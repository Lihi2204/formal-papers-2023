module

public import Papers.arxiv_2305_04932.OperatorPreliminaries
public import Papers.arxiv_2305_04932.ZOperatorsAndStability

/-!
# Idempotency and Range Monotonicity of Lyapunov and Stein Operators

This module formalizes Section 3, Part 1 (`main.tex`, lines 413–591)
of A. M. Encinas, Samir Mondal, and K. C. Sivakumar, "On an Analogue of a Property of Singular
$M$-matrices, for the Lyapunov and the Stein Operators" (`arXiv:2305.04932v1`) in Lean with
standard axioms:

1. **Concrete $2 \times 2$ range-monotonicity examples**:
   - `Matrix.lyapunovRangeMonotoneExMatrix` (`[[1, 1], [0, 0]]`): explicit entry formula for
     $L_A(X)$, singularity (`¬ IsUnit (lyapunovSymmMap A)`), range monotonicity
     (`Matrix.SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A)`), and failure of trivial range
     monotonicity (`¬ Matrix.SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A)`).
   - `Matrix.steinNotRangeMonotoneExMatrix` (`[[1, 1], [0, 1]]`): explicit entry formula for
     $S_A(X)$ and failure of both range monotonicity and trivial range monotonicity.
2. **Basic algebraic properties of the Lyapunov operator $L_A$**:
   bilinearity/linearity in $A$ (`Matrix.lyapunovSymmMap_smul_add_smul`), kernel and identity
   characterizations (`Matrix.lyapunovSymmMap_eq_zero_iff`, `Matrix.lyapunovSymmMap_eq_one_iff`),
   evaluation at the identity matrix $I$ (`Matrix.toMatrix_lyapunovSymmMap_one`,
   `Matrix.lyapunovSymmMap_add_transpose_eq_sq_one`), and orthogonal similarity equivariance
   (`Matrix.lyapunovSymmMap_conjSymm`).
3. **Lyapunov idempotent matrices ($L$-idempotent matrices)**:
   `Matrix.IsLyapunovIdempotent`, idempotency of $0$ and $\frac{1}{2} I$, scalar-multiple
   characterization (`Matrix.isLyapunovIdempotent_smul_iff_of_isLyapunovIdempotent`,
   `Matrix.isLyapunovIdempotent_smul_iff`), diagonal and spectral necessity
   (`Matrix.isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent`,
   `Matrix.exists_diagonal_and_spectrum_complex_of_isLyapunovIdempotent`,
   `Matrix.exists_diagonal_and_spectrum_real_of_isLyapunovIdempotent`), the sharp characterization
   `A = 0 ∨ A = (1 / 2 : ℝ) • 1` (`Matrix.isLyapunovIdempotent_iff_eq_zero_or_half_smul_one`), and
   the nonsingular specialization `A = (1 / 2 : ℝ) • 1`
   (`Matrix.eq_half_smul_one_of_isUnit_of_isLyapunovIdempotent`).
4. **Basic algebraic properties of the Stein operator $S_A$ and $S$-idempotent matrices**:
   linearity of $S_A$, orthogonal similarity equivariance (`Matrix.steinSymmMap_conjSymm`),
   identity and zero characterizations (`Matrix.steinSymmMap_eq_one_iff`,
   `Matrix.steinSymmMap_eq_zero_iff`), `Matrix.IsSteinIdempotent`, idempotency of $0$, $I$, and
   $-I$, the full characterization $S_A^2 = S_A \iff A^2 = A \lor A^2 = -A$
   (`Matrix.isSteinIdempotent_iff_sq_eq_self_or_neg`), and the nonsingular specialization
   $A = I \lor A = -I$ (`Matrix.eq_one_or_neg_one_of_isUnit_of_isSteinIdempotent`).
5. **Range monotonicity consequences**:
   range monotonicity of $L_A$ for every diagonal matrix with entries in $\{0, \frac{1}{2}\}$
   (and for every $L$-idempotent matrix), and range monotonicity of $S_A$ whenever
   $A^2 = A \lor A^2 = -A$ (equivalently, whenever $A$ is $S$-idempotent).

## Main declarations

* `Matrix.lyapunovRangeMonotoneExMatrix`,
  `Matrix.toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply`,
  `Matrix.not_isUnit_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`,
  `Matrix.isRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`,
  `Matrix.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`.
* `Matrix.steinNotRangeMonotoneExMatrix`,
  `Matrix.toMatrix_steinSymmMap_steinNotRangeMonotoneExMatrix_apply`,
  `Matrix.not_isRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix`.
* `Matrix.SymmFrobenius.conjSymm`, `Matrix.SymmFrobenius.conjSymm_def`,
  `Matrix.SymmFrobenius.toMatrix_conjSymm`.
* `Matrix.lyapunovSymmMap_smul_add_smul`, `Matrix.lyapunovSymmMap_eq_zero_iff`,
  `Matrix.lyapunovSymmMap_eq_one_iff`, `Matrix.lyapunovSymmMap_eq_id_iff`,
  `Matrix.toMatrix_lyapunovSymmMap_one`, `Matrix.lyapunovSymmMap_lyapunovSymmMap_one`,
  `Matrix.lyapunovSymmMap_add_transpose_eq_sq_one`, `Matrix.lyapunovSymmMap_conjSymm`.
* `Matrix.IsLyapunovIdempotent`, `Matrix.isLyapunovIdempotent_def`,
  `Matrix.isLyapunovIdempotent_iff`, `Matrix.isLyapunovIdempotent_iff_sq`,
  `Matrix.isLyapunovIdempotent_iff_forall_symmFrobenius`,
  `Matrix.isLyapunovIdempotent_iff_eq_zero_or_half_smul_one`, `Matrix.isLyapunovIdempotent_zero`,
  `Matrix.isLyapunovIdempotent_half_smul_one`,
  `Matrix.isLyapunovIdempotent_smul_iff_of_isLyapunovIdempotent`,
  `Matrix.isLyapunovIdempotent_smul_iff`,
  `Matrix.isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent`,
  `Matrix.exists_diagonal_and_spectrum_complex_of_isLyapunovIdempotent`,
  `Matrix.exists_diagonal_and_spectrum_real_of_isLyapunovIdempotent`,
  `Matrix.exists_diagonal_spectrum_not_isLyapunovIdempotent_fin_two`,
  `Matrix.eq_half_smul_one_of_isUnit_of_isLyapunovIdempotent`,
  `Matrix.isUnit_and_isLyapunovIdempotent_iff`.
* `Matrix.steinSymmMap_apply_add`, `Matrix.steinSymmMap_apply_smul`,
  `Matrix.steinSymmMap_conjSymm`, `Matrix.steinSymmMap_eq_one_iff`,
  `Matrix.steinSymmMap_eq_id_iff`, `Matrix.steinSymmMap_eq_zero_iff`.
* `Matrix.IsSteinIdempotent`, `Matrix.isSteinIdempotent_def`, `Matrix.isSteinIdempotent_iff`,
  `Matrix.isSteinIdempotent_iff_sq`, `Matrix.isSteinIdempotent_iff_forall_symmFrobenius`,
  `Matrix.isSteinIdempotent_zero`, `Matrix.isSteinIdempotent_one`,
  `Matrix.isSteinIdempotent_neg_one`, `Matrix.isSteinIdempotent_iff_sq_eq_self_or_neg`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_isSteinIdempotent`,
  `Matrix.isUnit_and_isSteinIdempotent_iff`.
* `Matrix.isRangeMonotoneOp_lyapunovSymmMap_of_isDiag_zero_or_half`,
  `Matrix.IsLyapunovIdempotent.isRangeMonotoneOp_lyapunovSymmMap`,
  `Matrix.isRangeMonotoneOp_steinSymmMap_of_sq_eq_self_or_neg`,
  `Matrix.IsSteinIdempotent.isRangeMonotoneOp_steinSymmMap`.

## Source correspondence

Corresponds to `main.tex`, Section 3, Part 1 (lines 413–591) of
`arXiv:2305.04932v1`:
* Example 3.1 (lines 413–433): `Matrix.lyapunovRangeMonotoneExMatrix`,
  `Matrix.toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply`,
  `Matrix.not_isUnit_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`,
  `Matrix.isRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`,
  `Matrix.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix`.
* Example 3.2 (`\label{remstein}`, lines 435–458): `Matrix.steinNotRangeMonotoneExMatrix`,
  `Matrix.toMatrix_steinSymmMap_steinNotRangeMonotoneExMatrix_apply`,
  `Matrix.not_isRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix`.
* Lemma 3.4 (`\label{Ly:properties1}`, lines 472–478): `Matrix.lyapunovSymmMap_smul_add_smul`,
  `Matrix.lyapunovSymmMap_eq_zero_iff`, `Matrix.lyapunovSymmMap_eq_one_iff`,
  `Matrix.toMatrix_lyapunovSymmMap_one`, `Matrix.lyapunovSymmMap_add_transpose_eq_sq_one`,
  `Matrix.lyapunovSymmMap_conjSymm`.
* Definition 3.5 (lines 487–489) and scaling remark (line 491): `Matrix.IsLyapunovIdempotent`,
  `Matrix.isLyapunovIdempotent_zero`, `Matrix.isLyapunovIdempotent_half_smul_one`,
  `Matrix.isLyapunovIdempotent_smul_iff_of_isLyapunovIdempotent`,
  `Matrix.isLyapunovIdempotent_smul_iff`.
* Theorem 3.6 (`\label{Ly:ch}`, lines 493–496):
  `Matrix.isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent`,
  `Matrix.exists_diagonal_and_spectrum_complex_of_isLyapunovIdempotent`,
  `Matrix.exists_diagonal_and_spectrum_real_of_isLyapunovIdempotent`,
  `Matrix.isLyapunovIdempotent_iff_eq_zero_or_half_smul_one`,
  `Matrix.exists_diagonal_spectrum_not_isLyapunovIdempotent_fin_two`,
  `Matrix.eq_half_smul_one_of_isUnit_of_isLyapunovIdempotent`.
* Lemma 3.7 (`\label{Ly:properties}`, lines 508–514): `Matrix.steinSymmMap_apply_add`,
  `Matrix.steinSymmMap_apply_smul`, `Matrix.steinSymmMap_conjSymm`,
  `Matrix.steinSymmMap_eq_one_iff`, `Matrix.steinSymmMap_eq_zero_iff`.
* Definition 3.8 (lines 530–532) and remark (line 534): `Matrix.IsSteinIdempotent`,
  `Matrix.isSteinIdempotent_zero`, `Matrix.isSteinIdempotent_one`,
  `Matrix.isSteinIdempotent_neg_one`.
* Theorem 3.9 (`\label{St:ch}`, lines 536–539):
  `Matrix.isSteinIdempotent_iff_sq_eq_self_or_neg`,
  `Matrix.eq_one_or_neg_one_of_isUnit_of_isSteinIdempotent`.
* Theorem 3.10 (`\label{idem_result}`, lines 587–591):
  `Matrix.isRangeMonotoneOp_lyapunovSymmMap_of_isDiag_zero_or_half`,
  `Matrix.IsLyapunovIdempotent.isRangeMonotoneOp_lyapunovSymmMap`,
  `Matrix.isRangeMonotoneOp_steinSymmMap_of_sq_eq_self_or_neg`,
  `Matrix.IsSteinIdempotent.isRangeMonotoneOp_steinSymmMap`.
-/

public section

namespace Papers.arxiv_2305_04932

open _root_.Matrix
open scoped _root_.Matrix

namespace Matrix

/-! ### 1. Examples of range monotone and non-range-monotone symmetric operators -/

section RangeMonotoneExamples

/-- The $2 \times 2$ upper-triangular idempotent matrix `[[1, 1], [0, 0]]`, whose symmetric Lyapunov
operator is singular and range monotone, yet not trivially range monotone. -/
def lyapunovRangeMonotoneExMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Explicit entry formulas for `lyapunovSymmMap lyapunovRangeMonotoneExMatrix X`. -/
theorem toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply (X : SymmFrobenius (Fin 2)) :
    (lyapunovSymmMap lyapunovRangeMonotoneExMatrix X).toMatrix 0 0 =
        2 * (X.toMatrix 0 0 + X.toMatrix 0 1) ∧
      (lyapunovSymmMap lyapunovRangeMonotoneExMatrix X).toMatrix 0 1 =
        X.toMatrix 0 1 + X.toMatrix 1 1 ∧
      (lyapunovSymmMap lyapunovRangeMonotoneExMatrix X).toMatrix 1 0 =
        X.toMatrix 0 1 + X.toMatrix 1 1 ∧
      (lyapunovSymmMap lyapunovRangeMonotoneExMatrix X).toMatrix 1 1 = 0 := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [toMatrix_lyapunovSymmMap, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, lyapunovRangeMonotoneExMatrix, Matrix.of_apply,
      ↓reduceIte, h10]
    ring
  · simp only [toMatrix_lyapunovSymmMap, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, lyapunovRangeMonotoneExMatrix, Matrix.of_apply,
      ↓reduceIte, one_ne_zero]
    ring
  · simp only [toMatrix_lyapunovSymmMap, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, lyapunovRangeMonotoneExMatrix, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, h10]
    ring
  · simp only [toMatrix_lyapunovSymmMap, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, lyapunovRangeMonotoneExMatrix, Matrix.of_apply,
      one_ne_zero, ↓reduceIte]
    ring

/-- The Lyapunov operator `lyapunovSymmMap lyapunovRangeMonotoneExMatrix` is singular, as witnessed
by `[[1, -1], [-1, 1]] ≠ 0` in its kernel. -/
theorem not_isUnit_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix :
    ¬ IsUnit (lyapunovSymmMap lyapunovRangeMonotoneExMatrix) := by
  intro hunit
  let X₀ : SymmFrobenius (Fin 2) :=
    SymmFrobenius.symmSingle 0 0 + SymmFrobenius.symmSingle 1 1 - SymmFrobenius.symmSingle 0 1
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (congrArg SymmFrobenius.toMatrix h0) 0) 0
    simp [X₀, SymmFrobenius.toMatrix_symmSingle_apply] at h00
  have hLX₀ : lyapunovSymmMap lyapunovRangeMonotoneExMatrix X₀ = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply X₀
    apply SymmFrobenius.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h00]; simp [X₀, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h01]; simp [X₀, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h10]; simp [X₀, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h11]; simp
  have hinj : Function.Injective (lyapunovSymmMap lyapunovRangeMonotoneExMatrix) :=
    (Module.End.isUnit_iff _).mp hunit |>.1
  exact hX₀_ne (hinj (hLX₀.trans (map_zero _).symm))

/-- The Lyapunov operator `lyapunovSymmMap lyapunovRangeMonotoneExMatrix` is range monotone. -/
theorem isRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix :
    SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap lyapunovRangeMonotoneExMatrix) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff]
  rintro X hLX ⟨Y, rfl⟩
  set L := lyapunovSymmMap lyapunovRangeMonotoneExMatrix
  have hX11 : (L Y).toMatrix 1 1 = 0 :=
    (toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply Y).2.2.2
  have hL2_11 : (L (L Y)).toMatrix 1 1 = 0 :=
    (toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply (L Y)).2.2.2
  have h11_quad : star (Pi.single (1 : Fin 2) (1 : ℝ)) ⬝ᵥ
      ((L (L Y)).toMatrix *ᵥ Pi.single 1 1) = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hL2_11]
  have hcol1 := hLX.dotProduct_mulVec_zero_iff.mp h11_quad
  have hL2_01 : (L (L Y)).toMatrix 0 1 = 0 := by
    simpa using congrFun hcol1 0
  rw [(toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply (L Y)).2.1, hX11,
    add_zero] at hL2_01
  have hX10 : (L Y).toMatrix 1 0 = 0 := by
    rw [(L Y).toMatrix_apply_comm 1 0, hL2_01]
  have h00_nonneg : 0 ≤ (L (L Y)).toMatrix 0 0 := by
    have h := hLX.dotProduct_mulVec_nonneg (Pi.single (0 : Fin 2) (1 : ℝ))
    simpa using h
  rw [(toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply (L Y)).1, hL2_01,
    add_zero] at h00_nonneg
  have hX00_nonneg : 0 ≤ (L Y).toMatrix 0 0 := by linarith
  have hX_eq : (L Y).toMatrix =
      ((L Y).toMatrix 0 0) • (SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SymmFrobenius.toMatrix_symmSingle_apply, hL2_01, hX10, hX11]
  rw [hX_eq]
  exact (SymmFrobenius.posSemidef_toMatrix_symmSingle_self (0 : Fin 2)).smul hX00_nonneg

/-- The Lyapunov operator `lyapunovSymmMap lyapunovRangeMonotoneExMatrix` is not trivially range
monotone, as witnessed by `[[1, 0], [0, 0]] ∈ LinearMap.range L_A`. -/
theorem not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp
      (lyapunovSymmMap lyapunovRangeMonotoneExMatrix) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]
  push Not
  let X₁ : SymmFrobenius (Fin 2) := SymmFrobenius.symmSingle 0 0
  let Y₁ : SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • SymmFrobenius.symmSingle 0 0
  have hLY₁ : lyapunovSymmMap lyapunovRangeMonotoneExMatrix Y₁ = X₁ := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply Y₁
    apply SymmFrobenius.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h00]; simp [X₁, Y₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h01]; simp [X₁, Y₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h10]; simp [X₁, Y₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h11]; simp [X₁, SymmFrobenius.toMatrix_symmSingle_apply]
  have hLX₁ : lyapunovSymmMap lyapunovRangeMonotoneExMatrix X₁ = (2 : ℝ) • X₁ := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      toMatrix_lyapunovSymmMap_lyapunovRangeMonotoneExMatrix_apply X₁
    apply SymmFrobenius.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h00]; simp [X₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h01]; simp [X₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h10]; simp [X₁, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h11]; simp [X₁, SymmFrobenius.toMatrix_symmSingle_apply]
  refine ⟨X₁, ?_, ⟨Y₁, hLY₁⟩, SymmFrobenius.symmSingle_ne_zero 0 0⟩
  rw [hLX₁, map_smul]
  exact (SymmFrobenius.posSemidef_toMatrix_symmSingle_self (0 : Fin 2)).smul (by norm_num)

/-- The $2 \times 2$ Jordan block `[[1, 1], [0, 1]]`, whose symmetric Stein operator fails to be
range monotone (and hence also fails to be trivially range monotone). -/
def steinNotRangeMonotoneExMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Explicit entry formulas for `steinSymmMap steinNotRangeMonotoneExMatrix X`. -/
theorem toMatrix_steinSymmMap_steinNotRangeMonotoneExMatrix_apply (X : SymmFrobenius (Fin 2)) :
    (steinSymmMap steinNotRangeMonotoneExMatrix X).toMatrix 0 0 =
        -(2 * X.toMatrix 0 1 + X.toMatrix 1 1) ∧
      (steinSymmMap steinNotRangeMonotoneExMatrix X).toMatrix 0 1 = -X.toMatrix 1 1 ∧
      (steinSymmMap steinNotRangeMonotoneExMatrix X).toMatrix 1 0 = -X.toMatrix 1 1 ∧
      (steinSymmMap steinNotRangeMonotoneExMatrix X).toMatrix 1 1 = 0 := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have h10_le : ¬ ((1 : Fin 2) ≤ 0) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [toMatrix_steinSymmMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, steinNotRangeMonotoneExMatrix, Matrix.of_apply, ↓reduceIte,
      Fin.zero_le, h10]
    ring
  · simp only [toMatrix_steinSymmMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, steinNotRangeMonotoneExMatrix, Matrix.of_apply, le_refl, ↓reduceIte,
      Fin.zero_le, h10_le]
    ring
  · simp only [toMatrix_steinSymmMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, steinNotRangeMonotoneExMatrix, Matrix.of_apply, le_refl, ↓reduceIte,
      Fin.zero_le, h10_le]
    ring
  · simp only [toMatrix_steinSymmMap, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, steinNotRangeMonotoneExMatrix, Matrix.of_apply, le_refl, ↓reduceIte,
      h10_le]
    ring

/-- The Stein operator `steinSymmMap steinNotRangeMonotoneExMatrix` is not range monotone, as
witnessed by `X = [[-1, 0], [0, 0]] = S_A([[0, 1/2], [1/2, 0]])` with `S_A(X) = 0`. -/
theorem not_isRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix :
    ¬ SymmFrobenius.IsRangeMonotoneOp (steinSymmMap steinNotRangeMonotoneExMatrix) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff]
  push Not
  let X : SymmFrobenius (Fin 2) := -SymmFrobenius.symmSingle 0 0
  let Y : SymmFrobenius (Fin 2) := (1 / 2 : ℝ) • SymmFrobenius.symmSingle 0 1
  have hSY : steinSymmMap steinNotRangeMonotoneExMatrix Y = X := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      toMatrix_steinSymmMap_steinNotRangeMonotoneExMatrix_apply Y
    apply SymmFrobenius.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h00]; simp [X, Y, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h01]; simp [X, Y, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h10]; simp [X, Y, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h11]; simp [X, SymmFrobenius.toMatrix_symmSingle_apply]
  have hSX : steinSymmMap steinNotRangeMonotoneExMatrix X = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ :=
      toMatrix_steinSymmMap_steinNotRangeMonotoneExMatrix_apply X
    apply SymmFrobenius.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [h00]; simp [X, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h01]; simp [X, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h10]; simp [X, SymmFrobenius.toMatrix_symmSingle_apply]
    · rw [h11]; simp
  refine ⟨X, ?_, ⟨Y, hSY⟩, fun hpsd ↦ ?_⟩
  · rw [hSX, map_zero]
    exact Matrix.PosSemidef.zero
  · have h00 := hpsd.dotProduct_mulVec_nonneg (Pi.single (0 : Fin 2) (1 : ℝ))
    simp [X] at h00
    norm_num at h00

/-- The Stein operator `steinSymmMap steinNotRangeMonotoneExMatrix` is not trivially range
monotone. -/
theorem not_isTriviallyRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp
      (steinSymmMap steinNotRangeMonotoneExMatrix) :=
  fun h ↦ not_isRangeMonotoneOp_steinSymmMap_steinNotRangeMonotoneExMatrix h.isRangeMonotoneOp

end RangeMonotoneExamples

/-! ### 2. Orthogonal congruence on `SymmFrobenius` and basic properties of $L_A$ -/

section ConjSymm

variable {ι : Type*} [Fintype ι]

/-- Symmetric matrix congruence `X ↦ P * X * Pᵀ` on `Matrix.SymmFrobenius ι`. -/
@[expose] def SymmFrobenius.conjSymm (P : Matrix ι ι ℝ) (X : SymmFrobenius ι) : SymmFrobenius ι :=
  SymmFrobenius.ofIsSymm (P * X.toMatrix * Pᵀ) (by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, X.transpose_toMatrix,
      Matrix.mul_assoc])

/-- Definitional formula for `Matrix.SymmFrobenius.conjSymm`. -/
theorem SymmFrobenius.conjSymm_def (P : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    SymmFrobenius.conjSymm P X =
      SymmFrobenius.ofIsSymm (P * X.toMatrix * Pᵀ) (by
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, X.transpose_toMatrix,
          Matrix.mul_assoc]) :=
  rfl

@[simp, grind =]
theorem SymmFrobenius.toMatrix_conjSymm (P : Matrix ι ι ℝ) (X : SymmFrobenius ι) :
    (SymmFrobenius.conjSymm P X).toMatrix = P * X.toMatrix * Pᵀ :=
  rfl

end ConjSymm

section LyapunovProperties

variable {ι : Type*} [Fintype ι]

/-- Linearity of `Matrix.lyapunovSymmMap` in the drift matrix:
`lyapunovSymmMap (t • A + s • B) = t • lyapunovSymmMap A + s • lyapunovSymmMap B`. -/
theorem lyapunovSymmMap_smul_add_smul (t s : ℝ) (A B : Matrix ι ι ℝ) :
    lyapunovSymmMap (t • A + s • B) = t • lyapunovSymmMap A + s • lyapunovSymmMap B := by
  rw [lyapunovSymmMap_add, lyapunovSymmMap_smul, lyapunovSymmMap_smul]

/-- `lyapunovSymmMap A = 0` if and only if `A = 0`. -/
theorem lyapunovSymmMap_eq_zero_iff {A : Matrix ι ι ℝ} :
    lyapunovSymmMap A = 0 ↔ A = 0 := by
  rw [← forall_symmFrobenius_mul_add_transpose_eq_zero_iff]
  refine ⟨fun h X ↦ ?_, fun h ↦ LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective (h X)⟩
  simpa using congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)

/-- `lyapunovSymmMap A = 1` if and only if `A = (1 / 2 : ℝ) • 1`. -/
theorem lyapunovSymmMap_eq_one_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    lyapunovSymmMap A = 1 ↔ A = (1 / 2 : ℝ) • 1 := by
  rw [← forall_symmFrobenius_mul_add_transpose_eq_self_iff]
  refine ⟨fun h X ↦ ?_, fun h ↦ LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective (h X)⟩
  simpa using congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)

/-- `lyapunovSymmMap A = LinearMap.id` if and only if `A = (1 / 2 : ℝ) • 1`. -/
theorem lyapunovSymmMap_eq_id_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    lyapunovSymmMap A = LinearMap.id ↔ A = (1 / 2 : ℝ) • 1 :=
  lyapunovSymmMap_eq_one_iff

/-- Evaluating `lyapunovSymmMap A` at the symmetric identity matrix yields `A + Aᵀ`. -/
theorem toMatrix_lyapunovSymmMap_one [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (lyapunovSymmMap A (SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one)).toMatrix = A + Aᵀ := by
  simp

/-- Applying `lyapunovSymmMap A` twice to the identity matrix agrees with
`(lyapunovSymmMap A ^ 2)`. -/
theorem lyapunovSymmMap_lyapunovSymmMap_one [DecidableEq ι] (A : Matrix ι ι ℝ) :
    lyapunovSymmMap A (lyapunovSymmMap A (SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one)) =
      (lyapunovSymmMap A ^ 2) (SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one) := by
  simp [sq]

/-- Evaluating `lyapunovSymmMap A` at `A + Aᵀ` yields `(lyapunovSymmMap A ^ 2) I`. -/
theorem lyapunovSymmMap_add_transpose_eq_sq_one [DecidableEq ι] (A : Matrix ι ι ℝ) :
    lyapunovSymmMap A
        (SymmFrobenius.ofIsSymm (A + Aᵀ)
          (by rw [IsSymm, transpose_add, transpose_transpose, add_comm])) =
      (lyapunovSymmMap A ^ 2) (SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one) := by
  have h1 : SymmFrobenius.ofIsSymm (A + Aᵀ)
      (by rw [IsSymm, transpose_add, transpose_transpose, add_comm]) =
      lyapunovSymmMap A (SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one) :=
    SymmFrobenius.toMatrix_injective (by simp)
  rw [h1, lyapunovSymmMap_lyapunovSymmMap_one]

/-- Orthogonal similarity equivariance of `Matrix.lyapunovSymmMap`: for any orthogonal matrix `P`
(`P * Pᵀ = 1` and `Pᵀ * P = 1`),
`lyapunovSymmMap (P * A * Pᵀ) (conjSymm P X) = conjSymm P (lyapunovSymmMap A X)`. -/
theorem lyapunovSymmMap_conjSymm [DecidableEq ι] (P A : Matrix ι ι ℝ) (_hP₁ : P * Pᵀ = 1)
    (hP₂ : Pᵀ * P = 1) (X : SymmFrobenius ι) :
    lyapunovSymmMap (P * A * Pᵀ) (SymmFrobenius.conjSymm P X) =
      SymmFrobenius.conjSymm P (lyapunovSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  simp only [toMatrix_lyapunovSymmMap, SymmFrobenius.toMatrix_conjSymm, transpose_mul,
    transpose_transpose, mul_add, add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᵀ P, hP₂, Matrix.one_mul, ← Matrix.mul_assoc Pᵀ P, hP₂, Matrix.one_mul]

end LyapunovProperties

/-! ### 3. Lyapunov idempotent ($L$-idempotent) matrices -/

section LyapunovIdempotent

variable {ι : Type*} [Fintype ι]

/-- A square matrix `A : Matrix ι ι ℝ` is **Lyapunov idempotent** ($L$-idempotent) if its
symmetric Lyapunov operator `lyapunovSymmMap A` is idempotent. -/
def IsLyapunovIdempotent (A : Matrix ι ι ℝ) : Prop :=
  IsIdempotentElem (lyapunovSymmMap A)

/-- Definitional expansion of `Matrix.IsLyapunovIdempotent`. -/
theorem isLyapunovIdempotent_def (A : Matrix ι ι ℝ) :
    IsLyapunovIdempotent A ↔ IsIdempotentElem (lyapunovSymmMap A) :=
  Iff.rfl

@[simp, grind =]
theorem isLyapunovIdempotent_iff {A : Matrix ι ι ℝ} :
    IsLyapunovIdempotent A ↔ IsIdempotentElem (lyapunovSymmMap A) :=
  Iff.rfl

/-- Squared-operator form of `Matrix.IsLyapunovIdempotent`. -/
theorem isLyapunovIdempotent_iff_sq {A : Matrix ι ι ℝ} :
    IsLyapunovIdempotent A ↔ lyapunovSymmMap A ^ 2 = lyapunovSymmMap A := by
  rw [isLyapunovIdempotent_iff, IsIdempotentElem, ← sq]

/-- Entrywise symmetric-matrix identity characterizing `Matrix.IsLyapunovIdempotent`. -/
theorem isLyapunovIdempotent_iff_forall_symmFrobenius [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsLyapunovIdempotent A ↔
      ∀ X : SymmFrobenius ι,
        A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 =
          A * X.toMatrix + X.toMatrix * Aᵀ := by
  rw [isLyapunovIdempotent_iff_sq]
  constructor
  · intro h X
    have hX := congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)
    change (lyapunovSymmMap A (lyapunovSymmMap A X)).toMatrix =
      (lyapunovSymmMap A X).toMatrix at hX
    simp only [toMatrix_lyapunovSymmMap, mul_add, add_mul] at hX
    have hexpand :
        A * (A * X.toMatrix) + A * (X.toMatrix * Aᵀ) +
            (A * X.toMatrix * Aᵀ + X.toMatrix * Aᵀ * Aᵀ) =
          A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 := by
      rw [sq, sq, two_smul]
      simp only [Matrix.mul_assoc]
      abel
    rwa [hexpand] at hX
  · intro h
    refine LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective ?_
    change (lyapunovSymmMap A (lyapunovSymmMap A X)).toMatrix =
      (lyapunovSymmMap A X).toMatrix
    simp only [toMatrix_lyapunovSymmMap, mul_add, add_mul]
    have hexpand :
        A * (A * X.toMatrix) + A * (X.toMatrix * Aᵀ) +
            (A * X.toMatrix * Aᵀ + X.toMatrix * Aᵀ * Aᵀ) =
          A ^ 2 * X.toMatrix + (2 : ℝ) • (A * X.toMatrix * Aᵀ) + X.toMatrix * (Aᵀ) ^ 2 := by
      rw [sq, sq, two_smul]
      simp only [Matrix.mul_assoc]
      abel
    rw [hexpand, h X]

/-- Sharp algebraic characterization of `Matrix.IsLyapunovIdempotent`: `IsLyapunovIdempotent A`
holds if and only if `A = 0 ∨ A = (1 / 2 : ℝ) • 1`. -/
theorem isLyapunovIdempotent_iff_eq_zero_or_half_smul_one [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsLyapunovIdempotent A ↔ A = 0 ∨ A = (1 / 2 : ℝ) • 1 :=
  isLyapunovIdempotent_iff_forall_symmFrobenius.trans forall_symmFrobenius_lyapunov_sq_eq_iff

/-- The zero matrix is Lyapunov idempotent. -/
theorem isLyapunovIdempotent_zero : IsLyapunovIdempotent (0 : Matrix ι ι ℝ) := by
  rw [isLyapunovIdempotent_iff, lyapunovSymmMap_zero]
  exact IsIdempotentElem.zero

/-- The scalar matrix `(1 / 2 : ℝ) • 1` is Lyapunov idempotent. -/
theorem isLyapunovIdempotent_half_smul_one [DecidableEq ι] :
    IsLyapunovIdempotent ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) :=
  isLyapunovIdempotent_iff_eq_zero_or_half_smul_one.mpr (.inr rfl)

/-- Scaling property for an $L$-idempotent matrix `A`: `t • A` is $L$-idempotent if and only if
`t = 0`, `A = 0`, or `t = 1`. -/
theorem isLyapunovIdempotent_smul_iff_of_isLyapunovIdempotent {A : Matrix ι ι ℝ}
    (hA : IsLyapunovIdempotent A) (t : ℝ) :
    IsLyapunovIdempotent (t • A) ↔ t = 0 ∨ A = 0 ∨ t = 1 := by
  rw [isLyapunovIdempotent_iff, IsIdempotentElem, lyapunovSymmMap_smul, smul_mul_smul_comm]
  have hidem : lyapunovSymmMap A * lyapunovSymmMap A = lyapunovSymmMap A := hA.eq
  rw [hidem, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, lyapunovSymmMap_eq_zero_iff]
  constructor
  · rintro (ht | hA0)
    · have ht' : t * (t - 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp ht' with rfl | ht1
      · exact .inl rfl
      · exact .inr (.inr (sub_eq_zero.mp ht1))
    · exact .inr (.inl hA0)
  · rintro (rfl | rfl | rfl)
    · exact .inl (by ring)
    · exact .inr rfl
    · exact .inl (by ring)

/-- General scalar-multiple characterization of `Matrix.IsLyapunovIdempotent`: `t • A` is
$L$-idempotent if and only if `t = 0`, `A = 0`, or `t • A = (1 / 2 : ℝ) • 1`. -/
theorem isLyapunovIdempotent_smul_iff [DecidableEq ι] (t : ℝ) (A : Matrix ι ι ℝ) :
    IsLyapunovIdempotent (t • A) ↔ t = 0 ∨ A = 0 ∨ t • A = (1 / 2 : ℝ) • 1 := by
  rw [isLyapunovIdempotent_iff_eq_zero_or_half_smul_one, smul_eq_zero, or_assoc]

/-- Necessity in Theorem 3.6: every $L$-idempotent matrix is diagonal and its diagonal entries
belong to `{0, 1 / 2}`. -/
theorem isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent {A : Matrix ι ι ℝ}
    (hA : IsLyapunovIdempotent A) :
    (∀ i j : ι, i ≠ j → A i j = 0) ∧ ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2 := by
  classical
  exact isDiag_and_diag_zero_or_half_of_lyapunov_sq_eq
    (isLyapunovIdempotent_iff_forall_symmFrobenius.mp hA)

/-- Complex spectral necessity in Theorem 3.6: every $L$-idempotent matrix is diagonal and its
complex spectrum is contained in `{0, 1 / 2}`. -/
theorem exists_diagonal_and_spectrum_complex_of_isLyapunovIdempotent [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsLyapunovIdempotent A) :
    (∃ d : ι → ℝ, A = diagonal d) ∧ spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, (1 / 2 : ℂ)} :=
  exists_diagonal_and_spectrum_of_lyapunov_sq_eq
    (isLyapunovIdempotent_iff_forall_symmFrobenius.mp hA)

/-- Real spectral necessity in Theorem 3.6: every $L$-idempotent matrix is diagonal and its real
spectrum is contained in `{0, 1 / 2}`. -/
theorem exists_diagonal_and_spectrum_real_of_isLyapunovIdempotent [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsLyapunovIdempotent A) :
    (∃ d : ι → ℝ, A = diagonal d) ∧ spectrum ℝ A ⊆ {0, (1 / 2 : ℝ)} :=
  isDiag_zero_or_half_iff_diagonal_and_spectrum_real.mp
    (isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent hA)

/-- Concrete $2 \times 2$ counterexample showing that the converse of Theorem 3.6 fails when both
`0` and `1 / 2` occur on the diagonal: `A = diag(1 / 2, 0)` is diagonal with spectrum `{0, 1 / 2}`,
yet `¬ IsLyapunovIdempotent A`. -/
theorem exists_diagonal_spectrum_not_isLyapunovIdempotent_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ d : Fin 2 → ℝ, A = diagonal d) ∧
        spectrum ℂ (A.map Complex.ofRealHom) ⊆ {0, (1 / 2 : ℂ)} ∧
        spectrum ℝ A ⊆ {0, (1 / 2 : ℝ)} ∧
        ¬ IsLyapunovIdempotent A := by
  obtain ⟨A, X, hdiag, hspecC, hspecR, hne⟩ := exists_diagonal_spectrum_not_lyapunov_sq_eq_fin_two
  exact ⟨A, hdiag, hspecC, hspecR, fun hA ↦
    hne (isLyapunovIdempotent_iff_forall_symmFrobenius.mp hA X)⟩

/-- Nonsingular specialization of Theorem 3.6: the only invertible $L$-idempotent matrix is
`(1 / 2 : ℝ) • 1`. -/
theorem eq_half_smul_one_of_isUnit_of_isLyapunovIdempotent [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hidem : IsLyapunovIdempotent A) :
    A = (1 / 2 : ℝ) • 1 :=
  eq_half_smul_one_of_isUnit_of_lyapunov_sq_eq hA
    (isLyapunovIdempotent_iff_forall_symmFrobenius.mp hidem)

/-- Equivalence characterizing nonsingular $L$-idempotent matrices. -/
theorem isUnit_and_isLyapunovIdempotent_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsUnit A ∧ IsLyapunovIdempotent A ↔ A = (1 / 2 : ℝ) • 1 := by
  refine ⟨fun ⟨hA, hidem⟩ ↦ eq_half_smul_one_of_isUnit_of_isLyapunovIdempotent hA hidem, ?_⟩
  rintro rfl
  refine ⟨⟨⟨(1 / 2 : ℝ) • 1, (2 : ℝ) • 1, ?_, ?_⟩, rfl⟩, isLyapunovIdempotent_half_smul_one⟩
  · rw [smul_mul_smul_comm, mul_one]; norm_num
  · rw [smul_mul_smul_comm, mul_one]; norm_num

end LyapunovIdempotent

/-! ### 4. Basic properties of the Stein operator $S_A$ and $S$-idempotent matrices -/

section SteinPropertiesAndIdempotent

variable {ι : Type*} [Fintype ι]

/-- Additivity of `Matrix.steinSymmMap A` on symmetric matrices. -/
theorem steinSymmMap_apply_add (A : Matrix ι ι ℝ) (X Y : SymmFrobenius ι) :
    steinSymmMap A (X + Y) = steinSymmMap A X + steinSymmMap A Y :=
  map_add (steinSymmMap A) X Y

/-- Scalar homogeneity of `Matrix.steinSymmMap A` on symmetric matrices. -/
theorem steinSymmMap_apply_smul (A : Matrix ι ι ℝ) (c : ℝ) (X : SymmFrobenius ι) :
    steinSymmMap A (c • X) = c • steinSymmMap A X :=
  map_smul (steinSymmMap A) c X

/-- Orthogonal similarity equivariance of `Matrix.steinSymmMap`: for any orthogonal matrix `P`
(`P * Pᵀ = 1` and `Pᵀ * P = 1`),
`steinSymmMap (P * A * Pᵀ) (conjSymm P X) = conjSymm P (steinSymmMap A X)`. -/
theorem steinSymmMap_conjSymm [DecidableEq ι] (P A : Matrix ι ι ℝ) (_hP₁ : P * Pᵀ = 1)
    (hP₂ : Pᵀ * P = 1) (X : SymmFrobenius ι) :
    steinSymmMap (P * A * Pᵀ) (SymmFrobenius.conjSymm P X) =
      SymmFrobenius.conjSymm P (steinSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  simp only [toMatrix_steinSymmMap, SymmFrobenius.toMatrix_conjSymm, transpose_mul,
    transpose_transpose, mul_sub, sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pᵀ P, hP₂, Matrix.one_mul, ← Matrix.mul_assoc Pᵀ P, hP₂, Matrix.one_mul]

/-- `steinSymmMap A = 1` if and only if `A = 0`. -/
theorem steinSymmMap_eq_one_iff {A : Matrix ι ι ℝ} :
    steinSymmMap A = 1 ↔ A = 0 := by
  rw [← forall_symmFrobenius_conj_eq_zero_iff]
  constructor
  · intro h X
    have hX := congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)
    change X.toMatrix - A * X.toMatrix * Aᵀ = X.toMatrix at hX
    have hneg : -(A * X.toMatrix * Aᵀ) = 0 :=
      add_left_cancel (a := X.toMatrix) (by simpa [sub_eq_add_neg] using hX)
    exact neg_eq_zero.mp hneg
  · intro h
    refine LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective ?_
    change X.toMatrix - A * X.toMatrix * Aᵀ = X.toMatrix
    rw [h X, sub_zero]

/-- `steinSymmMap A = LinearMap.id` if and only if `A = 0`. -/
theorem steinSymmMap_eq_id_iff {A : Matrix ι ι ℝ} :
    steinSymmMap A = LinearMap.id ↔ A = 0 :=
  steinSymmMap_eq_one_iff

/-- `steinSymmMap A = 0` if and only if `A = 1 ∨ A = -1`. -/
theorem steinSymmMap_eq_zero_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    steinSymmMap A = 0 ↔ A = 1 ∨ A = -1 := by
  rw [← forall_symmFrobenius_conj_eq_self_iff]
  constructor
  · intro h X
    have hX := congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)
    change X.toMatrix - A * X.toMatrix * Aᵀ = 0 at hX
    exact (sub_eq_zero.mp hX).symm
  · intro h
    refine LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective ?_
    change X.toMatrix - A * X.toMatrix * Aᵀ = 0
    rw [h X, sub_self]

/-- A square matrix `A : Matrix ι ι ℝ` is **Stein idempotent** ($S$-idempotent) if its symmetric
Stein operator `steinSymmMap A` is idempotent. -/
def IsSteinIdempotent (A : Matrix ι ι ℝ) : Prop :=
  IsIdempotentElem (steinSymmMap A)

/-- Definitional expansion of `Matrix.IsSteinIdempotent`. -/
theorem isSteinIdempotent_def (A : Matrix ι ι ℝ) :
    IsSteinIdempotent A ↔ IsIdempotentElem (steinSymmMap A) :=
  Iff.rfl

@[simp, grind =]
theorem isSteinIdempotent_iff {A : Matrix ι ι ℝ} :
    IsSteinIdempotent A ↔ IsIdempotentElem (steinSymmMap A) :=
  Iff.rfl

/-- Squared-operator form of `Matrix.IsSteinIdempotent`. -/
theorem isSteinIdempotent_iff_sq {A : Matrix ι ι ℝ} :
    IsSteinIdempotent A ↔ steinSymmMap A ^ 2 = steinSymmMap A := by
  rw [isSteinIdempotent_iff, IsIdempotentElem, ← sq]

/-- Entrywise symmetric-matrix conjugation identity characterizing `Matrix.IsSteinIdempotent`. -/
theorem isSteinIdempotent_iff_forall_symmFrobenius [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsSteinIdempotent A ↔
      ∀ X : SymmFrobenius ι, A * X.toMatrix * Aᵀ = A ^ 2 * X.toMatrix * (Aᵀ) ^ 2 := by
  rw [isSteinIdempotent_iff_sq]
  have hsq_apply : ∀ X : SymmFrobenius ι,
      ((steinSymmMap A ^ 2) X).toMatrix =
        X.toMatrix - (2 : ℝ) • (A * X.toMatrix * Aᵀ) + A ^ 2 * X.toMatrix * (Aᵀ) ^ 2 := by
    intro X
    change (steinSymmMap A (steinSymmMap A X)).toMatrix = _
    simp only [toMatrix_steinSymmMap, mul_sub, sub_mul, two_smul, sq]
    simp only [Matrix.mul_assoc]
    abel
  constructor
  · intro h X
    have hX := congrArg SymmFrobenius.toMatrix (LinearMap.congr_fun h X)
    rw [hsq_apply, toMatrix_steinSymmMap, two_smul] at hX
    have hdiff :
        (X.toMatrix - (A * X.toMatrix * Aᵀ + A * X.toMatrix * Aᵀ) +
            A ^ 2 * X.toMatrix * (Aᵀ) ^ 2) - (X.toMatrix - A * X.toMatrix * Aᵀ) = 0 :=
      sub_eq_zero.mpr hX
    have hsimp :
        A ^ 2 * X.toMatrix * (Aᵀ) ^ 2 - A * X.toMatrix * Aᵀ = 0 := by
      calc A ^ 2 * X.toMatrix * (Aᵀ) ^ 2 - A * X.toMatrix * Aᵀ
          = (X.toMatrix - (A * X.toMatrix * Aᵀ + A * X.toMatrix * Aᵀ) +
              A ^ 2 * X.toMatrix * (Aᵀ) ^ 2) - (X.toMatrix - A * X.toMatrix * Aᵀ) := by abel
        _ = 0 := hdiff
    exact (sub_eq_zero.mp hsimp).symm
  · intro h
    refine LinearMap.ext fun X ↦ SymmFrobenius.toMatrix_injective ?_
    rw [hsq_apply, toMatrix_steinSymmMap, ← h X, two_smul]
    abel

/-- Characterization of $S$-idempotent matrices (Theorem 3.9): `IsSteinIdempotent A` holds if and
only if `A ^ 2 = A ∨ A ^ 2 = -A`. -/
theorem isSteinIdempotent_iff_sq_eq_self_or_neg [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsSteinIdempotent A ↔ A ^ 2 = A ∨ A ^ 2 = -A :=
  isSteinIdempotent_iff_forall_symmFrobenius.trans forall_symmFrobenius_conj_sq_eq_iff

/-- The zero matrix is Stein idempotent. -/
theorem isSteinIdempotent_zero : IsSteinIdempotent (0 : Matrix ι ι ℝ) := by
  classical
  exact isSteinIdempotent_iff_sq_eq_self_or_neg.mpr (.inl (by simp))

/-- The identity matrix is Stein idempotent. -/
theorem isSteinIdempotent_one [DecidableEq ι] : IsSteinIdempotent (1 : Matrix ι ι ℝ) :=
  isSteinIdempotent_iff_sq_eq_self_or_neg.mpr (.inl (one_pow 2))

/-- The negative identity matrix `-1` is Stein idempotent. -/
theorem isSteinIdempotent_neg_one [DecidableEq ι] : IsSteinIdempotent (-1 : Matrix ι ι ℝ) :=
  isSteinIdempotent_iff_sq_eq_self_or_neg.mpr (.inr (by simp))

/-- Nonsingular specialization of Theorem 3.9: the only invertible $S$-idempotent matrices are
`1` and `-1`. -/
theorem eq_one_or_neg_one_of_isUnit_of_isSteinIdempotent [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : IsUnit A) (hidem : IsSteinIdempotent A) :
    A = 1 ∨ A = -1 :=
  eq_one_or_neg_one_of_isUnit_of_sq_eq_self_or_neg hA
    (isSteinIdempotent_iff_sq_eq_self_or_neg.mp hidem)

/-- Equivalence characterizing nonsingular $S$-idempotent matrices. -/
theorem isUnit_and_isSteinIdempotent_iff [DecidableEq ι] {A : Matrix ι ι ℝ} :
    IsUnit A ∧ IsSteinIdempotent A ↔ A = 1 ∨ A = -1 := by
  refine ⟨fun ⟨hA, hidem⟩ ↦ eq_one_or_neg_one_of_isUnit_of_isSteinIdempotent hA hidem, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨isUnit_one, isSteinIdempotent_one⟩
  · exact ⟨isUnit_one.neg, isSteinIdempotent_neg_one⟩

end SteinPropertiesAndIdempotent

/-! ### 5. Range monotonicity for diagonal $\{0, \frac{1}{2}\}$ and $S$-idempotent matrices -/

section IdempotentRangeMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Theorem 3.10(a): if `A : Matrix ι ι ℝ` is diagonal with diagonal entries in `{0, 1 / 2}`, then
`lyapunovSymmMap A` is range monotone on `Matrix.SymmFrobenius ι`. -/
theorem isRangeMonotoneOp_lyapunovSymmMap_of_isDiag_zero_or_half {A : Matrix ι ι ℝ}
    (hoff : ∀ i j : ι, i ≠ j → A i j = 0) (hdiag : ∀ i : ι, A i i = 0 ∨ A i i = 1 / 2) :
    SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff_sq]
  intro Y hsq
  have hsq' : (A * (A * Y.toMatrix + Y.toMatrix * Aᵀ) +
      (A * Y.toMatrix + Y.toMatrix * Aᵀ) * Aᵀ).PosSemidef := by
    change ((lyapunovSymmMap A) ((lyapunovSymmMap A) Y)).toMatrix.PosSemidef at hsq
    simpa only [toMatrix_lyapunovSymmMap] using hsq
  simpa only [toMatrix_lyapunovSymmMap] using
    posSemidef_lyapunov_of_sq_of_isDiag_zero_or_half hoff hdiag hsq'

/-- Every $L$-idempotent matrix induces a range monotone Lyapunov operator. -/
theorem IsLyapunovIdempotent.isRangeMonotoneOp_lyapunovSymmMap {A : Matrix ι ι ℝ}
    (hA : IsLyapunovIdempotent A) :
    SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A) :=
  SymmFrobenius.isRangeMonotoneOp_of_isIdempotentElem hA

/-- Theorem 3.10(c) (numbered `(c)` immediately after `(a)` in `main.tex`, line 590): if
`A : Matrix ι ι ℝ` satisfies `A ^ 2 = A ∨ A ^ 2 = -A`, then `steinSymmMap A` is range monotone on
`Matrix.SymmFrobenius ι`. -/
theorem isRangeMonotoneOp_steinSymmMap_of_sq_eq_self_or_neg [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = A ∨ A ^ 2 = -A) :
    SymmFrobenius.IsRangeMonotoneOp (steinSymmMap A) :=
  SymmFrobenius.isRangeMonotoneOp_of_isIdempotentElem
    (isSteinIdempotent_iff_sq_eq_self_or_neg.mpr hA)

/-- Every $S$-idempotent matrix induces a range monotone Stein operator. -/
theorem IsSteinIdempotent.isRangeMonotoneOp_steinSymmMap {A : Matrix ι ι ℝ}
    (hA : IsSteinIdempotent A) :
    SymmFrobenius.IsRangeMonotoneOp (steinSymmMap A) :=
  SymmFrobenius.isRangeMonotoneOp_of_isIdempotentElem hA

end IdempotentRangeMonotonicity

end Matrix

end Papers.arxiv_2305_04932
