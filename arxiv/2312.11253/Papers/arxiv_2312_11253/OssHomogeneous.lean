module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.ClassicalIPM

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Homogeneous Symmetrized Newton System and Scaling Nonsingularity

Formalizes the homogeneous symmetrized Monteiro–Zhang Newton system `IsHomogSymmSdoNewtonStep` and
proves triviality of homogeneous steps under `LinearIndependent ℝ A` and `X.PosDef`, `S.PosDef` for
NT, HKM, Dual HKM, and (in `IsInFrobeniusNeighborhood` with $\gamma < 1/2$) AHO scalings, supporting
Theorem 3 Part 2 and Theorem 5 of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*.

## Main declarations

- **Frobenius and orthogonal congruence helpers**: `cfcSqrt_orthogonal_diagonal`,
  `matrixFrobNorm_congr_orthogonal`, `matrixFrobNorm_mul_le`, `abs_sum_mul_le_matrixFrobNorm`.
- **Homogeneous Newton system and scaling uniqueness**: `IsHomogSymmSdoNewtonStep`,
  `trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep`, `homogSymmSdoNewtonStep_eq_zero_nt`,
  `homogSymmSdoNewtonStep_eq_zero_hkm`, `homogSymmSdoNewtonStep_eq_zero_dualHkm`,
  `aho_newton_whitened_bounds`, `homogSymmSdoNewtonStep_eq_zero_aho`.

## Source correspondence

`sn-article.tex`, Section 5.1 (`\label{e:IF-Newton}`, line 831)
and Section 5.2 (`\label{theo: conditionAHO}`, lines 946–956):
- Homogeneous uniqueness for NT, HKM, Dual HKM, and AHO ($\gamma < 1/2$) scalings.
- Whitened AHO Lyapunov coercivity and upper bounds (`aho_newton_whitened_bounds`).

## Formalization Notes

None (see `OrthogonalSubspacesThm3` and `OssConditioning` for the Theorem 3 Part 2 and Theorem 5
errata and `Fin 2` / `Fin 6` counterexamples when `LinearIndependent ℝ A` or $\gamma$ thresholds are
omitted).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

/-! ### 1. Orthogonal Congruence and Frobenius Norm Helpers -/

section FrobAndOrthogonal

/-- Spectral square root of an orthogonally diagonalized positive-definite matrix. -/
theorem cfcSqrt_orthogonal_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (O : orthogonalGroup n ℝ) {a : n → ℝ} (ha : ∀ i, 0 < a i) :
    CFC.sqrt ((O : Matrix n n ℝ) * diagonal a * (O : Matrix n n ℝ)ᵀ) =
      (O : Matrix n n ℝ) * diagonal (fun i ↦ Real.sqrt (a i)) * (O : Matrix n n ℝ)ᵀ := by
  set X := (O : Matrix n n ℝ) * diagonal a * (O : Matrix n n ℝ)ᵀ
  set R := (O : Matrix n n ℝ) * diagonal (fun i ↦ Real.sqrt (a i)) * (O : Matrix n n ℝ)ᵀ
  have hX_psd : X.PosSemidef :=
    ((posDef_orthogonal_mul_diagonal_mul_transpose_iff O a).mpr ha).posSemidef
  have hR_psd : R.PosSemidef :=
    ((posDef_orthogonal_mul_diagonal_mul_transpose_iff O (fun i ↦ Real.sqrt (a i))).mpr
      (fun i ↦ Real.sqrt_pos.mpr (ha i))).posSemidef
  have hO_orth : (O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp O.property
  have hRR : R * R = X := by
    calc R * R
      _ = (O : Matrix n n ℝ) * (diagonal (fun i ↦ Real.sqrt (a i)) *
            ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) *
            diagonal (fun i ↦ Real.sqrt (a i))) * (O : Matrix n n ℝ)ᵀ := by
          simp only [R, Matrix.mul_assoc]
      _ = (O : Matrix n n ℝ) *
            diagonal (fun i ↦ Real.sqrt (a i) * Real.sqrt (a i)) * (O : Matrix n n ℝ)ᵀ := by
          rw [hO_orth, Matrix.mul_one, diagonal_mul_diagonal]
      _ = X := by
          rw [show (fun i ↦ Real.sqrt (a i) * Real.sqrt (a i)) = a from
            funext fun i ↦ Real.mul_self_sqrt (ha i).le]
  rw [CFC.sqrt_eq_iff X R (Matrix.PosSemidef.nonneg hX_psd) (Matrix.PosSemidef.nonneg hR_psd)]
  simpa [sq] using hRR

/-- Orthogonal congruence preserves `matrixFrobNorm`. -/
theorem matrixFrobNorm_congr_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (O : orthogonalGroup n ℝ) (M : Matrix n n ℝ) :
    matrixFrobNorm ((O : Matrix n n ℝ)ᵀ * M * (O : Matrix n n ℝ)) = matrixFrobNorm M := by
  have hO_orth : (O : Matrix n n ℝ) * (O : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp O.property
  rw [← sq_eq_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _),
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    RCLike.re_to_real, RCLike.re_to_real]
  have hprod : ((O : Matrix n n ℝ)ᵀ * M * (O : Matrix n n ℝ))ᵀ *
      ((O : Matrix n n ℝ)ᵀ * M * (O : Matrix n n ℝ)) =
      (O : Matrix n n ℝ)ᵀ * (Mᵀ * M) * (O : Matrix n n ℝ) := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ, hO_orth, Matrix.one_mul]
  rw [hprod, trace_mul_comm ((O : Matrix n n ℝ)ᵀ * (Mᵀ * M)) (O : Matrix n n ℝ),
    ← Matrix.mul_assoc, hO_orth, Matrix.one_mul]

/-- Submultiplicativity of `matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_le {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matrixFrobNorm (A * B) ≤ matrixFrobNorm A * matrixFrobNorm B := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _)
    (mul_nonneg (matrixFrobNorm_nonneg A) (matrixFrobNorm_nonneg B))).mp ?_
  rw [mul_pow, matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mul_apply]
  calc ∑ i : n, ∑ j : n, (∑ k : n, A i k * B k j) ^ 2
    _ ≤ ∑ i : n, ∑ j : n, (∑ k : n, A i k ^ 2) * (∑ k : n, B k j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i : n, ∑ k : n, A i k ^ 2) * (∑ k : n, ∑ j : n, B k j ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- Cauchy–Schwarz bound for the Frobenius inner product `∑ i, ∑ j, A i j * B i j`. -/
theorem abs_sum_mul_le_matrixFrobNorm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    |∑ i : n, ∑ j : n, A i j * B i j| ≤ matrixFrobNorm A * matrixFrobNorm B := by
  refine (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (matrixFrobNorm_nonneg A) (matrixFrobNorm_nonneg B))).mp ?_
  rw [sq_abs, mul_pow, matrixFrobNorm_sq, matrixFrobNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcs : (∑ p : n × n, A p.1 p.2 * B p.1 p.2) ^ 2 ≤
      (∑ p : n × n, A p.1 p.2 ^ 2) * (∑ p : n × n, B p.1 p.2 ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  simpa only [Fintype.sum_prod_type] using hcs

private lemma matrixFrobNorm_sub_le {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matrixFrobNorm (A - B) ≤ matrixFrobNorm A + matrixFrobNorm B := by
  rw [sub_eq_add_neg]
  exact (matrixFrobNorm_add_le A (-B)).trans_eq (by rw [matrixFrobNorm_neg])

private lemma matrixFrobNorm_le_of_abs_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : ∀ i j : n, |A i j| ≤ |B i j|) : matrixFrobNorm A ≤ matrixFrobNorm B := by
  rw [matrixFrobNorm_def, matrixFrobNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  simpa only [Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (h i j)

end FrobAndOrthogonal

/-! ### 2. Homogeneous Symmetrized Newton System and Scaling Uniqueness -/

section HomogUniqueness

/-- Homogeneous symmetrized Monteiro–Zhang Newton system `H_P(X ΔS + ΔX S) = 0`. -/
def IsHomogSymmSdoNewtonStep {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : m → Matrix n n ℝ) (P X S ΔX : Matrix n n ℝ) (Δy : m → ℝ)
    (ΔS : Matrix n n ℝ) : Prop :=
  ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
    zhangTransform P (X * ΔS + ΔX * S) = 0

lemma isHomogSymmSdoNewtonStep_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : m → Matrix n n ℝ) (P X S ΔX : Matrix n n ℝ) (Δy : m → ℝ)
    (ΔS : Matrix n n ℝ) :
    IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS =
      (ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        zhangTransform P (X * ΔS + ΔX * S) = 0) := by rfl

@[simp, grind =] lemma isHomogSymmSdoNewtonStep_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : m → Matrix n n ℝ} {P X S ΔX : Matrix n n ℝ} {Δy : m → ℝ}
    {ΔS : Matrix n n ℝ} :
    IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS ↔
      ΔX.IsSymm ∧ (∀ i : m, (A i * ΔX).trace = 0) ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧
        zhangTransform P (X * ΔS + ΔX * S) = 0 := by rfl

/-- Orthogonality `(ΔX * ΔS).trace = 0` for any homogeneous symmetrized Newton step. -/
theorem trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : m → Matrix n n ℝ} {P X S ΔX : Matrix n n ℝ} {Δy : m → ℝ}
    {ΔS : Matrix n n ℝ} (h : IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS) :
    (ΔX * ΔS).trace = 0 := by
  rcases isHomogSymmSdoNewtonStep_iff.mp h with ⟨_, hAx, hΔS, _⟩
  rw [trace_mul_comm, eq_neg_of_add_eq_zero_right hΔS, Matrix.neg_mul, trace_neg,
    Matrix.sum_mul, trace_sum, Finset.sum_eq_zero fun i _ ↦ by
      rw [Matrix.smul_mul, trace_smul, hAx i, smul_zero], neg_zero]

private lemma matrix_eq_zero_of_posDef_trace_mul_sq {n : Type*} [Fintype n]
    {D Z : Matrix n n ℝ} (hD : D.PosDef) (hZ : Z.IsSymm)
    (htr : (D * Z * Z).trace = 0) : Z = 0 := by
  classical
  obtain ⟨hRs, hRsq, hRdet, -, -⟩ := posDef_cfcSqrt_props hD
  set R := CFC.sqrt D
  have htr_sq : matrixFrobNorm (Z * R) ^ 2 = 0 := by
    have h1 : matrixFrobNorm (Z * R) ^ 2 = (R * Z * Z * R).trace := by
      rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        RCLike.re_to_real, transpose_mul, hRs.eq, hZ.eq]
      simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm (R * Z * Z) R, ← Matrix.mul_assoc R (R * Z) Z,
      ← Matrix.mul_assoc R R Z, hRsq, htr]
  have hZR0 : Z * R = 0 := matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp htr_sq)
  calc Z = Z * (R * R⁻¹) := by rw [mul_nonsing_inv _ hRdet, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hZR0, Matrix.zero_mul]

private lemma zhangTransform_sandwich_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {P X S ΔX ΔS : Matrix n n ℝ} (hP : IsUnit P) (hX : X.IsSymm) (hS : S.IsSymm)
    (hΔX : ΔX.IsSymm) (hΔS : ΔS.IsSymm) :
    let Xtilde := P * X * Pᵀ
    let Stilde := P⁻¹ᵀ * S * P⁻¹
    let ΔXtilde := P * ΔX * Pᵀ
    let ΔStilde := P⁻¹ᵀ * ΔS * P⁻¹
    Xtilde.IsSymm ∧ Stilde.IsSymm ∧ ΔXtilde.IsSymm ∧ ΔStilde.IsSymm ∧
      (ΔXtilde * ΔStilde).trace = (ΔX * ΔS).trace ∧
      zhangTransform P (X * ΔS + ΔX * S) =
        (1 / 2 : ℝ) •
          (Xtilde * ΔStilde + ΔStilde * Xtilde + ΔXtilde * Stilde + Stilde * ΔXtilde) := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPtP : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul P hPdet, transpose_one]
  have hPPt : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  have hs1 : (P * X * Pᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]
  have hs2 : (P⁻¹ᵀ * S * P⁻¹).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  have hs3 : (P * ΔX * Pᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΔX.eq, Matrix.mul_assoc]
  have hs4 : (P⁻¹ᵀ * ΔS * P⁻¹).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΔS.eq, Matrix.mul_assoc]
  have htr : ((P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹)).trace = (ΔX * ΔS).trace := by
    have hmid : (P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) = P * (ΔX * ΔS * P⁻¹) := by
      calc (P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹)
        _ = P * ΔX * (Pᵀ * P⁻¹ᵀ) * ΔS * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (ΔX * ΔS * P⁻¹) := by rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, trace_mul_comm P (ΔX * ΔS * P⁻¹), Matrix.mul_assoc (ΔX * ΔS), hPPt, Matrix.mul_one]
  have h1 : P * (X * ΔS) * P⁻¹ = (P * X * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) := by
    calc P * (X * ΔS) * P⁻¹ = P * X * (Pᵀ * P⁻¹ᵀ) * ΔS * P⁻¹ := by
          rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (P * X * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) := by simp only [Matrix.mul_assoc]
  have h2 : P * (ΔX * S) * P⁻¹ = (P * ΔX * Pᵀ) * (P⁻¹ᵀ * S * P⁻¹) := by
    calc P * (ΔX * S) * P⁻¹ = P * ΔX * (Pᵀ * P⁻¹ᵀ) * S * P⁻¹ := by
          rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (P * ΔX * Pᵀ) * (P⁻¹ᵀ * S * P⁻¹) := by simp only [Matrix.mul_assoc]
  have hz : zhangTransform P (X * ΔS + ΔX * S) =
      (1 / 2 : ℝ) • ((P * (X * ΔS + ΔX * S) * P⁻¹) + (P * (X * ΔS + ΔX * S) * P⁻¹)ᵀ) := by
    simp only [zhangTransform_def, transpose_mul, Matrix.mul_assoc]
  refine ⟨hs1, hs2, hs3, hs4, htr, ?_⟩
  rw [hz, Matrix.mul_add, Matrix.add_mul, h1, h2, transpose_add,
    transpose_mul (M := P * X * Pᵀ), transpose_mul (M := P * ΔX * Pᵀ), hs1.eq, hs2.eq, hs3.eq,
    hs4.eq]
  congr 1; abel

private lemma eq_zero_of_sandwich_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℝ} (hP : IsUnit P) (h : P * M * Pᵀ = 0) : M = 0 := by
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPt : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hPdet, transpose_one]
  calc M = (P⁻¹ * P) * M * (Pᵀ * P⁻¹ᵀ) := by rw [nonsing_inv_mul P hPdet, hPt, Matrix.one_mul,
        Matrix.mul_one]
    _ = P⁻¹ * (P * M * Pᵀ) * P⁻¹ᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

private lemma homog_unpack_symm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {P X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (h : IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS) :
    ΔX.IsSymm ∧ (∑ i : m, Δy i • A i) + ΔS = 0 ∧ ΔS.IsSymm ∧
      zhangTransform P (X * ΔS + ΔX * S) = 0 := by
  rcases isHomogSymmSdoNewtonStep_iff.mp h with ⟨hΔX, _, hΔS, hcomp⟩
  have hΔS_symm : ΔS.IsSymm := by
    rw [eq_neg_of_add_eq_zero_right hΔS]; refine IsSymm.neg ?_
    rw [IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]
  exact ⟨hΔX, hΔS, hΔS_symm, hcomp⟩

private lemma homog_finish_of_sandwich_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {P ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hAli : LinearIndependent ℝ A) (hP : IsUnit P)
    (hΔS : (∑ i : m, Δy i • A i) + ΔS = 0)
    (hXt0 : P * ΔX * Pᵀ = 0) (hSt0 : P⁻¹ᵀ * ΔS * P⁻¹ = 0) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  have hPinv : IsUnit P⁻¹ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det P).mp hP)
  have hΔX0 : ΔX = 0 := eq_zero_of_sandwich_eq_zero hP hXt0
  have hΔS0 : ΔS = 0 :=
    eq_zero_of_sandwich_eq_zero hPinv (by simpa [transpose_transpose] using hSt0)
  have hy0 : Δy = 0 := by
    rw [hΔS0, add_zero] at hΔS
    ext i; exact Fintype.linearIndependent_iff.mp hAli Δy hΔS i
  exact ⟨hΔX0, hy0, hΔS0⟩

private lemma homog_nt_core {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {P X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) (hP : IsUnit P)
    (hD_eq : P⁻¹ᵀ * S * P⁻¹ = P * X * Pᵀ)
    (h : IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨hΔX, hΔS, hΔS_symm, hcomp⟩ := homog_unpack_symm hA h
  have hD_pd : (P * X * Pᵀ).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_right_conjugate_iff hP (x := X)).mpr hX
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp
  obtain ⟨_, _, hΔXt_symm, _, htr, hdec⟩ :=
    zhangTransform_sandwich_decomp hP hX_symm hS_symm hΔX hΔS_symm
  rw [hcomp, hD_eq] at hdec
  set D := P * X * Pᵀ
  set Z := P * ΔX * Pᵀ + P⁻¹ᵀ * ΔS * P⁻¹
  have hZ_symm : Z.IsSymm := hΔXt_symm.add (by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΔS_symm.eq, Matrix.mul_assoc])
  have hDZ : D * Z + Z * D = 0 := by
    have hz0 : (1 / 2 : ℝ) • (D * Z + Z * D) = 0 := by
      have hmul : D * Z + Z * D =
          (P * X * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) + (P⁻¹ᵀ * ΔS * P⁻¹) * (P * X * Pᵀ) +
            (P * ΔX * Pᵀ) * (P * X * Pᵀ) + (P * X * Pᵀ) * (P * ΔX * Pᵀ) := by
        dsimp only [D, Z]; rw [Matrix.mul_add, Matrix.add_mul]; abel
      rw [hmul, ← hdec]
    exact (smul_eq_zero.mp hz0).resolve_left (by norm_num)
  have hZ0 : Z = 0 := by
    refine matrix_eq_zero_of_posDef_trace_mul_sq hD_pd hZ_symm ?_
    have h1 : ((D * Z + Z * D) * Z).trace = 0 := by rw [hDZ, Matrix.zero_mul, trace_zero]
    rw [Matrix.add_mul, trace_add, Matrix.mul_assoc Z D Z, trace_mul_comm Z (D * Z),
      ← two_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hneg : P⁻¹ᵀ * ΔS * P⁻¹ = -(P * ΔX * Pᵀ) := eq_neg_of_add_eq_zero_right hZ0
  have hXt0 : P * ΔX * Pᵀ = 0 := by
    have horth : ((P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹)).trace = 0 :=
      htr.trans (trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep h)
    rw [hneg, Matrix.mul_neg, trace_neg, neg_eq_zero] at horth
    have hf : matrixFrobNorm (P * ΔX * Pᵀ) ^ 2 = 0 := by
      rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        RCLike.re_to_real, hΔXt_symm.eq, horth]
    exact matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hf)
  have hSt0 : P⁻¹ᵀ * ΔS * P⁻¹ = 0 := by rw [hneg, hXt0, neg_zero]
  exact homog_finish_of_sandwich_zero hAli hP hΔS hXt0 hSt0

/-- **NT scaling homogeneous uniqueness**: under `LinearIndependent ℝ A`, `X.PosDef`, `S.PosDef`,
and `P = sdpNtScalingG X S`, every homogeneous Newton step vanishes identically. -/
theorem homogSymmSdoNewtonStep_eq_zero_nt {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef)
    (h : IsHomogSymmSdoNewtonStep A (sdpNtScalingG X S) X S ΔX Δy ΔS) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  have hG_inv_s : ((sdpNtScalingG X S)⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (sdpNtScalingG_isSymm X S).eq]
  have hD_eq : (sdpNtScalingG X S)⁻¹ᵀ * S * (sdpNtScalingG X S)⁻¹ =
      sdpNtScalingG X S * X * (sdpNtScalingG X S)ᵀ := by
    calc (sdpNtScalingG X S)⁻¹ᵀ * S * (sdpNtScalingG X S)⁻¹
      _ = (sdpNtScalingG X S)⁻¹ * S * (sdpNtScalingG X S)⁻¹ᵀ := by rw [hG_inv_s.eq]
      _ = sdpNtScalingG X S * X * (sdpNtScalingG X S)ᵀ :=
          sdpNtScalingG_inv_mul_z_mul_inv_eq hX hS
  exact homog_nt_core hA hAli hX hS (isUnit_sdpNtScalingG hX hS) hD_eq h

/-- **HKM scaling homogeneous uniqueness**: under `LinearIndependent ℝ A`, `X.PosDef`, `S.PosDef`,
and `P = hkmScalingMatrix S`, every homogeneous Newton step vanishes identically. -/
theorem homogSymmSdoNewtonStep_eq_zero_hkm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef)
    (h : IsHomogSymmSdoNewtonStep A (hkmScalingMatrix S) X S ΔX Δy ΔS) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  set P := hkmScalingMatrix S
  have hP : IsUnit P := isUnit_hkmScalingMatrix hS
  obtain ⟨hPs, hPsq, hPdet, _, _⟩ := posDef_cfcSqrt_props hS
  have hSt1 : P⁻¹ᵀ * S * P⁻¹ = 1 := by
    dsimp only [P]; rw [hkmScalingMatrix_def]
    calc (CFC.sqrt S)⁻¹ᵀ * S * (CFC.sqrt S)⁻¹
      _ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
          rw [transpose_nonsing_inv, hPs.eq, hPsq]
      _ = 1 := by
          rw [← Matrix.mul_assoc (CFC.sqrt S)⁻¹ (CFC.sqrt S), nonsing_inv_mul _ hPdet,
            Matrix.one_mul, mul_nonsing_inv _ hPdet]
  have hXt_pd : (P * X * Pᵀ).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_right_conjugate_iff hP (x := X)).mpr hX
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨hΔX, hΔS, hΔS_symm, hcomp⟩ := homog_unpack_symm hA h
  obtain ⟨_, _, _, hΔSt_symm, htr, hdec⟩ :=
    zhangTransform_sandwich_decomp hP hX_symm hS_symm hΔX hΔS_symm
  rw [hcomp, hSt1, Matrix.mul_one, Matrix.one_mul] at hdec
  set Xt := P * X * Pᵀ
  set ΔXt := P * ΔX * Pᵀ
  set ΔSt := P⁻¹ᵀ * ΔS * P⁻¹
  have hhalf : (1 / 2 : ℝ) • (Xt * ΔSt + ΔSt * Xt + (2 : ℝ) • ΔXt) = 0 := by
    have h2 : Xt * ΔSt + ΔSt * Xt + (2 : ℝ) • ΔXt =
        Xt * ΔSt + ΔSt * Xt + ΔXt + ΔXt := by rw [two_smul]; abel
    rw [h2]; exact hdec.symm
  have heq0 : Xt * ΔSt + ΔSt * Xt + (2 : ℝ) • ΔXt = 0 :=
    (smul_eq_zero.mp hhalf).resolve_left (by norm_num)
  have hΔSt0 : ΔSt = 0 := by
    refine matrix_eq_zero_of_posDef_trace_mul_sq hXt_pd hΔSt_symm ?_
    have h1 : ((Xt * ΔSt + ΔSt * Xt + (2 : ℝ) • ΔXt) * ΔSt).trace = 0 := by
      rw [heq0, Matrix.zero_mul, trace_zero]
    rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.smul_mul, trace_smul,
      smul_eq_mul, htr.trans (trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep h), mul_zero, add_zero,
      Matrix.mul_assoc ΔSt Xt ΔSt, trace_mul_comm ΔSt (Xt * ΔSt), ← two_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hΔXt0 : ΔXt = 0 := by
    rw [hΔSt0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at heq0
    exact (smul_eq_zero.mp heq0).resolve_left (by norm_num)
  exact homog_finish_of_sandwich_zero hAli hP hΔS hΔXt0 hΔSt0

/-- **Dual HKM scaling homogeneous uniqueness**: under `LinearIndependent ℝ A`, `X.PosDef`,
`S.PosDef`, and `P = dualHkmScalingMatrix X`, every homogeneous Newton step vanishes identically. -/
theorem homogSymmSdoNewtonStep_eq_zero_dualHkm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef)
    (h : IsHomogSymmSdoNewtonStep A (dualHkmScalingMatrix X) X S ΔX Δy ΔS) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  set P := dualHkmScalingMatrix X
  have hP : IsUnit P := isUnit_dualHkmScalingMatrix hX
  obtain ⟨_, hQsq, hQdet, hQinvs, _⟩ := posDef_cfcSqrt_props hX
  have hP_symm : P.IsSymm := by dsimp only [P]; rw [dualHkmScalingMatrix_def]; exact hQinvs
  have hXt1 : P * X * Pᵀ = 1 := by
    rw [hP_symm.eq]; dsimp only [P]; rw [dualHkmScalingMatrix_def]
    calc (CFC.sqrt X)⁻¹ * X * (CFC.sqrt X)⁻¹
      _ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X * CFC.sqrt X) * (CFC.sqrt X)⁻¹ := by
          nth_rw 2 [← hQsq]
      _ = ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hQdet, mul_nonsing_inv _ hQdet, Matrix.one_mul]
  have hPinv0 : IsUnit P⁻¹ :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det P).mp hP))
  have hSt_pd : (P⁻¹ᵀ * S * P⁻¹).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_left_conjugate_iff hPinv0 (x := S)).mpr hS
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  obtain ⟨hΔX, hΔS, hΔS_symm, hcomp⟩ := homog_unpack_symm hA h
  obtain ⟨_, _, hΔXt_symm, _, htr, hdec⟩ :=
    zhangTransform_sandwich_decomp hP hX_symm hS_symm hΔX hΔS_symm
  rw [hcomp, hXt1, Matrix.one_mul, Matrix.mul_one] at hdec
  set St := P⁻¹ᵀ * S * P⁻¹
  set ΔXt := P * ΔX * Pᵀ
  set ΔSt := P⁻¹ᵀ * ΔS * P⁻¹
  have hhalf : (1 / 2 : ℝ) • (St * ΔXt + ΔXt * St + (2 : ℝ) • ΔSt) = 0 := by
    have h2 : St * ΔXt + ΔXt * St + (2 : ℝ) • ΔSt =
        ΔSt + ΔSt + ΔXt * St + St * ΔXt := by rw [two_smul]; abel
    rw [h2]; exact hdec.symm
  have heq0 : St * ΔXt + ΔXt * St + (2 : ℝ) • ΔSt = 0 :=
    (smul_eq_zero.mp hhalf).resolve_left (by norm_num)
  have hΔXt0 : ΔXt = 0 := by
    refine matrix_eq_zero_of_posDef_trace_mul_sq hSt_pd hΔXt_symm ?_
    have h1 : ((St * ΔXt + ΔXt * St + (2 : ℝ) • ΔSt) * ΔXt).trace = 0 := by
      rw [heq0, Matrix.zero_mul, trace_zero]
    rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.smul_mul, trace_smul,
      smul_eq_mul, trace_mul_comm ΔSt ΔXt,
      htr.trans (trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep h), mul_zero, add_zero,
      Matrix.mul_assoc ΔXt St ΔXt, trace_mul_comm ΔXt (St * ΔXt), ← two_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hΔSt0 : ΔSt = 0 := by
    rw [hΔXt0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at heq0
    exact (smul_eq_zero.mp heq0).resolve_left (by norm_num)
  exact homog_finish_of_sandwich_zero hAli hP hΔS hΔXt0 hΔSt0

/-- **AHO diagonalized-eigenbasis Lyapunov lower bound**: for `X.PosDef`, `S.PosDef`, symmetric
`(ΔX, ΔS)` with `(ΔX * ΔS).trace = 0`, `matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ`
(`0 < μ`), and $R = H_I(X \Delta S + \Delta X S)$, the whitened components
$U = X^{-1/2} \Delta X X^{-1/2}$ and $W = X^{1/2} \Delta S X^{1/2}$ satisfy
`(1 - 2 * γ) * μ * ‖U‖_F ≤ ‖R‖_F` and `‖W‖_F ≤ ‖R‖_F + (1 + 2 * γ) * μ * ‖U‖_F`. -/
theorem aho_newton_whitened_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {X S ΔX ΔS R : Matrix n n ℝ} {γ μ : ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (hΔX : ΔX.IsSymm) (hΔS : ΔS.IsSymm)
    (horth : (ΔX * ΔS).trace = 0) (hμ : 0 < μ)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ)
    (heq : zhangTransform 1 (X * ΔS + ΔX * S) = R) :
    (1 - 2 * γ) * μ * matrixFrobNorm ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) ≤
        matrixFrobNorm R ∧
      matrixFrobNorm (CFC.sqrt X * ΔS * CFC.sqrt X) ≤
        matrixFrobNorm R + (1 + 2 * γ) * μ *
          matrixFrobNorm ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) := by
  obtain ⟨O, a, ha, hX_eq⟩ := hX.exists_orthogonal_mul_diagonal_mul_transpose
  set D_sqrt := diagonal (fun i ↦ Real.sqrt (a i))
  set D_invSqrt := diagonal (fun i ↦ (Real.sqrt (a i))⁻¹)
  have hQ_eq : CFC.sqrt X = (O : Matrix n n ℝ) * D_sqrt * (O : Matrix n n ℝ)ᵀ := by
    rw [hX_eq]; exact cfcSqrt_orthogonal_diagonal O ha
  have hQ_inv_eq : (CFC.sqrt X)⁻¹ = (O : Matrix n n ℝ) * D_invSqrt * (O : Matrix n n ℝ)ᵀ := by
    rw [hQ_eq]
    exact inv_orthogonal_mul_diagonal_mul_transpose O (fun i ↦ (Real.sqrt_pos.mpr (ha i)).ne')
  have hO_l : (O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp O.property
  have hO_r : (O : Matrix n n ℝ) * (O : Matrix n n ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp O.property
  have hD_sqrt_inv : D_sqrt * D_invSqrt = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (ha i)).ne'
  have hD_inv_sqrt : D_invSqrt * D_sqrt = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (ha i)).ne'
  set M₀ := (O : Matrix n n ℝ)ᵀ * (CFC.sqrt X * S * CFC.sqrt X) * (O : Matrix n n ℝ)
  set E₀ := M₀ - μ • (1 : Matrix n n ℝ)
  set U₀ := (O : Matrix n n ℝ)ᵀ * ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) * (O : Matrix n n ℝ)
  set W₀ := (O : Matrix n n ℝ)ᵀ * (CFC.sqrt X * ΔS * CFC.sqrt X) * (O : Matrix n n ℝ)
  set R₀ := (O : Matrix n n ℝ)ᵀ * R * (O : Matrix n n ℝ)
  have hE₀_norm : matrixFrobNorm E₀ ≤ γ * μ := by
    have hcongr : (O : Matrix n n ℝ)ᵀ * sdoCentralityMatrix X S μ * (O : Matrix n n ℝ) = E₀ := by
      rw [sdoCentralityMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hO_l]
    rwa [← hcongr, matrixFrobNorm_congr_orthogonal O]
  have hU₀_norm : matrixFrobNorm U₀ = matrixFrobNorm ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) :=
    matrixFrobNorm_congr_orthogonal O _
  have hW₀_norm : matrixFrobNorm W₀ = matrixFrobNorm (CFC.sqrt X * ΔS * CFC.sqrt X) :=
    matrixFrobNorm_congr_orthogonal O _
  have hR₀_norm : matrixFrobNorm R₀ = matrixFrobNorm R := matrixFrobNorm_congr_orthogonal O R
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hU₀_eq :
      U₀ = D_invSqrt * ((O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ)) * D_invSqrt := by
    calc U₀
      _ = ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) * D_invSqrt *
            ((O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ)) * D_invSqrt *
            ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) := by
          dsimp only [U₀]; rw [hQ_inv_eq]; simp only [Matrix.mul_assoc]
      _ = D_invSqrt * ((O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ)) * D_invSqrt := by
          rw [hO_l, Matrix.one_mul, Matrix.mul_one]
  have hM₀_eq :
      M₀ = D_sqrt * ((O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ)) * D_sqrt := by
    calc M₀
      _ = ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) * D_sqrt *
            ((O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ)) * D_sqrt *
            ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) := by
          dsimp only [M₀]; rw [hQ_eq]; simp only [Matrix.mul_assoc]
      _ = D_sqrt * ((O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ)) * D_sqrt := by
          rw [hO_l, Matrix.one_mul, Matrix.mul_one]
  have hW₀_eq :
      W₀ = D_sqrt * ((O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ)) * D_sqrt := by
    calc W₀
      _ = ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) * D_sqrt *
            ((O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ)) * D_sqrt *
            ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) := by
          dsimp only [W₀]; rw [hQ_eq]; simp only [Matrix.mul_assoc]
      _ = D_sqrt * ((O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ)) * D_sqrt := by
          rw [hO_l, Matrix.one_mul, Matrix.mul_one]
  have hΔX_congr : (O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ) = D_sqrt * U₀ * D_sqrt := by
    calc (O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ)
      _ = (D_sqrt * D_invSqrt) * ((O : Matrix n n ℝ)ᵀ * ΔX * (O : Matrix n n ℝ)) *
            (D_invSqrt * D_sqrt) := by
          rw [hD_sqrt_inv, hD_inv_sqrt, Matrix.one_mul, Matrix.mul_one]
      _ = D_sqrt * U₀ * D_sqrt := by rw [hU₀_eq]; simp only [Matrix.mul_assoc]
  have hS_congr : (O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ) = D_invSqrt * M₀ * D_invSqrt := by
    calc (O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ)
      _ = (D_invSqrt * D_sqrt) * ((O : Matrix n n ℝ)ᵀ * S * (O : Matrix n n ℝ)) *
            (D_sqrt * D_invSqrt) := by
          rw [hD_inv_sqrt, hD_sqrt_inv, Matrix.one_mul, Matrix.mul_one]
      _ = D_invSqrt * M₀ * D_invSqrt := by rw [hM₀_eq]; simp only [Matrix.mul_assoc]
  have hΔS_congr : (O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ) = D_invSqrt * W₀ * D_invSqrt := by
    calc (O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ)
      _ = (D_invSqrt * D_sqrt) * ((O : Matrix n n ℝ)ᵀ * ΔS * (O : Matrix n n ℝ)) *
            (D_sqrt * D_invSqrt) := by
          rw [hD_inv_sqrt, hD_sqrt_inv, Matrix.one_mul, Matrix.mul_one]
      _ = D_invSqrt * W₀ * D_invSqrt := by rw [hW₀_eq]; simp only [Matrix.mul_assoc]
  have hcongr_eq : (1 / 2 : ℝ) •
      (diagonal a * (D_invSqrt * W₀ * D_invSqrt) + (D_invSqrt * W₀ * D_invSqrt) * diagonal a +
        D_sqrt * U₀ * M₀ * D_invSqrt + D_invSqrt * M₀ * U₀ * D_sqrt) = R₀ := by
    have hzs : zhangTransform 1 (X * ΔS + ΔX * S) =
        (1 / 2 : ℝ) • (X * ΔS + ΔS * X + ΔX * S + S * ΔX) := by
      simp only [zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
        transpose_add, transpose_mul, (isHermitian_iff_isSymm.mp hX.isHermitian).eq, hS_symm.eq,
        hΔX.eq, hΔS.eq]
      congr 1; abel
    have hc := congrArg (fun M ↦ (O : Matrix n n ℝ)ᵀ * M * (O : Matrix n n ℝ)) (hzs.symm.trans heq)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul] at hc
    have hmul_congr (A B : Matrix n n ℝ) :
        (O : Matrix n n ℝ)ᵀ * (A * B) * (O : Matrix n n ℝ) =
          ((O : Matrix n n ℝ)ᵀ * A * (O : Matrix n n ℝ)) *
            ((O : Matrix n n ℝ)ᵀ * B * (O : Matrix n n ℝ)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ, hO_r, Matrix.one_mul]
    have hX_congr : (O : Matrix n n ℝ)ᵀ * X * (O : Matrix n n ℝ) = diagonal a := by
      calc (O : Matrix n n ℝ)ᵀ * X * (O : Matrix n n ℝ)
        _ = ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) * diagonal a *
              ((O : Matrix n n ℝ)ᵀ * (O : Matrix n n ℝ)) := by
            rw [hX_eq]; simp only [Matrix.mul_assoc]
        _ = diagonal a := by rw [hO_l, Matrix.one_mul, Matrix.mul_one]
    have ht1 : (O : Matrix n n ℝ)ᵀ * (X * ΔS) * (O : Matrix n n ℝ) =
        diagonal a * (D_invSqrt * W₀ * D_invSqrt) := by
      rw [hmul_congr, hX_congr, hΔS_congr]
    have ht2 : (O : Matrix n n ℝ)ᵀ * (ΔS * X) * (O : Matrix n n ℝ) =
        (D_invSqrt * W₀ * D_invSqrt) * diagonal a := by
      rw [hmul_congr, hΔS_congr, hX_congr]
    have ht3 : (O : Matrix n n ℝ)ᵀ * (ΔX * S) * (O : Matrix n n ℝ) =
        D_sqrt * U₀ * M₀ * D_invSqrt := by
      rw [hmul_congr, hΔX_congr, hS_congr]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_sqrt D_invSqrt, hD_sqrt_inv, Matrix.one_mul]
    have ht4 : (O : Matrix n n ℝ)ᵀ * (S * ΔX) * (O : Matrix n n ℝ) =
        D_invSqrt * M₀ * U₀ * D_sqrt := by
      rw [hmul_congr, hS_congr, hΔX_congr]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_invSqrt D_sqrt, hD_inv_sqrt, Matrix.one_mul]
    have hcongr' : (1 / 2 : ℝ) •
        ((O : Matrix n n ℝ)ᵀ * (X * ΔS) * (O : Matrix n n ℝ) +
         (O : Matrix n n ℝ)ᵀ * (ΔS * X) * (O : Matrix n n ℝ) +
         (O : Matrix n n ℝ)ᵀ * (ΔX * S) * (O : Matrix n n ℝ) +
         (O : Matrix n n ℝ)ᵀ * (S * ΔX) * (O : Matrix n n ℝ)) = R₀ := by
      change (1 / 2 : ℝ) • _ = R₀ at hc
      simpa only [Matrix.mul_assoc] using hc
    rwa [ht1, ht2, ht3, ht4] at hcongr'
  let c : n → n → ℝ := fun i j ↦ 2 * Real.sqrt (a i) * Real.sqrt (a j) / (a i + a j)
  let α : n → n → ℝ := fun i j ↦ a i / (a i + a j)
  have hW_entry : ∀ i j : n,
      W₀ i j = c i j * R₀ i j - μ * U₀ i j -
        (α i j * (U₀ * E₀) i j + α j i * (E₀ * U₀) i j) := by
    intro i j
    have hij := congrFun (congrFun hcongr_eq i) j
    have ha_pos : 0 < a i + a j := add_pos (ha i) (ha j)
    have hri : Real.sqrt (a i) ≠ 0 := (Real.sqrt_pos.mpr (ha i)).ne'
    have hrj : Real.sqrt (a j) ≠ 0 := (Real.sqrt_pos.mpr (ha j)).ne'
    have h1_ij : (diagonal a * (D_invSqrt * W₀ * D_invSqrt)) i j =
        a i * ((Real.sqrt (a i))⁻¹ * W₀ i j * (Real.sqrt (a j))⁻¹) := by
      rw [diagonal_mul, mul_diagonal, diagonal_mul]
    have h2_ij : ((D_invSqrt * W₀ * D_invSqrt) * diagonal a) i j =
        (Real.sqrt (a i))⁻¹ * W₀ i j * (Real.sqrt (a j))⁻¹ * a j := by
      rw [mul_diagonal, mul_diagonal, diagonal_mul]
    have h3_ij : (D_sqrt * U₀ * M₀ * D_invSqrt) i j =
        Real.sqrt (a i) * (U₀ * M₀) i j * (Real.sqrt (a j))⁻¹ := by
      rw [mul_diagonal, Matrix.mul_assoc D_sqrt, diagonal_mul]
    have h4_ij : (D_invSqrt * M₀ * U₀ * D_sqrt) i j =
        (Real.sqrt (a i))⁻¹ * (M₀ * U₀) i j * Real.sqrt (a j) := by
      rw [mul_diagonal, Matrix.mul_assoc D_invSqrt, diagonal_mul]
    have hM_split1 : (U₀ * M₀) i j = μ * U₀ i j + (U₀ * E₀) i j := by
      have : M₀ = μ • 1 + E₀ := by simp [E₀]
      rw [this, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]; rfl
    have hM_split2 : (M₀ * U₀) i j = μ * U₀ i j + (E₀ * U₀) i j := by
      have : M₀ = μ • 1 + E₀ := by simp [E₀]
      rw [this, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; rfl
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij
    rw [h1_ij, h2_ij, h3_ij, h4_ij, hM_split1, hM_split2] at hij
    have hij' := congrArg (fun t ↦ c i j * t) hij
    dsimp only [c, α] at hij' ⊢
    rw [add_comm (a j) (a i)]
    field_simp [ha_pos.ne', hri, hrj] at hij' ⊢
    rw [Real.sq_sqrt (ha i).le, Real.sq_sqrt (ha j).le] at hij'
    linarith
  have hc_bnd : ∀ i j : n, 0 ≤ c i j ∧ c i j ≤ 1 := fun i j ↦ by
    have ha_pos : 0 < a i + a j := add_pos (ha i) (ha j)
    have hrn : 0 ≤ 2 * Real.sqrt (a i) * Real.sqrt (a j) := by positivity
    refine ⟨div_nonneg hrn ha_pos.le, (div_le_one ha_pos).mpr ?_⟩
    nlinarith [sq_nonneg (Real.sqrt (a i) - Real.sqrt (a j)),
      Real.mul_self_sqrt (ha i).le, Real.mul_self_sqrt (ha j).le]
  have hα_bnd : ∀ i j : n, 0 ≤ α i j ∧ α i j ≤ 1 := fun i j ↦
    ⟨div_nonneg (ha i).le (add_pos (ha i) (ha j)).le,
      (div_le_one (add_pos (ha i) (ha j))).mpr (by linarith [ha j])⟩
  have htr_UW : ∑ i : n, ∑ j : n, U₀ i j * W₀ i j = 0 := by
    have hW₀_symm : W₀.IsSymm := by
      have hQs : (CFC.sqrt X).IsSymm := (posDef_cfcSqrt_props hX).1
      rw [IsSymm]; dsimp only [W₀]
      rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
        hQs.eq, hΔS.eq]; simp only [Matrix.mul_assoc]
    have hUW : (U₀ * W₀).trace = 0 := by
      obtain ⟨-, -, hQ_det, -, -⟩ := posDef_cfcSqrt_props hX
      have hmid : U₀ * W₀ =
          ((O : Matrix n n ℝ)ᵀ * (CFC.sqrt X)⁻¹) * (ΔX * ΔS) *
            (CFC.sqrt X * (O : Matrix n n ℝ)) := by
        dsimp only [U₀, W₀]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (O : Matrix n n ℝ) (O : Matrix n n ℝ)ᵀ, hO_r, Matrix.one_mul,
          ← Matrix.mul_assoc (CFC.sqrt X)⁻¹ (CFC.sqrt X), nonsing_inv_mul _ hQ_det, Matrix.one_mul]
      have hcancel : (CFC.sqrt X * (O : Matrix n n ℝ)) *
          ((O : Matrix n n ℝ)ᵀ * (CFC.sqrt X)⁻¹) = 1 := by
        calc (CFC.sqrt X * (O : Matrix n n ℝ)) * ((O : Matrix n n ℝ)ᵀ * (CFC.sqrt X)⁻¹)
          _ = CFC.sqrt X * ((O : Matrix n n ℝ) * (O : Matrix n n ℝ)ᵀ) * (CFC.sqrt X)⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hO_r, Matrix.mul_one, mul_nonsing_inv _ hQ_det]
      rw [hmid, Matrix.mul_assoc ((O : Matrix n n ℝ)ᵀ * (CFC.sqrt X)⁻¹) (ΔX * ΔS),
        trace_mul_comm ((O : Matrix n n ℝ)ᵀ * (CFC.sqrt X)⁻¹),
        Matrix.mul_assoc (ΔX * ΔS), hcancel, Matrix.mul_one, horth]
    calc ∑ i : n, ∑ j : n, U₀ i j * W₀ i j
      _ = ∑ i : n, ∑ j : n, U₀ i j * W₀ j i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hW₀_symm.apply j i]
      _ = (U₀ * W₀).trace := by simp only [trace, diag_apply, Matrix.mul_apply]
      _ = 0 := hUW
  have hlo : (1 - 2 * γ) * μ * matrixFrobNorm U₀ ≤ matrixFrobNorm R₀ := by
    let CU := Matrix.of fun i j : n ↦ c i j * U₀ i j
    let AU := Matrix.of fun i j : n ↦ α i j * U₀ i j
    let BU := Matrix.of fun i j : n ↦ α j i * U₀ i j
    have hCU_le : matrixFrobNorm CU ≤ matrixFrobNorm U₀ :=
      matrixFrobNorm_le_of_abs_le fun i j ↦ by
        simp only [CU, of_apply, abs_mul, abs_of_nonneg (hc_bnd i j).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hc_bnd i j).2
    have hAU_le : matrixFrobNorm AU ≤ matrixFrobNorm U₀ :=
      matrixFrobNorm_le_of_abs_le fun i j ↦ by
        simp only [AU, of_apply, abs_mul, abs_of_nonneg (hα_bnd i j).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hα_bnd i j).2
    have hBU_le : matrixFrobNorm BU ≤ matrixFrobNorm U₀ :=
      matrixFrobNorm_le_of_abs_le fun i j ↦ by
        simp only [BU, of_apply, abs_mul, abs_of_nonneg (hα_bnd j i).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hα_bnd j i).2
    have hU_sq : matrixFrobNorm U₀ ^ 2 = ∑ i : n, ∑ j : n, U₀ i j * U₀ i j := by
      rw [matrixFrobNorm_sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, sq]
    have hbal : μ * matrixFrobNorm U₀ ^ 2 =
        (∑ i : n, ∑ j : n, CU i j * R₀ i j) -
        (∑ i : n, ∑ j : n, AU i j * (U₀ * E₀) i j) -
        (∑ i : n, ∑ j : n, BU i j * (E₀ * U₀) i j) := by
      have hs0 : ∑ i : n, ∑ j : n, (U₀ i j * W₀ i j) =
          (∑ i : n, ∑ j : n, CU i j * R₀ i j) -
          (∑ i : n, ∑ j : n, AU i j * (U₀ * E₀) i j) -
          (∑ i : n, ∑ j : n, BU i j * (E₀ * U₀) i j) -
          μ * ∑ i : n, ∑ j : n, U₀ i j * U₀ i j := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, CU, AU, BU, of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hW_entry i j]; ring
      rw [htr_UW, ← hU_sq] at hs0
      linarith
    have hb1 : ∑ i : n, ∑ j : n, CU i j * R₀ i j ≤ matrixFrobNorm U₀ * matrixFrobNorm R₀ :=
      (le_abs_self _).trans ((abs_sum_mul_le_matrixFrobNorm CU R₀).trans
        (mul_le_mul_of_nonneg_right hCU_le (matrixFrobNorm_nonneg _)))
    have hb2 : -(∑ i : n, ∑ j : n, AU i j * (U₀ * E₀) i j) ≤
        γ * μ * matrixFrobNorm U₀ ^ 2 := by
      have hneg : -(∑ i : n, ∑ j : n, AU i j * (U₀ * E₀) i j) ≤
          matrixFrobNorm AU * matrixFrobNorm (U₀ * E₀) :=
        (neg_le_abs _).trans (abs_sum_mul_le_matrixFrobNorm AU (U₀ * E₀))
      have hm : matrixFrobNorm AU * matrixFrobNorm (U₀ * E₀) ≤
          matrixFrobNorm U₀ * (matrixFrobNorm U₀ * (γ * μ)) :=
        mul_le_mul hAU_le ((matrixFrobNorm_mul_le U₀ E₀).trans
          (mul_le_mul_of_nonneg_left hE₀_norm (matrixFrobNorm_nonneg _)))
          (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)
      linarith [hneg.trans hm]
    have hb3 : -(∑ i : n, ∑ j : n, BU i j * (E₀ * U₀) i j) ≤
        γ * μ * matrixFrobNorm U₀ ^ 2 := by
      have hneg : -(∑ i : n, ∑ j : n, BU i j * (E₀ * U₀) i j) ≤
          matrixFrobNorm BU * matrixFrobNorm (E₀ * U₀) :=
        (neg_le_abs _).trans (abs_sum_mul_le_matrixFrobNorm BU (E₀ * U₀))
      have hm : matrixFrobNorm BU * matrixFrobNorm (E₀ * U₀) ≤
          matrixFrobNorm U₀ * ((γ * μ) * matrixFrobNorm U₀) :=
        mul_le_mul hBU_le ((matrixFrobNorm_mul_le E₀ U₀).trans
          (mul_le_mul_of_nonneg_right hE₀_norm (matrixFrobNorm_nonneg _)))
          (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)
      linarith [hneg.trans hm]
    have hsq_bnd : (1 - 2 * γ) * μ * matrixFrobNorm U₀ ^ 2 ≤
        matrixFrobNorm U₀ * matrixFrobNorm R₀ := by linarith
    by_cases hU0 : matrixFrobNorm U₀ = 0
    · simp only [hU0, mul_zero, matrixFrobNorm_nonneg]
    · have hU_pos : 0 < matrixFrobNorm U₀ :=
        lt_of_le_of_ne (matrixFrobNorm_nonneg _) (Ne.symm hU0)
      have hsq' : matrixFrobNorm U₀ * ((1 - 2 * γ) * μ * matrixFrobNorm U₀) ≤
          matrixFrobNorm U₀ * matrixFrobNorm R₀ := by nlinarith
      exact le_of_mul_le_mul_left hsq' hU_pos
  have hhi : matrixFrobNorm W₀ ≤
      matrixFrobNorm R₀ + (1 + 2 * γ) * μ * matrixFrobNorm U₀ := by
    let CR := Matrix.of fun i j : n ↦ c i j * R₀ i j
    let UE := Matrix.of fun i j : n ↦ α i j * (U₀ * E₀) i j
    let EU := Matrix.of fun i j : n ↦ α j i * (E₀ * U₀) i j
    have hW_eq : W₀ = CR - μ • U₀ - (UE + EU) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        CR, UE, EU, of_apply]
      rw [hW_entry i j]
    have hCR_le : matrixFrobNorm CR ≤ matrixFrobNorm R₀ :=
      matrixFrobNorm_le_of_abs_le fun i j ↦ by
        simp only [CR, of_apply, abs_mul, abs_of_nonneg (hc_bnd i j).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hc_bnd i j).2
    have hUE_le : matrixFrobNorm UE ≤ γ * μ * matrixFrobNorm U₀ := by
      have h1 : matrixFrobNorm UE ≤ matrixFrobNorm (U₀ * E₀) :=
        matrixFrobNorm_le_of_abs_le fun i j ↦ by
          simp only [UE, of_apply, abs_mul, abs_of_nonneg (hα_bnd i j).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hα_bnd i j).2
      have h2 : matrixFrobNorm (U₀ * E₀) ≤ matrixFrobNorm U₀ * (γ * μ) :=
        (matrixFrobNorm_mul_le U₀ E₀).trans
          (mul_le_mul_of_nonneg_left hE₀_norm (matrixFrobNorm_nonneg _))
      linarith [h1.trans h2]
    have hEU_le : matrixFrobNorm EU ≤ γ * μ * matrixFrobNorm U₀ := by
      have h1 : matrixFrobNorm EU ≤ matrixFrobNorm (E₀ * U₀) :=
        matrixFrobNorm_le_of_abs_le fun i j ↦ by
          simp only [EU, of_apply, abs_mul, abs_of_nonneg (hα_bnd j i).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hα_bnd j i).2
      have h2 : matrixFrobNorm (E₀ * U₀) ≤ (γ * μ) * matrixFrobNorm U₀ :=
        (matrixFrobNorm_mul_le E₀ U₀).trans
          (mul_le_mul_of_nonneg_right hE₀_norm (matrixFrobNorm_nonneg _))
      linarith [h1.trans h2]
    have htri : matrixFrobNorm W₀ ≤
        matrixFrobNorm CR + matrixFrobNorm (μ • U₀) +
          (matrixFrobNorm UE + matrixFrobNorm EU) := by
      rw [hW_eq]
      exact (matrixFrobNorm_sub_le _ _).trans
        (add_le_add (matrixFrobNorm_sub_le _ _) (matrixFrobNorm_add_le _ _))
    have hsm : matrixFrobNorm (μ • U₀) = μ * matrixFrobNorm U₀ := by
      rw [matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    linarith
  rw [hU₀_norm, hR₀_norm] at hlo
  rw [hW₀_norm, hR₀_norm, hU₀_norm] at hhi
  exact ⟨hlo, hhi⟩

/-- **AHO scaling homogeneous uniqueness (`γ < 1 / 2`)**: under `LinearIndependent ℝ A`,
`X.PosDef`, `S.PosDef`, and `matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ` with `0 < μ` and
`γ < 1 / 2`, every homogeneous AHO (`P = 1`) Newton step vanishes identically. -/
theorem homogSymmSdoNewtonStep_eq_zero_aho {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : m → Matrix n n ℝ} {X S ΔX : Matrix n n ℝ} {Δy : m → ℝ} {ΔS : Matrix n n ℝ}
    {γ μ : ℝ} (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ)
    (h : IsHomogSymmSdoNewtonStep A 1 X S ΔX Δy ΔS) :
    ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0 := by
  have horth : (ΔX * ΔS).trace = 0 := trace_mul_eq_zero_of_isHomogSymmSdoNewtonStep h
  obtain ⟨hΔX, hΔS, hΔS_symm, hcomp⟩ := homog_unpack_symm hA h
  obtain ⟨hlo, hhi⟩ :=
    aho_newton_whitened_bounds hX hS hΔX hΔS_symm horth hμ hNF hcomp
  rw [matrixFrobNorm_zero] at hlo hhi
  have hc_pos : 0 < (1 - 2 * γ) * μ := mul_pos (by linarith) hμ
  have hU_le0 : matrixFrobNorm ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) ≤ 0 :=
    le_of_mul_le_mul_left (by simpa [mul_zero] using hlo) hc_pos
  have hU_zero : matrixFrobNorm ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) = 0 :=
    le_antisymm hU_le0 (matrixFrobNorm_nonneg _)
  have hW_zero : matrixFrobNorm (CFC.sqrt X * ΔS * CFC.sqrt X) = 0 := by
    rw [hU_zero, mul_zero, add_zero] at hhi
    exact le_antisymm hhi (matrixFrobNorm_nonneg _)
  obtain ⟨_, _, hQdet, _, _⟩ := posDef_cfcSqrt_props hX
  have hU_mat : (CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹ = 0 :=
    matrixFrobNorm_eq_zero_iff.mp hU_zero
  have hW_mat : CFC.sqrt X * ΔS * CFC.sqrt X = 0 :=
    matrixFrobNorm_eq_zero_iff.mp hW_zero
  have hΔX0 : ΔX = 0 := by
    calc ΔX = (CFC.sqrt X * (CFC.sqrt X)⁻¹) * ΔX * ((CFC.sqrt X)⁻¹ * CFC.sqrt X) := by
          rw [mul_nonsing_inv _ hQdet, nonsing_inv_mul _ hQdet, Matrix.one_mul, Matrix.mul_one]
      _ = CFC.sqrt X * ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) * CFC.sqrt X := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU_mat, Matrix.mul_zero, Matrix.zero_mul]
  have hΔS0 : ΔS = 0 := by
    calc ΔS = ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * ΔS * (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
          rw [nonsing_inv_mul _ hQdet, mul_nonsing_inv _ hQdet, Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X * ΔS * CFC.sqrt X) * (CFC.sqrt X)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hW_mat, Matrix.mul_zero, Matrix.zero_mul]
  have hy0 : Δy = 0 := by
    rw [hΔS0, add_zero] at hΔS
    ext i; exact Fintype.linearIndependent_iff.mp hAli Δy hΔS i
  exact ⟨hΔX0, hy0, hΔS0⟩

end HomogUniqueness

end Papers.arxiv_2312_11253
