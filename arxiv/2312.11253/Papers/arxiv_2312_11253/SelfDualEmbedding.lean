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

public import Papers.arxiv_2312_11253.SelfDualOss

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Self-Dual Embedding Uniqueness (Lemma 3 Part 2) and Section 5.3 Errata

Formalizes Lemma 3 Part 2 unique solvability of the self-dual Orthogonal Subspaces System `(OSS)`
across NT, HKM, Dual HKM, and proximity-guarded AHO (`γ < 1 / 2`) scalings, together with concrete
`Fin 2` witnesses refuting literal Section 5.3 sign, vectorization, dimension, and unconstrained
AHO claims (`sn-article.tex`, lines 998–1083) of Mohammadisiahroudi, Augustino, Sampourmahani, and
Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*, under standard Lean axioms.

## Main declarations

- **Lemma 3 Part 2 (repaired scaling uniqueness)**: `existsUnique_sdOssSolution_nt`,
  `existsUnique_sdOssSolution_hkm`, `existsUnique_sdOssSolution_dualHkm`,
  `existsUnique_sdOssSolution_aho`.
- **Section 5.3 Newton, OSS, and literal Lemma 3 errata (`Fin 2`)**:
  `exists_literal_sdNewton_and_oss_errata_fin_two`,
  `exists_sdOssSolution_not_unique_aho_fin_two`.

## Source correspondence

`sn-article.tex`, Section 5.3 (lines 998–1083):
- `\label{lemma: oss for self-dual}` (lines 1074–1083): Part 2 uniqueness for NT, HKM, Dual HKM,
  and AHO ($\gamma < 1/2$).
- Lines 1004, 1006, 1022, 1024, 1034, 1050–1053, 1078: Section 5.3 Newton/OSS/Lemma 3 errata.

## Formalization Notes

1. **Lines 1004, 1006, 1022, 1024, 1034, 1050–1053**: lines 1004/1006/1022/1024/1051/1053 flip the
   signs on `\overline{C}`, breaking feasibility preservation; line 1034 writes
   `\sigma \mu^{(k)} e - H_P(X^{(k)} S^{(k)})` instead of
   `\mathbf{svec}(\sigma \mu^{(k)} I - H_P(X^{(k)} S^{(k)}))`; line 1050 writes `\mathcal{A}`
   (`m \times n^2`) instead of `\mathcal{A}_s` (`exists_literal_sdNewton_and_oss_errata_fin_two`).
2. **Lemma 3 Part 2 (line 1078)**: asserts uniqueness for unspecified scaling `P`; for AHO `P = 1`
   without a proximity condition `\gamma < 1/2`, the self-dual OSS matrix can be singular at a
   strictly interior self-dual point (`exists_sdOssSolution_not_unique_aho_fin_two`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Lemma 3 Part 2: Concrete Scaling Uniqueness -/

section ScalingHomogUniqueness
open scoped MatrixOrder

private lemma posDef_lyap_sandwich_eq_zero {n : ℕ}
    {D Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (hZ₁ : Z₁.IsSymm)
    (_hZ₂ : Z₂.IsSymm) (hlyap : D * Z₁ + Z₁ * D + (2 : ℝ) • Z₂ = 0)
    (htr : 0 ≤ (Z₁ * Z₂).trace) : Z₁ = 0 ∧ Z₂ = 0 := by
  obtain ⟨hRs, hRsq, hRdet, -, -⟩ := posDef_cfcSqrt_props hD
  set R := CFC.sqrt D
  have hquad_eq : (D * Z₁ * Z₁).trace = matrixFrobNorm (Z₁ * R) ^ 2 := by
    rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      RCLike.re_to_real, transpose_mul, hRs.eq, hZ₁.eq]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm R (Z₁ * (Z₁ * R)), ← Matrix.mul_assoc Z₁ Z₁ R,
      Matrix.mul_assoc (Z₁ * Z₁) R R, hRsq, trace_mul_comm (Z₁ * Z₁) D, ← Matrix.mul_assoc]
  have htr_sum : 2 * (D * Z₁ * Z₁).trace + 2 * (Z₁ * Z₂).trace = 0 := by
    have h1 : ((D * Z₁ + Z₁ * D + (2 : ℝ) • Z₂) * Z₁).trace = 0 := by
      rw [hlyap, Matrix.zero_mul, trace_zero]
    rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.smul_mul, trace_smul,
      smul_eq_mul, trace_mul_comm Z₂ Z₁, Matrix.mul_assoc Z₁ D Z₁,
      trace_mul_comm Z₁ (D * Z₁)] at h1
    linarith
  have hZR0 : Z₁ * R = 0 := by
    have hsq0 : matrixFrobNorm (Z₁ * R) ^ 2 = 0 := by linarith [sq_nonneg (matrixFrobNorm (Z₁ * R))]
    exact matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)
  have hZ₁0 : Z₁ = 0 := calc Z₁ = Z₁ * (R * R⁻¹) := by rw [mul_nonsing_inv _ hRdet, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hZR0, Matrix.zero_mul]
  have hZ₂0 : Z₂ = 0 := by
    rw [hZ₁0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hlyap
    exact (smul_eq_zero.mp hlyap).resolve_left (by norm_num)
  exact ⟨hZ₁0, hZ₂0⟩

private lemma zhang_sandwich_decomp {n : ℕ}
    {P X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P) (hX : X.IsSymm) (hS : S.IsSymm)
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
  have hPtP : Pᵀ * P⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul P hPdet, transpose_one]
  have hPPt : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  have hs : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → (P * M * Pᵀ).IsSymm := fun M hM ↦ by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
  have hsi : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → (P⁻¹ᵀ * M * P⁻¹).IsSymm := fun M hM ↦ by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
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
  refine ⟨hs X hX, hsi S hS, hs ΔX hΔX, hsi ΔS hΔS, htr, ?_⟩
  rw [hz, Matrix.mul_add, Matrix.add_mul, h1, h2, transpose_add,
    transpose_mul (M := P * X * Pᵀ), transpose_mul (M := P * ΔX * Pᵀ), (hs X hX).eq,
    (hsi S hS).eq, (hs ΔX hΔX).eq, (hsi ΔS hΔS).eq]
  congr 1; abel

private lemma sd_homog_nt {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ)
    (h : IsHomogSdNewtonStep A b C (sdpNtScalingG X S) y X τ θ u S φ ρ
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0 := by
  rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, -, -, -, -⟩
  set P := sdpNtScalingG X S
  have hP : IsUnit P := isUnit_sdpNtScalingG hX hS
  have hP_inv_s : (P⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (sdpNtScalingG_isSymm X S).eq]
  have hD_eq : P⁻¹ᵀ * S * P⁻¹ = P * X * Pᵀ := by
    calc P⁻¹ᵀ * S * P⁻¹ = P⁻¹ * S * P⁻¹ᵀ := by rw [hP_inv_s.eq]
      _ = P * X * Pᵀ := sdpNtScalingG_inv_mul_z_mul_inv_eq hX hS
  have hD_pd : (P * X * Pᵀ).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_right_conjugate_iff hP (x := X)).mpr hX
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp
  obtain ⟨hΔX, hΔS, hcomp⟩ := sd_homog_unpack_symm hA hC h
  obtain ⟨_, _, hΔXt_symm, hΔSt_symm, htr, hdec⟩ := zhang_sandwich_decomp hP
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian) hΔX hΔS
  rw [hcomp, hD_eq] at hdec
  set D := P * X * Pᵀ
  set Z := P * ΔX * Pᵀ + P⁻¹ᵀ * ΔS * P⁻¹
  have hDZ : D * Z + Z * D + (2 : ℝ) • (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have hz0 : (1 / 2 : ℝ) • (D * Z + Z * D) = 0 := by
      have hmul : D * Z + Z * D = D * (P⁻¹ᵀ * ΔS * P⁻¹) + (P⁻¹ᵀ * ΔS * P⁻¹) * D +
          (P * ΔX * Pᵀ) * D + D * (P * ΔX * Pᵀ) := by
        dsimp only [Z]; rw [Matrix.mul_add, Matrix.add_mul]; abel
      rw [hmul, ← hdec]
    rw [smul_zero, add_zero]; exact (smul_eq_zero.mp hz0).resolve_left (by norm_num)
  obtain ⟨hZ0, -⟩ := posDef_lyap_sandwich_eq_zero hD_pd (hΔXt_symm.add hΔSt_symm) isSymm_zero hDZ
    (by simp)
  have hneg : P⁻¹ᵀ * ΔS * P⁻¹ = -(P * ΔX * Pᵀ) := eq_neg_of_add_eq_zero_right hZ0
  have htr_nn : 0 ≤ (ΔX * ΔS).trace := (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).1
  have hXt0 : P * ΔX * Pᵀ = 0 := by
    have hsq0 : matrixFrobNorm (P * ΔX * Pᵀ) ^ 2 = 0 := by
      have hneg_norm : -matrixFrobNorm (P * ΔX * Pᵀ) ^ 2 = (ΔX * ΔS).trace := by
        rw [← htr, hneg, Matrix.mul_neg, trace_neg,
          matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
          RCLike.re_to_real, hΔXt_symm.eq]
      linarith [sq_nonneg (matrixFrobNorm (P * ΔX * Pᵀ))]
    exact matrixFrobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq0)
  exact sd_homog_finish hy hu hτ hφ hθ hρ h hP hXt0 (by rw [hneg, hXt0, neg_zero])

private lemma sd_homog_hkm {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ)
    (h : IsHomogSdNewtonStep A b C (hkmScalingMatrix S) y X τ θ u S φ ρ
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0 := by
  rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, -, -, -, -⟩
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
  obtain ⟨hΔX, hΔS, hcomp⟩ := sd_homog_unpack_symm hA hC h
  obtain ⟨_, _, hΔXt_symm, hΔSt_symm, htr, hdec⟩ := zhang_sandwich_decomp hP
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian) hΔX hΔS
  rw [hcomp, hSt1, Matrix.mul_one, Matrix.one_mul] at hdec
  have hlyap : (P * X * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) + (P⁻¹ᵀ * ΔS * P⁻¹) * (P * X * Pᵀ) +
      (2 : ℝ) • (P * ΔX * Pᵀ) = 0 := by
    have hh : (1 / 2 : ℝ) • ((P * X * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹) +
        (P⁻¹ᵀ * ΔS * P⁻¹) * (P * X * Pᵀ) + (2 : ℝ) • (P * ΔX * Pᵀ)) = 0 := by
      rw [two_smul]; convert hdec.symm using 2; abel
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have htr_nn : 0 ≤ ((P⁻¹ᵀ * ΔS * P⁻¹) * (P * ΔX * Pᵀ)).trace := by
    rw [trace_mul_comm, htr]; exact (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).1
  obtain ⟨hSt0, hXt0⟩ := posDef_lyap_sandwich_eq_zero hXt_pd hΔSt_symm hΔXt_symm hlyap htr_nn
  exact sd_homog_finish hy hu hτ hφ hθ hρ h hP hXt0 hSt0

private lemma sd_homog_dualHkm {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ)
    (h : IsHomogSdNewtonStep A b C (dualHkmScalingMatrix X) y X τ θ u S φ ρ
      Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0 := by
  rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, -, -, -, -⟩
  set P := dualHkmScalingMatrix X
  have hP : IsUnit P := isUnit_dualHkmScalingMatrix hX
  obtain ⟨_, hQsq, hQdet, hQinvs, _⟩ := posDef_cfcSqrt_props hX
  have hP_symm : P.IsSymm := by dsimp only [P]; rw [dualHkmScalingMatrix_def]; exact hQinvs
  have hXt1 : P * X * Pᵀ = 1 := by
    rw [hP_symm.eq]; dsimp only [P]; rw [dualHkmScalingMatrix_def]
    calc (CFC.sqrt X)⁻¹ * X * (CFC.sqrt X)⁻¹
      _ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X * CFC.sqrt X) * (CFC.sqrt X)⁻¹ := by nth_rw 2 [← hQsq]
      _ = ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hQdet, mul_nonsing_inv _ hQdet, Matrix.one_mul]
  have hPinv0 : IsUnit P⁻¹ :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det P).mp hP))
  have hSt_pd : (P⁻¹ᵀ * S * P⁻¹).PosDef := by
    have hp := (Matrix.IsUnit.posDef_star_left_conjugate_iff hPinv0 (x := S)).mpr hS
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hp
  obtain ⟨hΔX, hΔS, hcomp⟩ := sd_homog_unpack_symm hA hC h
  obtain ⟨_, _, hΔXt_symm, hΔSt_symm, htr, hdec⟩ := zhang_sandwich_decomp hP
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian) hΔX hΔS
  rw [hcomp, hXt1, Matrix.one_mul, Matrix.mul_one] at hdec
  have hlyap : (P⁻¹ᵀ * S * P⁻¹) * (P * ΔX * Pᵀ) + (P * ΔX * Pᵀ) * (P⁻¹ᵀ * S * P⁻¹) +
      (2 : ℝ) • (P⁻¹ᵀ * ΔS * P⁻¹) = 0 := by
    have hh : (1 / 2 : ℝ) • ((P⁻¹ᵀ * S * P⁻¹) * (P * ΔX * Pᵀ) +
        (P * ΔX * Pᵀ) * (P⁻¹ᵀ * S * P⁻¹) + (2 : ℝ) • (P⁻¹ᵀ * ΔS * P⁻¹)) = 0 := by
      rw [two_smul]; convert hdec.symm using 2; abel
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have htr_nn : 0 ≤ ((P * ΔX * Pᵀ) * (P⁻¹ᵀ * ΔS * P⁻¹)).trace := by
    rw [htr]; exact (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).1
  obtain ⟨hXt0, hSt0⟩ := posDef_lyap_sandwich_eq_zero hSt_pd hΔXt_symm hΔSt_symm hlyap htr_nn
  exact sd_homog_finish hy hu hτ hφ hθ hρ h hP hXt0 hSt0

private lemma isSymm_fromBlocks_diag {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (fromBlocks A 0 0 B).IsSymm := by
  ext (i | a) (j | b) <;> simp [hA.apply, hB.apply]

private lemma posDef_fromBlocks_diag {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_fromBlocks_diag
      (isHermitian_iff_isSymm.mp hA.isHermitian)
      (isHermitian_iff_isSymm.mp hB.isHermitian))) fun v hv ↦ ?_
  have hq : star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
      star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type]
  rw [hq]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := fun hr0 ↦ hv (funext fun x ↦ match x with
      | Sum.inl i => congrFun hl i
      | Sum.inr a => congrFun hr0 a)
    have hhl : star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) = 0 := by simp [hl]
    rw [hhl, zero_add]; exact (posDef_iff_dotProduct_mulVec.mp hB).2 hr
  · have hhr : 0 ≤ star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
      simpa using (posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 (v ∘ Sum.inr)
    exact add_pos_of_pos_of_nonneg ((posDef_iff_dotProduct_mulVec.mp hA).2 hl) hhr

private lemma posSemidef_fromBlocks_diag {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_fromBlocks_diag
      (isHermitian_iff_isSymm.mp hA.isHermitian)
      (isHermitian_iff_isSymm.mp hB.isHermitian))) fun v ↦ ?_
  have hq : star v ⬝ᵥ (fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
      star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type]
  rw [hq]
  exact add_nonneg ((posSemidef_iff_dotProduct_mulVec.mp hA).2 _)
    ((posSemidef_iff_dotProduct_mulVec.mp hB).2 _)

private lemma sd_homog_aho {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {y u Δy Δu : m → ℝ} {τ θ φ ρ γ μ Δτ Δθ Δφ Δρ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ)
    (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ)
    (h : IsHomogSdNewtonStep A b C 1 y X τ θ u S φ ρ Δy ΔX Δτ Δθ Δu ΔS Δφ Δρ) :
    Δy = 0 ∧ ΔX = 0 ∧ Δτ = 0 ∧ Δθ = 0 ∧ Δu = 0 ∧ ΔS = 0 ∧ Δφ = 0 ∧ Δρ = 0 := by
  rcases isSelfDualInterior_iff.mp hInt with ⟨hy, hX, hτ, hθ, hu, hS, hφ, hρ, -, -, -, -⟩
  obtain ⟨hΔX, hΔS, hcomp⟩ := sd_homog_unpack_symm hA hC h
  have htr_nn : 0 ≤ (ΔX * ΔS).trace := (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).1
  set d : ℝ := Real.sqrt ((ΔX * ΔS).trace / μ)
  have hd_sq : μ * (d * d) = (ΔX * ΔS).trace := by
    rw [Real.mul_self_sqrt (div_nonneg htr_nn hμ.le), mul_div_cancel₀ _ hμ.ne']
  let Xb : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fromBlocks X 0 0 1
  let Sb : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fromBlocks S 0 0 (μ • 1)
  let ΔXb : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fromBlocks ΔX 0 0 (d • 1)
  let ΔSb : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := fromBlocks ΔS 0 0 (-(μ * d) • 1)
  have hXb_pd : Xb.PosDef := posDef_fromBlocks_diag hX PosDef.one
  have hSb_pd : Sb.PosDef := posDef_fromBlocks_diag hS (PosDef.one.smul hμ)
  have hΔXb_symm : ΔXb.IsSymm := isSymm_fromBlocks_diag hΔX (isSymm_one.smul d)
  have hΔSb_symm : ΔSb.IsSymm := isSymm_fromBlocks_diag hΔS (isSymm_one.smul _)
  obtain ⟨_, hQsq, hQdet, _, _⟩ := posDef_cfcSqrt_props hX
  have hQ_eq : CFC.sqrt Xb = fromBlocks (CFC.sqrt X) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    set R := fromBlocks (CFC.sqrt X) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hR_psd : R.PosSemidef :=
      posSemidef_fromBlocks_diag (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)) PosDef.one.posSemidef
    have hRR : R * R = Xb := by
      dsimp only [R, Xb]; rw [fromBlocks_multiply]; simp [hQsq]
    rw [CFC.sqrt_eq_iff Xb R (Matrix.PosSemidef.nonneg hXb_pd.posSemidef)
      (Matrix.PosSemidef.nonneg hR_psd)]
    simpa [sq] using hRR
  have hQ_inv : (CFC.sqrt Xb)⁻¹ =
      fromBlocks (CFC.sqrt X)⁻¹ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hQ_eq, fromBlocks_multiply]; simp [mul_nonsing_inv _ hQdet, fromBlocks_one]
  have hcent : sdoCentralityMatrix Xb Sb μ = fromBlocks (sdoCentralityMatrix X S μ) 0 0 0 := by
    have hmul : CFC.sqrt Xb * Sb * CFC.sqrt Xb =
        fromBlocks (CFC.sqrt X * S * CFC.sqrt X) 0 0 (μ • 1) := by
      rw [hQ_eq]; dsimp only [Sb]; rw [fromBlocks_multiply, fromBlocks_multiply]; simp
    rw [sdoCentralityMatrix_def, hmul, ← fromBlocks_one]
    ext (i | a) (j | b) <;>
      simp [sdoCentralityMatrix_def, Matrix.one_apply]
  have hNFb : matrixFrobNorm (sdoCentralityMatrix Xb Sb μ) ≤ γ * μ := by
    have hfn : matrixFrobNorm (fromBlocks (sdoCentralityMatrix X S μ)
        (0 : Matrix (Fin n) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin n) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ)) = matrixFrobNorm (sdoCentralityMatrix X S μ) := by
      simp [matrixFrobNorm_def, Fintype.sum_sum_type]
    rwa [hcent, hfn]
  have horthb : (ΔXb * ΔSb).trace = 0 := by
    have hmul : ΔXb * ΔSb = fromBlocks (ΔX * ΔS) 0 0 ((d * -(μ * d)) • 1) := by
      dsimp only [ΔXb, ΔSb]; rw [fromBlocks_multiply]
      simp [Matrix.mul_smul, smul_smul]; ring
    rw [hmul]
    simp only [trace, diag_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_one, one_mul, mul_one]
    change (ΔX * ΔS).trace + d * -(μ * d) = 0
    linarith [hd_sq]
  have hcompb : zhangTransform (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)
      (Xb * ΔSb + ΔXb * Sb) = 0 := by
    have hsum : Xb * ΔSb + ΔXb * Sb = fromBlocks (X * ΔS + ΔX * S) 0 0 0 := by
      dsimp only [Xb, Sb, ΔXb, ΔSb]
      rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
      ext (i | a) (j | b) <;> simp [Matrix.mul_smul, smul_smul]
    have hzt : zhangTransform (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)
        (fromBlocks (X * ΔS + ΔX * S) 0 0 0) =
        fromBlocks (zhangTransform 1 (X * ΔS + ΔX * S)) 0 0 0 := by
      simp only [zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
        fromBlocks_transpose, transpose_zero, fromBlocks_add, fromBlocks_smul, add_zero, smul_zero]
    rw [hsum, hzt, hcomp]; simp
  obtain ⟨hlo, hhi⟩ := aho_newton_whitened_bounds hXb_pd hSb_pd hΔXb_symm hΔSb_symm
    horthb hμ hNFb hcompb
  rw [matrixFrobNorm_zero] at hlo hhi
  have hc_pos : 0 < (1 - 2 * γ) * μ := mul_pos (by linarith) hμ
  have hU_zero : matrixFrobNorm ((CFC.sqrt Xb)⁻¹ * ΔXb * (CFC.sqrt Xb)⁻¹) = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by simpa [mul_zero] using hlo) hc_pos)
      (matrixFrobNorm_nonneg _)
  have hW_zero : matrixFrobNorm (CFC.sqrt Xb * ΔSb * CFC.sqrt Xb) = 0 := by
    rw [hU_zero, mul_zero, add_zero] at hhi
    exact le_antisymm hhi (matrixFrobNorm_nonneg _)
  have hUb0 : (CFC.sqrt Xb)⁻¹ * ΔXb * (CFC.sqrt Xb)⁻¹ = 0 := matrixFrobNorm_eq_zero_iff.mp hU_zero
  have hWb0 : CFC.sqrt Xb * ΔSb * CFC.sqrt Xb = 0 := matrixFrobNorm_eq_zero_iff.mp hW_zero
  rw [hQ_inv, fromBlocks_multiply, fromBlocks_multiply] at hUb0
  rw [hQ_eq, fromBlocks_multiply, fromBlocks_multiply] at hWb0
  have hU0 : (CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹ = 0 := by
    ext i j; simpa using congrFun (congrFun hUb0 (Sum.inl i)) (Sum.inl j)
  have hW0 : CFC.sqrt X * ΔS * CFC.sqrt X = 0 := by
    ext i j; simpa using congrFun (congrFun hWb0 (Sum.inl i)) (Sum.inl j)
  have hΔX0 : ΔX = 0 := by
    calc ΔX = (CFC.sqrt X * (CFC.sqrt X)⁻¹) * ΔX * ((CFC.sqrt X)⁻¹ * CFC.sqrt X) := by
          rw [mul_nonsing_inv _ hQdet, nonsing_inv_mul _ hQdet, Matrix.one_mul, Matrix.mul_one]
      _ = CFC.sqrt X * ((CFC.sqrt X)⁻¹ * ΔX * (CFC.sqrt X)⁻¹) * CFC.sqrt X := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU0, Matrix.mul_zero, Matrix.zero_mul]
  have hΔS0 : ΔS = 0 := by
    calc ΔS = ((CFC.sqrt X)⁻¹ * CFC.sqrt X) * ΔS * (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
          rw [nonsing_inv_mul _ hQdet, mul_nonsing_inv _ hQdet, Matrix.one_mul, Matrix.mul_one]
      _ = (CFC.sqrt X)⁻¹ * (CFC.sqrt X * ΔS * CFC.sqrt X) * (CFC.sqrt X)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hW0, Matrix.mul_zero, Matrix.zero_mul]
  have htr0 : (ΔX * ΔS).trace = 0 := by rw [hΔX0, Matrix.zero_mul, trace_zero]
  obtain ⟨hΔy0, hΔu0, hΔτ0, hΔφ0, hΔθ0, hΔρ0⟩ :=
    (sd_homog_trace_nonneg hy hu hτ hφ hθ hρ h).2 htr0
  exact ⟨hΔy0, hΔX0, hΔτ0, hΔθ0, hΔu0, hΔS0, hΔφ0, hΔρ0⟩

end ScalingHomogUniqueness

/-- **Lemma 3 Part 2 (repaired, NT scaling)**: under `IsSelfDualInterior`, `(OSS)` with
`P = sdpNtScalingG X S` admits a unique solution. -/
theorem existsUnique_sdOssSolution_nt {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ} (σ μ : ℝ)
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ) :
    ∃! lam : SdIdx n m → ℝ,
      IsSdOssSolution A b C (sdpNtScalingG X S) y X τ θ u S φ ρ σ μ lam :=
  existsUnique_sdOssSolution_of_homog hA hC
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.1.isHermitian)
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.2.2.2.2.1.isHermitian)
    fun _ _ _ _ _ _ _ _ h ↦ sd_homog_nt hA hC hInt h

/-- **Lemma 3 Part 2 (repaired, HKM scaling)**: under `IsSelfDualInterior`, `(OSS)` with
`P = hkmScalingMatrix S` admits a unique solution. -/
theorem existsUnique_sdOssSolution_hkm {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ} (σ μ : ℝ)
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ) :
    ∃! lam : SdIdx n m → ℝ,
      IsSdOssSolution A b C (hkmScalingMatrix S) y X τ θ u S φ ρ σ μ lam :=
  existsUnique_sdOssSolution_of_homog hA hC
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.1.isHermitian)
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.2.2.2.2.1.isHermitian)
    fun _ _ _ _ _ _ _ _ h ↦ sd_homog_hkm hA hC hInt h

/-- **Lemma 3 Part 2 (repaired, Dual HKM scaling)**: under `IsSelfDualInterior`, `(OSS)` with
`P = dualHkmScalingMatrix X` admits a unique solution. -/
theorem existsUnique_sdOssSolution_dualHkm {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ} (σ μ : ℝ)
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ) :
    ∃! lam : SdIdx n m → ℝ,
      IsSdOssSolution A b C (dualHkmScalingMatrix X) y X τ θ u S φ ρ σ μ lam :=
  existsUnique_sdOssSolution_of_homog hA hC
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.1.isHermitian)
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.2.2.2.2.1.isHermitian)
    fun _ _ _ _ _ _ _ _ h ↦ sd_homog_dualHkm hA hC hInt h

/-- **Lemma 3 Part 2 (repaired, AHO scaling with `γ < 1 / 2`)**: under `IsSelfDualInterior` and
`matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ` with `0 < μ` and `γ < 1 / 2`, `(OSS)` with
`P = 1` admits a unique solution. -/
theorem existsUnique_sdOssSolution_aho {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
    {y u : m → ℝ} {τ θ φ ρ : ℝ} (σ μ γ : ℝ)
    (hA : ∀ i, (A i).IsSymm) (hC : C.IsSymm)
    (hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ)
    (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ) :
    ∃! lam : SdIdx n m → ℝ, IsSdOssSolution A b C 1 y X τ θ u S φ ρ σ μ lam :=
  existsUnique_sdOssSolution_of_homog hA hC
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.1.isHermitian)
    (isHermitian_iff_isSymm.mp (isSelfDualInterior_iff.mp hInt).2.2.2.2.2.1.isHermitian)
    fun _ _ _ _ _ _ _ _ h ↦ sd_homog_aho hA hC hInt hμ hγ hNF h

/-! ### 2. Section 5.3 Newton, OSS, and Literal Lemma 3 Errata (`Fin 2`) -/

section SelfDualErrataWitnesses

/-- **Errata to literal lines 1004, 1006, 1034, and 1050 (`Fin 2`, `m = 1`)**:
1. Literal `\mathcal{V}` column width `Fin 2 × Fin 2` (`4`) mismatches `\mathcal{A}_s` (`3`);
2. Literal line 1034 RHS `σ μ e - svec(H_P(X S))` is nonzero (`1 ≠ 0`) even at `X = S = 1`,
   `σ = μ = 1`;
3. Literal lines 1004/1006 (`+\overline{C}`) admit a Newton step at `(e, 1, 1, 1, e, 1, 1, 1)` that
   violates equation 978 of `IsSelfDualFeasible` at `α = 1`. -/
theorem exists_literal_sdNewton_and_oss_errata_fin_two :
    Fintype.card (UpperTriIdx 2) ≠ Fintype.card (Fin 2 × Fin 2) ∧
    (∃ idx : UpperTriIdx 2,
      (1 : ℝ) * 1 - (zhangTransform (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 * 1)).svec idx ≠ 0) ∧
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (Δy Δu : Fin 1 → ℝ) (ΔX ΔS : Matrix (Fin 2) (Fin 2) ℝ) (Δτ Δθ Δφ Δρ : ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      ΔX.IsSymm ∧ ΔS.IsSymm ∧
      (∀ i, (A i * ΔX).trace - b i * Δτ + sdBBar A b i * Δθ - Δu i = 0) ∧
      -(∑ j : Fin 1, Δy j • A j) + Δτ • C + Δθ • sdCBar A C - ΔS = 0 ∧
      b ⬝ᵥ Δy - (C * ΔX).trace + sdOBar b C * Δθ - Δφ = 0 ∧
      -(sdBBar A b ⬝ᵥ Δy) - (sdCBar A C * ΔX).trace - sdOBar b C * Δτ - Δρ = 0 ∧
      zhangTransform 1 (1 * ΔS + ΔX * 1) = 0 - zhangTransform 1 (1 * 1) ∧
      (∀ i, 1 * Δu i + 1 * Δy i = 0 - 1 * 1) ∧
      1 * Δφ + 1 * Δτ = 0 - 1 * 1 ∧
      1 * Δρ + 1 * Δθ = 0 - 1 * 1 ∧
      -(∑ j : Fin 1, (1 + Δy j) • A j) + (1 + Δτ) • C - (1 + Δθ) • sdCBar A C - (1 + ΔS) ≠ 0) := by
  refine ⟨by rw [card_upperTriIdx]; norm_num, ⟨⟨(0, 1), by decide⟩, ?_⟩, ?_⟩
  · have hz : zhangTransform (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 * 1) = 1 := by
      rw [Matrix.mul_one]
      simpa using zhangTransform_smul_one (n := Fin 2) isUnit_one 1
    rw [hz, svec_apply_of_lt _ (by decide : (0 : Fin 2) < 1), Matrix.one_apply_ne (by decide)]
    norm_num
  · let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Δy : Fin 1 → ℝ := fun _ ↦ 6 / 25
    let Δu : Fin 1 → ℝ := fun _ ↦ -31 / 25
    let ΔX : Matrix (Fin 2) (Fin 2) ℝ := (-26 / 25 : ℝ) • 1
    let ΔS : Matrix (Fin 2) (Fin 2) ℝ := (1 / 25 : ℝ) • 1
    let Δτ : ℝ := -14 / 25
    let Δθ : ℝ := -21 / 25
    let Δφ : ℝ := -11 / 25
    let Δρ : ℝ := -4 / 25
    have hCbar : sdCBar A C = -1 := by simp [sdCBar_def, A, C]
    have hBbar : sdBBar A b = fun _ ↦ -1 := by ext i; simp [sdBBar_apply, A, b]; norm_num
    have hObar : sdOBar b C = 3 := by simp [sdOBar_def, C, b]; norm_num
    refine ⟨A, b, C, Δy, Δu, ΔX, ΔS, Δτ, Δθ, Δφ, Δρ, fun _ ↦ isSymm_one, isSymm_one,
      isSymm_one.smul _, isSymm_one.smul _, fun i ↦ ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases i; simp [A, b, ΔX, Δu]; norm_num
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, A, C,
        Δy, ΔS, Δτ, Δθ, hCbar]
      ext i j
      by_cases hij : i = j
      · simp [hij]; norm_num
      · simp [hij]
    · simp [b, C, ΔX, Δθ, Δφ, hObar]; norm_num
    · simp [b, hCbar, hObar, Δy, ΔX, Δτ, Δρ, dotProduct]; norm_num
    · have hcomb : (1 : Matrix (Fin 2) (Fin 2) ℝ) * ΔS + ΔX * 1 = (-1 : ℝ) • 1 := by
        simp only [ΔX, ΔS, Matrix.one_mul, Matrix.mul_one, ← add_smul]
        norm_num
      have hz1 : zhangTransform (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 * 1) = 1 := by
        rw [Matrix.mul_one]
        simpa using zhangTransform_smul_one (n := Fin 2) isUnit_one 1
      rw [hcomb, zhangTransform_smul_one isUnit_one, hz1]
      ext i j; by_cases hij : i = j <;> simp [hij]
    · simp [Δu, Δy]; norm_num
    · simp [Δφ, Δτ]; norm_num
    · simp [Δρ, Δθ]; norm_num
    · intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp [A, C, hCbar, Δy, ΔS, Δτ, Δθ] at h00
      norm_num at h00

/-- **Counterexample to literal Lemma 3 Part 2 (`sn-article.tex`, line 1078, AHO `P = 1`)**:
there exists a strictly interior self-dual `Fin 2, m = 1` state `(y, X, τ, θ, u, S, φ, ρ)` with
`LinearIndependent ℝ A` where the AHO (`P = 1`) `sdOssMatrix` is singular with an explicit
nonzero kernel vector `lam`, so `IsSdOssSolution` fails uniqueness for every `(σ, μ)`. -/
theorem exists_sdOssSolution_not_unique_aho_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C X S : Matrix (Fin 2) (Fin 2) ℝ)
      (y u : Fin 1 → ℝ) (τ θ φ ρ : ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧
      IsSelfDualInterior A b C y X τ θ u S φ ρ ∧
      ¬ Function.Injective (sdOssMatrix A b C 1 y X τ θ u S φ ρ).mulVec ∧
      (∃ lam ≠ 0, sdOssMatrix A b C 1 y X τ θ u S φ ρ *ᵥ lam = 0) ∧
      ∀ σ μ : ℝ, ¬ ∃! lam : SdIdx 2 (Fin 1) → ℝ,
        IsSdOssSolution A b C 1 y X τ θ u S φ ρ σ μ lam := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![5 / 6, 1 / 6; 1 / 6, 35 / 288]
  let b : Fin 1 → ℝ := ![-3 / 4]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![43 / 24, -3 / 16; -3 / 16, 43 / 24]
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 24]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![25 / 24, 15 / 16; 15 / 16, 25 / 24]
  let y : Fin 1 → ℝ := ![10]
  let u : Fin 1 → ℝ := ![65 / 144]
  let τ : ℝ := 5
  let θ : ℝ := 10
  let φ : ℝ := 25 / 24
  let ρ : ℝ := 205 / 144
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i; ext a d; fin_cases a <;> fin_cases d <;> rfl
  have hC : C.IsSymm := by ext a d; fin_cases a <;> fin_cases d <;> rfl
  have hAli : LinearIndependent ℝ A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    have h0 := congrFun (congrFun hc 0) 0
    simp only [Fin.sum_univ_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, A, of_apply, cons_val', cons_val_zero, cons_val_fin_one] at h0
    change c 0 = 0
    linarith
  have hX_pd : X.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hS_pd : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext a d; fin_cases a <;> fin_cases d <;> rfl)) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0; exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hq : star v ⬝ᵥ (S *ᵥ v) =
        (5 / 48 : ℝ) * ((3 * v 0 + 3 * v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2) := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, S, Fin.isValue, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
      ring
    rw [hq]
    rcases hv01 with h0 | h1 <;> positivity
  have hInt : IsSelfDualInterior A b C y X τ θ u S φ ρ := by
    refine isSelfDualInterior_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num [y], hX_pd,
      by norm_num [τ], by norm_num [θ], fun i ↦ by fin_cases i; norm_num [u], hS_pd,
      by norm_num [φ], by norm_num [ρ], fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases i
      simp [A, b, X, u, τ, θ, trace, vecMul, dotProduct, Fin.sum_univ_two]
      norm_num
    · ext a d; fin_cases a <;> fin_cases d <;>
        simp [sdCBar_def, A, C, S, y, τ, θ] <;> norm_num
    · simp [sdOBar_def, b, C, X, y, θ, φ, dotProduct, trace, vecMul, Fin.sum_univ_two]
      norm_num
    · simp [sdCBar_def, sdOBar_def, A, b, C, X, y, τ, ρ, dotProduct, trace, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
  let ΔX : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 2, 1]
  let Δy : Fin 1 → ℝ := ![1]
  let Δu : Fin 1 → ℝ := ![-13 / 288]
  let ΔS : Matrix (Fin 2) (Fin 2) ℝ := -(A 0)
  have hstep0 : IsHomogSdNewtonStep A b C 1 y X τ θ u S φ ρ Δy ΔX 0 0 Δu ΔS 0 0 := by
    refine isHomogSdNewtonStep_iff.mpr ⟨by ext a d; fin_cases a <;> fin_cases d <;> rfl,
      fun i ↦ ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i; simp [A, ΔX, Δu, trace, Fin.sum_univ_two]; norm_num
    · ext a d; fin_cases a <;> fin_cases d <;> simp [Δy, ΔS, A]
    · simp [b, C, Δy, ΔX, dotProduct, trace, Fin.sum_univ_two]; norm_num
    · simp [sdCBar_def, A, b, C, Δy, ΔX, dotProduct, trace, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
    · ext a d; fin_cases a <;> fin_cases d <;>
        simp [zhangTransform_def, X, S, ΔX, ΔS, A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · fin_cases i; simp [y, u, Δy, Δu]; norm_num
    · norm_num
    · norm_num
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  let lam := -sdVec Δy ΔX.svec 0 0
  have hlam_ker : sdOssMatrix A b C 1 y X τ θ u S φ ρ *ᵥ lam = 0 :=
    sdOssMatrix_mulVec_eq_zero_of_isHomogSdNewtonStep hA hC hX_symm hS_symm hstep0
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Sum.inl 0)
    simp [lam, Δy] at hval
  have hninj : ¬ Function.Injective (sdOssMatrix A b C 1 y X τ θ u S φ ρ).mulVec := fun hinj ↦
    hlam_ne (hinj (hlam_ker.trans (mulVec_zero _).symm))
  refine ⟨A, b, C, X, S, y, u, τ, θ, φ, ρ, hA, hC, hAli, hInt, hninj, ⟨lam, hlam_ne, hlam_ker⟩,
    fun σ μ ⟨lam₁, hsol₁, huniq⟩ ↦ ?_⟩
  have hsol₂ : IsSdOssSolution A b C 1 y X τ θ u S φ ρ σ μ (lam₁ + lam) := by
    rw [isSdOssSolution_iff, mulVec_add, isSdOssSolution_iff.mp hsol₁, hlam_ker, add_zero]
  have heq := huniq (lam₁ + lam) hsol₂
  exact hlam_ne (by simpa using congrArg (fun v ↦ v - lam₁) heq)

end SelfDualErrataWitnesses

end Papers.arxiv_2312_11253
