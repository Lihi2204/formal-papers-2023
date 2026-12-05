module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Structural Spectral Theory for Two-Off-Diagonal Toeplitz Matrices

This module proves all unconditional analytical, algebraic, combinatorial, and algorithmic
theorems from Sections 1–2 and Appendix A of Sven-Erik Ekström and David Meadon, *On the
eigenvalues of Toeplitz matrices with two off-diagonals* (`arXiv:2305.15107`), together with the
conditional correctness theorem under Conjecture 1 (`Matrix.EkstromMeadonTwoOffDiagonalConjecture`):

- **Fourier coefficient evaluation and `Matrix.toeplitz1D` bridges (`sec:int`, Remark 3)**:
  `fourierCoeff1D_exp_mul`, `fourierCoeff1D_twoOffDiagGeneralSymbol`, `fourierCoeff1D_gSymbol`,
  `fourierCoeff1D_shiftedBinomialSymbol`, `toeplitz1D_twoOffDiagGeneralSymbol`,
  `toeplitz1D_gSymbol`, `toeplitz1D_symmetrisedSymbol`, `toeplitz1D_shiftedBinomialSymbol`, and
  `appendixConstructShiftedTncm_eq_toeplitz`.
- **Diagonal similarity and spectral reduction (`sec:int`, `\eqref{eq:symmetrised}`,
  `\eqref{intro:spectrum_reduced}`)**:
  `exists_unit_pow_eq_div`, `diagSimilarity_twoOffDiag_to_symmetrised`,
  `charpoly_twoOffDiagGeneral_eq_scaled`, `isRoot_charpoly_twoOffDiagGeneral_iff`,
  `charpoly_toeplitz_lower_oneSided`, `charpoly_toeplitz_upper_oneSided`,
  `toeplitz1D_twoOffDiagGeneralSymbol_neg`, `charpoly_toeplitz1D_twoOffDiagGeneralSymbol_neg`, and
  `charpoly_toeplitzG_transpose`.
- **Star-arm rotational symmetry and zero-eigenvalue counts (`sec:main:propfull`)**:
  `gSymbol_rotation`, `armSymbol_periodic_omega`, and `zeroEigCount_le_and_omega_dvd`.
- **Symbol factorizations (`sec:main:propposreal`, `\eqref{eq:realEigMat}`)**:
  `posArmSymbol_pow_sigma_eq_bSymbol`, `toeplitz_shiftBinomialCoeff_transpose`,
  `bSymbol_eq_prod_factors`, and `bSymbol_eq_prod_factors_zpow`.
- **Corner-perturbation identity and conditional algorithm correctness (`sec:main:constructposreal`,
  `conj:1`, `sec:appendix`)**:
  `rawBMatrix_eq_reduced_add_corner_of_odd`, `rawBMatrix_eq_reduced_sub_corner_of_even`,
  `appendixConstructMP_eq`, and `appendixCharacteristicPoly_eq_toeplitzG_of_conjecture`.

## Main declarations

- `Papers.arxiv_2305_15107.fourierCoeff1D_twoOffDiagGeneralSymbol`,
  `Papers.arxiv_2305_15107.fourierCoeff1D_shiftedBinomialSymbol`,
  `Papers.arxiv_2305_15107.toeplitz1D_twoOffDiagGeneralSymbol`,
  `Papers.arxiv_2305_15107.toeplitz1D_symmetrisedSymbol`.
- `Papers.arxiv_2305_15107.exists_unit_pow_eq_div`,
  `Papers.arxiv_2305_15107.diagSimilarity_twoOffDiag_to_symmetrised`,
  `Papers.arxiv_2305_15107.charpoly_twoOffDiagGeneral_eq_scaled`,
  `Papers.arxiv_2305_15107.isRoot_charpoly_twoOffDiagGeneral_iff`.
- `Papers.arxiv_2305_15107.charpoly_toeplitz_lower_oneSided`,
  `Papers.arxiv_2305_15107.charpoly_toeplitz_upper_oneSided`,
  `Papers.arxiv_2305_15107.toeplitz1D_twoOffDiagGeneralSymbol_neg`,
  `Papers.arxiv_2305_15107.charpoly_toeplitzG_transpose`.
- `Papers.arxiv_2305_15107.gSymbol_rotation`,
  `Papers.arxiv_2305_15107.armSymbol_periodic_omega`,
  `Papers.arxiv_2305_15107.zeroEigCount_le_and_omega_dvd`.
- `Papers.arxiv_2305_15107.posArmSymbol_pow_sigma_eq_bSymbol`,
  `Papers.arxiv_2305_15107.bSymbol_eq_prod_factors`,
  `Papers.arxiv_2305_15107.bSymbol_eq_prod_factors_zpow`.
- `Papers.arxiv_2305_15107.rawBMatrix_eq_reduced_add_corner_of_odd`,
  `Papers.arxiv_2305_15107.rawBMatrix_eq_reduced_sub_corner_of_even`,
  `Papers.arxiv_2305_15107.appendixConstructMP_eq`,
  `Papers.arxiv_2305_15107.appendixCharacteristicPoly_eq_toeplitzG_of_conjecture`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.15107`):
- Section `\ref{sec:int}` (`\eqref{eq:symbol}`, `\eqref{eq:symmetrised}`,
  `\eqref{intro:spectrum_reduced}`, Remark 1): `fourierCoeff1D_twoOffDiagGeneralSymbol`,
  `toeplitz1D_twoOffDiagGeneralSymbol`, `toeplitz1D_symmetrisedSymbol`, `exists_unit_pow_eq_div`,
  `diagSimilarity_twoOffDiag_to_symmetrised`, `charpoly_twoOffDiagGeneral_eq_scaled`,
  `isRoot_charpoly_twoOffDiagGeneral_iff`, `charpoly_toeplitz_lower_oneSided`,
  `charpoly_toeplitz_upper_oneSided`, `toeplitz1D_twoOffDiagGeneralSymbol_neg`,
  `charpoly_toeplitzG_transpose`.
- Subsection `\ref{sec:main:propfull}` (`\eqref{eq:gamma}`–`\eqref{eq:n0}`): `gSymbol_rotation`,
  `armSymbol_periodic_omega`, `zeroEigCount_le_and_omega_dvd`.
- Subsection `\ref{sec:main:propposreal}` (`\eqref{eq:b}`, `\eqref{eq:bcmc}`):
  `posArmSymbol_pow_sigma_eq_bSymbol`.
- Subsection `\ref{sec:main:constructposreal}` (Remark 3, `\eqref{eq:realEigMatCode}`,
  `\eqref{eq:realEigMat}`, `\eqref{results:Mmatrix}`, `\eqref{results:Pmatrix}`):
  `fourierCoeff1D_shiftedBinomialSymbol`, `toeplitz1D_shiftedBinomialSymbol`,
  `toeplitz_shiftBinomialCoeff_transpose`, `bSymbol_eq_prod_factors`,
  `bSymbol_eq_prod_factors_zpow`, `rawBMatrix_eq_reduced_add_corner_of_odd`,
  `rawBMatrix_eq_reduced_sub_corner_of_even`.
- Conjecture `\ref{conj:1}` and Appendix `\ref{sec:appendix}`
  (`\ref{code:MP}`–`\ref{code:alleigs}`): `appendixConstructShiftedTncm_eq_toeplitz`,
  `appendixConstructMP_eq`, `appendixCharacteristicPoly_eq_toeplitzG_of_conjecture`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### 1. Fourier Coefficients of Exponential Polynomials and `Matrix.toeplitz1D` Bridges -/

section FourierCoefficients

private lemma fourierCoeff1D_eq_intervalIntegral (g : ℝ → ℂ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D g k =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ θ in (-Real.pi)..Real.pi, g θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [MeasureTheory.fourierCoeff1D_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- Orthogonality of Fourier modes `e^{i m θ}` on `[-π, π]`:
`(1 / (2 π)) ∫_{-π}^{π} e^{i m θ} e^{-i k θ} dθ = 1` if `k = m` and `0` otherwise. -/
theorem fourierCoeff1D_exp_mul (m k : ℤ) :
    MeasureTheory.fourierCoeff1D
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) k =
      if k = m then 1 else 0 := by
  rw [fourierCoeff1D_eq_intervalIntegral]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  by_cases hkm : k = m
  · subst hkm
    have hint : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) = 1 := by
      intro θ _
      rw [← Complex.exp_add]
      have h0 : Complex.I * (k : ℂ) * (θ : ℂ) + -Complex.I * (k : ℂ) * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const, Complex.real_smul,
      mul_one, sub_neg_eq_add, ← two_mul]
    push_cast
    rw [inv_mul_cancel₀ hpi]
    simp only [↓reduceIte]
  · simp only [hkm, ↓reduceIte]
    set d : ℂ := Complex.I * ((m : ℂ) - (k : ℂ))
    have hd : d ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Int.cast_injective.ne (Ne.symm hkm)))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (d * (t : ℂ)) / d)
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ d * (t : ℂ)) d θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul d
      have h2 := (Complex.hasDerivAt_exp (d * (θ : ℂ))).comp θ h1
      have h3 := h2.div_const d
      rw [mul_div_cancel_right₀ _ hd] at h3
      convert h3 using 1
      · rfl
      · rw [← Complex.exp_add]
        congr 1
        dsimp only [d]
        ring
    have hintCont : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintCont]
    have hper : Complex.exp (d * (Real.pi : ℂ)) = Complex.exp (d * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m - k, ?_⟩
      dsimp only [d]
      push_cast
      ring
    rw [hper, sub_self, mul_zero]

/-- Exact Fourier coefficients of `f(θ) = f̂₀ + f̂_r e^{i r θ} + f̂_{-s} e^{-i s θ}` for
all `r, s : ℕ` (generalizing `1 ≤ r, s`). -/
theorem fourierCoeff1D_twoOffDiagGeneralSymbol (r s : ℕ) (f₀ fr fms : ℂ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (twoOffDiagGeneralSymbol r s f₀ fr fms) k =
      twoOffDiagGeneralCoeff r s f₀ fr fms k := by
  simp only [fourierCoeff1D_eq_intervalIntegral, twoOffDiagGeneralSymbol_def,
    twoOffDiagGeneralCoeff_def]
  have hsplit : ∀ θ : ℝ,
      (f₀ + fr * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) +
        fms * Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      f₀ * (Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) +
      fr * (Complex.exp (Complex.I * ((r : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) +
      fms * (Complex.exp (Complex.I * ((-(s : ℤ)) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
    intro θ
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul, mul_assoc]
    ring_nf
  simp_rw [hsplit]
  have hi0 : IntervalIntegrable
      (fun θ : ℝ ↦ f₀ * (Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hir : IntervalIntegrable
      (fun θ : ℝ ↦ fr * (Complex.exp (Complex.I * ((r : ℤ) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have his : IntervalIntegrable
      (fun θ : ℝ ↦ fms * (Complex.exp (Complex.I * ((-(s : ℤ)) : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hi0.add hir) his, intervalIntegral.integral_add hi0 hir,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have e0 := fourierCoeff1D_exp_mul 0 k
  have er := fourierCoeff1D_exp_mul (r : ℤ) k
  have es := fourierCoeff1D_exp_mul (-(s : ℤ)) k
  rw [fourierCoeff1D_eq_intervalIntegral] at e0 er es
  rw [Int.cast_neg] at es
  rw [mul_add, mul_add, mul_left_comm _ f₀, mul_left_comm _ fr, mul_left_comm _ fms, e0, er, es]
  simp

/-- Exact Fourier coefficients of `g_{r,s}(θ) = e^{i r θ} + e^{-i s θ}`. -/
theorem fourierCoeff1D_gSymbol (r s : ℕ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (gSymbol r s) k = Matrix.twoOffDiagCoeff r s (R := ℂ) k := by
  have hg : gSymbol r s = twoOffDiagGeneralSymbol r s 0 1 1 := by
    ext θ
    simp [gSymbol_def, Matrix.twoOffDiagSymbol_def, twoOffDiagGeneralSymbol_def]
  rw [hg, fourierCoeff1D_twoOffDiagGeneralSymbol, twoOffDiagGeneralCoeff_def,
    Matrix.twoOffDiagCoeff_def]
  simp

/-- Remark 3 (`main.tex:292-297`): the Fourier coefficients of `e^{-i θ}(1 + e^{i θ})^m` equal
`binom(m, k + 1)` for `k = -1, ..., m - 1` and `0` otherwise. -/
theorem fourierCoeff1D_shiftedBinomialSymbol (m : ℕ) (k : ℤ) :
    MeasureTheory.fourierCoeff1D (shiftedBinomialSymbol m) k =
      Matrix.shiftBinomialCoeff m (R := ℂ) k := by
  simp only [fourierCoeff1D_eq_intervalIntegral, shiftedBinomialSymbol_def, cUnitSymbol_def]
  have hbinom : ∀ θ : ℝ,
      Complex.exp (-Complex.I * (θ : ℂ)) * (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ m *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℂ) *
          (Complex.exp (Complex.I * (((j : ℤ) - 1) : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))) := by
    intro θ
    rw [add_comm 1 (Complex.exp (Complex.I * (θ : ℂ))), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) ^ j * (Nat.choose m j : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        (Nat.choose m j : ℂ) *
          ((Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ^ j) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
    rw [hexp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  simp_rw [hbinom]
  have hint_sum : ∀ N : ℕ,
      (∫ θ in (-Real.pi)..Real.pi,
        ∑ j ∈ Finset.range N,
          ((Nat.choose m j : ℂ) *
            (Complex.exp (Complex.I * (((j : ℤ) - 1) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))))) =
      ∑ j ∈ Finset.range N,
        ((Nat.choose m j : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (((j : ℤ) - 1) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      have hi1 : IntervalIntegrable
          (fun θ : ℝ ↦ ∑ j ∈ Finset.range N,
            ((Nat.choose m j : ℂ) *
              (Complex.exp (Complex.I * (((j : ℤ) - 1) : ℂ) * (θ : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))))
          MeasureTheory.volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ ↦ ((Nat.choose m N : ℂ) *
            (Complex.exp (Complex.I * (((N : ℤ) - 1) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))))
          MeasureTheory.volume (-Real.pi) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_add hi1 hi2, ih, intervalIntegral.integral_const_mul]
  rw [hint_sum (m + 1), Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ((2 * Real.pi : ℂ)⁻¹) *
        ((Nat.choose m j : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (((j : ℤ) - 1) : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      (Nat.choose m j : ℂ) * (if k = (j : ℤ) - 1 then 1 else 0) := by
    intro j _
    have ej := fourierCoeff1D_exp_mul ((j : ℤ) - 1) k
    rw [fourierCoeff1D_eq_intervalIntegral] at ej
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one] at ej
    simp only [Int.cast_natCast]
    calc ((2 * Real.pi : ℂ)⁻¹) *
          ((Nat.choose m j : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((j : ℂ) - 1) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
        = (Nat.choose m j : ℂ) * (((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * ((j : ℂ) - 1) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
      _ = (Nat.choose m j : ℂ) * (if k = (j : ℤ) - 1 then 1 else 0) := by rw [ej]
  rw [Finset.sum_congr rfl hterm, Matrix.shiftBinomialCoeff_def]
  split_ifs with hk
  · have hmem : (k + 1).toNat ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (k + 1).toNat]
    · have hk1 : 0 ≤ k + 1 := by omega
      have hkeq : k = ((k + 1).toNat : ℤ) - 1 := by rw [Int.toNat_of_nonneg hk1]; ring
      rw [show (if k = ((k + 1).toNat : ℤ) - 1 then (1 : ℂ) else 0) = 1 from by
        rw [← hkeq]; simp]
      ring
    · intro j _ hne
      have hk1 : 0 ≤ k + 1 := by omega
      have hjne : k ≠ (j : ℤ) - 1 := by
        intro h
        apply hne
        have hpos : (j : ℤ) = k + 1 := by linarith
        have hnat : ((j : ℤ).toNat) = (k + 1).toNat := congrArg Int.toNat hpos
        simpa using hnat
      simp only [hjne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    by_cases h : k = (j : ℤ) - 1
    · omega
    · simp only [h, ↓reduceIte, mul_zero]

/-- Bridge between `Matrix.toeplitz1D` and `Matrix.toeplitz` for general two-off-diagonal symbols
`f(θ) = f̂₀ + f̂_r e^{i r θ} + f̂_{-s} e^{-i s θ}` (`\eqref{eq:symbol}`, `main.tex:82-104`). -/
theorem toeplitz1D_twoOffDiagGeneralSymbol (n r s : ℕ) (f₀ fr fms : ℂ) :
    Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms) =
      Matrix.toeplitz n (twoOffDiagGeneralCoeff r s f₀ fr fms) := by
  ext i j
  rw [Matrix.toeplitz1D_apply, Matrix.toeplitz_apply, fourierCoeff1D_twoOffDiagGeneralSymbol]

/-- Bridge between `Matrix.toeplitz1D n (gSymbol r s)` and `toeplitzG n r s`
(`\eqref{eq:intro:Tng}`, `main.tex:146-160`). -/
theorem toeplitz1D_gSymbol (n r s : ℕ) :
    Matrix.toeplitz1D n (gSymbol r s) = toeplitzG n r s := by
  ext i j
  rw [Matrix.toeplitz1D_apply, toeplitzG_def, Matrix.toeplitz_apply, fourierCoeff1D_gSymbol]

/-- Explicit matrix representation of the symmetrised symbol `\eqref{eq:symmetrised}`:
`T_n(f̄) = f̂₀ I_n + μ₀ T_n(g_{r,s})` (`main.tex:121-125, 136-138`). -/
theorem toeplitz1D_symmetrisedSymbol (n r s : ℕ) (f₀ mu₀ : ℂ) :
    Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀) =
      f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s := by
  have hsym : symmetrisedSymbol r s f₀ mu₀ = twoOffDiagGeneralSymbol r s f₀ mu₀ mu₀ := by
    ext θ
    simp only [symmetrisedSymbol_def, Matrix.twoOffDiagSymbol_def, twoOffDiagGeneralSymbol_def]
    ring
  rw [hsym, toeplitz1D_twoOffDiagGeneralSymbol]
  ext i j
  rw [Matrix.toeplitz_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, toeplitzG_def,
    Matrix.toeplitz_apply, twoOffDiagGeneralCoeff_def, Matrix.twoOffDiagCoeff_def]
  simp only [smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, ↓reduceIte, Matrix.one_apply_eq, mul_one]
    split_ifs <;> ring
  · have hk0 : (i : ℤ) - j ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    simp only [hk0, ↓reduceIte, Matrix.one_apply_ne hij, mul_zero, zero_add]
    split_ifs <;> ring

/-- Bridge between `Matrix.toeplitz1D n (shiftedBinomialSymbol m)` and
`Matrix.toeplitz n (Matrix.shiftBinomialCoeff m (R := ℂ))` (Remark 3, `main.tex:291-297`). -/
theorem toeplitz1D_shiftedBinomialSymbol (n m : ℕ) :
    Matrix.toeplitz1D n (shiftedBinomialSymbol m) =
      Matrix.toeplitz n (Matrix.shiftBinomialCoeff m (R := ℂ)) := by
  ext i j
  rw [Matrix.toeplitz1D_apply, Matrix.toeplitz_apply, fourierCoeff1D_shiftedBinomialSymbol]

/-- Appendix A.4 (`code:tnc`) agrees identically with `Matrix.toeplitz n (shiftBinomialCoeff m)`
for every `1 ≤ m`. -/
theorem appendixConstructShiftedTncm_eq_toeplitz (n m : ℕ) (hm : 1 ≤ m) :
    appendixConstructShiftedTncm n m =
      Matrix.toeplitz n (Matrix.shiftBinomialCoeff m (R := ℤ)) := by
  ext i j
  rw [appendixConstructShiftedTncm_def, appendixToeplitz_apply, Matrix.toeplitz_apply,
    Matrix.shiftBinomialCoeff_def]
  by_cases hji : j.1 ≤ i.1
  · simp only [hji, ↓reduceIte]
    have htoNat : ((i : ℤ) - j + 1).toNat = (i.1 - j.1) + 1 := by omega
    by_cases hlt : i.1 - j.1 < m
    · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < (m : ℤ) := by omega
      have hlt' : 1 + (i.1 - j.1) < m + 1 := by omega
      simp only [hcond, and_self, ↓reduceIte, htoNat, List.getElem?_drop, List.getElem?_ofFn, hlt',
        ↓reduceDIte, Option.getD_some]
      congr 1; congr 1; omega
    · have hcond : ¬(-1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < (m : ℤ)) := by omega
      simp only [hcond, ↓reduceIte]
      simp [hlt]
  · simp only [hji, ↓reduceIte]
    by_cases h1 : j.1 = i.1 + 1
    · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < (m : ℤ) := by omega
      simp only [hcond, and_self, ↓reduceIte]
      have hsub : j.1 - i.1 = 1 := by omega
      have htoNat : ((i : ℤ) - j + 1).toNat = 0 := by omega
      rw [hsub, htoNat, Nat.choose_zero_right]
      cases m with
      | zero => omega
      | succ m' => simp
    · have hcond : ¬(-1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < (m : ℤ)) := by omega
      simp only [hcond, ↓reduceIte]
      have hge : 2 ≤ j.1 - i.1 := by omega
      have hlen : ((List.ofFn fun k : Fin (m + 1) ↦ (Nat.choose m k.1 : ℤ)).take 2).reverse.length ≤
          j.1 - i.1 := by
        simp [List.length_reverse]; omega
      rw [List.getElem?_eq_none hlen, Option.getD_none]

end FourierCoefficients

/-! ### 2. Diagonal Similarity, Spectral Reduction, One-Sided and Transpose Cases -/

section DiagonalReduction

/-- Existence of a scaling unit `w : ℂˣ` with `(w : ℂ) ^ σ = f̂_r / f̂_{-s}` whenever
`1 ≤ σ` and `f̂_r, f̂_{-s} ≠ 0` (`\eqref{eq:symmetrised}`, `main.tex:121-125`). -/
theorem exists_unit_pow_eq_div (σ : ℕ) (hσ : 1 ≤ σ) {fr fms : ℂ}
    (hfr : fr ≠ 0) (hfms : fms ≠ 0) :
    ∃ w : ℂˣ, (w : ℂ) ^ σ = fr / fms := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (fr / fms) (n := σ) (by omega)
  have hz_ne : z ≠ 0 := by
    intro h0
    subst h0
    rw [zero_pow (by omega)] at hz
    exact (div_ne_zero hfr hfms) hz.symm
  exact ⟨Units.mk0 z hz_ne, hz⟩

private lemma diagSimilarity_twoOffDiagCoeff_to_symmetrised (n r s : ℕ) (f₀ fr fms : ℂ) (w : ℂˣ)
    (hw : (w : ℂ) ^ (r + s) = fr / fms) (hfms : fms ≠ 0) :
    let mu₀ : ℂ := fms * (w : ℂ) ^ s
    diagonal (fun i : Fin n ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ i.1) *
        Matrix.toeplitz n (twoOffDiagGeneralCoeff r s f₀ fr fms) *
        diagonal (fun i : Fin n ↦ (w : ℂ) ^ i.1) =
      f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s := by
  dsimp only
  have hconj := Matrix.conj_diagonal_pow_toeplitz n (w⁻¹) (twoOffDiagGeneralCoeff r s f₀ fr fms)
  rw [inv_inv] at hconj
  rw [hconj]
  ext i j
  rw [Matrix.toeplitz_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    toeplitzG_def, Matrix.toeplitz_apply, twoOffDiagGeneralCoeff_def, Matrix.twoOffDiagCoeff_def]
  simp only [smul_eq_mul]
  have hfr : fr = fms * (w : ℂ) ^ r * (w : ℂ) ^ s := by
    have hmul : fr = fms * (w : ℂ) ^ (r + s) := by rw [hw, mul_div_cancel₀ _ hfms]
    rw [hmul, pow_add]
    ring
  set k : ℤ := (i : ℤ) - j
  by_cases hk0 : k = 0
  · rw [hk0]
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [↓reduceIte, zpow_zero, Units.val_one, mul_one, Matrix.one_apply_eq]
    by_cases hr0 : (0 : ℤ) = (r : ℤ)
    · have hr : r = 0 := by omega
      subst hr
      by_cases hs0 : (0 : ℤ) = -(s : ℤ)
      · have hs : s = 0 := by omega
        subst hs
        simp [hfr]; ring
      · rw [hfr]
        simp [hs0]
    · by_cases hs0 : (0 : ℤ) = -(s : ℤ)
      · have hs : s = 0 := by omega
        subst hs
        simp [hr0]
      · simp [hr0, hs0]
  · have hij : i ≠ j := fun h ↦ hk0 (by dsimp only [k]; subst h; simp)
    simp only [Matrix.one_apply_ne hij, mul_zero, zero_add, hk0, ↓reduceIte]
    have h1 : (if k = (r : ℤ) then fr else 0) * (((w⁻¹) ^ k : ℂˣ) : ℂ) =
        fms * (w : ℂ) ^ s * (if k = (r : ℤ) then 1 else 0) := by
      split_ifs with hkr
      · rw [hkr]
        simp only [Units.val_inv_eq_inv_val, zpow_natCast, inv_pow, mul_one]
        have hwne : (w : ℂ) ^ r ≠ 0 := pow_ne_zero r (Units.ne_zero w)
        rw [hfr]
        calc fms * (w : ℂ) ^ r * (w : ℂ) ^ s * ((w : ℂ) ^ r)⁻¹
            = fms * (w : ℂ) ^ s * ((w : ℂ) ^ r * ((w : ℂ) ^ r)⁻¹) := by ring
          _ = fms * (w : ℂ) ^ s := by rw [mul_inv_cancel₀ hwne, mul_one]
      · simp
    have h2 : (if k = -(s : ℤ) then fms else 0) * (((w⁻¹) ^ k : ℂˣ) : ℂ) =
        fms * (w : ℂ) ^ s * (if k = -(s : ℤ) then 1 else 0) := by
      split_ifs with hks
      · rw [hks]
        simp only [_root_.zpow_neg, zpow_natCast, inv_pow, inv_inv, Units.val_pow_eq_pow_val,
          mul_one]
      · simp
    calc ((if k = (r : ℤ) then fr else 0) + (if k = -(s : ℤ) then fms else 0)) *
          (((w⁻¹) ^ k : ℂˣ) : ℂ)
        = (if k = (r : ℤ) then fr else 0) * (((w⁻¹) ^ k : ℂˣ) : ℂ) +
          (if k = -(s : ℤ) then fms else 0) * (((w⁻¹) ^ k : ℂˣ) : ℂ) := by ring
      _ = fms * (w : ℂ) ^ s * (if k = (r : ℤ) then 1 else 0) +
          fms * (w : ℂ) ^ s * (if k = -(s : ℤ) then 1 else 0) := by rw [h1, h2]
      _ = fms * (w : ℂ) ^ s *
            ((if k = (r : ℤ) then 1 else 0) + (if k = -(s : ℤ) then 1 else 0)) := by ring

/-- Diagonal similarity `\eqref{eq:symmetrised}`: conjugating `T_n(f)` by
`diagonal (fun i ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ i.1)` where `(w : ℂ)^{r + s} = f̂_r / f̂_{-s}` and
`μ₀ = f̂_{-s} w^s` (satisfying `μ₀^{r + s} = f̂_r^s f̂_{-s}^r`) transforms `T_n(f)` into
`T_n(f̄) = f̂₀ I_n + μ₀ T_n(g_{r,s})`. -/
theorem diagSimilarity_twoOffDiag_to_symmetrised (n r s : ℕ) (f₀ fr fms : ℂ) (w : ℂˣ)
    (hw : (w : ℂ) ^ (r + s) = fr / fms) (hfms : fms ≠ 0) :
    let mu₀ : ℂ := fms * (w : ℂ) ^ s
    diagonal (fun i : Fin n ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ i.1) *
        Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms) *
        diagonal (fun i : Fin n ↦ (w : ℂ) ^ i.1) =
      Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀) ∧
      Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀) =
        f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s ∧
      mu₀ ^ (r + s) = fr ^ s * fms ^ r := by
  dsimp only
  set mu₀ : ℂ := fms * (w : ℂ) ^ s
  have hsym := toeplitz1D_symmetrisedSymbol n r s f₀ mu₀
  have hsim := diagSimilarity_twoOffDiagCoeff_to_symmetrised n r s f₀ fr fms w hw hfms
  dsimp only at hsim
  rw [← toeplitz1D_twoOffDiagGeneralSymbol, ← hsym] at hsim
  refine ⟨hsim, hsym, ?_⟩
  calc (fms * (w : ℂ) ^ s) ^ (r + s)
      = fms ^ (r + s) * ((w : ℂ) ^ (r + s)) ^ s := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s (r + s)]
    _ = fms ^ r * fms ^ s * (fr / fms) ^ s := by rw [pow_add, hw]
    _ = fms ^ r * (fms ^ s * (fr ^ s / fms ^ s)) := by rw [div_pow]; ring
    _ = fr ^ s * fms ^ r := by rw [mul_div_cancel₀ _ (pow_ne_zero s hfms)]; ring

/-- Characteristic polynomial reduction `\eqref{intro:spectrum_reduced}`:
`charpoly(T_n(f)) = charpoly(T_n(f̄)) = μ₀^n · charpoly(T_n(g_{r,s}))((X - f̂₀) / μ₀)`. -/
theorem charpoly_twoOffDiagGeneral_eq_scaled (n r s : ℕ) (f₀ fr fms : ℂ) (w : ℂˣ)
    (hw : (w : ℂ) ^ (r + s) = fr / fms) (hfms : fms ≠ 0) :
    let mu₀ : ℂ := fms * (w : ℂ) ^ s
    (Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms)).charpoly =
        (Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀)).charpoly ∧
      (Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀)).charpoly =
        Polynomial.C (mu₀ ^ n) *
          ((toeplitzG n r s).charpoly.comp
            (Polynomial.C mu₀⁻¹ * (Polynomial.X - Polynomial.C f₀))) := by
  dsimp only
  set mu₀ : ℂ := fms * (w : ℂ) ^ s
  have hmu : mu₀ ≠ 0 := mul_ne_zero hfms (pow_ne_zero s (Units.ne_zero w))
  have hsim := diagSimilarity_twoOffDiagCoeff_to_symmetrised n r s f₀ fr fms w hw hfms
  dsimp only at hsim
  have hconj_eq :
      Matrix.toeplitz n
          (fun k ↦ twoOffDiagGeneralCoeff r s f₀ fr fms k * (((w⁻¹) ^ k : ℂˣ) : ℂ)) =
        f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s := by
    rw [← hsim]
    have hc := Matrix.conj_diagonal_pow_toeplitz n (w⁻¹) (twoOffDiagGeneralCoeff r s f₀ fr fms)
    rw [inv_inv] at hc
    exact hc.symm
  have hcp0 : (Matrix.toeplitz n (twoOffDiagGeneralCoeff r s f₀ fr fms)).charpoly =
      (f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s).charpoly := by
    have h0 := Matrix.charpoly_conj_diagonal_pow_toeplitz n (w⁻¹)
      (twoOffDiagGeneralCoeff r s f₀ fr fms)
    rw [← h0, hconj_eq]
  have hcp1 : (Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms)).charpoly =
      (Matrix.toeplitz1D n (symmetrisedSymbol r s f₀ mu₀)).charpoly := by
    rw [toeplitz1D_twoOffDiagGeneralSymbol, toeplitz1D_symmetrisedSymbol, hcp0]
  refine ⟨hcp1, ?_⟩
  rw [toeplitz1D_symmetrisedSymbol]
  dsimp only [Matrix.charpoly, Matrix.charmatrix]
  have hmat : Matrix.scalar (Fin n) Polynomial.X -
      Polynomial.C.mapMatrix (f₀ • (1 : Matrix (Fin n) (Fin n) ℂ) + mu₀ • toeplitzG n r s) =
      (Polynomial.C mu₀) •
        (Matrix.scalar (Fin n) (Polynomial.C mu₀⁻¹ * (Polynomial.X - Polynomial.C f₀)) -
          Polynomial.C.mapMatrix (toeplitzG n r s)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.scalar_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_add, map_mul, map_one]
      have hmul : Polynomial.C mu₀ * Polynomial.C mu₀⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hmu, map_one]
      calc Polynomial.X -
            (Polynomial.C f₀ * 1 + Polynomial.C mu₀ * Polynomial.C (toeplitzG n r s i i))
          = (Polynomial.C mu₀ * Polynomial.C mu₀⁻¹) * (Polynomial.X - Polynomial.C f₀) -
              Polynomial.C mu₀ * Polynomial.C (toeplitzG n r s i i) := by rw [hmul]; ring
        _ = Polynomial.C mu₀ *
              (Polynomial.C mu₀⁻¹ * (Polynomial.X - Polynomial.C f₀) -
                Polynomial.C (toeplitzG n r s i i)) := by ring
    · simp only [Matrix.diagonal, Matrix.of_apply, hij, ↓reduceIte, Matrix.one_apply_ne hij,
        mul_zero, map_mul, zero_add]
      ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, ← map_pow]
  congr 1
  set q := Polynomial.C mu₀⁻¹ * (Polynomial.X - Polynomial.C f₀)
  have hcomp_det :
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (toeplitzG n r s)).det.comp q =
      ((Polynomial.eval₂RingHom Polynomial.C q).mapMatrix
        (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (toeplitzG n r s))).det :=
    RingHom.map_det (Polynomial.eval₂RingHom Polynomial.C q) _
  change _ =
    ((Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (toeplitzG n r s)).det).comp q
  rw [hcomp_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_C]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Polynomial.eval₂_X]
  · simp only [Matrix.diagonal, Matrix.of_apply, hij, ↓reduceIte, Polynomial.eval₂_zero]

/-- Eigenvalue correspondence `\eqref{intro:spectrum_reduced}`: `λ` is an eigenvalue of `T_n(f)`
(equivalently of `T_n(f̄)`) iff `λ = f̂₀ + μ₀ ν` for an eigenvalue `ν` of `T_n(g_{r,s})`. -/
theorem isRoot_charpoly_twoOffDiagGeneral_iff (n r s : ℕ) (f₀ fr fms : ℂ) (w : ℂˣ)
    (hw : (w : ℂ) ^ (r + s) = fr / fms) (hfms : fms ≠ 0) (lam : ℂ) :
    let mu₀ : ℂ := fms * (w : ℂ) ^ s
    (Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms)).charpoly.IsRoot lam ↔
      ∃ nu : ℂ, (toeplitzG n r s).charpoly.IsRoot nu ∧ lam = f₀ + mu₀ * nu := by
  dsimp only
  set mu₀ : ℂ := fms * (w : ℂ) ^ s
  have hmu : mu₀ ≠ 0 := mul_ne_zero hfms (pow_ne_zero s (Units.ne_zero w))
  obtain ⟨hcp1, hcp2⟩ := charpoly_twoOffDiagGeneral_eq_scaled n r s f₀ fr fms w hw hfms
  rw [Polynomial.IsRoot, hcp1, hcp2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, or_iff_right (pow_ne_zero n hmu)]
  constructor
  · intro h
    refine ⟨mu₀⁻¹ * (lam - f₀), h, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hmu, one_mul, add_sub_cancel]
  · rintro ⟨nu, hnu, rfl⟩
    have harg : mu₀⁻¹ * (f₀ + mu₀ * nu - f₀) = nu := by
      rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hmu, one_mul]
    rw [harg]
    exact hnu

/-- Remark 1 (`main.tex:131-133`, lower triangular case): when both off-diagonals lie strictly
below the main diagonal (`c k = 0` for all `k < 0`), `T_n(c)` is lower triangular with constant
diagonal `c 0`, so `charpoly(T_n(c)) = (X - C (c 0))^n`. -/
theorem charpoly_toeplitz_lower_oneSided (n : ℕ) {R : Type*} [CommRing R] (c : ℤ → R)
    (hc : ∀ k : ℤ, k < 0 → c k = 0) :
    (Matrix.toeplitz n c).charpoly = (Polynomial.X - Polynomial.C (c 0)) ^ n := by
  have hbt : (Matrix.toeplitz n c).BlockTriangular (fun i : Fin n ↦ n - 1 - i.1) := by
    intro i j hij
    dsimp only at hij
    have hilt : (i.1 : ℤ) < (j.1 : ℤ) := Int.ofNat_lt.mpr (by omega)
    rw [Matrix.toeplitz_apply]
    exact hc ((i : ℤ) - j) (sub_lt_zero.mpr hilt)
  rw [hbt.charpoly]
  have himg : Finset.image (fun i : Fin n ↦ n - 1 - i.1) Finset.univ = Finset.range n := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ by omega, fun hx ↦ ⟨⟨n - 1 - x, by omega⟩, by dsimp only; omega⟩⟩
  rw [himg]
  have hterm : ∀ a ∈ Finset.range n,
      ((Matrix.toeplitz n c).toSquareBlock (fun i : Fin n ↦ n - 1 - i.1) a).charpoly =
        Polynomial.X - Polynomial.C (c 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    have h1 : (Matrix.toeplitz n c).toSquareBlock (fun i : Fin n ↦ n - 1 - i.1) a =
        Matrix.diagonal (fun _ : {i : Fin n // n - 1 - i.1 = a} ↦ c 0) := by
      refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [Matrix.toSquareBlock_def, Matrix.toeplitz_apply]
    have : Unique {i : Fin n // n - 1 - i.1 = a} :=
      ⟨⟨⟨n - 1 - a, by omega⟩, by dsimp only; omega⟩,
        fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by dsimp only; have := i.isLt; omega))⟩
    rw [h1, Matrix.charpoly_diagonal, Finset.univ_unique, Finset.prod_singleton]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- Remark 1 (`main.tex:131-133`, upper triangular case): when both off-diagonals lie strictly
above the main diagonal (`c k = 0` for all `0 < k`), `T_n(c)` is upper triangular with constant
diagonal `c 0`, so `charpoly(T_n(c)) = (X - C (c 0))^n`. -/
theorem charpoly_toeplitz_upper_oneSided (n : ℕ) {R : Type*} [CommRing R] (c : ℤ → R)
    (hc : ∀ k : ℤ, 0 < k → c k = 0) :
    (Matrix.toeplitz n c).charpoly = (Polynomial.X - Polynomial.C (c 0)) ^ n := by
  have htr : (Matrix.toeplitz n c)ᵀ = Matrix.toeplitz n (fun k ↦ c (-k)) := by
    ext i j
    simp [Matrix.toeplitz_apply]
  rw [← Matrix.charpoly_transpose, htr]
  have h0 : c (-0) = c 0 := by simp
  rw [← h0]
  exact charpoly_toeplitz_lower_oneSided n (fun k ↦ c (-k)) fun k hk ↦ hc (-k) (by omega)

/-- Sign-reversal of the general two-off-diagonal symbol (`main.tex:104`):
`f(-θ) = f̂₀ + f̂_{-s} e^{i s θ} + f̂_r e^{-i r θ}`. -/
theorem twoOffDiagGeneralSymbol_neg (r s : ℕ) (f₀ fr fms : ℂ) (θ : ℝ) :
    twoOffDiagGeneralSymbol r s f₀ fr fms (-θ) = twoOffDiagGeneralSymbol s r f₀ fms fr θ := by
  simp only [twoOffDiagGeneralSymbol_def, Complex.ofReal_neg]
  have h1 : Complex.I * (r : ℂ) * -(θ : ℂ) = -Complex.I * (r : ℂ) * (θ : ℂ) := by ring
  have h2 : -Complex.I * (s : ℂ) * -(θ : ℂ) = Complex.I * (s : ℂ) * (θ : ℂ) := by ring
  rw [h1, h2]
  ring

/-- General transpose reduction (`main.tex:104`): reversing `θ ↦ -θ` in the symbol
transposes the generated Toeplitz matrix, `T_n(f(-θ)) = T_n(f)^ᵀ`. -/
theorem toeplitz1D_twoOffDiagGeneralSymbol_neg (n r s : ℕ) (f₀ fr fms : ℂ) :
    Matrix.toeplitz1D n (fun θ ↦ twoOffDiagGeneralSymbol r s f₀ fr fms (-θ)) =
      (Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms))ᵀ := by
  have hfun : (fun θ ↦ twoOffDiagGeneralSymbol r s f₀ fr fms (-θ)) =
      twoOffDiagGeneralSymbol s r f₀ fms fr := by
    ext θ; exact twoOffDiagGeneralSymbol_neg r s f₀ fr fms θ
  rw [hfun, toeplitz1D_twoOffDiagGeneralSymbol, toeplitz1D_twoOffDiagGeneralSymbol]
  ext i j
  rw [Matrix.transpose_apply, Matrix.toeplitz_apply, Matrix.toeplitz_apply,
    twoOffDiagGeneralCoeff_def, twoOffDiagGeneralCoeff_def]
  have h0 : ((i : ℤ) - j = 0) ↔ ((j : ℤ) - i = 0) := by omega
  have hsr : ((i : ℤ) - j = (s : ℤ)) ↔ ((j : ℤ) - i = -(s : ℤ)) := by omega
  have hrs : ((i : ℤ) - j = -(r : ℤ)) ↔ ((j : ℤ) - i = (r : ℤ)) := by omega
  simp only [h0, hsr, hrs]
  ring

/-- Characteristic polynomial invariance under `θ ↦ -θ` for `T_n(f)` (`main.tex:104`). -/
theorem charpoly_toeplitz1D_twoOffDiagGeneralSymbol_neg (n r s : ℕ) (f₀ fr fms : ℂ) :
    (Matrix.toeplitz1D n (fun θ ↦ twoOffDiagGeneralSymbol r s f₀ fr fms (-θ))).charpoly =
      (Matrix.toeplitz1D n (twoOffDiagGeneralSymbol r s f₀ fr fms)).charpoly := by
  rw [toeplitz1D_twoOffDiagGeneralSymbol_neg, Matrix.charpoly_transpose]

/-- Transpose symmetry (`main.tex:104`): `T_n(g_{r,s})ᵀ = T_n(g_{s,r})`, hence
`charpoly(T_n(g_{s,r})) = charpoly(T_n(g_{r,s}))`. -/
theorem charpoly_toeplitzG_transpose (n r s : ℕ) :
    (toeplitzG n s r).charpoly = (toeplitzG n r s).charpoly := by
  have htr : (toeplitzG n r s)ᵀ = toeplitzG n s r := by
    ext i j
    rw [Matrix.transpose_apply, toeplitzG_def, toeplitzG_def, Matrix.toeplitz_apply,
      Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.twoOffDiagCoeff_def]
    split_ifs <;> simp only [add_zero, zero_add] <;> omega
  rw [← htr, Matrix.charpoly_transpose]

end DiagonalReduction

/-! ### 3. Star-Arm Rotational Symmetry and Zero-Eigenvalue Multiplicities -/

section StarArmsAndZeros

/-- Rotational symmetry of `g_{r,s}` (`sec:main:propfull`):
`g_{r,s}(θ + 2 π k / σ) = e^{2 π i k r / σ} g_{r,s}(θ)`. -/
theorem gSymbol_rotation {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (k : ℕ) (θ : ℝ) :
    gSymbol r s (θ + (k : ℝ) * (2 * Real.pi / (sigmaParam r s : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * r : ℕ) : ℂ) / (sigmaParam r s : ℂ)) *
        gSymbol r s θ := by
  have hσpos : 0 < sigmaParam r s := by rw [sigmaParam_def]; omega
  have hσ : (sigmaParam r s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσeq : (sigmaParam r s : ℂ) = (r : ℂ) + (s : ℂ) := by
    rw [sigmaParam_def]; push_cast; rfl
  simp only [gSymbol_def, Matrix.twoOffDiagSymbol_def]
  rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  · congr 1
    push_cast
    field_simp
    ring
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(k : ℤ), ?_⟩
    push_cast
    field_simp
    rw [hσeq]
    ring

/-- Periodicity of star arms modulo `ω = σ / γ`: `armSymbol r s (α + ω) θ = armSymbol r s α θ`. -/
theorem armSymbol_periodic_omega {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (alpha : ℕ) (θ : ℝ) :
    armSymbol r s (alpha + omegaParam r s) θ = armSymbol r s alpha θ := by
  have hγpos : 0 < gammaParam r s := Nat.gcd_pos_of_pos_left s (by omega)
  have hγdvd : gammaParam r s ∣ sigmaParam r s :=
    dvd_add (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_right r s)
  have hωγ : omegaParam r s * gammaParam r s = sigmaParam r s := Nat.div_mul_cancel hγdvd
  have hσpos : 0 < sigmaParam r s := by rw [sigmaParam_def]; omega
  have hσ : (sigmaParam r s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [armSymbol_def, gSymbol_def, Matrix.twoOffDiagSymbol_def]
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left r s
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right r s
  congr 1
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(a : ℤ), ?_⟩
    have hmul : (omegaParam r s : ℂ) * (r : ℂ) = (a : ℂ) * (sigmaParam r s : ℂ) := by
      have hnat : omegaParam r s * r = a * sigmaParam r s := by
        calc omegaParam r s * r = omegaParam r s * (gammaParam r s * a) := by
              conv_lhs => arg 2; rw [ha]
              rfl
          _ = (omegaParam r s * gammaParam r s) * a := by ring
          _ = sigmaParam r s * a := by rw [hωγ]
          _ = a * sigmaParam r s := by ring
      exact_mod_cast hnat
    push_cast
    have hσc : (sigmaParam r s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    calc (r : ℂ) * ((θ : ℂ) + ((alpha : ℂ) + (omegaParam r s : ℂ)) * 2 * (Real.pi : ℂ))
        = (r : ℂ) * ((θ : ℂ) + (alpha : ℂ) * 2 * (Real.pi : ℂ)) +
            2 * (Real.pi : ℂ) * ((omegaParam r s : ℂ) * (r : ℂ)) := by ring
      _ = (r : ℂ) * ((θ : ℂ) + (alpha : ℂ) * 2 * (Real.pi : ℂ)) +
            (sigmaParam r s : ℂ) * 2 * (Real.pi : ℂ) * (a : ℂ) := by rw [hmul]; ring
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(b : ℤ), ?_⟩
    have hmul : (omegaParam r s : ℂ) * (s : ℂ) = (b : ℂ) * (sigmaParam r s : ℂ) := by
      have hnat : omegaParam r s * s = b * sigmaParam r s := by
        calc omegaParam r s * s = omegaParam r s * (gammaParam r s * b) := by
              conv_lhs => arg 2; rw [hb]
              rfl
          _ = (omegaParam r s * gammaParam r s) * b := by ring
          _ = sigmaParam r s * b := by rw [hωγ]
          _ = b * sigmaParam r s := by ring
      exact_mod_cast hnat
    push_cast
    have hσc : (sigmaParam r s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    calc -((s : ℂ) * ((θ : ℂ) + ((alpha : ℂ) + (omegaParam r s : ℂ)) * 2 * (Real.pi : ℂ)))
        = -((s : ℂ) * ((θ : ℂ) + (alpha : ℂ) * 2 * (Real.pi : ℂ))) -
            2 * (Real.pi : ℂ) * ((omegaParam r s : ℂ) * (s : ℂ)) := by ring
      _ = -((s : ℂ) * ((θ : ℂ) + (alpha : ℂ) * 2 * (Real.pi : ℂ))) +
            -((sigmaParam r s : ℂ) * 2 * (Real.pi : ℂ) * (b : ℂ)) := by rw [hmul]; ring

/-- Zero-eigenvalue multiplicity bounds and divisibility (`\eqref{eq:n0}`, `main.tex:204-208`):
`n₀ ≤ n`, `ω ∣ (n - n₀)`, and
`(n - n₀) / ω = (γ - β_γ) ⌊n_γ / ω⌋ + β_γ ⌊(n_γ + 1) / ω⌋`. -/
theorem zeroEigCount_le_and_omega_dvd {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (n : ℕ) :
    zeroEigCount n r s ≤ n ∧
      omegaParam r s ∣ (n - zeroEigCount n r s) ∧
      (n - zeroEigCount n r s) / omegaParam r s =
        (gammaParam r s - betaGamma n r s) * (nGamma n r s / omegaParam r s) +
          betaGamma n r s * ((nGamma n r s + 1) / omegaParam r s) := by
  have hγpos : 0 < gammaParam r s := Nat.gcd_pos_of_pos_left s (by omega)
  have hγdvd : gammaParam r s ∣ sigmaParam r s :=
    dvd_add (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_right r s)
  have hσpos : 0 < sigmaParam r s := by rw [sigmaParam_def]; omega
  have hωpos : 0 < omegaParam r s := Nat.div_pos (Nat.le_of_dvd hσpos hγdvd) hγpos
  have hβγlt : betaGamma n r s < gammaParam r s := Nat.mod_lt n hγpos
  have hnγ : gammaParam r s * nGamma n r s + betaGamma n r s = n := by
    rw [nGamma_def, betaGamma_def]
    have hdivmod : gammaParam r s * (n / gammaParam r s) + n % gammaParam r s = n :=
      Nat.div_add_mod n (gammaParam r s)
    have hmodlt : n % gammaParam r s < gammaParam r s := Nat.mod_lt n hγpos
    have hsub : (n - n % gammaParam r s) / gammaParam r s = n / gammaParam r s := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    rw [hsub]
    exact hdivmod
  set q₁ := nGamma n r s / omegaParam r s
  set q₂ := (nGamma n r s + 1) / omegaParam r s
  have hdiv1 : omegaParam r s * q₁ + nGamma n r s % omegaParam r s = nGamma n r s :=
    Nat.div_add_mod _ _
  have hdiv2 : omegaParam r s * q₂ + (nGamma n r s + 1) % omegaParam r s = nGamma n r s + 1 :=
    Nat.div_add_mod _ _
  have hdecomp : n =
      omegaParam r s * ((gammaParam r s - betaGamma n r s) * q₁ + betaGamma n r s * q₂) +
        zeroEigCount n r s := by
    rw [zeroEigCount_def]
    have hsplit : (gammaParam r s - betaGamma n r s) * nGamma n r s +
        betaGamma n r s * (nGamma n r s + 1) = n := by
      zify [le_of_lt hβγlt] at hnγ ⊢
      linarith
    calc n = (gammaParam r s - betaGamma n r s) * (omegaParam r s * q₁ +
              nGamma n r s % omegaParam r s) +
            betaGamma n r s * (omegaParam r s * q₂ + (nGamma n r s + 1) % omegaParam r s) := by
          rw [hdiv1, hdiv2, hsplit]
      _ = omegaParam r s * ((gammaParam r s - betaGamma n r s) * q₁ + betaGamma n r s * q₂) +
            ((gammaParam r s - betaGamma n r s) * (nGamma n r s % omegaParam r s) +
              betaGamma n r s * ((nGamma n r s + 1) % omegaParam r s)) := by ring
  have hsub : n - zeroEigCount n r s =
      omegaParam r s * ((gammaParam r s - betaGamma n r s) * q₁ + betaGamma n r s * q₂) := by
    omega
  refine ⟨by omega, ⟨_, hsub⟩, ?_⟩
  rw [hsub, Nat.mul_div_cancel_left _ hωpos]

end StarArmsAndZeros

/-! ### 4. Symbol Factorizations and Shapiro–Böttcher Limit -/

section SymbolFactorizations

/-- Powered arm identity `\eqref{eq:b}` and `\eqref{eq:bcmc}`:
`a_{r,s}(θ)^σ = b_{r,s}(θ) = c(θ)^r c(-θ)^s`. -/
theorem posArmSymbol_pow_sigma_eq_bSymbol {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (θ : ℝ) :
    posArmSymbol r s θ ^ (r + s) = bSymbol r s θ := by
  have hσpos : 0 < sigmaParam r s := by rw [sigmaParam_def]; omega
  have hσc : (sigmaParam r s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hσeq : (sigmaParam r s : ℂ) = (r : ℂ) + (s : ℂ) := by
    rw [sigmaParam_def]; push_cast; rfl
  have hrs_ne : (r : ℂ) + (s : ℂ) ≠ 0 := by rw [← hσeq]; exact hσc
  simp only [posArmSymbol_def, armSymbol_def, gSymbol_def, Matrix.twoOffDiagSymbol_def, bSymbol_def,
    cUnitSymbol_def, Nat.cast_zero, zero_mul, add_zero]
  have hfactor : Complex.exp (Complex.I * (r : ℂ) * ((θ : ℂ) / (sigmaParam r s : ℂ))) +
      Complex.exp (-Complex.I * (s : ℂ) * ((θ : ℂ) / (sigmaParam r s : ℂ))) =
      Complex.exp (-Complex.I * (s : ℂ) * ((θ : ℂ) / (sigmaParam r s : ℂ))) *
        (1 + Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [add_comm (Complex.exp (Complex.I * (r : ℂ) * ((θ : ℂ) / (sigmaParam r s : ℂ))))]
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 2
    rw [hσeq]
    calc Complex.I * (r : ℂ) * ((θ : ℂ) / ((r : ℂ) + (s : ℂ)))
        = Complex.I * (θ : ℂ) * ((r : ℂ) / ((r : ℂ) + (s : ℂ))) := by ring
      _ = Complex.I * (θ : ℂ) * (1 - (s : ℂ) / ((r : ℂ) + (s : ℂ))) := by
          congr 1
          rw [one_sub_div hrs_ne]
          ring
      _ = -Complex.I * (s : ℂ) * ((θ : ℂ) / ((r : ℂ) + (s : ℂ))) + Complex.I * (θ : ℂ) := by ring
  have hfactor' : Complex.exp (Complex.I * (r : ℂ) * ↑(θ / (sigmaParam r s : ℝ))) +
      Complex.exp (-Complex.I * (s : ℂ) * ↑(θ / (sigmaParam r s : ℝ))) =
      Complex.exp (-Complex.I * (s : ℂ) * ↑(θ / (sigmaParam r s : ℝ))) *
        (1 + Complex.exp (Complex.I * (θ : ℂ))) := by
    push_cast
    exact hfactor
  rw [hfactor', mul_pow, ← Complex.exp_nat_mul]
  have hexp1 : ((r + s : ℕ) : ℂ) * (-Complex.I * (s : ℂ) * ↑(θ / (sigmaParam r s : ℝ))) =
      -Complex.I * (s : ℂ) * (θ : ℂ) := by
    rw [Nat.cast_add, ← hσeq]
    push_cast
    field_simp
  rw [hexp1, pow_add]
  have hexp2 : Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ)) =
      (Complex.exp (-Complex.I * (θ : ℂ))) ^ s := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hexp2]
  calc (Complex.exp (-Complex.I * (θ : ℂ))) ^ s *
        ((1 + Complex.exp (Complex.I * (θ : ℂ))) ^ r *
          (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ s)
      = (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ r *
          (Complex.exp (-Complex.I * (θ : ℂ)) * (1 + Complex.exp (Complex.I * (θ : ℂ)))) ^ s := by
          rw [mul_pow]; ring
    _ = (1 + Complex.exp (Complex.I * (θ : ℂ))) ^ r *
          (1 + Complex.exp (Complex.I * ↑(-θ))) ^ s := by
          congr 2
          have h1 : -Complex.I * (θ : ℂ) = Complex.I * ↑(-θ) := by push_cast; ring
          rw [mul_add, mul_one, ← Complex.exp_add,
            show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring,
            Complex.exp_zero, add_comm, h1]

/-- Transpose identity connecting `\eqref{eq:realEigMatCode}` and `\eqref{eq:realEigMat}`:
`T_m(e^{-i θ} c(θ)^k)ᵀ` has `(i, j)` entry `shiftBinomialCoeff k (j - i)`. -/
theorem toeplitz_shiftBinomialCoeff_transpose (m k : ℕ) {R : Type*} [Semiring R] :
    (Matrix.toeplitz m (Matrix.shiftBinomialCoeff k (R := R)))ᵀ =
      Matrix.toeplitz m (fun d ↦ Matrix.shiftBinomialCoeff k (R := R) (-d)) := by
  ext i j
  simp [Matrix.toeplitz_apply]

private lemma matrixM_entry_closed {r s : ℕ} (i : Fin (r + s)) (k : Fin r) :
    matrixM r s i k = 1 + (((i.1 + r - ((permOrder r s k).1 + 1)) / r : ℕ) : ℤ) := by
  rw [matrixM_def, permOrder_def]
  set j := Matrix.toeplitzTwoOffDiagPerm r s k
  suffices h : ∀ m : ℕ, (hm : m < r + s) →
      Matrix.toeplitzTwoOffDiagM r s ⟨m, hm⟩ k = 1 + (((m + r - (j.1 + 1)) / r : ℕ) : ℤ) from
    h i.1 i.isLt
  intro m hm
  induction m with
  | zero =>
    rw [Matrix.toeplitzTwoOffDiagM_zero]
    have hlt : r - (j.1 + 1) < r := by omega
    simp [Nat.div_eq_of_lt hlt]
  | succ m ih =>
    rw [Matrix.toeplitzTwoOffDiagM_succ, ih (by omega)]
    have hdivstep :
        (m + 1 + r - (j.1 + 1)) / r =
          (m + r - (j.1 + 1)) / r + (if (m + 1 + r - (j.1 + 1)) % r = 0 then 1 else 0) := by
      have hsucc : m + 1 + r - (j.1 + 1) = (m + r - (j.1 + 1)) + 1 := by omega
      rw [hsucc, Nat.succ_div]
      simp only [Nat.dvd_iff_mod_eq_zero]
    have hcond :
        (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) = (-1 : ℤ) % (r : ℤ)) ↔
          (m + 1 + r - (j.1 + 1)) % r = 0 := by
      have hjlt : j.1 < r := j.isLt
      have hle : j.1 + 1 ≤ m + 1 + r := by omega
      constructor
      · intro h
        have hdvd : (r : ℤ) ∣ (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) - (-1 : ℤ)) :=
          Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
        obtain ⟨c, hc⟩ := hdvd
        have hdvd2 : (r : ℤ) ∣ ((m + 1 + r - (j.1 + 1) : ℕ) : ℤ) := by
          refine ⟨1 - c, ?_⟩
          zify [hle]
          push_cast at hc ⊢
          ring_nf at hc ⊢
          linarith
        exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdvd2)
      · intro h
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨1 - (c : ℤ), ?_⟩)
        zify [hle] at hc
        push_cast at hc ⊢
        ring_nf at hc ⊢
        linarith
    by_cases hc : (m + 1 + r - (j.1 + 1)) % r = 0
    · have hite :
          (if (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) = (-1 : ℤ) % (r : ℤ)) then (1 : ℤ)
            else 0) = 1 := by
        split_ifs with hif
        · rfl
        · exact absurd (hcond.mpr hc) hif
      rw [hite, hdivstep]
      simp [hc]; ring
    · have hite :
          (if (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) = (-1 : ℤ) % (r : ℤ)) then (1 : ℤ)
            else 0) = 0 := by
        split_ifs with hif
        · exact absurd (hcond.mp hif) hc
        · rfl
      rw [hite, hdivstep]
      simp [hc]

private lemma matrixP_entry_closed {r s : ℕ} (hr : 1 ≤ r) (i : Fin (r + s)) (k : Fin r) :
    matrixP r s i k = (((s + (permOrder r s k).1 + r - i.1) / r : ℕ) : ℤ) - 1 := by
  rw [matrixP_def, permOrder_def]
  set j := Matrix.toeplitzTwoOffDiagPerm r s k
  suffices h : ∀ m : ℕ, (hm : m < r + s) →
      Matrix.toeplitzTwoOffDiagP r s ⟨m, hm⟩ k = (((s + j.1 + r - m) / r : ℕ) : ℤ) - 1 from
    h i.1 i.isLt
  intro m hm
  have hrpos : 0 < r := by omega
  induction m with
  | zero =>
    rw [Matrix.toeplitzTwoOffDiagP_zero]
    dsimp only
    have hτlt : s % r < r := Nat.mod_lt s hrpos
    have hdivmod : r * (s / r) + s % r = s := Nat.div_add_mod s r
    have hsubdiv : (s - s % r) / r = s / r := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    rw [hsubdiv]
    split_ifs with hjle
    · have hdiv : (s + j.1 + r - 0) / r = s / r + 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
        · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [hdiv]; push_cast; ring
    · have hdiv : (s + j.1 + r - 0) / r = s / r + 2 := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.mul_comm]; omega
        · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [hdiv]; push_cast; ring
  | succ m ih =>
    rw [Matrix.toeplitzTwoOffDiagP_succ, ih (by omega)]
    have hdivstep :
        (s + j.1 + r - m) / r =
          (s + j.1 + r - (m + 1)) / r + (if (s + j.1 + r - m) % r = 0 then 1 else 0) := by
      have hsucc : s + j.1 + r - m = (s + j.1 + r - (m + 1)) + 1 := by omega
      rw [hsucc, Nat.succ_div]
      simp only [Nat.dvd_iff_mod_eq_zero]
    have hcond :
        (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) =
          ((r : ℤ) - ((s % r : ℕ) : ℤ) - 1) % (r : ℤ)) ↔
          (s + j.1 + r - m) % r = 0 := by
      have hq : (r : ℤ) * ((s / r : ℕ) : ℤ) + ((s % r : ℕ) : ℤ) = (s : ℤ) := by
        exact_mod_cast Nat.div_add_mod s r
      push_cast at hq
      have hle : m ≤ s + j.1 + r := by omega
      constructor
      · intro h
        have hdvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
        obtain ⟨c, hc⟩ := hdvd
        have hdvd2 : (r : ℤ) ∣ ((s + j.1 + r - m : ℕ) : ℤ) := by
          refine ⟨c + 2 + ((s / r : ℕ) : ℤ), ?_⟩
          zify [hle]
          push_cast at hc ⊢
          ring_nf at hc ⊢
          linarith
        exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdvd2)
      · intro h
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd ⟨(c : ℤ) - 2 - ((s / r : ℕ) : ℤ), ?_⟩)
        zify [hle] at hc
        push_cast at hc ⊢
        ring_nf at hc ⊢
        linarith
    by_cases hc : (s + j.1 + r - m) % r = 0
    · have hite :
          (if (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) =
            ((r : ℤ) - ((s % r : ℕ) : ℤ) - 1) % (r : ℤ)) then (1 : ℤ) else 0) = 1 := by
        split_ifs with hif
        · rfl
        · exact absurd (hcond.mpr hc) hif
      rw [hite, hdivstep]
      simp [hc]
    · have hite :
          (if (((j.1 : ℤ) - ((m + 1 : ℕ) : ℤ)) % (r : ℤ) =
            ((r : ℤ) - ((s % r : ℕ) : ℤ) - 1) % (r : ℤ)) then (1 : ℤ) else 0) = 0 := by
        split_ifs with hif
        · exact absurd (hcond.mp hif) hc
        · rfl
      rw [hite, hdivstep]
      simp [hc]

/-- Symbol product identity (`main.tex:306-310`) for every row `i` (i.e. both `β_σ ≤ s` and
`β_σ > s`) using integer powers when `c(-θ) ≠ 0`. -/
theorem bSymbol_eq_prod_factors_zpow {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hcop : Nat.Coprime r s) (i : Fin (r + s)) {θ : ℝ} (hc : cUnitSymbol (-θ) ≠ 0) :
    (∏ k : Fin r,
      cUnitSymbol θ * cUnitSymbol (-θ) ^ (matrixM r s i k - 1) *
        cUnitSymbol (-θ) ^ (matrixP r s i k)) = bSymbol r s θ := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hprodM :
      (∏ k : Fin r, cUnitSymbol (-θ) ^ (matrixM r s i k - 1)) =
        cUnitSymbol (-θ) ^ (∑ k : Fin r, (matrixM r s i k - 1)) := by
    induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc]
  have hprodP :
      (∏ k : Fin r, cUnitSymbol (-θ) ^ (matrixP r s i k)) =
        cUnitSymbol (-θ) ^ (∑ k : Fin r, matrixP r s i k) := by
    induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hc]
  rw [hprodM, hprodP, mul_assoc, ← zpow_add₀ hc, ← Finset.sum_add_distrib, bSymbol_def]
  congr 1
  have hsum := Matrix.sum_toeplitzTwoOffDiagM_add_P hr hrs hcop i
  have hexp : ∑ k : Fin r, (matrixM r s i k - 1 + matrixP r s i k) = (s : ℤ) := by
    have hrew : ∀ k : Fin r, matrixM r s i k - 1 + matrixP r s i k =
        (matrixM r s i k + matrixP r s i k) - 1 := fun _ ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      matrixM_def, matrixP_def, nsmul_eq_mul, mul_one]
    omega
  rw [hexp, zpow_natCast]

/-- Symbol product identity (`main.tex:306-310`) for every row `i` with `i.1 ≤ s` (`β_σ ≤ s`),
where `1 ≤ ℳ_{i,k}` and `0 ≤ 𝒫_{i,k}` hold unconditionally: the product of factor symbols equals
`b_{r,s}(θ) = c(θ)^r c(-θ)^s`. -/
theorem bSymbol_eq_prod_factors {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hcop : Nat.Coprime r s)
    (i : Fin (r + s)) (hi : i.1 ≤ s) (θ : ℝ) :
    (∏ k : Fin r,
      cUnitSymbol θ * cUnitSymbol (-θ) ^ (matrixM r s i k - 1).toNat *
        cUnitSymbol (-θ) ^ (matrixP r s i k).toNat) = bSymbol r s θ := by
  have hM : ∀ k : Fin r, 1 ≤ matrixM r s i k := fun k ↦ by
    rw [matrixM_entry_closed]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hP : ∀ k : Fin r, 0 ≤ matrixP r s i k := fun k ↦ by
    rw [matrixP_entry_closed hr]
    have hle : r ≤ s + (permOrder r s k).1 + r - i.1 := by omega
    have hdiv : 0 < (s + (permOrder r s k).1 + r - i.1) / r := Nat.div_pos hle hr
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← pow_add, ← Finset.sum_add_distrib, bSymbol_def]
  congr 1
  have hsum := Matrix.sum_toeplitzTwoOffDiagM_add_P hr hrs hcop i
  have hnat : ∑ k : Fin r, ((matrixM r s i k - 1).toNat + (matrixP r s i k).toNat) = s := by
    have hcast :
        (((∑ k : Fin r, ((matrixM r s i k - 1).toNat + (matrixP r s i k).toNat)) : ℕ) : ℤ) =
        (s : ℤ) := by
      push_cast
      have hterm : ∀ k : Fin r,
          (((matrixM r s i k - 1).toNat : ℤ) + ((matrixP r s i k).toNat : ℤ)) =
            (matrixM r s i k + matrixP r s i k) - 1 := by
        intro k
        have hm1 : 0 ≤ matrixM r s i k - 1 := by have := hM k; omega
        have hp0 : 0 ≤ matrixP r s i k := hP k
        rw [Int.toNat_of_nonneg hm1, Int.toNat_of_nonneg hp0]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        matrixM_def, matrixP_def, nsmul_eq_mul, mul_one]
      omega
    exact Nat.cast_injective hcast
  rw [hnat]

end SymbolFactorizations

/-! ### 5. Corner Perturbations, `constructMP` Equivalence, and Conjecture 1 -/

section AlgorithmAndConjecture

/-- Corner perturbation decomposition (`main.tex:337`) for odd `n_σ`:
`B_raw(n, r, s) = B_{n_σ}^{n,r,s} + R_{n_σ}^{n,r,s}`. -/
theorem rawBMatrix_eq_reduced_add_corner_of_odd (n r s : ℕ) (hodd : nSigma n r s % 2 = 1) :
    rawBMatrix n r s = reducedBMatrix n r s + cornerPerturbationR n r s := by
  have hodd' : (n - n % (r + s)) / (r + s) % 2 = 1 := hodd
  ext i j
  rw [Matrix.add_apply, rawBMatrix_def, reducedBMatrix_def, cornerPerturbationR_def,
    Matrix.toeplitzTwoOffDiagReducedMatrix_def]
  simp only [hodd', ↓reduceIte]
  by_cases h1 : s < n % (r + s) ∧ 0 < r + s
  · rw [dite_eq_iff.mpr (Or.inl ⟨h1, rfl⟩), dite_eq_iff.mpr (Or.inl ⟨h1, rfl⟩)]
    simp only [Matrix.of_apply]
    set mSize := (n - n % (r + s)) / (r + s)
    set nMin := min (r - 1) mSize
    set nLarge := (r + s) ^ 3 + n % (r + s)
    set mLarge := (nLarge - nLarge % (r + s)) / (r + s)
    set P : Prop := i.1 < nMin ∧ mSize - nMin ≤ j.1
    set Q : Prop :=
      i.1 < mLarge ∧ j.1 - (mSize - nMin) + (mLarge - nMin) < mLarge
    change Matrix.toeplitzTwoOffDiagRawBlock n r s i j =
      (if hP : P then
        if hQ : Q then
          Matrix.toeplitzTwoOffDiagRawBlock n r s i j +
            -1 * |Matrix.toeplitzTwoOffDiagRawBlock nLarge r s ⟨i.1, hQ.1⟩
              ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hQ.2⟩|
        else Matrix.toeplitzTwoOffDiagRawBlock n r s i j
      else Matrix.toeplitzTwoOffDiagRawBlock n r s i j) +
      if hP : P then
        if hQ : Q then
          |Matrix.toeplitzTwoOffDiagRawBlock nLarge r s ⟨i.1, hQ.1⟩
            ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hQ.2⟩|
        else 0
      else 0
    split_ifs <;> ring
  · rw [dite_eq_iff.mpr (Or.inr ⟨h1, rfl⟩), dite_eq_iff.mpr (Or.inr ⟨h1, rfl⟩)]
    simp

/-- Corner perturbation decomposition (`main.tex:337`) for even `n_σ`:
`B_raw(n, r, s) = B_{n_σ}^{n,r,s} - R_{n_σ}^{n,r,s}`. -/
theorem rawBMatrix_eq_reduced_sub_corner_of_even (n r s : ℕ) (heven : nSigma n r s % 2 = 0) :
    rawBMatrix n r s = reducedBMatrix n r s - cornerPerturbationR n r s := by
  have hnotodd : ¬((n - n % (r + s)) / (r + s) % 2 = 1) := by
    rw [nSigma_def, betaSigma_def, sigmaParam_def] at heven
    omega
  ext i j
  rw [Matrix.sub_apply, rawBMatrix_def, reducedBMatrix_def, cornerPerturbationR_def,
    Matrix.toeplitzTwoOffDiagReducedMatrix_def]
  simp only [hnotodd, ↓reduceIte]
  by_cases h1 : s < n % (r + s) ∧ 0 < r + s
  · rw [dite_eq_iff.mpr (Or.inl ⟨h1, rfl⟩), dite_eq_iff.mpr (Or.inl ⟨h1, rfl⟩)]
    simp only [Matrix.of_apply]
    set mSize := (n - n % (r + s)) / (r + s)
    set nMin := min (r - 1) mSize
    set nLarge := (r + s) ^ 3 + n % (r + s)
    set mLarge := (nLarge - nLarge % (r + s)) / (r + s)
    set P : Prop := i.1 < nMin ∧ mSize - nMin ≤ j.1
    set Q : Prop :=
      i.1 < mLarge ∧ j.1 - (mSize - nMin) + (mLarge - nMin) < mLarge
    change Matrix.toeplitzTwoOffDiagRawBlock n r s i j =
      (if hP : P then
        if hQ : Q then
          Matrix.toeplitzTwoOffDiagRawBlock n r s i j +
            1 * |Matrix.toeplitzTwoOffDiagRawBlock nLarge r s ⟨i.1, hQ.1⟩
              ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hQ.2⟩|
        else Matrix.toeplitzTwoOffDiagRawBlock n r s i j
      else Matrix.toeplitzTwoOffDiagRawBlock n r s i j) -
      if hP : P then
        if hQ : Q then
          |Matrix.toeplitzTwoOffDiagRawBlock nLarge r s ⟨i.1, hQ.1⟩
            ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hQ.2⟩|
        else 0
      else 0
    split_ifs <;> ring
  · rw [dite_eq_iff.mpr (Or.inr ⟨h1, rfl⟩), dite_eq_iff.mpr (Or.inr ⟨h1, rfl⟩)]
    simp

private lemma getElem?_flatMap_replicate_range (K r : ℕ) (f : ℕ → ℤ) (idx : ℕ)
    (hidx : idx < K * r) :
    ((List.range K).flatMap fun x ↦ List.replicate r (f x))[idx]? = some (f (idx / r)) := by
  induction K generalizing idx with
  | zero => simp at hidx
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range K).flatMap fun x ↦ List.replicate r (f x)).length = K * r := by
      simp [List.length_flatMap]
    by_cases hlt : idx < K * r
    · rw [List.getElem?_append_left (by omega)]
      exact ih idx hlt
    · rw [List.getElem?_append_right (by omega), hlen]
      have hkr : (K + 1) * r = K * r + r := by ring
      have hsub : idx - K * r < r := by omega
      simp only [List.getElem?_replicate, hsub, ↓reduceIte]
      congr 1
      have hdiv : idx / r = K := by
        have h1 : K * r ≤ idx := by omega
        have h2 : idx < (K + 1) * r := by linarith
        exact Nat.div_eq_of_lt_le h1 h2
      rw [hdiv]

private lemma getElem?_flatMap_replicate_range_int (K r : ℕ) (idx : ℕ) (hidx : idx < K * r) :
    (((List.range K).map fun x : ℕ ↦ (x : ℤ)).flatMap fun x : ℤ ↦
      List.replicate r (x - 1))[idx]? = some (((idx / r : ℕ) : ℤ) - 1) := by
  have hmap :
      (((List.range K).map fun x : ℕ ↦ (x : ℤ)).flatMap fun x : ℤ ↦
        List.replicate r (x - 1)) =
      (List.range K).flatMap fun x : ℕ ↦ List.replicate r ((x : ℤ) - 1) := by
    rw [List.flatMap_map]
  rw [hmap]
  exact getElem?_flatMap_replicate_range K r (fun x : ℕ ↦ (x : ℤ) - 1) idx hidx

/-- Equivalence of Appendix A.3 (`construct_M_P`) with `matrixM` and `matrixP`
(`\eqref{results:Mmatrix}`, `\eqref{results:Pmatrix}`) for all `1 ≤ r ≤ s`. -/
theorem appendixConstructMP_eq {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    appendixConstructMP r s = (matrixM r s, matrixP r s) := by
  have hrpos : 0 < r := by omega
  have hmul_rs : 2 * (r + s) ≤ (r + s) * r ∨ r = 1 := by
    by_cases hr1 : r = 1
    · exact Or.inr hr1
    · left
      calc 2 * (r + s) = (r + s) * 2 := by ring
        _ ≤ (r + s) * r := Nat.mul_le_mul_left (r + s) (by omega)
  have hmul_s2 : 3 * (s + 2) ≤ (s + 2) * r ∨ r = 1 ∨ r = 2 := by
    by_cases hr1 : r = 1
    · exact Or.inr (Or.inl hr1)
    · by_cases hr2 : r = 2
      · exact Or.inr (Or.inr hr2)
      · left
        calc 3 * (s + 2) = (s + 2) * 3 := by ring
          _ ≤ (s + 2) * r := Nat.mul_le_mul_left (s + 2) (by omega)
  have hbind :
      (do let a ← List.range (s + 2); pure (a : ℤ)) =
        List.map (fun a : ℕ ↦ (a : ℤ)) (List.range (s + 2)) := by
    induction (List.range (s + 2)) with
    | nil => rfl
    | cons a l ih =>
      simp only [List.pure_def, List.bind_eq_flatMap, List.flatMap_cons, List.cons_append,
        List.nil_append, List.map_cons, List.cons.injEq, true_and] at ih ⊢
      exact ih
  refine Prod.ext ?_ ?_
  · ext i k
    rw [appendixConstructMP_def]
    dsimp only [Matrix.of_apply]
    rw [matrixM_entry_closed, appendixRectToeplitz_apply]
    set j := permOrder r s k
    by_cases hji : j.1 ≤ i.1
    · simp only [hji, ↓reduceIte]
      have hidx : (r - 1) + (i.1 - j.1) < (r + s) * r := by
        have hi := i.isLt; have hj := j.isLt
        rcases hmul_rs with h2 | rfl <;> omega
      have hget := getElem?_flatMap_replicate_range (r + s) r (fun x ↦ ((x + 1 : ℕ) : ℤ))
        ((r - 1) + (i.1 - j.1)) hidx
      have hdlt : i.1 - j.1 < r + s := by omega
      have hlen_m :
          (((List.range (r + s)).flatMap fun x ↦ List.replicate r ((x + 1 : ℕ) : ℤ)).drop
            (r - 1)).length ≥ r + s := by
        rw [List.length_drop, List.length_flatMap]
        simp only [Nat.cast_add, Nat.cast_one, List.length_replicate, List.map_const',
          List.length_range, List.sum_replicate, smul_eq_mul, ge_iff_le]
        rcases hmul_rs with h2 | rfl <;> omega
      simp only [List.getElem?_take, List.getElem?_drop, hdlt, ↓reduceIte, hget, Option.getD_some]
      have heq : (r - 1 + (i.1 - j.1)) / r + 1 = 1 + (i.1 + r - (j.1 + 1)) / r := by
        rw [Nat.add_comm _ 1]
        congr 2
        omega
      zify
      exact_mod_cast heq
    · simp only [hji, ↓reduceIte]
      have hdlt : j.1 - i.1 < r := by have := j.isLt; omega
      simp only [List.getElem?_replicate, hdlt, ↓reduceIte, Option.getD_some]
      have hdiv0 : (i.1 + r - (j.1 + 1)) / r = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0]; simp
  · ext i k
    rw [appendixConstructMP_def]
    dsimp only [Matrix.of_apply]
    rw [matrixP_entry_closed hr, appendixRectToeplitz_apply, hbind]
    set j := permOrder r s k
    by_cases hji : j.1 ≤ i.1
    · simp only [hji, ↓reduceIte]
      have hdlt : i.1 - j.1 < r + s := by omega
      have hlen :
          (((List.map (fun a : ℕ ↦ (a : ℤ)) (List.range (s + 2))).flatMap
              (fun x ↦ List.replicate r (x - 1))).drop 1 |>.take (r + s)).length = r + s := by
        rw [List.length_take, List.length_drop, List.length_flatMap]
        simp only [List.length_replicate, List.map_map, Function.comp_def, List.map_const',
          List.length_range, List.sum_replicate, smul_eq_mul, inf_eq_left]
        rcases hmul_s2 with h3 | rfl | rfl <;> omega
      rw [List.getElem?_reverse (by omega), hlen]
      have hidx : 1 + (r + s - 1 - (i.1 - j.1)) < (s + 2) * r := by
        have hi := i.isLt
        rcases hmul_s2 with h3 | rfl | rfl <;> omega
      have hget := getElem?_flatMap_replicate_range_int (s + 2) r
        (1 + (r + s - 1 - (i.1 - j.1))) hidx
      have hsublt : r + s - 1 - (i.1 - j.1) < r + s := by omega
      simp only [List.getElem?_take, List.getElem?_drop, hsublt, ↓reduceIte, hget, Option.getD_some]
      have heq : (1 + (r + s - 1 - (i.1 - j.1))) / r = (s + j.1 + r - i.1) / r := by
        congr 1; omega
      simp [heq]
    · simp only [hji, ↓reduceIte]
      have hdlt : j.1 - i.1 < r := by have := j.isLt; omega
      have hidx : (r + s) + (j.1 - i.1) < (s + 2) * r := by
        have hj := j.isLt; have hi := i.isLt
        rcases hmul_s2 with h3 | rfl | rfl <;> omega
      have hget := getElem?_flatMap_replicate_range_int (s + 2) r
        ((r + s) + (j.1 - i.1)) hidx
      simp only [List.getElem?_take, List.getElem?_drop, hdlt, ↓reduceIte, hget, Option.getD_some]
      have heq : (r + s + (j.1 - i.1)) / r = (s + j.1 + r - i.1) / r := by
        congr 1; omega
      simp [heq]

/-- Conditional correctness of Appendix A (`\ref{sec:appendix}`): assuming Conjecture 1
(`Matrix.EkstromMeadonTwoOffDiagonalConjecture`), for all `1 ≤ n`, `1 ≤ r ≤ s` with
`(r_γ - 1) ω < n_γ`, the characteristic polynomial of `T_n(g_{r,s})` coincides with
`appendixCharacteristicPoly n r s`. -/
theorem appendixCharacteristicPoly_eq_toeplitzG_of_conjecture
    (hconj : Matrix.EkstromMeadonTwoOffDiagonalConjecture) {n r s : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hbound : (rGamma r s - 1) * omegaParam r s < nGamma n r s) :
    (toeplitzG n r s).charpoly = appendixCharacteristicPoly n r s := by
  rw [Matrix.ekstromMeadonTwoOffDiagonalConjecture_def] at hconj
  obtain ⟨_, _, hcp⟩ := hconj n r s hn hr hrs hbound
  simp only [toeplitzG_def, appendixCharacteristicPoly_def, appendixConstructB_def, ↓reduceIte,
    reducedBMatrix_def, gammaParam_def, sigmaParam_def, omegaParam_def, betaGamma_def, nGamma_def,
    rGamma_def, sGamma_def, zeroEigCount_def]
  exact hcp

end AlgorithmAndConjecture

end Papers.arxiv_2305_15107
