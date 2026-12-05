module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v1), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Radius and Power Norm Bounds for the 2×2 Companion Matrix

Exact spectral radius formula, monotonicity, real-eigenvalue linear upper bounds, Frobenius vs
Euclidean operator norm comparison, and power norm bounds for the `2 × 2` Heavy Ball companion
matrix `heavyBallCompanion η β lam`.

## Main declarations

- `Papers.arxiv_2312_14567.momentumDiscriminant` (`_def`, `_eq_mul`, `_nonneg_iff`,
  `_nonneg_iff_of_le_one`): discriminant `(1 + β - η * lam) ^ 2 - 4 * β`.
- `Papers.arxiv_2312_14567.momentumSpectralRadius` (`_def`, `_nonneg`,
  `isGreatest_norm_spectrum_momentumMatrix`, `_eq_real`, `_eq_complex`, `_le_of_mul_le`,
  `_antitone`, `sqrt_le_momentumSpectralRadius`, `_le_one`, `_lt_one`, `_le_one_sub`,
  `_le_one_sub_quarter`): exact spectral radius and parameter bounds.
- `Papers.arxiv_2312_14567.frobenius_norm_fin2_sq`, `l2_opNorm_le_frobenius_fin2`,
  `abs_toEuclideanLin_zero_le_l2_opNorm`: `Matrix.Norms.Frobenius` vs `Matrix.Norms.L2Operator`
  bounds on `2 × 2` real matrices.
- `Papers.arxiv_2312_14567.momentumSeq`, `momentumMatrix_pow_succ_entries`: two-step scalar
  recurrence parametrizing powers of `heavyBallCompanion η β lam`.
- `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_le_linear`,
  `frobenius_norm_momentumMatrix_pow_le_inv_sqrt`, `frobenius_norm_momentumMatrix_pow_le_min`,
  `frobenius_norm_heavyBallCompanion_pow_le_min`: Frobenius norm bounds on
  `(heavyBallCompanion η β lam) ^ k`.

## Source correspondence

Anchored to `new_proof.tex`:
- `\label{lem:1}` / `\eqref{eq:lem_1}` (`new_proof.tex` lines 71–299):
  `frobenius_norm_momentumMatrix_pow_le_linear`,
  `frobenius_norm_momentumMatrix_pow_le_inv_sqrt`,
  `frobenius_norm_momentumMatrix_pow_le_min`.
- `\label{lem:rho_monotonic}` (`new_proof.tex` lines 444–502):
  `momentumDiscriminant`, `momentumSpectralRadius`, `isGreatest_norm_spectrum_momentumMatrix`,
  `momentumSpectralRadius_eq_real`, `momentumSpectralRadius_eq_complex`,
  `momentumSpectralRadius_antitone`.
- `\label{lem:rho_eta_beta}` / `\eqref{eq:lem_rho_eta_beta}` (`new_proof.tex` lines 504–543):
  `momentumSpectralRadius_le_one_sub`, `momentumSpectralRadius_le_one_sub_quarter`.

## Formalization Notes

Boundary-hypothesis clarifications logged in `README.md#formalization-notes`:
- Lemma 6 (`lem:1`, `new_proof.tex:71–77`): omits `β ≤ 1`, `0 ≤ η * lam ≤ 1`, and `Δ ≠ 0`
  in the `8 / √|Δ|` branch; see `lem1_fails_without_beta_le_one`,
  `lem1_fails_without_eta_lam_le_one`, `lem1_fails_without_eta_lam_nonneg`.
- Lemma 9 (`lem:rho_monotonic`, `new_proof.tex:444–502`): writes `Δ > 0` for `Δ ≥ 0`, omits `|·|`
  on `1 + β - η * lam`, and omits `0 ≤ β` for monotonicity; see
  `lem_rho_monotonic_eq_real_at_zero_disc`, `lem_rho_monotonic_formula_fails_without_abs`,
  `lem_rho_monotonic_antitone_fails_without_beta_nonneg`.
- Lemma 10 (`lem:rho_eta_beta`, `new_proof.tex:504–516`): omits `0 ≤ β < 1` and
  `0 ≤ η * lam ≤ 1 + β`; see `lem_rho_eta_beta_fails_without_beta_lt_one`,
  `lem_rho_eta_beta_fails_without_eta_lam_nonneg`,
  `lem_rho_eta_beta_fails_without_eta_lam_le_one_add_beta`.
-/

public section

namespace Papers.arxiv_2312_14567

open Optimization
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Discriminant and Exact Spectral Radius -/

/-- Discriminant `(1 + β - η * lam) ^ 2 - 4 * β` of the characteristic polynomial
`z ^ 2 - (1 + β - η * lam) * z + β` of `heavyBallCompanion η β lam`. -/
def momentumDiscriminant (η β lam : ℝ) : ℝ :=
  (1 + β - η * lam) ^ 2 - 4 * β

/-- Definitional unfolding of `momentumDiscriminant`. -/
theorem momentumDiscriminant_def (η β lam : ℝ) :
    momentumDiscriminant η β lam = (1 + β - η * lam) ^ 2 - 4 * β := by rfl

/-- Factorization of `momentumDiscriminant η β lam` into
`((1 - √β) ^ 2 - η * lam) * ((1 + √β) ^ 2 - η * lam)` for `0 ≤ β`. -/
theorem momentumDiscriminant_eq_mul {η β lam : ℝ} (hβ : 0 ≤ β) :
    momentumDiscriminant η β lam =
      ((1 - Real.sqrt β) ^ 2 - η * lam) * ((1 + Real.sqrt β) ^ 2 - η * lam) := by
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ
  rw [momentumDiscriminant_def]
  calc (1 + β - η * lam) ^ 2 - 4 * β
      = (1 + Real.sqrt β ^ 2 - η * lam) ^ 2 - 4 * Real.sqrt β ^ 2 := by rw [hsq]
    _ = ((1 - Real.sqrt β) ^ 2 - η * lam) * ((1 + Real.sqrt β) ^ 2 - η * lam) := by ring

/-- For `0 ≤ β` and `η * lam ≤ 1 + β`, `0 ≤ momentumDiscriminant η β lam` if and only if
`η * lam ≤ (1 - √β) ^ 2`. -/
theorem momentumDiscriminant_nonneg_iff {η β lam : ℝ} (hβ : 0 ≤ β) (hηlam : η * lam ≤ 1 + β) :
    0 ≤ momentumDiscriminant η β lam ↔ η * lam ≤ (1 - Real.sqrt β) ^ 2 := by
  rw [momentumDiscriminant_eq_mul hβ]
  have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ
  have hpos_factor : 0 ≤ (1 + Real.sqrt β) ^ 2 - η * lam := by nlinarith
  refine ⟨fun hmul ↦ ?_, fun hle ↦ mul_nonneg (sub_nonneg.mpr hle) hpos_factor⟩
  rcases eq_or_lt_of_le hpos_factor with heq | hgt
  · have hs0 : Real.sqrt β = 0 := by nlinarith
    have h1 : (1 - Real.sqrt β) ^ 2 = (1 + Real.sqrt β) ^ 2 := by rw [hs0]; ring
    linarith
  · linarith [nonneg_of_mul_nonneg_left hmul hgt]

/-- For `0 ≤ β` and `η * lam ≤ 1`, `0 ≤ momentumDiscriminant η β lam` if and only if
`η * lam ≤ (1 - √β) ^ 2`. -/
theorem momentumDiscriminant_nonneg_iff_of_le_one {η β lam : ℝ} (hβ : 0 ≤ β)
    (hηlam : η * lam ≤ 1) :
    0 ≤ momentumDiscriminant η β lam ↔ η * lam ≤ (1 - Real.sqrt β) ^ 2 :=
  momentumDiscriminant_nonneg_iff hβ (by linarith)

/-- Spectral radius of `heavyBallCompanion η β lam`:
`(|1 + β - η * lam| + √((1 + β - η * lam)^2 - 4 * β)) / 2` when the discriminant is nonnegative,
and `√β` when the discriminant is negative. -/
noncomputable def momentumSpectralRadius (η β lam : ℝ) : ℝ :=
  if 0 ≤ momentumDiscriminant η β lam then
    (|1 + β - η * lam| + Real.sqrt (momentumDiscriminant η β lam)) / 2
  else
    Real.sqrt β

/-- Definitional unfolding of `momentumSpectralRadius`. -/
theorem momentumSpectralRadius_def (η β lam : ℝ) :
    momentumSpectralRadius η β lam =
      if 0 ≤ momentumDiscriminant η β lam then
        (|1 + β - η * lam| + Real.sqrt (momentumDiscriminant η β lam)) / 2
      else
        Real.sqrt β := by rfl

/-- The spectral radius `momentumSpectralRadius η β lam` is always nonnegative. -/
theorem momentumSpectralRadius_nonneg (η β lam : ℝ) :
    0 ≤ momentumSpectralRadius η β lam := by
  rw [momentumSpectralRadius_def]; split_ifs <;> positivity

/-- Characterization of the complex spectrum of `heavyBallCompanion η β lam` as the roots of
`z ^ 2 - (1 + β - η * lam) * z + β = 0`. -/
theorem mem_spectrum_momentumMatrix_iff {η β lam : ℝ} {z : ℂ} :
    z ∈ spectrum ℂ ((heavyBallCompanion η β lam).map Complex.ofReal) ↔
      z ^ 2 - ((1 + β - η * lam : ℝ) : ℂ) * z + (β : ℂ) = 0 := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := (heavyBallCompanion η β lam).map Complex.ofReal
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    Matrix.det_fin_two]
  have h00 : (Matrix.scalar (Fin 2) z - T) 0 0 = z - ((1 + β - η * lam : ℝ) : ℂ) := by
    simp [T]
  have h01 : (Matrix.scalar (Fin 2) z - T) 0 1 = (β : ℂ) := by simp [T]
  have h10 : (Matrix.scalar (Fin 2) z - T) 1 0 = -1 := by simp [T]
  have h11 : (Matrix.scalar (Fin 2) z - T) 1 1 = z := by simp [T]
  rw [h00, h01, h10, h11]
  constructor <;> intro h <;> linear_combination h

/-- Every complex root `z` of `z ^ 2 - (1 + β - η * lam) * z + β = 0` has norm at most
`momentumSpectralRadius η β lam`. -/
theorem norm_le_momentumSpectralRadius_of_root {η β lam : ℝ} {z : ℂ}
    (hz : z ^ 2 - ((1 + β - η * lam : ℝ) : ℂ) * z + (β : ℂ) = 0) :
    ‖z‖ ≤ momentumSpectralRadius η β lam := by
  let a : ℝ := 1 + β - η * lam
  have hz' : z ^ 2 - (a : ℂ) * z + (β : ℂ) = 0 := hz
  rw [momentumSpectralRadius_def]
  have hsq : (2 * z - (a : ℂ)) ^ 2 = ((momentumDiscriminant η β lam : ℝ) : ℂ) := by
    change (2 * z - (a : ℂ)) ^ 2 = ((a ^ 2 - 4 * β : ℝ) : ℂ)
    push_cast; linear_combination 4 * hz'
  split_ifs with hdisc
  · let s : ℝ := Real.sqrt (momentumDiscriminant η β lam)
    have hs2 : (s : ℂ) ^ 2 = ((momentumDiscriminant η β lam : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hdisc
    have hfac : (2 * z - (a : ℂ) - s) * (2 * z - (a : ℂ) + s) = 0 := by
      calc (2 * z - (a : ℂ) - s) * (2 * z - (a : ℂ) + s)
          = (2 * z - (a : ℂ)) ^ 2 - (s : ℂ) ^ 2 := by ring
        _ = 0 := by rw [hsq, hs2, sub_self]
    have hbound : ‖2 * z‖ ≤ |a| + s := by
      rcases mul_eq_zero.mp hfac with hm | hp
      · rw [show 2 * z = ((a + s : ℝ) : ℂ) by push_cast; linear_combination hm,
          Complex.norm_real, Real.norm_eq_abs]
        exact (abs_add_le a s).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
      · rw [show 2 * z = ((a - s : ℝ) : ℂ) by push_cast; linear_combination hp,
          Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub_le a 0 s).trans (by
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])
    rw [norm_mul, Complex.norm_ofNat] at hbound
    dsimp [a, s] at hbound; linarith
  · have hnonneg : 0 ≤ -momentumDiscriminant η β lam := by linarith
    let s : ℝ := Real.sqrt (-momentumDiscriminant η β lam)
    have hs2_real : s ^ 2 = 4 * β - a ^ 2 := by
      have h := Real.sq_sqrt hnonneg
      dsimp only [s, momentumDiscriminant, a] at h ⊢; linarith
    have hs2 : (s : ℂ) ^ 2 = ((-momentumDiscriminant η β lam : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hnonneg
    have hfac : (2 * z - (a : ℂ) - Complex.I * s) * (2 * z - (a : ℂ) + Complex.I * s) = 0 := by
      calc (2 * z - (a : ℂ) - Complex.I * s) * (2 * z - (a : ℂ) + Complex.I * s)
          = (2 * z - (a : ℂ)) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2 := by ring
        _ = ((momentumDiscriminant η β lam : ℝ) : ℂ) +
              ((-momentumDiscriminant η β lam : ℝ) : ℂ) := by
            rw [hsq, Complex.I_sq, hs2]; ring
        _ = 0 := by rw [← Complex.ofReal_add]; norm_num
    have hnorm4 : ‖2 * z‖ ^ 2 = 4 * β := by
      rcases mul_eq_zero.mp hfac with hm | hp
      · rw [show 2 * z = (a : ℂ) + (s : ℝ) * Complex.I by linear_combination hm,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        linear_combination hs2_real
      · rw [show 2 * z = (a : ℂ) + ((-s : ℝ) : ℂ) * Complex.I by push_cast; linear_combination hp,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        linear_combination hs2_real
    rw [norm_mul, Complex.norm_ofNat, mul_pow] at hnorm4
    have hnz : ‖z‖ = Real.sqrt β := by
      rw [← Real.sqrt_sq (norm_nonneg z), show ‖z‖ ^ 2 = β by linarith]
    exact hnz.le

/-- Every eigenvalue `z` in the complex spectrum of `heavyBallCompanion η β lam` has norm at most
`momentumSpectralRadius η β lam`. -/
theorem norm_le_momentumSpectralRadius_of_mem_spectrum {η β lam : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ ((heavyBallCompanion η β lam).map Complex.ofReal)) :
    ‖z‖ ≤ momentumSpectralRadius η β lam :=
  norm_le_momentumSpectralRadius_of_root (mem_spectrum_momentumMatrix_iff.mp hz)

/-- There exists an eigenvalue `z` in the complex spectrum of `heavyBallCompanion η β lam` whose
norm equals `momentumSpectralRadius η β lam`. -/
theorem exists_mem_spectrum_norm_eq_momentumSpectralRadius (η β lam : ℝ) :
    ∃ z ∈ spectrum ℂ ((heavyBallCompanion η β lam).map Complex.ofReal),
      ‖z‖ = momentumSpectralRadius η β lam := by
  let a : ℝ := 1 + β - η * lam
  by_cases hdisc : 0 ≤ momentumDiscriminant η β lam
  · let s : ℝ := Real.sqrt (momentumDiscriminant η β lam)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = a ^ 2 - 4 * β := Real.sq_sqrt hdisc
    by_cases ha : 0 ≤ a
    · refine ⟨(((a + s) / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_spectrum_momentumMatrix_iff]
        change ((((a + s) / 2 : ℝ) : ℂ) ^ 2 - (a : ℂ) * (((a + s) / 2 : ℝ) : ℂ) + (β : ℂ)) = 0
        exact_mod_cast (by linear_combination (1 / 4 : ℝ) * hs2 :
          ((a + s) / 2) ^ 2 - a * ((a + s) / 2) + β = 0)
      · rw [momentumSpectralRadius_def]; split_ifs
        rw [Complex.norm_real, Real.norm_eq_abs]
        change |(a + s) / 2| = (|a| + s) / 2
        rw [abs_of_nonneg (by positivity), abs_of_nonneg ha]
    · have ha_neg : a < 0 := not_le.mp ha
      refine ⟨(((a - s) / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_spectrum_momentumMatrix_iff]
        change ((((a - s) / 2 : ℝ) : ℂ) ^ 2 - (a : ℂ) * (((a - s) / 2 : ℝ) : ℂ) + (β : ℂ)) = 0
        exact_mod_cast (by linear_combination (1 / 4 : ℝ) * hs2 :
          ((a - s) / 2) ^ 2 - a * ((a - s) / 2) + β = 0)
      · rw [momentumSpectralRadius_def]; split_ifs
        rw [Complex.norm_real, Real.norm_eq_abs]
        change |(a - s) / 2| = (|a| + s) / 2
        rw [abs_of_nonpos (by linarith), abs_of_neg ha_neg]; ring
  · have hnonneg : 0 ≤ -momentumDiscriminant η β lam := by linarith
    let s : ℝ := Real.sqrt (-momentumDiscriminant η β lam)
    have hs2 : s ^ 2 = 4 * β - a ^ 2 := by
      have h := Real.sq_sqrt hnonneg
      dsimp only [s, momentumDiscriminant, a] at h ⊢; linarith
    let z : ℂ := ((a / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
    refine ⟨z, ?_, ?_⟩
    · rw [mem_spectrum_momentumMatrix_iff]
      change z ^ 2 - (a : ℂ) * z + (β : ℂ) = 0
      have hs2C : (s : ℂ) ^ 2 = ((4 * β - a ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs2
      dsimp [z]; push_cast
      calc ((a : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) ^ 2 -
            (a : ℂ) * ((a : ℂ) / 2 + (s : ℂ) / 2 * Complex.I) + (β : ℂ)
          = -((a : ℂ) ^ 2) / 4 + Complex.I ^ 2 * (s : ℂ) ^ 2 / 4 + (β : ℂ) := by ring
        _ = 0 := by rw [Complex.I_sq, hs2C]; push_cast; ring
    · rw [momentumSpectralRadius_def]; split_ifs
      have hnorm_sq : ‖z‖ ^ 2 = β := by
        rw [← Complex.normSq_eq_norm_sq]; dsimp [z]
        rw [Complex.normSq_add_mul_I]; linear_combination (1 / 4 : ℝ) * hs2
      rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq]

/-- `momentumSpectralRadius η β lam` is the greatest norm of any element in the complex spectrum of
`heavyBallCompanion η β lam`. -/
theorem isGreatest_norm_spectrum_momentumMatrix (η β lam : ℝ) :
    IsGreatest ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ ((heavyBallCompanion η β lam).map Complex.ofReal))
      (momentumSpectralRadius η β lam) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hnorm⟩ := exists_mem_spectrum_norm_eq_momentumSpectralRadius η β lam
    exact ⟨z, hz, hnorm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact norm_le_momentumSpectralRadius_of_mem_spectrum hz

/-- Bridge from `momentumSpectralRadius` to Mathlib's `spectralRadius ℂ` on
`(heavyBallCompanion η β lam).map Complex.ofReal`. -/
theorem ennreal_momentumSpectralRadius_eq_spectralRadius (η β lam : ℝ) :
    ENNReal.ofReal (momentumSpectralRadius η β lam) =
      spectralRadius ℂ ((heavyBallCompanion η β lam).map Complex.ofReal) := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hnorm⟩ := exists_mem_spectrum_norm_eq_momentumSpectralRadius η β lam
    rw [← hnorm, ofReal_norm]
    exact le_iSup₂_of_le z hz le_rfl
  · refine iSup₂_le fun z hz ↦ ?_
    change ‖z‖ₑ ≤ ENNReal.ofReal (momentumSpectralRadius η β lam)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_momentumSpectralRadius_of_mem_spectrum hz)

/-- Bridge from `momentumSpectralRadius` to `Optimization.companionSpectralBound` for `0 ≤ β`. -/
theorem momentumSpectralRadius_eq_companionSpectralBound {η β lam : ℝ} (hβ : 0 ≤ β) :
    momentumSpectralRadius η β lam =
      Optimization.companionSpectralBound (1 + β - η * lam) β := by
  rw [momentumSpectralRadius_def, Optimization.companionSpectralBound_def, momentumDiscriminant_def]
  split_ifs with h1 h2
  · have hzero : (1 + β - η * lam) ^ 2 - 4 * β = 0 := by linarith
    rw [hzero, Real.sqrt_zero, add_zero]
    have hsq : |1 + β - η * lam| ^ 2 = (2 * Real.sqrt β) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hβ]; linarith
    have habs := (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    linarith
  · rfl
  · rfl
  · exfalso; linarith

/-- Explicit formula for `momentumSpectralRadius η β lam` when `0 ≤ momentumDiscriminant η β lam`
and `0 ≤ 1 + β - η * lam`. -/
theorem momentumSpectralRadius_eq_real {η β lam : ℝ}
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam) :
    momentumSpectralRadius η β lam =
      (1 + β - η * lam + Real.sqrt ((1 + β - η * lam) ^ 2 - 4 * β)) / 2 := by
  rw [momentumSpectralRadius_def]; split_ifs; rw [abs_of_nonneg ha, momentumDiscriminant_def]

/-- Explicit formula `momentumSpectralRadius η β lam = √β` when `momentumDiscriminant η β lam ≤ 0`
and `0 ≤ β`. -/
theorem momentumSpectralRadius_eq_complex {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : momentumDiscriminant η β lam ≤ 0) :
    momentumSpectralRadius η β lam = Real.sqrt β := by
  rw [momentumSpectralRadius_def]
  split_ifs with hge
  · have hzero : momentumDiscriminant η β lam = 0 := le_antisymm hΔ hge
    rw [hzero, Real.sqrt_zero, add_zero]
    have hsq : |1 + β - η * lam| ^ 2 = (2 * Real.sqrt β) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hβ]
      dsimp [momentumDiscriminant] at hzero; linarith
    have habs : |1 + β - η * lam| = 2 * Real.sqrt β :=
      (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    linarith
  · rfl

/-- For `0 ≤ β`, `Real.sqrt β ≤ momentumSpectralRadius η β lam`. -/
theorem sqrt_le_momentumSpectralRadius {η β lam : ℝ} (hβ : 0 ≤ β) :
    Real.sqrt β ≤ momentumSpectralRadius η β lam := by
  rw [momentumSpectralRadius_def]
  split_ifs with hΔ
  · have hsq : (2 * Real.sqrt β) ^ 2 ≤ |1 + β - η * lam| ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hβ]
      dsimp [momentumDiscriminant] at hΔ; linarith
    have habs : 2 * Real.sqrt β ≤ |1 + β - η * lam| :=
      (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp hsq
    linarith [Real.sqrt_nonneg (momentumDiscriminant η β lam)]
  · exact le_rfl

/-- For `1 / 4 ≤ β`, `1 / 2 ≤ momentumSpectralRadius η β lam`. -/
theorem one_half_le_momentumSpectralRadius {η β lam : ℝ} (hβ : 1 / 4 ≤ β) :
    1 / 2 ≤ momentumSpectralRadius η β lam := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt β := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact hhalf.trans (sqrt_le_momentumSpectralRadius (by linarith))

/-- For `0 ≤ β`, `momentumSpectralRadius` is antitone with respect to `η * lam` on `(-∞, 1 + β]`. -/
theorem momentumSpectralRadius_le_of_mul_le {η₁ lam₁ η₂ lam₂ β : ℝ} (hβ : 0 ≤ β)
    (h12 : η₁ * lam₁ ≤ η₂ * lam₂) (h2 : η₂ * lam₂ ≤ 1 + β) :
    momentumSpectralRadius η₂ β lam₂ ≤ momentumSpectralRadius η₁ β lam₁ := by
  have ha2 : 0 ≤ 1 + β - η₂ * lam₂ := by linarith
  have ha_le : 1 + β - η₂ * lam₂ ≤ 1 + β - η₁ * lam₁ := by linarith
  have hΔ_le : momentumDiscriminant η₂ β lam₂ ≤ momentumDiscriminant η₁ β lam₁ := by
    simp only [momentumDiscriminant_def]; nlinarith
  by_cases hΔ2 : 0 ≤ momentumDiscriminant η₂ β lam₂
  · have hΔ1 : 0 ≤ momentumDiscriminant η₁ β lam₁ := hΔ2.trans hΔ_le
    rw [momentumSpectralRadius_eq_real hΔ2 ha2,
      momentumSpectralRadius_eq_real hΔ1 (ha2.trans ha_le),
      ← momentumDiscriminant_def, ← momentumDiscriminant_def]
    linarith [Real.sqrt_le_sqrt hΔ_le]
  · rw [momentumSpectralRadius_eq_complex hβ (le_of_not_ge hΔ2)]
    exact sqrt_le_momentumSpectralRadius hβ

/-- Under `0 ≤ β` and `η₂ * lam₂ ≤ 1`, `momentumSpectralRadius` decreases monotonically as
`η * lam` increases. -/
theorem momentumSpectralRadius_antitone {η₁ lam₁ η₂ lam₂ β : ℝ} (hβ : 0 ≤ β)
    (h12 : η₁ * lam₁ ≤ η₂ * lam₂) (h2 : η₂ * lam₂ ≤ 1) :
    momentumSpectralRadius η₂ β lam₂ ≤ momentumSpectralRadius η₁ β lam₁ :=
  momentumSpectralRadius_le_of_mul_le hβ h12 (by linarith)

/-- For `0 ≤ β ≤ 1` and `0 ≤ η * lam ≤ 1`, `momentumSpectralRadius η β lam ≤ 1`. -/
theorem momentumSpectralRadius_le_one {η β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1) :
    momentumSpectralRadius η β lam ≤ 1 := by
  have hle : momentumSpectralRadius η β lam ≤ momentumSpectralRadius 0 β 0 :=
    momentumSpectralRadius_antitone hβ0 (by simpa using h0) h1
  have h00 : momentumSpectralRadius 0 β 0 ≤ 1 := by
    have hΔ0 : momentumDiscriminant 0 β 0 = (1 - β) ^ 2 := by
      simp only [momentumDiscriminant_def]; ring
    rw [momentumSpectralRadius_eq_real (by rw [hΔ0]; positivity) (by linarith),
      ← momentumDiscriminant_def, hΔ0, Real.sqrt_sq (by linarith)]
    linarith
  exact hle.trans h00

/-- For `0 ≤ β < 1` and `0 < η * lam ≤ 1`, `momentumSpectralRadius η β lam < 1`. -/
theorem momentumSpectralRadius_lt_one {η β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h0 : 0 < η * lam) (h1 : η * lam ≤ 1) :
    momentumSpectralRadius η β lam < 1 := by
  rw [momentumSpectralRadius_def]
  split_ifs with hΔ
  · rw [abs_of_nonneg (by linarith)]
    have hpos : 0 < 1 - β + η * lam := by linarith
    have hdiff : momentumDiscriminant η β lam < (1 - β + η * lam) ^ 2 := by
      dsimp [momentumDiscriminant]; nlinarith
    linarith [(Real.sqrt_lt' hpos).mpr hdiff]
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ1)

/-- Linearized upper bound on `momentumSpectralRadius η β lam` in the real-eigenvalue regime:
for `0 ≤ β < 1`, `0 ≤ η * lam ≤ 1 + β`, and `0 ≤ momentumDiscriminant η β lam`,
`momentumSpectralRadius η β lam ≤ 1 - η * lam / 2 - η * lam / (4 * (1 - √β))`. -/
theorem momentumSpectralRadius_le_one_sub {η β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h0 : 0 ≤ η * lam) (hΔ : 0 ≤ momentumDiscriminant η β lam) (h1 : η * lam ≤ 1 + β) :
    momentumSpectralRadius η β lam ≤
      1 - η * lam / 2 - η * lam / (4 * (1 - Real.sqrt β)) := by
  have hs0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hs1 : Real.sqrt β < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ1)
  have h1s : 0 < 1 - Real.sqrt β := sub_pos.mpr hs1
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0
  have hle_sq : η * lam ≤ (1 - Real.sqrt β) ^ 2 :=
    (momentumDiscriminant_nonneg_iff hβ0 h1).mp hΔ
  rw [momentumSpectralRadius_eq_real hΔ (by linarith), ← momentumDiscriminant_def]
  let B : ℝ := (1 + Real.sqrt β) * (1 - Real.sqrt β - η * lam / (2 * (1 - Real.sqrt β)))
  have hB_nonneg : 0 ≤ B := by
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  have hΔ_le_B2 : momentumDiscriminant η β lam ≤ B ^ 2 := by
    rw [momentumDiscriminant_eq_mul hβ0]
    have hfac1 : (1 + Real.sqrt β) ^ 2 - η * lam ≤ (1 + Real.sqrt β) ^ 2 := by linarith
    have hfac2 : (1 - Real.sqrt β) ^ 2 - η * lam ≤
        (1 - Real.sqrt β - η * lam / (2 * (1 - Real.sqrt β))) ^ 2 := by
      have hident : (1 - Real.sqrt β - η * lam / (2 * (1 - Real.sqrt β))) ^ 2 =
          (1 - Real.sqrt β) ^ 2 - η * lam + (η * lam / (2 * (1 - Real.sqrt β))) ^ 2 := by
        field_simp [h1s.ne']; ring
      rw [hident]; linarith [sq_nonneg (η * lam / (2 * (1 - Real.sqrt β)))]
    calc ((1 - Real.sqrt β) ^ 2 - η * lam) * ((1 + Real.sqrt β) ^ 2 - η * lam)
        ≤ ((1 - Real.sqrt β) ^ 2 - η * lam) * (1 + Real.sqrt β) ^ 2 :=
          mul_le_mul_of_nonneg_left hfac1 (sub_nonneg.mpr hle_sq)
      _ ≤ (1 - Real.sqrt β - η * lam / (2 * (1 - Real.sqrt β))) ^ 2 * (1 + Real.sqrt β) ^ 2 :=
          mul_le_mul_of_nonneg_right hfac2 (sq_nonneg _)
      _ = B ^ 2 := by dsimp [B]; ring
  have hsqrt_le : Real.sqrt (momentumDiscriminant η β lam) ≤ B :=
    (Real.sqrt_le_iff).mpr ⟨hB_nonneg, hΔ_le_B2⟩
  have hB_le : B ≤ 1 - β - η * lam / (2 * (1 - Real.sqrt β)) := by
    have hB_expand : B = 1 - Real.sqrt β ^ 2 -
        (1 + Real.sqrt β) * (η * lam / (2 * (1 - Real.sqrt β))) := by dsimp [B]; ring
    have hq_nn : 0 ≤ η * lam / (2 * (1 - Real.sqrt β)) := div_nonneg h0 (by positivity)
    rw [hB_expand, hsq]; nlinarith
  have hdiv : (η * lam / (2 * (1 - Real.sqrt β))) / 2 =
      η * lam / (4 * (1 - Real.sqrt β)) := by rw [div_div]; ring
  linarith

/-- Simplified linear upper bound `momentumSpectralRadius η β lam ≤ 1 - η * lam / (4 * (1 - √β))`
in the real-eigenvalue regime. -/
theorem momentumSpectralRadius_le_one_sub_quarter {η β lam : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h0 : 0 ≤ η * lam) (hΔ : 0 ≤ momentumDiscriminant η β lam) (h1 : η * lam ≤ 1 + β) :
    momentumSpectralRadius η β lam ≤ 1 - η * lam / (4 * (1 - Real.sqrt β)) := by
  linarith [momentumSpectralRadius_le_one_sub hβ0 hβ1 h0 hΔ h1]

/-! ### 2. Frobenius Norm vs `ℓ²` Operator Norm and Power Bounds -/

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of a `2 × 2` real matrix via `Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_fin2_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  ring

/-- The Euclidean `ℓ²` operator norm of a `2 × 2` real matrix is bounded by its Frobenius norm
(`Matrix.Norms.Frobenius`). -/
theorem l2_opNorm_le_frobenius_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  have hf_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) :=
    open scoped Matrix.Norms.Frobenius in norm_nonneg A
  have hf_sq : (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 =
      A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 :=
    frobenius_norm_fin2_sq A
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hf_nn fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf_nn (norm_nonneg v))).mp ?_
  rw [mul_pow, hf_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change (A *ᵥ v.ofLp) 0 ^ 2 + (A *ᵥ v.ofLp) 1 ^ 2 ≤
    (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdiff :
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2) -
        ((A 0 0 * v.ofLp 0 + A 0 1 * v.ofLp 1) ^ 2 +
          (A 1 0 * v.ofLp 0 + A 1 1 * v.ofLp 1) ^ 2) =
      (A 0 0 * v.ofLp 1 - A 0 1 * v.ofLp 0) ^ 2 +
        (A 1 0 * v.ofLp 1 - A 1 1 * v.ofLp 0) ^ 2 := by ring
  linarith [sq_nonneg (A 0 0 * v.ofLp 1 - A 0 1 * v.ofLp 0),
    sq_nonneg (A 1 0 * v.ofLp 1 - A 1 1 * v.ofLp 0)]

/-- The first coordinate of `A.toEuclideanLin v` is bounded in absolute value by `‖A‖ * ‖v‖`. -/
theorem abs_toEuclideanLin_zero_le_l2_opNorm (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    |(A.toEuclideanLin v).ofLp 0| ≤ ‖A‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (A.toEuclideanLin v) 0).trans (A.l2_opNorm_mulVec v)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_fin2_le_two_mul_of_abs_le {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h00 : |A 0 0| ≤ c) (h01 : |A 0 1| ≤ c) (h10 : |A 1 0| ≤ c) (h11 : |A 1 1| ≤ c) :
    ‖A‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg (A 0 0)).trans h00
  refine (sq_le_sq₀ (norm_nonneg A) (by positivity)).mp ?_
  rw [frobenius_norm_fin2_sq]
  have h1 : A 0 0 ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (A 0 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h00 2
  have h2 : A 0 1 ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (A 0 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h01 2
  have h3 : A 1 0 ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (A 1 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h10 2
  have h4 : A 1 1 ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (A 1 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h11 2
  linarith

/-- Two-step scalar recurrence `u_0 = 0, u_1 = 1, u_{m+2} = (1 + β - η * lam) * u_{m+1} - β * u_m`
parametrizing the entries of powers of `heavyBallCompanion η β lam`. -/
def momentumSeq (η β lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => (1 + β - η * lam) * momentumSeq η β lam (m + 1) - β * momentumSeq η β lam m

/-- Definitional unfolding of `momentumSeq`. -/
theorem momentumSeq_def (η β lam : ℝ) (m : ℕ) :
    momentumSeq η β lam m =
      match m with
      | 0 => 0
      | 1 => 1
      | k + 2 => (1 + β - η * lam) * momentumSeq η β lam (k + 1) - β * momentumSeq η β lam k := by
  cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem momentumSeq_zero (η β lam : ℝ) : momentumSeq η β lam 0 = 0 := by rfl

@[simp, grind =]
theorem momentumSeq_one (η β lam : ℝ) : momentumSeq η β lam 1 = 1 := by rfl

@[simp, grind =]
theorem momentumSeq_add_two (η β lam : ℝ) (m : ℕ) :
    momentumSeq η β lam (m + 2) =
      (1 + β - η * lam) * momentumSeq η β lam (m + 1) - β * momentumSeq η β lam m := by rfl

/-- Explicit entry representation of `(heavyBallCompanion η β lam) ^ (m + 1)` in terms of
`momentumSeq η β lam`. -/
theorem momentumMatrix_pow_succ_entries (η β lam : ℝ) (m : ℕ) :
    ((heavyBallCompanion η β lam) ^ (m + 1)) 0 0 = momentumSeq η β lam (m + 2) ∧
    ((heavyBallCompanion η β lam) ^ (m + 1)) 0 1 = -β * momentumSeq η β lam (m + 1) ∧
    ((heavyBallCompanion η β lam) ^ (m + 1)) 1 0 = momentumSeq η β lam (m + 1) ∧
    ((heavyBallCompanion η β lam) ^ (m + 1)) 1 1 = -β * momentumSeq η β lam m := by
  induction m with
  | zero => simp [pow_one]
  | succ m ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    rw [pow_succ']
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, heavyBallCompanion_zero_zero,
        heavyBallCompanion_zero_one, h00, h10, momentumSeq_add_two]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, heavyBallCompanion_zero_zero,
        heavyBallCompanion_zero_one, h01, h11, momentumSeq_add_two]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, heavyBallCompanion_one_zero,
        heavyBallCompanion_one_one, h00, h10]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, heavyBallCompanion_one_zero,
        heavyBallCompanion_one_one, h01, h11]; ring

/-- Complex root recurrence `(momentumSeq η β lam (m + 1) : ℂ) = γ₁ * u_m + γ₂ ^ m` when
`γ₁ + γ₂ = 1 + β - η * lam` and `γ₁ * γ₂ = β`. -/
theorem momentumSeq_succ_eq_of_roots_complex {η β lam : ℝ} {γ₁ γ₂ : ℂ}
    (hsum : γ₁ + γ₂ = ((1 + β - η * lam : ℝ) : ℂ)) (hmul : γ₁ * γ₂ = (β : ℂ)) (m : ℕ) :
    (momentumSeq η β lam (m + 1) : ℂ) = γ₁ * (momentumSeq η β lam m : ℂ) + γ₂ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [momentumSeq_add_two, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      ← hsum, ← hmul]
    calc (γ₁ + γ₂) * (momentumSeq η β lam (m + 1) : ℂ) -
          γ₁ * γ₂ * (momentumSeq η β lam m : ℂ)
        = γ₁ * (momentumSeq η β lam (m + 1) : ℂ) +
            γ₂ * ((momentumSeq η β lam (m + 1) : ℂ) - γ₁ * (momentumSeq η β lam m : ℂ)) := by ring
      _ = γ₁ * (momentumSeq η β lam (m + 1) : ℂ) + γ₂ * γ₂ ^ m := by rw [ih]; ring
      _ = γ₁ * (momentumSeq η β lam (m + 1) : ℂ) + γ₂ ^ (m + 1) := by rw [pow_succ']

private lemma sub_mul_momentumSeq_eq_sub_pow {η β lam : ℝ} {γ₁ γ₂ : ℂ}
    (hsum : γ₁ + γ₂ = ((1 + β - η * lam : ℝ) : ℂ)) (hmul : γ₁ * γ₂ = (β : ℂ)) (m : ℕ) :
    (γ₁ - γ₂) * (momentumSeq η β lam m : ℂ) = γ₁ ^ m - γ₂ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [momentumSeq_succ_eq_of_roots_complex hsum hmul m]
    calc (γ₁ - γ₂) * (γ₁ * (momentumSeq η β lam m : ℂ) + γ₂ ^ m)
        = γ₁ * ((γ₁ - γ₂) * (momentumSeq η β lam m : ℂ)) + (γ₁ - γ₂) * γ₂ ^ m := by ring
      _ = γ₁ * (γ₁ ^ m - γ₂ ^ m) + (γ₁ - γ₂) * γ₂ ^ m := by rw [ih]
      _ = γ₁ ^ (m + 1) - γ₂ ^ (m + 1) := by rw [pow_succ', pow_succ']; ring

private lemma abs_momentumSeq_succ_le {η β lam ρ : ℝ} {γ₁ γ₂ : ℂ}
    (hsum : γ₁ + γ₂ = ((1 + β - η * lam : ℝ) : ℂ)) (hmul : γ₁ * γ₂ = (β : ℂ))
    (hρ : 0 ≤ ρ) (hγ₁ : ‖γ₁‖ ≤ ρ) (hγ₂ : ‖γ₂‖ ≤ ρ) (m : ℕ) :
    |momentumSeq η β lam (m + 1)| ≤ (m + 1 : ℝ) * ρ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := momentumSeq_succ_eq_of_roots_complex hsum hmul (m + 1)
    have hnorm : |momentumSeq η β lam (m + 2)| =
        ‖γ₁ * (momentumSeq η β lam (m + 1) : ℂ) + γ₂ ^ (m + 1)‖ := by
      rw [← hrec, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h1 : ‖γ₁ * (momentumSeq η β lam (m + 1) : ℂ)‖ ≤ ρ * ((m + 1 : ℝ) * ρ ^ m) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hγ₁ ih (abs_nonneg _) hρ
    have h2 : ‖γ₂ ^ (m + 1)‖ ≤ ρ ^ (m + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hγ₂ (m + 1)
    calc ‖γ₁ * (momentumSeq η β lam (m + 1) : ℂ) + γ₂ ^ (m + 1)‖
        ≤ ‖γ₁ * (momentumSeq η β lam (m + 1) : ℂ)‖ + ‖γ₂ ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ ρ * ((m + 1 : ℝ) * ρ ^ m) + ρ ^ (m + 1) := add_le_add h1 h2
      _ = ((m + 1 : ℕ) + 1 : ℝ) * ρ ^ (m + 1) := by push_cast; rw [pow_succ']; ring

private lemma abs_beta_mul_momentumSeq_le {η β lam ρ : ℝ} {γ₁ γ₂ : ℂ}
    (hsum : γ₁ + γ₂ = ((1 + β - η * lam : ℝ) : ℂ)) (hmul : γ₁ * γ₂ = (β : ℂ))
    (hρ : 0 ≤ ρ) (hγ₁ : ‖γ₁‖ ≤ ρ) (hγ₂ : ‖γ₂‖ ≤ ρ) (m : ℕ) :
    |β * momentumSeq η β lam m| ≤ (m : ℝ) * ρ ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := momentumSeq_succ_eq_of_roots_complex hsum hmul m
    have hβrec : ((β * momentumSeq η β lam (m + 1) : ℝ) : ℂ) =
        γ₁ * ((β * momentumSeq η β lam m : ℝ) : ℂ) + γ₁ * γ₂ ^ (m + 1) := by
      push_cast; rw [hrec, ← hmul, pow_succ']; ring
    have hnorm : |β * momentumSeq η β lam (m + 1)| =
        ‖γ₁ * ((β * momentumSeq η β lam m : ℝ) : ℂ) + γ₁ * γ₂ ^ (m + 1)‖ := by
      rw [← hβrec, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h1 : ‖γ₁ * ((β * momentumSeq η β lam m : ℝ) : ℂ)‖ ≤ ρ * ((m : ℝ) * ρ ^ (m + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hγ₁ ih (abs_nonneg _) hρ
    have h2 : ‖γ₁ * γ₂ ^ (m + 1)‖ ≤ ρ ^ (m + 2) := by
      rw [norm_mul, norm_pow, pow_succ' ρ (m + 1)]
      exact mul_le_mul hγ₁ (pow_le_pow_left₀ (norm_nonneg _) hγ₂ (m + 1)) (by positivity) hρ
    calc ‖γ₁ * ((β * momentumSeq η β lam m : ℝ) : ℂ) + γ₁ * γ₂ ^ (m + 1)‖
        ≤ ‖γ₁ * ((β * momentumSeq η β lam m : ℝ) : ℂ)‖ + ‖γ₁ * γ₂ ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ ρ * ((m : ℝ) * ρ ^ (m + 1)) + ρ ^ (m + 2) := add_le_add h1 h2
      _ = (m + 1 : ℕ) * ρ ^ (m + 2) := by push_cast; rw [pow_succ' ρ (m + 1)]; ring

private lemma exists_complex_roots_momentumMatrix (η β lam : ℝ) :
    ∃ γ₁ γ₂ : ℂ,
      γ₁ + γ₂ = ((1 + β - η * lam : ℝ) : ℂ) ∧
      γ₁ * γ₂ = (β : ℂ) ∧
      ‖γ₁ - γ₂‖ = Real.sqrt |momentumDiscriminant η β lam| ∧
      ‖γ₁‖ ≤ momentumSpectralRadius η β lam ∧
      ‖γ₂‖ ≤ momentumSpectralRadius η β lam := by
  let a : ℝ := 1 + β - η * lam
  let Δ : ℝ := momentumDiscriminant η β lam
  by_cases hΔ : 0 ≤ Δ
  · let s : ℝ := Real.sqrt Δ
    have hs2 : s ^ 2 = a ^ 2 - 4 * β := Real.sq_sqrt hΔ
    let γ₁ : ℂ := (((a + s) / 2 : ℝ) : ℂ)
    let γ₂ : ℂ := (((a - s) / 2 : ℝ) : ℂ)
    have hsum : γ₁ + γ₂ = (a : ℂ) := by dsimp [γ₁, γ₂]; push_cast; ring
    have hmul : γ₁ * γ₂ = (β : ℂ) := by
      dsimp [γ₁, γ₂]
      exact_mod_cast (by linear_combination -(1 / 4 : ℝ) * hs2 :
        ((a + s) / 2) * ((a - s) / 2) = β)
    have hdiff : ‖γ₁ - γ₂‖ = Real.sqrt |Δ| := by
      have hsub : γ₁ - γ₂ = (s : ℂ) := by dsimp [γ₁, γ₂]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg hΔ]
    have hroot1 : γ₁ ^ 2 - (a : ℂ) * γ₁ + (β : ℂ) = 0 := by rw [← hsum, ← hmul]; ring
    have hroot2 : γ₂ ^ 2 - (a : ℂ) * γ₂ + (β : ℂ) = 0 := by rw [← hsum, ← hmul]; ring
    refine ⟨γ₁, γ₂, hsum, hmul, hdiff,
      norm_le_momentumSpectralRadius_of_root hroot1,
      norm_le_momentumSpectralRadius_of_root hroot2⟩
  · have hnonneg : 0 ≤ -Δ := by linarith
    let s : ℝ := Real.sqrt (-Δ)
    have hs2 : s ^ 2 = 4 * β - a ^ 2 := by
      have h := Real.sq_sqrt hnonneg
      dsimp only [s, Δ, momentumDiscriminant, a] at h ⊢; linarith
    have hs2C : (s : ℂ) ^ 2 = ((4 * β - a ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs2
    let γ₁ : ℂ := ((a : ℂ) + Complex.I * (s : ℂ)) / 2
    let γ₂ : ℂ := ((a : ℂ) - Complex.I * (s : ℂ)) / 2
    have hsum : γ₁ + γ₂ = (a : ℂ) := by dsimp [γ₁, γ₂]; ring
    have hmul : γ₁ * γ₂ = (β : ℂ) := by
      dsimp [γ₁, γ₂]
      calc ((a : ℂ) + Complex.I * (s : ℂ)) / 2 * (((a : ℂ) - Complex.I * (s : ℂ)) / 2)
          = ((a : ℂ) ^ 2 - Complex.I ^ 2 * (s : ℂ) ^ 2) / 4 := by ring
        _ = (β : ℂ) := by rw [Complex.I_sq, hs2C]; push_cast; ring
    have hdiff : ‖γ₁ - γ₂‖ = Real.sqrt |Δ| := by
      have hsub : γ₁ - γ₂ = Complex.I * (s : ℂ) := by dsimp [γ₁, γ₂]; ring
      rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (not_le.mp hΔ)]
    have hroot1 : γ₁ ^ 2 - (a : ℂ) * γ₁ + (β : ℂ) = 0 := by rw [← hsum, ← hmul]; ring
    have hroot2 : γ₂ ^ 2 - (a : ℂ) * γ₂ + (β : ℂ) = 0 := by rw [← hsum, ← hmul]; ring
    refine ⟨γ₁, γ₂, hsum, hmul, hdiff,
      norm_le_momentumSpectralRadius_of_root hroot1,
      norm_le_momentumSpectralRadius_of_root hroot2⟩

open scoped Matrix.Norms.Frobenius in
/-- Linear-in-`k` Frobenius norm bound on powers of `heavyBallCompanion η β lam`:
for `1 / 4 ≤ β ≤ 1`, `0 ≤ η * lam ≤ 1`, and `1 ≤ k`,
`‖(heavyBallCompanion η β lam) ^ k‖ ≤
  8 * (k : ℝ) * (momentumSpectralRadius η β lam) ^ k` (`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_momentumMatrix_pow_le_linear {η β lam : ℝ} (hβ0 : 1 / 4 ≤ β)
    (hβ1 : β ≤ 1) (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖(heavyBallCompanion η β lam) ^ k‖ ≤
      8 * (k : ℝ) * (momentumSpectralRadius η β lam) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let ρ : ℝ := momentumSpectralRadius η β lam
  have hρ_half : 1 / 2 ≤ ρ := one_half_le_momentumSpectralRadius hβ0
  have hρ_one : ρ ≤ 1 := momentumSpectralRadius_le_one (by linarith) hβ1 h0 h1
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨γ₁, γ₂, hsum, hmul, _, hγ₁, hγ₂⟩ := exists_complex_roots_momentumMatrix η β lam
  rcases momentumMatrix_pow_succ_entries η β lam m with ⟨e00, e01, e10, e11⟩
  have h00 : |((heavyBallCompanion η β lam) ^ (m + 1)) 0 0| ≤ 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by
    rw [e00]
    have hb := abs_momentumSeq_succ_le hsum hmul hρ0 hγ₁ hγ₂ (m + 1)
    have hm : ((m + 1 : ℕ) + 1 : ℝ) ≤ 2 * (m + 1 : ℕ) := by push_cast; linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hρ0 (m + 1)))
  have h01 : |((heavyBallCompanion η β lam) ^ (m + 1)) 0 1| ≤ 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by
    rw [e01, neg_mul, abs_neg]
    have hb := abs_beta_mul_momentumSeq_le hsum hmul hρ0 hγ₁ hγ₂ (m + 1)
    have hpow : ρ ^ (m + 2) ≤ ρ ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 (m + 1)) hρ_one
    have hm : (m + 1 : ℕ) * ρ ^ (m + 2) ≤ 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by
      calc ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 2)
          ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) := by nlinarith [pow_nonneg hρ0 (m + 1)]
    exact hb.trans hm
  have h10 : |((heavyBallCompanion η β lam) ^ (m + 1)) 1 0| ≤ 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by
    rw [e10]
    have hb := abs_momentumSeq_succ_le hsum hmul hρ0 hγ₁ hγ₂ m
    have hpow : ρ ^ m ≤ 2 * ρ ^ (m + 1) := by rw [pow_succ]; nlinarith [pow_nonneg hρ0 m]
    calc |momentumSeq η β lam (m + 1)|
        ≤ (m + 1 : ℝ) * ρ ^ m := hb
      _ ≤ (m + 1 : ℝ) * (2 * ρ ^ (m + 1)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by push_cast; ring
  have h11 : |((heavyBallCompanion η β lam) ^ (m + 1)) 1 1| ≤ 2 * (m + 1 : ℕ) * ρ ^ (m + 1) := by
    rw [e11, neg_mul, abs_neg]
    have hb := abs_beta_mul_momentumSeq_le hsum hmul hρ0 hγ₁ hγ₂ m
    have hm : (m : ℝ) ≤ 2 * (m + 1 : ℕ) := by push_cast; linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg hρ0 (m + 1)))
  have hfrob := frobenius_norm_fin2_le_two_mul_of_abs_le h00 h01 h10 h11
  have hle8 : 2 * (2 * ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1)) ≤
      8 * ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) := by nlinarith [pow_nonneg hρ0 (m + 1)]
  exact hfrob.trans hle8

open scoped Matrix.Norms.Frobenius in
/-- Inverse-square-root-discriminant Frobenius norm bound on powers of `heavyBallCompanion η β lam`:
for `0 ≤ β ≤ 1`, `0 ≤ η * lam ≤ 1`, `(1 + β - η * lam) ^ 2 - 4 * β ≠ 0`, and `1 ≤ k`,
`‖(heavyBallCompanion η β lam) ^ k‖ ≤
  (8 / √|(1 + β - η * lam) ^ 2 - 4 * β|) * (momentumSpectralRadius η β lam) ^ k`
(`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_momentumMatrix_pow_le_inv_sqrt {η β lam : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1)
    (hΔ : (1 + β - η * lam) ^ 2 - 4 * β ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖(heavyBallCompanion η β lam) ^ k‖ ≤
      (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius η β lam) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let ρ : ℝ := momentumSpectralRadius η β lam
  have hρ_one : ρ ≤ 1 := momentumSpectralRadius_le_one hβ0 hβ1 h0 h1
  have hρ0 : 0 ≤ ρ := momentumSpectralRadius_nonneg η β lam
  let d : ℝ := Real.sqrt |momentumDiscriminant η β lam|
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (abs_pos.mpr hΔ)
  obtain ⟨γ₁, γ₂, hsum, hmul, hdiff, hγ₁, hγ₂⟩ := exists_complex_roots_momentumMatrix η β lam
  have hu_bound : ∀ r : ℕ, |momentumSeq η β lam r| ≤ (2 / d) * ρ ^ r := fun r ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
    have hprod := congrArg (‖·‖) (sub_mul_momentumSeq_eq_sub_pow hsum hmul r)
    rw [norm_mul, hdiff, Complex.norm_real, Real.norm_eq_abs, mul_comm d] at hprod
    rw [hprod]
    calc ‖γ₁ ^ r - γ₂ ^ r‖
        ≤ ‖γ₁ ^ r‖ + ‖γ₂ ^ r‖ := norm_sub_le _ _
      _ ≤ ρ ^ r + ρ ^ r := by
          rw [norm_pow, norm_pow]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hγ₁ r)
            (pow_le_pow_left₀ (norm_nonneg _) hγ₂ r)
      _ = 2 * ρ ^ r := by ring
  have hβu_bound : ∀ r : ℕ, |β * momentumSeq η β lam r| ≤ (2 / d) * ρ ^ (r + 2) := fun r ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
    have hEq : (γ₁ - γ₂) * ((β * momentumSeq η β lam r : ℝ) : ℂ) =
        γ₁ * γ₂ * (γ₁ ^ r - γ₂ ^ r) := by
      push_cast; rw [← hmul, ← sub_mul_momentumSeq_eq_sub_pow hsum hmul r]; ring
    have hprod := congrArg (‖·‖) hEq
    rw [norm_mul, hdiff, Complex.norm_real, Real.norm_eq_abs, mul_comm d] at hprod
    rw [hprod, norm_mul, norm_mul]
    have h1 : ‖γ₁‖ * ‖γ₂‖ ≤ ρ ^ 2 := by rw [sq]; exact mul_le_mul hγ₁ hγ₂ (norm_nonneg _) hρ0
    have h2 : ‖γ₁ ^ r - γ₂ ^ r‖ ≤ 2 * ρ ^ r := by
      calc ‖γ₁ ^ r - γ₂ ^ r‖
          ≤ ‖γ₁ ^ r‖ + ‖γ₂ ^ r‖ := norm_sub_le _ _
        _ ≤ ρ ^ r + ρ ^ r := by
            rw [norm_pow, norm_pow]
            exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hγ₁ r)
              (pow_le_pow_left₀ (norm_nonneg _) hγ₂ r)
        _ = 2 * ρ ^ r := by ring
    calc ‖γ₁‖ * ‖γ₂‖ * ‖γ₁ ^ r - γ₂ ^ r‖
        ≤ ρ ^ 2 * (2 * ρ ^ r) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 * ρ ^ (r + 2) := by rw [pow_add]; ring
  have hpow_succ_le : ∀ r : ℕ, ρ ^ (r + 1) ≤ ρ ^ r := fun r ↦ by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 r) hρ_one
  rcases momentumMatrix_pow_succ_entries η β lam m with ⟨e00, e01, e10, e11⟩
  have h00 : |((heavyBallCompanion η β lam) ^ (m + 1)) 0 0| ≤ (2 / d) * ρ ^ (m + 1) := by
    rw [e00]
    exact (hu_bound (m + 2)).trans
      (mul_le_mul_of_nonneg_left (hpow_succ_le (m + 1)) (by positivity))
  have h01 : |((heavyBallCompanion η β lam) ^ (m + 1)) 0 1| ≤ (2 / d) * ρ ^ (m + 1) := by
    rw [e01, neg_mul, abs_neg]
    have hpow2 : ρ ^ (m + 3) ≤ ρ ^ (m + 1) :=
      (hpow_succ_le (m + 2)).trans (hpow_succ_le (m + 1))
    exact (hβu_bound (m + 1)).trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
  have h10 : |((heavyBallCompanion η β lam) ^ (m + 1)) 1 0| ≤ (2 / d) * ρ ^ (m + 1) := by
    rw [e10]; exact hu_bound (m + 1)
  have h11 : |((heavyBallCompanion η β lam) ^ (m + 1)) 1 1| ≤ (2 / d) * ρ ^ (m + 1) := by
    rw [e11, neg_mul, abs_neg]
    exact (hβu_bound m).trans (mul_le_mul_of_nonneg_left (hpow_succ_le (m + 1)) (by positivity))
  have hfrob := frobenius_norm_fin2_le_two_mul_of_abs_le h00 h01 h10 h11
  have hle8 : 2 * ((2 / d) * ρ ^ (m + 1)) ≤ (8 / d) * ρ ^ (m + 1) := by
    rw [show 2 * ((2 / d) * ρ ^ (m + 1)) = (4 / d) * ρ ^ (m + 1) by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hd_pos.le) (pow_nonneg hρ0 (m + 1))
  exact hfrob.trans hle8

open scoped Matrix.Norms.Frobenius in
/-- Combined Frobenius norm bound on powers of `heavyBallCompanion η β lam`:
for `1 / 4 ≤ β ≤ 1`, `0 ≤ η * lam ≤ 1`, `(1 + β - η * lam) ^ 2 - 4 * β ≠ 0`, and `1 ≤ k`,
`‖(heavyBallCompanion η β lam) ^ k‖ ≤
  min (8 * k) (8 / √|(1 + β - η * lam) ^ 2 - 4 * β|) * (momentumSpectralRadius η β lam) ^ k`
(`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_momentumMatrix_pow_le_min {η β lam : ℝ} (hβ0 : 1 / 4 ≤ β) (hβ1 : β ≤ 1)
    (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1)
    (hΔ : (1 + β - η * lam) ^ 2 - 4 * β ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖(heavyBallCompanion η β lam) ^ k‖ ≤
      min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius η β lam) ^ k := by
  rw [min_mul_of_nonneg _ _ (pow_nonneg (momentumSpectralRadius_nonneg η β lam) k)]
  exact le_min (frobenius_norm_momentumMatrix_pow_le_linear hβ0 hβ1 h0 h1 hk)
    (frobenius_norm_momentumMatrix_pow_le_inv_sqrt (by linarith) hβ1 h0 h1 hΔ hk)

open scoped Matrix.Norms.Frobenius in
/-- Alias for `frobenius_norm_momentumMatrix_pow_le_min`. -/
theorem frobenius_norm_heavyBallCompanion_pow_le_min {η β lam : ℝ} (hβ0 : 1 / 4 ≤ β)
    (hβ1 : β ≤ 1) (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1)
    (hΔ : (1 + β - η * lam) ^ 2 - 4 * β ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖(heavyBallCompanion η β lam) ^ k‖ ≤
      min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius η β lam) ^ k :=
  frobenius_norm_momentumMatrix_pow_le_min hβ0 hβ1 h0 h1 hΔ hk

/-! ### 3. Source Discrepancy Counterexamples for Lemmas 6, 9, and 10 -/

open scoped Matrix.Norms.Frobenius in
private lemma lem1_counterexample_k1 {η β lam r : ℝ} (hr : 0 < r)
    (hdisc : (1 + β - η * lam) ^ 2 - 4 * β = r ^ 2)
    (hrho : momentumSpectralRadius η β lam = 10)
    (hsq : (min (8 : ℝ) (8 / r) * 10) ^ 2 <
      (1 + β - η * lam) ^ 2 + (-β) ^ 2 + 1 ^ 2 + 0 ^ 2) :
    min (8 * ((1 : ℕ) : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius η β lam) ^ 1 <
      ‖(heavyBallCompanion η β lam) ^ 1‖ := by
  have hlhs : min (8 * ((1 : ℕ) : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
      (momentumSpectralRadius η β lam) ^ 1 = min (8 : ℝ) (8 / r) * 10 := by
    rw [hrho, hdisc, abs_of_nonneg (sq_nonneg r), Real.sqrt_sq hr.le, Nat.cast_one, mul_one,
      pow_one]
  rw [hlhs, pow_one]
  refine (sq_lt_sq₀ (mul_nonneg (le_min (by norm_num) (by positivity)) (by norm_num))
    (norm_nonneg _)).mp ?_
  rw [frobenius_norm_fin2_sq]
  simpa [heavyBallCompanion_zero_zero, heavyBallCompanion_zero_one,
    heavyBallCompanion_one_zero, heavyBallCompanion_one_one] using hsq

open scoped Matrix.Norms.Frobenius in
/-- Counterexample for Lemma 6 (`lem:1`, `new_proof.tex:71–77`): without `β ≤ 1`,
at `η = 0`, `β = 10`, `lam = 1`, `k = 1`, we have `0 ≤ η * lam ≤ 1` and `1 / 4 ≤ β`, yet the
`Matrix.Norms.Frobenius` bound fails (`80 / 9 < √222`). -/
theorem lem1_fails_without_beta_le_one :
    ∃ (η β lam : ℝ) (k : ℕ), 1 / 4 ≤ β ∧ 0 ≤ η * lam ∧ η * lam ≤ 1 ∧ 1 ≤ k ∧
      (1 + β - η * lam) ^ 2 - 4 * β ≠ 0 ∧
      min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
          (momentumSpectralRadius η β lam) ^ k <
        ‖(heavyBallCompanion η β lam) ^ k‖ := by
  refine ⟨0, 10, 1, 1, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  have hdisc : (1 + 10 - (0 : ℝ) * 1) ^ 2 - 4 * 10 = 9 ^ 2 := by norm_num
  have hrho : momentumSpectralRadius 0 10 1 = 10 := by
    rw [momentumSpectralRadius_eq_real (by dsimp [momentumDiscriminant]; norm_num) (by norm_num),
      hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  exact lem1_counterexample_k1 (by norm_num) hdisc hrho (by norm_num)

open scoped Matrix.Norms.Frobenius in
/-- Counterexample for Lemma 6 (`lem:1`, `new_proof.tex:71–77`): without `η * lam ≤ 1`,
at `η = 121 / 10`, `β = 1`, `lam = 1`, `k = 1`, we have `1 / 4 ≤ β ≤ 1` and `0 ≤ η * lam`, yet the
`Matrix.Norms.Frobenius` bound fails (`800 / 99 < √(10401 / 100)`). -/
theorem lem1_fails_without_eta_lam_le_one :
    ∃ (η β lam : ℝ) (k : ℕ), 1 / 4 ≤ β ∧ β ≤ 1 ∧ 0 ≤ η * lam ∧ 1 ≤ k ∧
      (1 + β - η * lam) ^ 2 - 4 * β ≠ 0 ∧
      min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
          (momentumSpectralRadius η β lam) ^ k <
        ‖(heavyBallCompanion η β lam) ^ k‖ := by
  refine ⟨121 / 10, 1, 1, 1, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  have hdisc : (1 + 1 - (121 / 10 : ℝ) * 1) ^ 2 - 4 * 1 = (99 / 10) ^ 2 := by norm_num
  have hrho : momentumSpectralRadius (121 / 10) 1 1 = 10 := by
    rw [momentumSpectralRadius_def]
    split_ifs with h
    · rw [momentumDiscriminant_def, hdisc, Real.sqrt_sq (by norm_num)]; norm_num
    · exfalso; dsimp [momentumDiscriminant] at h; norm_num at h
  exact lem1_counterexample_k1 (by norm_num) hdisc hrho (by norm_num)

open scoped Matrix.Norms.Frobenius in
/-- Counterexample for Lemma 6 (`lem:1`, `new_proof.tex:71–77`): without `0 ≤ η * lam`,
at `η = -81 / 10`, `β = 1`, `lam = 1`, `k = 1`, we have `1 / 4 ≤ β ≤ 1` and `η * lam ≤ 1`, yet
the `Matrix.Norms.Frobenius` bound fails (`800 / 99 < √(10401 / 100)`). -/
theorem lem1_fails_without_eta_lam_nonneg :
    ∃ (η β lam : ℝ) (k : ℕ), 1 / 4 ≤ β ∧ β ≤ 1 ∧ η * lam ≤ 1 ∧ 1 ≤ k ∧
      (1 + β - η * lam) ^ 2 - 4 * β ≠ 0 ∧
      min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η * lam) ^ 2 - 4 * β|) *
          (momentumSpectralRadius η β lam) ^ k <
        ‖(heavyBallCompanion η β lam) ^ k‖ := by
  refine ⟨-(81 / 10), 1, 1, 1, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
  have hdisc : (1 + 1 - (-(81 / 10 : ℝ)) * 1) ^ 2 - 4 * 1 = (99 / 10) ^ 2 := by norm_num
  have hrho : momentumSpectralRadius (-(81 / 10)) 1 1 = 10 := by
    rw [momentumSpectralRadius_eq_real (by dsimp [momentumDiscriminant]; norm_num) (by norm_num),
      hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  exact lem1_counterexample_k1 (by norm_num) hdisc hrho (by norm_num)

/-- Boundary clarification for Lemma 9 (`lem:rho_monotonic`, `new_proof.tex:451`): at `η = 1 / 4`,
`β = 1 / 4`, `lam = 1`, the discriminant `(1 + β - η * lam) ^ 2 - 4 * β` vanishes, yet
`heavyBallCompanion` still has a real eigenvalue `1 / 2` in its complex spectrum. -/
theorem lem_rho_monotonic_eq_real_at_zero_disc :
    (1 + (1 / 4 : ℝ) - (1 / 4) * 1) ^ 2 - 4 * (1 / 4) = 0 ∧
      ((1 / 2 : ℝ) : ℂ) ∈ spectrum ℂ ((heavyBallCompanion (1 / 4) (1 / 4) 1).map Complex.ofReal) ∧
      momentumSpectralRadius (1 / 4) (1 / 4) 1 = 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [mem_spectrum_momentumMatrix_iff]
    norm_num
  · rw [momentumSpectralRadius_eq_real (by dsimp [momentumDiscriminant]; norm_num) (by norm_num)]
    norm_num

/-- Counterexample for Lemma 9 (`lem:rho_monotonic`, `new_proof.tex:454`): omitting `|·|` on
`1 + β - η * lam` fails when `1 + β - η * lam < 0`, e.g., at `η = 2`, `β = 0`, `lam = 1` where
`momentumSpectralRadius = 1` whereas `(1 + β - η * lam + √Δ) / 2 = 0`. -/
theorem lem_rho_monotonic_formula_fails_without_abs :
    ∃ η β lam : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ 0 < (1 + β - η * lam) ^ 2 - 4 * β ∧
      (1 + β - η * lam + Real.sqrt ((1 + β - η * lam) ^ 2 - 4 * β)) / 2 ≠
        momentumSpectralRadius η β lam := by
  refine ⟨2, 0, 1, le_refl 0, zero_le_one, by norm_num, ?_⟩
  rw [momentumSpectralRadius_def]
  split_ifs with h
  · rw [momentumDiscriminant_def]; norm_num
  · exfalso; dsimp [momentumDiscriminant] at h; norm_num at h

/-- Counterexample for Lemma 9 (`lem:rho_monotonic`, `new_proof.tex:460`): without `0 ≤ β`,
monotonicity of `momentumSpectralRadius` in `η * lam ≤ 1` fails (`β = -2`, `η₁ * lam₁ = 0 < 1`
gives `2 = ρ(0) < 1 + √3 = ρ(1)`). -/
theorem lem_rho_monotonic_antitone_fails_without_beta_nonneg :
    ∃ η₁ lam₁ η₂ lam₂ β : ℝ, η₁ * lam₁ < η₂ * lam₂ ∧ η₂ * lam₂ ≤ 1 ∧
      momentumSpectralRadius η₁ β lam₁ < momentumSpectralRadius η₂ β lam₂ := by
  refine ⟨0, 1, 1, 1, -2, by norm_num, by norm_num, ?_⟩
  have h1 : momentumSpectralRadius 0 (-2) 1 = 2 := by
    rw [momentumSpectralRadius_def]
    split_ifs with h
    · rw [momentumDiscriminant_def,
        show (1 + (-2 : ℝ) - 0 * 1) ^ 2 - 4 * (-2) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · exfalso; dsimp [momentumDiscriminant] at h; norm_num at h
  have h2 : momentumSpectralRadius 1 (-2) 1 = 1 + Real.sqrt 3 := by
    rw [momentumSpectralRadius_def]
    split_ifs with h
    · rw [momentumDiscriminant_def,
        show (1 + (-2 : ℝ) - 1 * 1) ^ 2 - 4 * (-2) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        show |1 + (-2 : ℝ) - 1 * 1| = 2 by norm_num]
      ring
    · exfalso; dsimp [momentumDiscriminant] at h; norm_num at h
  rw [h1, h2]
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Counterexample for Lemma 10 (`lem:rho_eta_beta`, `new_proof.tex:504–516`): without
`β < 1`, at `η = 1 / 2`, `β = 4`, `lam = 1`, we have `0 < Δ` and `0 ≤ η * lam`, yet
`1 - η * lam / 2 - η * lam / (4 * (1 - √β)) < momentumSpectralRadius`. -/
theorem lem_rho_eta_beta_fails_without_beta_lt_one :
    ∃ η β lam : ℝ, 0 ≤ β ∧ 0 ≤ η * lam ∧ 0 < momentumDiscriminant η β lam ∧
      1 - η * lam / 2 - η * lam / (4 * (1 - Real.sqrt β)) <
        momentumSpectralRadius η β lam := by
  refine ⟨1 / 2, 4, 1, by norm_num, by norm_num, by dsimp [momentumDiscriminant]; norm_num, ?_⟩
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [momentumSpectralRadius_eq_real (by dsimp [momentumDiscriminant]; norm_num) (by norm_num), hs4]
  have hsqrt : (2 : ℝ) < Real.sqrt ((1 + 4 - (1 / 2 : ℝ) * 1) ^ 2 - 4 * 4) :=
    hs4.symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  linarith

/-- Counterexample for Lemma 10 (`lem:rho_eta_beta`, `new_proof.tex:504–516`): without
`0 ≤ η * lam`, at `η = -4`, `β = 1 / 4`, `lam = 1`, we have `0 ≤ β < 1` and `0 < Δ`, yet
`1 - η * lam / 2 - η * lam / (4 * (1 - √β)) < momentumSpectralRadius`. -/
theorem lem_rho_eta_beta_fails_without_eta_lam_nonneg :
    ∃ η β lam : ℝ, 0 ≤ β ∧ β < 1 ∧ 0 < momentumDiscriminant η β lam ∧
      1 - η * lam / 2 - η * lam / (4 * (1 - Real.sqrt β)) <
        momentumSpectralRadius η β lam := by
  refine ⟨-4, 1 / 4, 1, by norm_num, by norm_num, by dsimp [momentumDiscriminant]; norm_num, ?_⟩
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [momentumSpectralRadius_eq_real (by dsimp [momentumDiscriminant]; norm_num) (by norm_num), hs]
  have hsqrt : (5 : ℝ) < Real.sqrt ((1 + (1 / 4 : ℝ) - -4 * 1) ^ 2 - 4 * (1 / 4)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Counterexample for Lemma 10 (`lem:rho_eta_beta`, `new_proof.tex:504–516`): without
`η * lam ≤ 1 + β`, at `η = 4`, `β = 1 / 4`, `lam = 1`, we have `0 ≤ β < 1`, `0 ≤ η * lam`, and
`0 < Δ`, yet `1 - η * lam / 2 - η * lam / (4 * (1 - √β)) < momentumSpectralRadius`. -/
theorem lem_rho_eta_beta_fails_without_eta_lam_le_one_add_beta :
    ∃ η β lam : ℝ, 0 ≤ β ∧ β < 1 ∧ 0 ≤ η * lam ∧ 0 < momentumDiscriminant η β lam ∧
      1 - η * lam / 2 - η * lam / (4 * (1 - Real.sqrt β)) <
        momentumSpectralRadius η β lam := by
  refine ⟨4, 1 / 4, 1, by norm_num, by norm_num, by norm_num,
    by dsimp [momentumDiscriminant]; norm_num, ?_⟩
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [momentumSpectralRadius_def]
  split_ifs with h
  · rw [hs, momentumDiscriminant_def]
    have hsqrt : (0 : ℝ) ≤ Real.sqrt ((1 + (1 / 4 : ℝ) - 4 * 1) ^ 2 - 4 * (1 / 4)) :=
      Real.sqrt_nonneg _
    have habs : |(1 + (1 / 4 : ℝ) - 4 * 1)| = 11 / 4 := by norm_num
    linarith
  · exfalso; dsimp [momentumDiscriminant] at h; norm_num at h

end Papers.arxiv_2312_14567
