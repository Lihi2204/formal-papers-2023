module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PlasmaDispersion
public import Papers.arxiv_2305_06612.SpectralFunction

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Matrix $\mathbf{N}(\zeta)$ and Cauchy–Gaussian Reduction

This module evaluates the aligned eight-by-eight Green's integral matrix of the linearized Shakhov
model explicitly in terms of the plasma dispersion function $Z(\zeta)$ via the symmetric matrix
$\mathbf{N}(\zeta)$ and establishes the determinant reduction from `greenIntegralMatrix` to
`matrixN` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.matrixNOf`, `Papers.arxiv_2305_06612.matrixN`,
  `Papers.arxiv_2305_06612.matrixNPos`, `Papers.arxiv_2305_06612.matrixNNeg`: explicit
  $8 \times 8$ symmetric matrix $\mathbf{N}(\zeta)$ and its upper/lower entire continuations.
- `Papers.arxiv_2305_06612.alignedGreenMatrix_eq_smul_matrixN`,
  `Papers.arxiv_2305_06612.det_diagDr_mul_greenIntegralMatrix_sub_one_eq_matrixN`:
  Cauchy–Gaussian reduction of the aligned Green's integral matrix and its determinant.

## Source correspondence

Formalizes the matrix $\mathbf{N}(\zeta)$ evaluation in Subsection 4.2
of Florian Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the
Linearized Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter MeasureTheory Real WithLp
open scoped Matrix Topology

/-! ### 1. Explicit Matrix $\mathbf{N}(\zeta)$ and Cauchy–Gaussian Reduction -/

/-- Parametric $8 \times 8$ symmetric matrix $\mathbf{N}(\zeta)$ evaluated at an arbitrary
dispersion value `Zval : ℂ` and spectral variable `ζ : ℂ`. -/
def matrixNOf (Zval ζ : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of
    ![![Zval, 0, 0, ζ * Zval + 1,
        ζ / Real.sqrt 6 + (ζ ^ 2 - 1) * Zval / Real.sqrt 6, 0, 0,
        (ζ ^ 2 - 2) / Real.sqrt 10 + ζ * (ζ ^ 2 - 3) * Zval / Real.sqrt 10],
      ![0, Zval, 0, 0,
        0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0, 0],
      ![0, 0, Zval, 0,
        0, 0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0],
      ![ζ * Zval + 1, 0, 0, ζ + ζ ^ 2 * Zval,
        ζ ^ 2 / Real.sqrt 6 + (ζ ^ 2 - 1) * ζ * Zval / Real.sqrt 6, 0, 0,
        (ζ ^ 2 - 2) * ζ / Real.sqrt 10 + (ζ ^ 2 - 3) * ζ ^ 2 * Zval / Real.sqrt 10],
      ![ζ / Real.sqrt 6 + (ζ ^ 2 - 1) * Zval / Real.sqrt 6, 0, 0,
        ζ ^ 2 / Real.sqrt 6 + (ζ ^ 2 - 1) * ζ * Zval / Real.sqrt 6,
        (1 / 6 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 6 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 5) * Zval, 0, 0,
        (ζ ^ 4 - 3 * ζ ^ 2 + 6) / (2 * Real.sqrt 15) +
          ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval / (2 * Real.sqrt 15)],
      ![0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0, 0,
        0, (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval,
        0, 0],
      ![0, 0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0,
        0, 0, (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval,
        0],
      ![(ζ ^ 2 - 2) / Real.sqrt 10 + ζ * (ζ ^ 2 - 3) * Zval / Real.sqrt 10, 0, 0,
        (ζ ^ 2 - 2) * ζ / Real.sqrt 10 + (ζ ^ 2 - 3) * ζ ^ 2 * Zval / Real.sqrt 10,
        (ζ ^ 4 - 3 * ζ ^ 2 + 6) / (2 * Real.sqrt 15) +
          ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval / (2 * Real.sqrt 15), 0, 0,
        (1 / 10 : ℂ) * (ζ ^ 4 - 5 * ζ ^ 2 + 10) * ζ +
          (1 / 10 : ℂ) * (ζ ^ 4 - 6 * ζ ^ 2 + 13) * ζ ^ 2 * Zval]]

/-- Defining formula for `matrixNOf`. -/
theorem matrixNOf_def (Zval ζ : ℂ) :
    matrixNOf Zval ζ =
      Matrix.of
        ![![Zval, 0, 0, ζ * Zval + 1,
            ζ / Real.sqrt 6 + (ζ ^ 2 - 1) * Zval / Real.sqrt 6, 0, 0,
            (ζ ^ 2 - 2) / Real.sqrt 10 + ζ * (ζ ^ 2 - 3) * Zval / Real.sqrt 10],
          ![0, Zval, 0, 0,
            0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0, 0],
          ![0, 0, Zval, 0,
            0, 0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0],
          ![ζ * Zval + 1, 0, 0, ζ + ζ ^ 2 * Zval,
            ζ ^ 2 / Real.sqrt 6 + (ζ ^ 2 - 1) * ζ * Zval / Real.sqrt 6, 0, 0,
            (ζ ^ 2 - 2) * ζ / Real.sqrt 10 + (ζ ^ 2 - 3) * ζ ^ 2 * Zval / Real.sqrt 10],
          ![ζ / Real.sqrt 6 + (ζ ^ 2 - 1) * Zval / Real.sqrt 6, 0, 0,
            ζ ^ 2 / Real.sqrt 6 + (ζ ^ 2 - 1) * ζ * Zval / Real.sqrt 6,
            (1 / 6 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 6 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 5) * Zval, 0, 0,
            (ζ ^ 4 - 3 * ζ ^ 2 + 6) / (2 * Real.sqrt 15) +
              ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval / (2 * Real.sqrt 15)],
          ![0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0, 0,
            0, (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval,
            0, 0],
          ![0, 0, ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Zval / Real.sqrt 10, 0,
            0, 0, (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) + (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Zval,
            0],
          ![(ζ ^ 2 - 2) / Real.sqrt 10 + ζ * (ζ ^ 2 - 3) * Zval / Real.sqrt 10, 0, 0,
            (ζ ^ 2 - 2) * ζ / Real.sqrt 10 + (ζ ^ 2 - 3) * ζ ^ 2 * Zval / Real.sqrt 10,
            (ζ ^ 4 - 3 * ζ ^ 2 + 6) / (2 * Real.sqrt 15) +
              ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Zval / (2 * Real.sqrt 15), 0, 0,
            (1 / 10 : ℂ) * (ζ ^ 4 - 5 * ζ ^ 2 + 10) * ζ +
              (1 / 10 : ℂ) * (ζ ^ 4 - 6 * ζ ^ 2 + 13) * ζ ^ 2 * Zval]] := by
  unfold matrixNOf; rfl

/-- Symmetry of `matrixNOf Zval ζ` under transposition. -/
theorem matrixNOf_transpose (Zval ζ : ℂ) : (matrixNOf Zval ζ).transpose = matrixNOf Zval ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit $8 \times 8$ matrix $\mathbf{N}(\zeta)$ evaluated with `Complex.plasmaDispersion`. -/
def matrixN (ζ : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  matrixNOf (Complex.plasmaDispersion ζ) ζ

/-- Defining formula for `matrixN`. -/
theorem matrixN_def (ζ : ℂ) : matrixN ζ = matrixNOf (Complex.plasmaDispersion ζ) ζ := by
  unfold matrixN; rfl

/-- Symmetry of `matrixN ζ` under transposition. -/
theorem matrixN_transpose (ζ : ℂ) : (matrixN ζ).transpose = matrixN ζ := by
  rw [matrixN_def, matrixNOf_transpose]

/-- Entire upper-sheet continuation $\mathbf{N}_+(\zeta)$ evaluated with
`Complex.plasmaDispersionPos`. -/
def matrixNPos (ζ : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  matrixNOf (Complex.plasmaDispersionPos ζ) ζ

/-- Defining formula for `matrixNPos`. -/
theorem matrixNPos_def (ζ : ℂ) : matrixNPos ζ = matrixNOf (Complex.plasmaDispersionPos ζ) ζ := by
  unfold matrixNPos; rfl

/-- Entire lower-sheet continuation $\mathbf{N}_-(\zeta)$ evaluated with
`Complex.plasmaDispersionNeg`. -/
def matrixNNeg (ζ : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  matrixNOf (Complex.plasmaDispersionNeg ζ) ζ

/-- Defining formula for `matrixNNeg`. -/
theorem matrixNNeg_def (ζ : ℂ) : matrixNNeg ζ = matrixNOf (Complex.plasmaDispersionNeg ζ) ζ := by
  unfold matrixNNeg; rfl

/-- In the upper half-plane $\mathrm{Im}\,\zeta > 0$, `matrixN` coincides with `matrixNPos`. -/
theorem matrixN_eq_pos_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) : matrixN ζ = matrixNPos ζ := by
  rw [matrixN_def, matrixNPos_def, Complex.plasmaDispersion_eq_pos_of_im_pos hζ]

/-- In the lower half-plane $\mathrm{Im}\,\zeta < 0$, `matrixN` coincides with `matrixNNeg`. -/
theorem matrixN_eq_neg_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) : matrixN ζ = matrixNNeg ζ := by
  rw [matrixN_def, matrixNNeg_def, Complex.plasmaDispersion_eq_neg_of_im_neg hζ]

/-! #### Private Gaussian-moment and Cauchy–Gaussian reduction helpers -/

private lemma alignedGreenMatrix_transpose (κ : ℝ) (z : ℂ) :
    (alignedGreenMatrix κ z).transpose = alignedGreenMatrix κ z := by
  ext i j
  simp only [Matrix.transpose_apply, alignedGreenMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp only; ring)

private lemma im_div_I_mul_real (z : ℂ) (κ : ℝ) :
    (z / (Complex.I * (κ : ℂ))).im = -z.re / κ := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · have hEq : z / (Complex.I * (κ : ℂ)) = (-Complex.I * z) / (κ : ℂ) := by
      have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
      field_simp [Complex.I_ne_zero, hκC]
      ring_nf
      simp
    rw [hEq, Complex.div_ofReal_im]
    simp

private lemma one_div_sqrt_two_pi_mul_gauss (n : ℕ) :
    (1 / Real.sqrt (2 * Real.pi) : ℝ) * (∫ w : ℝ, w ^ n * Real.exp (-w ^ 2 / 2)) =
      ∫ w : ℝ, gaussDensity1D w * w ^ n := by
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [gaussDensity1D_def, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity)]
  ring

private lemma integrable_pow_mul_gauss_div_sub {ζ : ℂ} (hζ : ζ.im ≠ 0) (n : ℕ) :
    Integrable (fun w : ℝ ↦
      (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) := by
  have him : 0 < |ζ.im| := abs_pos.mpr hζ
  have hsub_ne : ∀ w : ℝ, (w : ℂ) - ζ ≠ 0 := fun w h ↦ by
    have := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub] at this
    exact hζ (neg_eq_zero.mp this)
  have hnorm_ge : ∀ w : ℝ, |ζ.im| ≤ ‖(w : ℂ) - ζ‖ := fun w ↦ by
    simpa [abs_neg] using Complex.abs_im_le_norm ((w : ℂ) - ζ)
  have hbase : Integrable (fun w : ℝ ↦ w ^ n * Real.exp (-w ^ 2 / 2)) := by
    have h := (integrable_gaussDensity1D_mul_pow n).const_mul (Real.sqrt (2 * Real.pi))
    refine h.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [gaussDensity1D_def, Real.sqrt_eq_rpow,
      show (2 * Real.pi) ^ (1 / 2 : ℝ) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-w ^ 2 / 2) * w ^ n) =
        ((2 * Real.pi) ^ (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
          (w ^ n * Real.exp (-w ^ 2 / 2)) by ring,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi)]
    norm_num
  have hcont : Continuous (fun w : ℝ ↦
      (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) :=
    Continuous.div (by fun_prop) (by fun_prop) hsub_ne
  refine (hbase.norm.const_mul |ζ.im|⁻¹).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [show (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) = ((w ^ n * Real.exp (-w ^ 2 / 2) : ℝ) : ℂ)
      by push_cast; rfl,
    norm_div, Complex.norm_real, Real.norm_eq_abs, mul_comm |ζ.im|⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) him (hnorm_ge w)

private lemma cauchyGauss_poly {ζ : ℂ} (hζ : ζ.im ≠ 0) (c0 c1 c2 c3 c4 c5 c6 : ℂ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
      (∫ w : ℝ, (c0 + c1 * (w : ℂ) + c2 * (w : ℂ) ^ 2 + c3 * (w : ℂ) ^ 3 +
          c4 * (w : ℂ) ^ 4 + c5 * (w : ℂ) ^ 5 + c6 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
      (c0 + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3 + c4 * ζ ^ 4 + c5 * ζ ^ 5 + c6 * ζ ^ 6) *
          Complex.plasmaDispersion ζ +
        (c1 + c2 * ζ + c3 * (ζ ^ 2 + 1) + c4 * (ζ ^ 3 + ζ) +
          c5 * (ζ ^ 4 + ζ ^ 2 + 3) + c6 * (ζ ^ 5 + ζ ^ 3 + 3 * ζ)) := by
  let g : ℕ → ℝ → ℂ := fun n w ↦ (w : ℂ) ^ n * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)
  let t : Fin 7 → ℝ → ℂ
    | 0, w => c0 * g 0 w
    | 1, w => c1 * g 1 w
    | 2, w => c2 * g 2 w
    | 3, w => c3 * g 3 w
    | 4, w => c4 * g 4 w
    | 5, w => c5 * g 5 w
    | 6, w => c6 * g 6 w
  have hfun : (fun w : ℝ ↦ (c0 + c1 * (w : ℂ) + c2 * (w : ℂ) ^ 2 + c3 * (w : ℂ) ^ 3 +
        c4 * (w : ℂ) ^ 4 + c5 * (w : ℂ) ^ 5 + c6 * (w : ℂ) ^ 6) *
        (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
      fun w : ℝ ↦ ∑ k : Fin 7, t k w := by
    ext w
    rw [Fin.sum_univ_seven]
    dsimp only [t, g]
    ring
  have hi : ∀ n : ℕ, Integrable (g n) := fun n ↦ integrable_pow_mul_gauss_div_sub hζ n
  have hti : ∀ k : Fin 7, Integrable (t k) := fun k ↦ by
    fin_cases k <;> exact (hi _).const_mul _
  rw [hfun, integral_finsetSum Finset.univ fun k _ ↦ hti k, Fin.sum_univ_seven]
  dsimp only [t]
  simp only [integral_const_mul, mul_add]
  have hI : ∀ n : ℕ,
      (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ w : ℝ, g n w =
        ζ ^ n * Complex.plasmaDispersion ζ +
          ∑ j ∈ Finset.range n,
            ((∫ w : ℝ, gaussDensity1D w * w ^ (n - 1 - j) : ℝ) : ℂ) * ζ ^ j := fun n ↦ by
    have hbase := Complex.integral_pow_mul_gauss_div_sub hζ n
    simp only [g]
    rw [show (1 / Real.sqrt (2 * Real.pi) : ℂ) = 1 / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) from
        rfl,
      hbase]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div_sqrt_two_pi_mul_gauss (n - 1 - j)]
  have hm0 : (∫ w : ℝ, gaussDensity1D w * w ^ 0) = 1 := by simp [integral_gaussDensity1D]
  have hm1 : (∫ w : ℝ, gaussDensity1D w * w ^ 1) = 0 := by simp
  rw [mul_left_comm _ c0, hI 0, mul_left_comm _ c1, hI 1, mul_left_comm _ c2, hI 2,
    mul_left_comm _ c3, hI 3, mul_left_comm _ c4, hI 4, mul_left_comm _ c5, hI 5,
    mul_left_comm _ c6, hI 6]
  simp only [Finset.sum_range_zero, Finset.sum_range_succ, Nat.reduceSub, hm0, hm1,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_three,
    integral_gaussDensity1D_mul_pow_four, integral_gaussDensity1D_mul_pow_five]
  push_cast
  ring

private def perpInt (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u : Fin 2 → ℝ, gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)

private lemma perpInt_monomial (a b : ℕ) :
    perpInt (fun x y ↦ x ^ a * y ^ b) =
      (∫ x : ℝ, gaussDensity1D x * x ^ a) * (∫ y : ℝ, gaussDensity1D y * y ^ b) := by
  unfold perpInt
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ a * u 1 ^ b)) =
      fun u : Fin 2 → ℝ ↦
        ∏ k : Fin 2, gaussDensity1D (u k) * u k ^ (if k = 0 then a else b) := by
    ext u
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, h10]
    ring
  rw [heq, integral_fintype_prod_volume_eq_prod
    (fun k x ↦ gaussDensity1D x * x ^ (if k = (0 : Fin 2) then a else b)), Fin.prod_univ_two]
  simp

private lemma integrable_perpInt_monomial (a b : ℕ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ a * u 1 ^ b)) volume := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have heq : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ a * u 1 ^ b)) =
      fun u : Fin 2 → ℝ ↦
        ∏ k : Fin 2, gaussDensity1D (u k) * u k ^ (if k = 0 then a else b) := by
    ext u
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, h10]
    ring
  rw [heq]
  exact Integrable.fintype_prod (f := fun k x ↦ gaussDensity1D x *
      x ^ (if k = (0 : Fin 2) then a else b))
    fun k ↦ integrable_gaussDensity1D_mul_pow _

private lemma perpInt_odd_first {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f (-x) y = -f x y) :
    perpInt f = 0 := by
  unfold perpInt
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun k : Fin 2 ↦
      if k = 0 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_pi fun k : Fin 2 ↦ by
      fin_cases k
      · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
      · exact MeasurePreserving.id volume
  have hcomp := hmp.integral_comp'
    (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1))
  have heq : (fun u : Fin 2 → ℝ ↦
        gaussDensity1D (e u 0) * gaussDensity1D (e u 1) * f (e u 0) (e u 1)) =
      fun u : Fin 2 → ℝ ↦ -(gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)) := by
    ext u
    have he0 : e u 0 = -u 0 := rfl
    have he1 : e u 1 = u 1 := rfl
    rw [he0, he1, gaussDensity1D_neg, hf, mul_neg]
  rw [heq, integral_neg] at hcomp
  linarith

private lemma perpInt_odd_second {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x (-y) = -f x y) :
    perpInt f = 0 := by
  unfold perpInt
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrRight fun k : Fin 2 ↦
      if k = 1 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_pi fun k : Fin 2 ↦ by
      fin_cases k
      · exact MeasurePreserving.id volume
      · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hcomp := hmp.integral_comp'
    (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1))
  have heq : (fun u : Fin 2 → ℝ ↦
        gaussDensity1D (e u 0) * gaussDensity1D (e u 1) * f (e u 0) (e u 1)) =
      fun u : Fin 2 → ℝ ↦ -(gaussDensity1D (u 0) * gaussDensity1D (u 1) * f (u 0) (u 1)) := by
    ext u
    have he0 : e u 0 = u 0 := rfl
    have he1 : e u 1 = -u 1 := rfl
    rw [he0, he1, gaussDensity1D_neg, hf, mul_neg]
  rw [heq, integral_neg] at hcomp
  linarith

private lemma perpInt_monomial_quad (a b : ℕ) (c₀ c₁ c₂ : ℝ) :
    perpInt (fun x y ↦
        x ^ a * y ^ b * (c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2)) =
      c₀ * ((∫ t : ℝ, gaussDensity1D t * t ^ a) * (∫ t : ℝ, gaussDensity1D t * t ^ b)) +
        c₁ * ((∫ t : ℝ, gaussDensity1D t * t ^ (a + 2)) *
          (∫ t : ℝ, gaussDensity1D t * t ^ b)) +
        c₁ * ((∫ t : ℝ, gaussDensity1D t * t ^ a) *
          (∫ t : ℝ, gaussDensity1D t * t ^ (b + 2))) +
        c₂ * ((∫ t : ℝ, gaussDensity1D t * t ^ (a + 4)) *
          (∫ t : ℝ, gaussDensity1D t * t ^ b)) +
        (2 * c₂) * ((∫ t : ℝ, gaussDensity1D t * t ^ (a + 2)) *
          (∫ t : ℝ, gaussDensity1D t * t ^ (b + 2))) +
        c₂ * ((∫ t : ℝ, gaussDensity1D t * t ^ a) *
          (∫ t : ℝ, gaussDensity1D t * t ^ (b + 4))) := by
  let t : Fin 6 → (Fin 2 → ℝ) → ℝ
    | 0, u => c₀ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ a * u 1 ^ b))
    | 1, u => c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ (a + 2) * u 1 ^ b))
    | 2, u => c₁ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ a * u 1 ^ (b + 2)))
    | 3, u => c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ (a + 4) * u 1 ^ b))
    | 4, u =>
        (2 * c₂) * (gaussDensity1D (u 0) * gaussDensity1D (u 1) *
          (u 0 ^ (a + 2) * u 1 ^ (b + 2)))
    | 5, u => c₂ * (gaussDensity1D (u 0) * gaussDensity1D (u 1) * (u 0 ^ a * u 1 ^ (b + 4)))
  have hexp : (fun u : Fin 2 → ℝ ↦ gaussDensity1D (u 0) * gaussDensity1D (u 1) *
        (u 0 ^ a * u 1 ^ b * (c₀ + c₁ * (u 0 ^ 2 + u 1 ^ 2) + c₂ * (u 0 ^ 2 + u 1 ^ 2) ^ 2))) =
      fun u ↦ ∑ k : Fin 6, t k u := by
    ext u
    rw [Fin.sum_univ_six]
    change _ = t 0 u + t 1 u + t 2 u + t 3 u + t 4 u + t 5 u
    dsimp only [t]
    simp only [pow_add]
    ring
  unfold perpInt
  rw [hexp, integral_finsetSum Finset.univ fun k _ ↦ by
    fin_cases k <;> exact (integrable_perpInt_monomial _ _).const_mul _]
  rw [Fin.sum_univ_six]
  dsimp only [t]
  simp only [integral_const_mul]
  change c₀ * perpInt (fun x y ↦ x ^ a * y ^ b) + c₁ * perpInt (fun x y ↦ x ^ (a + 2) * y ^ b) +
      c₁ * perpInt (fun x y ↦ x ^ a * y ^ (b + 2)) +
      c₂ * perpInt (fun x y ↦ x ^ (a + 4) * y ^ b) +
      (2 * c₂) * perpInt (fun x y ↦ x ^ (a + 2) * y ^ (b + 2)) +
      c₂ * perpInt (fun x y ↦ x ^ a * y ^ (b + 4)) = _
  simp_rw [perpInt_monomial]

private lemma perpInt_quad (c₀ c₁ c₂ : ℝ) :
    perpInt (fun x y ↦ c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2) =
      c₀ + 2 * c₁ + 8 * c₂ := by
  have h := perpInt_monomial_quad 0 0 c₀ c₁ c₂
  simp only [pow_zero, one_mul, mul_one, zero_add, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four] at h
  linarith

private lemma perpInt_x_sq_quad (c₀ c₁ c₂ : ℝ) :
    perpInt (fun x y ↦ x ^ 2 * (c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2)) =
      c₀ + 4 * c₁ + 24 * c₂ := by
  have h := perpInt_monomial_quad 2 0 c₀ c₁ c₂
  simp only [pow_zero, mul_one, zero_add, Nat.reduceAdd, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four,
    integral_gaussDensity1D_mul_pow_six] at h
  linarith

private lemma perpInt_y_sq_quad (c₀ c₁ c₂ : ℝ) :
    perpInt (fun x y ↦ y ^ 2 * (c₀ + c₁ * (x ^ 2 + y ^ 2) + c₂ * (x ^ 2 + y ^ 2) ^ 2)) =
      c₀ + 4 * c₁ + 24 * c₂ := by
  have h := perpInt_monomial_quad 0 2 c₀ c₁ c₂
  simp only [pow_zero, one_mul, mul_one, zero_add, Nat.reduceAdd, integral_gaussDensity1D,
    integral_gaussDensity1D_mul_sq, integral_gaussDensity1D_mul_pow_four,
    integral_gaussDensity1D_mul_pow_six] at h
  linarith

private lemma sqrt_six_mul_sqrt_ten : Real.sqrt 6 * Real.sqrt 10 = 2 * Real.sqrt 15 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
    show (6 : ℝ) * 10 = 2 ^ 2 * 15 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]

private def vec3 (x y w : ℝ) : VelSpace :=
  toLp 2 ![x, y, w]

private lemma vec3_norm_sq (x y w : ℝ) : ‖vec3 x y w‖ ^ 2 = x ^ 2 + y ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private lemma integrable_aligned_entry (κ : ℝ) {z : ℂ} (hz : z.re ≠ 0) (i j : Fin 8) :
    Integrable (fun v : VelSpace ↦
      (shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z)) velMeasure := by
  have hm := (memLp_shakhovBasisFun i).integrable_mul (memLp_shakhovBasisFun j)
  have hsub : ∀ v : VelSpace, Complex.I * (κ : ℂ) * (v 2 : ℂ) - z ≠ 0 := fun v h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, zero_sub] at hre
    exact hz (neg_eq_zero.mp hre)
  have hle : ∀ v : VelSpace, |z.re| ≤ ‖Complex.I * (κ : ℂ) * (v 2 : ℂ) - z‖ := fun v ↦ by
    simpa [abs_neg] using Complex.abs_re_le_norm (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z)
  have hcont : Continuous (fun v : VelSpace ↦
      (shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z)) := by
    refine Continuous.div ?_ ?_ hsub
    · exact (Complex.continuous_ofReal.comp (continuous_shakhovBasisFun i)).mul
        (Complex.continuous_ofReal.comp (continuous_shakhovBasisFun j))
    · have hw2 : Continuous (fun v : VelSpace ↦ v 2) := PiLp.continuous_apply 2 _ 2
      fun_prop
  refine (hm.norm.const_mul |z.re|⁻¹).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [norm_div, mul_comm |z.re|⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hz) (hle v)

private lemma vec3_apply (x y w : ℝ) :
    vec3 x y w 0 = x ∧ vec3 x y w 1 = y ∧ vec3 x y w 2 = w :=
  ⟨rfl, rfl, rfl⟩

private lemma alignedGreenMatrix_apply_eq_oneD {κ : ℝ} (hκ : κ ≠ 0) {z : ℂ} (hz : z.re ≠ 0)
    (i j : Fin 8) (P : ℝ → ℝ)
    (hP : ∀ w : ℝ, perpInt (fun x y ↦ shakhovBasisFun i (vec3 x y w) *
        shakhovBasisFun j (vec3 x y w)) = P w) :
    alignedGreenMatrix κ z i j =
      (Complex.I * (κ : ℂ))⁻¹ *
        ((1 / Real.sqrt (2 * Real.pi) : ℂ) *
          ∫ w : ℝ, (P w : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
            ((w : ℂ) - z / (Complex.I * (κ : ℂ)))) := by
  let g : VelSpace → ℂ := fun v ↦
    (gaussDensity3D v : ℂ) *
      ((shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z))
  have hg_int : Integrable g volume := by
    have h := (integrable_velMeasure_iff
      (fun v : VelSpace ↦ (shakhovBasisFun i v : ℂ) * (shakhovBasisFun j v : ℂ) /
        (Complex.I * (κ : ℂ) * (v 2 : ℂ) - z))).mp
      (integrable_aligned_entry κ hz i j)
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ Complex.real_smul)
  have hpi_int : Integrable (fun x : Fin 3 → ℝ ↦ g (toLp 2 x)) volume :=
    (integrable_velSpace_iff_pi g).mp hg_int
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have hprod_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ g (toLp 2 (e.symm p)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpi_int
  have hsymm_eq : ∀ (w : ℝ) (u : Fin 2 → ℝ), toLp 2 (e.symm (w, u)) = vec3 (u 0) (u 1) w := by
    intro w u
    ext k
    change Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) 2 w u k = vec3 (u 0) (u 1) w k
    fin_cases k
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 w u 0
    · exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 w u 1
    · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 2 w u
  rw [alignedGreenMatrix_apply, integral_velMeasure_complex, integral_velSpace_eq_pi,
    ← hmp.symm.integral_comp' (fun x : Fin 3 → ℝ ↦ g (toLp 2 x)),
    show (volume : Measure (ℝ × (Fin 2 → ℝ))) =
      (volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)) from rfl,
    MeasureTheory.integral_prod _ hprod_int]
  have hinner : ∀ w : ℝ,
      (∫ u : Fin 2 → ℝ, g (toLp 2 (e.symm (w, u)))) =
        ((Complex.I * (κ : ℂ))⁻¹ * (1 / Real.sqrt (2 * Real.pi) : ℂ)) *
          ((P w : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
            ((w : ℂ) - z / (Complex.I * (κ : ℂ)))) := fun w ↦ by
    have hrew : (fun u : Fin 2 → ℝ ↦ g (toLp 2 (e.symm (w, u)))) =
        fun u : Fin 2 → ℝ ↦
          ((gaussDensity1D (u 0) * gaussDensity1D (u 1) *
              (shakhovBasisFun i (vec3 (u 0) (u 1) w) *
                shakhovBasisFun j (vec3 (u 0) (u 1) w)) : ℝ) : ℂ) *
            ((gaussDensity1D w : ℂ) / (Complex.I * (κ : ℂ) * (w : ℂ) - z)) := by
      ext u
      dsimp only [g]
      have he2 : e.symm (w, u) 2 = w :=
        Fin.insertNth_apply_same (α := fun _ : Fin 3 ↦ ℝ) 2 w u
      rw [hsymm_eq, he2, gaussDensity3D_eq_prod, Fin.prod_univ_three,
        (vec3_apply (u 0) (u 1) w).1, (vec3_apply (u 0) (u 1) w).2.1,
        (vec3_apply (u 0) (u 1) w).2.2]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall (congr_fun hrew)),
      MeasureTheory.integral_mul_const, integral_complex_ofReal]
    change (perpInt (fun x y ↦ shakhovBasisFun i (vec3 x y w) *
        shakhovBasisFun j (vec3 x y w)) : ℂ) *
      ((gaussDensity1D w : ℂ) / (Complex.I * (κ : ℂ) * (w : ℂ) - z)) = _
    rw [hP w, gaussDensity1D_def, Real.sqrt_eq_rpow,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← one_div]
    push_cast
    have hden : Complex.I * (κ : ℂ) * (w : ℂ) - z =
        Complex.I * (κ : ℂ) * ((w : ℂ) - z / (Complex.I * (κ : ℂ))) := by
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hκ]
    rw [hden]
    have hpiC : (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hκ, hpiC]
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul, mul_assoc]

private lemma shakhovBasisFun_vec3 (x y w : ℝ) :
    shakhovBasisFun 0 (vec3 x y w) = 1 ∧
    shakhovBasisFun 1 (vec3 x y w) = x ∧
    shakhovBasisFun 2 (vec3 x y w) = y ∧
    shakhovBasisFun 3 (vec3 x y w) = w ∧
    shakhovBasisFun 4 (vec3 x y w) = (x ^ 2 + y ^ 2 + w ^ 2 - 3) / Real.sqrt 6 ∧
    shakhovBasisFun 5 (vec3 x y w) = x * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 ∧
    shakhovBasisFun 6 (vec3 x y w) = y * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 ∧
    shakhovBasisFun 7 (vec3 x y w) = w * (x ^ 2 + y ^ 2 + w ^ 2 - 5) / Real.sqrt 10 :=
  ⟨shakhovBasisFun_zero _, shakhovBasisFun_one _, shakhovBasisFun_two _,
    shakhovBasisFun_three _, by rw [shakhovBasisFun_four, vec3_norm_sq],
    by rw [shakhovBasisFun_five, vec3_norm_sq]; rfl,
    by rw [shakhovBasisFun_six, vec3_norm_sq]; rfl,
    by rw [shakhovBasisFun_seven, vec3_norm_sq]; rfl⟩

private lemma shakhovBasisFun_vec3_neg_x (i : Fin 8) (x y w : ℝ) :
    shakhovBasisFun i (vec3 (-x) y w) =
      (if i = 1 ∨ i = 5 then -1 else 1) * shakhovBasisFun i (vec3 x y w) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := shakhovBasisFun_vec3 (-x) y w
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := shakhovBasisFun_vec3 x y w
  fin_cases i
  · simp [h0, g0]
  · simp [h1, g1]
  · simp [h2, g2]
  · simp [h3, g3]
  · simp [h4, g4]
  · simp [h5, g5]; ring
  · simp [h6, g6]
  · simp [h7, g7]

private lemma shakhovBasisFun_vec3_neg_y (i : Fin 8) (x y w : ℝ) :
    shakhovBasisFun i (vec3 x (-y) w) =
      (if i = 2 ∨ i = 6 then -1 else 1) * shakhovBasisFun i (vec3 x y w) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := shakhovBasisFun_vec3 x (-y) w
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := shakhovBasisFun_vec3 x y w
  fin_cases i
  · simp [h0, g0]
  · simp [h1, g1]
  · simp [h2, g2]
  · simp [h3, g3]
  · simp [h4, g4]
  · simp [h5, g5]
  · simp [h6, g6]; ring
  · simp [h7, g7]

private lemma perpInt_odd_x_of_parity {i j : Fin 8}
    (hodd : (i = 1 ∨ i = 5) ≠ (j = 1 ∨ j = 5)) (w : ℝ) :
    perpInt (fun x y ↦ shakhovBasisFun i (vec3 x y w) * shakhovBasisFun j (vec3 x y w)) = 0 := by
  refine perpInt_odd_first fun x y ↦ ?_
  rw [shakhovBasisFun_vec3_neg_x i, shakhovBasisFun_vec3_neg_x j]
  by_cases hi : i = 1 ∨ i = 5 <;> by_cases hj : j = 1 ∨ j = 5
  · exact absurd (propext (iff_of_true hi hj)) hodd
  · simp only [hi, hj, ↓reduceIte]; ring
  · simp only [hi, hj, ↓reduceIte]; ring
  · exact absurd (propext (iff_of_false hi hj)) hodd

private lemma perpInt_odd_y_of_parity {i j : Fin 8}
    (hodd : (i = 2 ∨ i = 6) ≠ (j = 2 ∨ j = 6)) (w : ℝ) :
    perpInt (fun x y ↦ shakhovBasisFun i (vec3 x y w) * shakhovBasisFun j (vec3 x y w)) = 0 := by
  refine perpInt_odd_second fun x y ↦ ?_
  rw [shakhovBasisFun_vec3_neg_y i, shakhovBasisFun_vec3_neg_y j]
  by_cases hi : i = 2 ∨ i = 6 <;> by_cases hj : j = 2 ∨ j = 6
  · exact absurd (propext (iff_of_true hi hj)) hodd
  · simp only [hi, hj, ↓reduceIte]; ring
  · simp only [hi, hj, ↓reduceIte]; ring
  · exact absurd (propext (iff_of_false hi hj)) hodd

private lemma matrixN_eq_zero_of_odd_x {ζ : ℂ} {i j : Fin 8}
    (hox : (i = 1 ∨ i = 5) ≠ (j = 1 ∨ j = 5)) : matrixN ζ i j = 0 := by
  rw [matrixN_def, matrixNOf_def]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd (propext (by decide)) hox
    | rfl

private lemma matrixN_eq_zero_of_odd_y {ζ : ℂ} {i j : Fin 8}
    (hoy : (i = 2 ∨ i = 6) ≠ (j = 2 ∨ j = 6)) : matrixN ζ i j = 0 := by
  rw [matrixN_def, matrixNOf_def]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd (propext (by decide)) hoy
    | rfl

private lemma alignedGreenMatrix_apply_eq_matrixN_of_le {κ : ℝ} (hκ : κ ≠ 0) {z : ℂ}
    (hz : z.re ≠ 0) (i j : Fin 8) (hij : i ≤ j) :
    alignedGreenMatrix κ z i j =
      (Complex.I * (κ : ℂ))⁻¹ * matrixN (z / (Complex.I * (κ : ℂ))) i j := by
  set ζ : ℂ := z / (Complex.I * (κ : ℂ))
  have hζ : ζ.im ≠ 0 := by
    rw [im_div_I_mul_real]
    exact div_ne_zero (neg_ne_zero.mpr hz) hκ
  have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hs610 : Real.sqrt 6 * Real.sqrt 10 = 2 * Real.sqrt 15 := sqrt_six_mul_sqrt_ten
  by_cases hox : (i = 1 ∨ i = 5) ≠ (j = 1 ∨ j = 5)
  · rw [alignedGreenMatrix_apply_eq_oneD hκ hz i j (fun _ ↦ 0) (perpInt_odd_x_of_parity hox),
      matrixN_eq_zero_of_odd_x hox]
    simp only [Complex.ofReal_zero, zero_mul, zero_div, integral_zero, mul_zero]
  by_cases hoy : (i = 2 ∨ i = 6) ≠ (j = 2 ∨ j = 6)
  · rw [alignedGreenMatrix_apply_eq_oneD hκ hz i j (fun _ ↦ 0) (perpInt_odd_y_of_parity hoy),
      matrixN_eq_zero_of_odd_y hoy]
    simp only [Complex.ofReal_zero, zero_mul, zero_div, integral_zero, mul_zero]
  fin_cases i <;> fin_cases j <;>
    try (first
      | exact absurd hij (by dsimp; decide)
      | exact absurd (Eq.to_iff (not_not.mp hox)) (by dsimp; decide)
      | exact absurd (Eq.to_iff (not_not.mp hoy)) (by dsimp; decide))
  -- (0, 0)
  · change alignedGreenMatrix κ z 0 0 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 0 0
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 0 0 (fun _ ↦ 1) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad 1 0 0).trans (by ring))]
    have hc := cauchyGauss_poly hζ 1 0 0 0 0 0 0
    rw [show (∫ w : ℝ, ((1 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (1 + 0 * (w : ℂ) + 0 * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 0 0 = Complex.plasmaDispersion ζ from rfl]
    ring
  -- (0, 3)
  · change alignedGreenMatrix κ z 0 3 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 0 3
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 0 3 (fun w ↦ w) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad w 0 0).trans (by ring))]
    have hc := cauchyGauss_poly hζ 0 1 0 0 0 0 0
    rw [show (∫ w : ℝ, (w : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + 1 * (w : ℂ) + 0 * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring), hc,
      show matrixN ζ 0 3 = ζ * Complex.plasmaDispersion ζ + 1 from rfl]
    ring
  -- (0, 4)
  · change alignedGreenMatrix κ z 0 4 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 0 4
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 0 4 (fun w ↦ (w ^ 2 - 1) / Real.sqrt 6) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad ((w ^ 2 - 3) / Real.sqrt 6) ((Real.sqrt 6)⁻¹) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ (-(1 / (Real.sqrt 6 : ℂ))) 0 (1 / (Real.sqrt 6 : ℂ)) 0 0 0 0
    rw [show (∫ w : ℝ, (((w ^ 2 - 1) / Real.sqrt 6 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (-(1 / (Real.sqrt 6 : ℂ)) + 0 * (w : ℂ) + (1 / (Real.sqrt 6 : ℂ)) * (w : ℂ) ^ 2 +
          0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 0 4 =
        ζ / Real.sqrt 6 + (ζ ^ 2 - 1) * Complex.plasmaDispersion ζ / Real.sqrt 6 from rfl]
    ring
  -- (0, 7)
  · change alignedGreenMatrix κ z 0 7 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 0 7
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 0 7 (fun w ↦ w * (w ^ 2 - 3) / Real.sqrt 10) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad (w * (w ^ 2 - 5) / Real.sqrt 10) (w / Real.sqrt 10) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ 0 (-(3 / (Real.sqrt 10 : ℂ))) 0 (1 / (Real.sqrt 10 : ℂ)) 0 0 0
    rw [show (∫ w : ℝ, ((w * (w ^ 2 - 3) / Real.sqrt 10 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + -(3 / (Real.sqrt 10 : ℂ)) * (w : ℂ) + 0 * (w : ℂ) ^ 2 +
          (1 / (Real.sqrt 10 : ℂ)) * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 +
          0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 0 7 = (ζ ^ 2 - 2) / Real.sqrt 10 +
        ζ * (ζ ^ 2 - 3) * Complex.plasmaDispersion ζ / Real.sqrt 10 from rfl]
    ring
  -- (1, 1)
  · change alignedGreenMatrix κ z 1 1 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 1 1
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 1 1 (fun _ ↦ 1) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_x_sq_quad 1 0 0).trans (by ring))]
    have hc := cauchyGauss_poly hζ 1 0 0 0 0 0 0
    rw [show (∫ w : ℝ, ((1 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (1 + 0 * (w : ℂ) + 0 * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 1 1 = Complex.plasmaDispersion ζ from rfl]
    ring
  -- (1, 5)
  · change alignedGreenMatrix κ z 1 5 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 1 5
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 1 5 (fun w ↦ (w ^ 2 - 1) / Real.sqrt 10) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_x_sq_quad ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ (-(1 / (Real.sqrt 10 : ℂ))) 0 (1 / (Real.sqrt 10 : ℂ)) 0 0 0 0
    rw [show (∫ w : ℝ, (((w ^ 2 - 1) / Real.sqrt 10 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (-(1 / (Real.sqrt 10 : ℂ)) + 0 * (w : ℂ) + (1 / (Real.sqrt 10 : ℂ)) * (w : ℂ) ^ 2 +
          0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 1 5 =
        ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Complex.plasmaDispersion ζ / Real.sqrt 10 from rfl]
    ring
  -- (2, 2)
  · change alignedGreenMatrix κ z 2 2 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 2 2
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 2 2 (fun _ ↦ 1) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_y_sq_quad 1 0 0).trans (by ring))]
    have hc := cauchyGauss_poly hζ 1 0 0 0 0 0 0
    rw [show (∫ w : ℝ, ((1 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (1 + 0 * (w : ℂ) + 0 * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 2 2 = Complex.plasmaDispersion ζ from rfl]
    ring
  -- (2, 6)
  · change alignedGreenMatrix κ z 2 6 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 2 6
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 2 6 (fun w ↦ (w ^ 2 - 1) / Real.sqrt 10) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_y_sq_quad ((w ^ 2 - 5) / Real.sqrt 10) ((Real.sqrt 10)⁻¹) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ (-(1 / (Real.sqrt 10 : ℂ))) 0 (1 / (Real.sqrt 10 : ℂ)) 0 0 0 0
    rw [show (∫ w : ℝ, (((w ^ 2 - 1) / Real.sqrt 10 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (-(1 / (Real.sqrt 10 : ℂ)) + 0 * (w : ℂ) + (1 / (Real.sqrt 10 : ℂ)) * (w : ℂ) ^ 2 +
          0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 2 6 =
        ζ / Real.sqrt 10 + (ζ ^ 2 - 1) * Complex.plasmaDispersion ζ / Real.sqrt 10 from rfl]
    ring
  -- (3, 3)
  · change alignedGreenMatrix κ z 3 3 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 3 3
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 3 3 (fun w ↦ w ^ 2) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad (w ^ 2) 0 0).trans (by ring))]
    have hc := cauchyGauss_poly hζ 0 0 1 0 0 0 0
    rw [show (∫ w : ℝ, ((w ^ 2 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + 0 * (w : ℂ) + 1 * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 3 3 = ζ + ζ ^ 2 * Complex.plasmaDispersion ζ from rfl]
    ring
  -- (3, 4)
  · change alignedGreenMatrix κ z 3 4 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 3 4
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 3 4 (fun w ↦ w * (w ^ 2 - 1) / Real.sqrt 6) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad (w * (w ^ 2 - 3) / Real.sqrt 6) (w / Real.sqrt 6) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ 0 (-(1 / (Real.sqrt 6 : ℂ))) 0 (1 / (Real.sqrt 6 : ℂ)) 0 0 0
    rw [show (∫ w : ℝ, ((w * (w ^ 2 - 1) / Real.sqrt 6 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + -(1 / (Real.sqrt 6 : ℂ)) * (w : ℂ) + 0 * (w : ℂ) ^ 2 +
          (1 / (Real.sqrt 6 : ℂ)) * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 +
          0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 3 4 = ζ ^ 2 / Real.sqrt 6 +
        (ζ ^ 2 - 1) * ζ * Complex.plasmaDispersion ζ / Real.sqrt 6 from rfl]
    ring
  -- (3, 7)
  · change alignedGreenMatrix κ z 3 7 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 3 7
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 3 7
      (fun w ↦ w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10) fun w ↦
      (congr_arg perpInt (by ext x y; simp only [shakhovBasisFun_vec3]; ring)).trans
        ((perpInt_quad (w ^ 2 * (w ^ 2 - 5) / Real.sqrt 10) (w ^ 2 / Real.sqrt 10) 0).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ 0 0 (-(3 / (Real.sqrt 10 : ℂ))) 0 (1 / (Real.sqrt 10 : ℂ)) 0 0
    rw [show (∫ w : ℝ, ((w ^ 2 * (w ^ 2 - 3) / Real.sqrt 10 : ℝ) : ℂ) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + 0 * (w : ℂ) + -(3 / (Real.sqrt 10 : ℂ)) * (w : ℂ) ^ 2 +
          0 * (w : ℂ) ^ 3 + (1 / (Real.sqrt 10 : ℂ)) * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 +
          0 * (w : ℂ) ^ 6) * (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 3 7 = (ζ ^ 2 - 2) * ζ / Real.sqrt 10 +
        (ζ ^ 2 - 3) * ζ ^ 2 * Complex.plasmaDispersion ζ / Real.sqrt 10 from rfl]
    ring
  -- (4, 4)
  · change alignedGreenMatrix κ z 4 4 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 4 4
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 4 4
      (fun w ↦ (w ^ 4 - 2 * w ^ 2 + 5) / 6) fun w ↦
      (congr_arg perpInt (by
        ext x y; simp only [shakhovBasisFun_vec3]; rw [div_mul_div_comm, hs6]; ring)).trans
        ((perpInt_quad ((w ^ 2 - 3) ^ 2 / 6) (2 * (w ^ 2 - 3) / 6) (1 / 6)).trans (by ring))]
    have hc := cauchyGauss_poly hζ (5 / 6) 0 (-(2 / 6)) 0 (1 / 6) 0 0
    rw [show (∫ w : ℝ, (((w ^ 4 - 2 * w ^ 2 + 5) / 6 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, ((5 / 6 : ℂ) + 0 * (w : ℂ) + -(2 / 6 : ℂ) * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 +
          (1 / 6 : ℂ) * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 4 4 = (1 / 6 : ℂ) * ζ * (ζ ^ 2 - 1) +
        (1 / 6 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 5) * Complex.plasmaDispersion ζ from rfl]
    ring
  -- (4, 7)
  · change alignedGreenMatrix κ z 4 7 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 4 7
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 4 7
      (fun w ↦ w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15)) fun w ↦
      (congr_arg perpInt (by
        ext x y; simp only [shakhovBasisFun_vec3]; rw [div_mul_div_comm, hs610]; field_simp
        ring)).trans
        ((perpInt_quad (w * (w ^ 2 - 3) * (w ^ 2 - 5) / (2 * Real.sqrt 15))
          (w * (2 * w ^ 2 - 8) / (2 * Real.sqrt 15)) (w / (2 * Real.sqrt 15))).trans
          (by field_simp; ring))]
    have hc := cauchyGauss_poly hζ 0 (7 / (2 * Real.sqrt 15 : ℂ)) 0
      (-(4 / (2 * Real.sqrt 15 : ℂ))) 0 (1 / (2 * Real.sqrt 15 : ℂ)) 0
    rw [show (∫ w : ℝ, ((w * (w ^ 4 - 4 * w ^ 2 + 7) / (2 * Real.sqrt 15) : ℝ) : ℂ) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + (7 / (2 * Real.sqrt 15 : ℂ)) * (w : ℂ) + 0 * (w : ℂ) ^ 2 +
          -(4 / (2 * Real.sqrt 15 : ℂ)) * (w : ℂ) ^ 3 + 0 * (w : ℂ) ^ 4 +
          (1 / (2 * Real.sqrt 15 : ℂ)) * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 4 7 = (ζ ^ 4 - 3 * ζ ^ 2 + 6) / (2 * Real.sqrt 15) +
        ζ * (ζ ^ 4 - 4 * ζ ^ 2 + 7) * Complex.plasmaDispersion ζ / (2 * Real.sqrt 15) from rfl]
    ring
  -- (5, 5)
  · change alignedGreenMatrix κ z 5 5 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 5 5
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 5 5
      (fun w ↦ (w ^ 4 - 2 * w ^ 2 + 9) / 10) fun w ↦
      (congr_arg perpInt (by
        ext x y; simp only [shakhovBasisFun_vec3]; rw [div_mul_div_comm, hs10]; ring)).trans
        ((perpInt_x_sq_quad ((w ^ 2 - 5) ^ 2 / 10) (2 * (w ^ 2 - 5) / 10) (1 / 10)).trans
          (by ring))]
    have hc := cauchyGauss_poly hζ (9 / 10) 0 (-(2 / 10)) 0 (1 / 10) 0 0
    rw [show (∫ w : ℝ, (((w ^ 4 - 2 * w ^ 2 + 9) / 10 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, ((9 / 10 : ℂ) + 0 * (w : ℂ) + -(2 / 10 : ℂ) * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 +
          (1 / 10 : ℂ) * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 5 5 = (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) +
        (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Complex.plasmaDispersion ζ from rfl]
    ring
  -- (6, 6)
  · change alignedGreenMatrix κ z 6 6 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 6 6
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 6 6
      (fun w ↦ (w ^ 4 - 2 * w ^ 2 + 9) / 10) fun w ↦
      (congr_arg perpInt (by
        ext x y; simp only [shakhovBasisFun_vec3]; rw [div_mul_div_comm, hs10]; ring)).trans
        ((perpInt_y_sq_quad ((w ^ 2 - 5) ^ 2 / 10) (2 * (w ^ 2 - 5) / 10) (1 / 10)).trans
          (by ring))]
    have hc := cauchyGauss_poly hζ (9 / 10) 0 (-(2 / 10)) 0 (1 / 10) 0 0
    rw [show (∫ w : ℝ, (((w ^ 4 - 2 * w ^ 2 + 9) / 10 : ℝ) : ℂ) * (Real.exp (-w ^ 2 / 2) : ℂ) /
          ((w : ℂ) - ζ)) =
        ∫ w : ℝ, ((9 / 10 : ℂ) + 0 * (w : ℂ) + -(2 / 10 : ℂ) * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 +
          (1 / 10 : ℂ) * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + 0 * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 6 6 = (1 / 10 : ℂ) * ζ * (ζ ^ 2 - 1) +
        (1 / 10 : ℂ) * (ζ ^ 4 - 2 * ζ ^ 2 + 9) * Complex.plasmaDispersion ζ from rfl]
    ring
  -- (7, 7)
  · change alignedGreenMatrix κ z 7 7 = (Complex.I * (κ : ℂ))⁻¹ * matrixN ζ 7 7
    rw [alignedGreenMatrix_apply_eq_oneD hκ hz 7 7
      (fun w ↦ w ^ 2 * (w ^ 4 - 6 * w ^ 2 + 13) / 10) fun w ↦
      (congr_arg perpInt (by
        ext x y; simp only [shakhovBasisFun_vec3]; rw [div_mul_div_comm, hs10]; ring)).trans
        ((perpInt_quad (w ^ 2 * (w ^ 2 - 5) ^ 2 / 10) (2 * w ^ 2 * (w ^ 2 - 5) / 10)
          (w ^ 2 / 10)).trans (by ring))]
    have hc := cauchyGauss_poly hζ 0 0 (13 / 10) 0 (-(6 / 10)) 0 (1 / 10)
    rw [show (∫ w : ℝ, ((w ^ 2 * (w ^ 4 - 6 * w ^ 2 + 13) / 10 : ℝ) : ℂ) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) =
        ∫ w : ℝ, (0 + 0 * (w : ℂ) + (13 / 10 : ℂ) * (w : ℂ) ^ 2 + 0 * (w : ℂ) ^ 3 +
          -(6 / 10 : ℂ) * (w : ℂ) ^ 4 + 0 * (w : ℂ) ^ 5 + (1 / 10 : ℂ) * (w : ℂ) ^ 6) *
          (Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ) from
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by push_cast; ring), hc,
      show matrixN ζ 7 7 = (1 / 10 : ℂ) * (ζ ^ 4 - 5 * ζ ^ 2 + 10) * ζ +
        (1 / 10 : ℂ) * (ζ ^ 4 - 6 * ζ ^ 2 + 13) * ζ ^ 2 * Complex.plasmaDispersion ζ from rfl]
    ring

/-- Cauchy–Gaussian evaluation of `alignedGreenMatrix`: for $\kappa \neq 0$ and
$\mathrm{Re}\,z \neq 0$, `alignedGreenMatrix κ z = (i κ)⁻¹ • matrixN (z / (i κ))`. -/
theorem alignedGreenMatrix_eq_smul_matrixN {κ : ℝ} (hκ : κ ≠ 0) {z : ℂ} (hz : z.re ≠ 0) :
    alignedGreenMatrix κ z =
      (Complex.I * (κ : ℂ))⁻¹ • matrixN (z / (Complex.I * (κ : ℂ))) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  rcases le_total i j with hij | hji
  · exact alignedGreenMatrix_apply_eq_matrixN_of_le hκ hz i j hij
  · rw [← Matrix.transpose_apply (alignedGreenMatrix κ z), alignedGreenMatrix_transpose,
      ← Matrix.transpose_apply (matrixN _), matrixN_transpose]
    exact alignedGreenMatrix_apply_eq_matrixN_of_le hκ hz j i hji

/-- Determinant reduction from `greenIntegralMatrix` to `matrixN`: for $\mathbf{k} \neq 0$,
$\tau \neq 0$, and $\mathrm{Re}\,z \neq 0$, setting $\kappa = \tau |\mathbf{k}|$ and
$\zeta = z / (\mathrm{i}\kappa)$,
$\det(\mathbf{D}_r G_S(z) - \mathrm{Id}) = (\mathrm{i}\kappa)^{-8}
\det(\mathbf{D}_r \mathbf{N}(\zeta) - (\mathrm{i}\kappa)\mathrm{Id})$. -/
theorem det_diagDr_mul_greenIntegralMatrix_sub_one_eq_matrixN {k : WaveVec} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {z : ℂ} (hz : z.re ≠ 0) :
    (diagDr r * greenIntegralMatrix k τ z - 1).det =
      (Complex.I * ((τ * waveNumber k : ℝ) : ℂ))⁻¹ ^ 8 *
        (diagDrC (r : ℂ) * matrixN (z / (Complex.I * ((τ * waveNumber k : ℝ) : ℂ))) -
          (Complex.I * ((τ * waveNumber k : ℝ) : ℂ)) • 1).det := by
  set κ : ℝ := τ * waveNumber k
  have hκ : κ ≠ 0 := mul_ne_zero hτ ((waveNumber_pos_iff k).mpr hk).ne'
  have hκC : Complex.I * (κ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
  rw [det_diagDr_mul_greenIntegralMatrix_sub_one_eq_aligned k τ r hz,
    alignedGreenMatrix_eq_smul_matrixN hκ hz, ← diagDrC_ofReal r]
  have hmat : diagDrC (r : ℂ) * ((Complex.I * (κ : ℂ))⁻¹ • matrixN (z / (Complex.I * (κ : ℂ)))) -
        1 =
      (Complex.I * (κ : ℂ))⁻¹ •
        (diagDrC (r : ℂ) * matrixN (z / (Complex.I * (κ : ℂ))) -
          (Complex.I * (κ : ℂ)) • 1) := by
    rw [Matrix.mul_smul, smul_sub, smul_smul, inv_mul_cancel₀ hκC, one_smul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]


end Papers.arxiv_2305_06612

end
