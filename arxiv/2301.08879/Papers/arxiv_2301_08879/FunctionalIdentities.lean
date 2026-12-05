module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Hemant Bhate, Subhash Kendre,
   "Ramanujan Theta Function Identities and Quadratic Numbers", arXiv:2301.08879,
   https://arxiv.org/abs/2301.08879v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08879.RamanujanTheta

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Functional Identities for Ramanujan Theta Functions

This module formalizes the size-2 and order-3 functional equations of Section 4 of Masal, Bhate,
and Kendre (`arXiv:2301.08879`) derived from the eigenvectors of the discrete Fourier transform
`dftMatrix`.

## Main declarations

* `Papers.arxiv_2301_08879.lemma_T1_one`, `Papers.arxiv_2301_08879.lemma_T1_two`:
  the size-2 DFT functional identities relating `f_{(0, 0, 2)}`, `f_{(±1/2, 0, 2)}`, and
  `f_{(0, ±1/2, 1)}`, `f_{(0, 0, 1)}`.
* `Papers.arxiv_2301_08879.corollary_r4_one`, `Papers.arxiv_2301_08879.corollary_r4_two`,
  `Papers.arxiv_2301_08879.corollary_r4_three`: the linear combinations and quadratic product
  identity derived from Lemma `T1`.
* `Papers.arxiv_2301_08879.dftMatrix_three_eigenvector_relations`: linear dependencies among the
  coordinates of any fixed point `v` of `dftMatrix 3`.
* `Papers.arxiv_2301_08879.eq_R2_5`: the order-3 functional identity derived from the
  eigenvector decomposition of `dftMatrix 3`.
* `Papers.arxiv_2301_08879.functionalIdentities_witness`: non-vacuity specialization check at
  `(a, b, x) = (1 / 2, 1 / 2, 0)`.

## Source correspondence

* Section 4 (`Ramanujan_Theta.tex`): Lemma `T1` (`lemma_T1_one`, `lemma_T1_two`), Corollary `r4`
  (`corollary_r4_one`, `corollary_r4_two`, `corollary_r4_three`), the order-3 eigenvector relations
  (`dftMatrix_three_eigenvector_relations`), and Eq. `R2:5` (`eq_R2_5`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_08879

/-! ### Size-2 DFT eigenvector coordinate helpers and Lemma T1 -/

private lemma sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma ramanujanThetaVec_two_zero_even (a b x : ℂ) :
    ramanujanThetaVec 2 a b x 0 0 =
      2 * ramanujanThetaChar 0 0 2 a b x +
        (1 / (Real.sqrt 2 : ℂ)) *
          (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  have hpow : (1 / (2 : ℂ) ^ 2) = (1 / 4 : ℂ) := by norm_num
  rw [ramanujanThetaVec_apply]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, neg_zero, zpow_zero, one_mul, mul_zero,
    Nat.cast_ofNat, hpow]
  ring

private lemma ramanujanThetaVec_two_zero_odd (a b x : ℂ) :
    ramanujanThetaVec 2 a b x 2 0 =
      2 * ramanujanThetaChar 0 0 2 a b x -
        (1 / (Real.sqrt 2 : ℂ)) *
          (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  have hpow : (1 / (2 : ℂ) ^ 2) = (1 / 4 : ℂ) := by norm_num
  have hm1 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have hI2 : (-Complex.I) ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  have hI6 : (-Complex.I) ^ (3 * (2 : ℤ)) = -1 := by
    rw [show (3 * (2 : ℤ)) = (6 : ℕ) by rfl, zpow_natCast]
    calc (-Complex.I) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [ramanujanThetaVec_apply]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, neg_zero, Nat.cast_ofNat, hpow]
  rw [hm1, hI2, hI6]
  ring

private lemma ramanujanThetaVec_two_one_even (a b x : ℂ) :
    ramanujanThetaVec 2 a b x 0 1 =
      (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) +
        (1 / (Real.sqrt 2 : ℂ)) *
          (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
            ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  have hpow : (1 / (2 : ℂ) ^ 2) = (1 / 4 : ℂ) := by norm_num
  rw [ramanujanThetaVec_apply]
  simp only [Fin.val_one, Nat.cast_one, neg_div, zpow_zero, one_mul, mul_zero,
    Nat.cast_ofNat, hpow]

private lemma ramanujanThetaVec_two_one_odd (a b x : ℂ) :
    ramanujanThetaVec 2 a b x 2 1 =
      (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) -
        (1 / (Real.sqrt 2 : ℂ)) *
          (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
            ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  have hpow : (1 / (2 : ℂ) ^ 2) = (1 / 4 : ℂ) := by norm_num
  have hm1 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have hI2 : (-Complex.I) ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  have hI6 : (-Complex.I) ^ (3 * (2 : ℤ)) = -1 := by
    rw [show (3 * (2 : ℤ)) = (6 : ℕ) by rfl, zpow_natCast]
    calc (-Complex.I) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = (-1) ^ 3 := by rw [Complex.I_sq]
      _ = -1 := by norm_num
  rw [ramanujanThetaVec_apply]
  simp only [Fin.val_one, Nat.cast_one, neg_div, Nat.cast_ofNat, hpow]
  rw [hm1, hI2, hI6]
  ring

private lemma dft2_sum_sub_relation {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    dftMatrix 2 *ᵥ (ramanujanThetaVec 2 a b x 0 + ramanujanThetaVec 2 a b x 2) =
      ramanujanThetaVec 2 a b x 0 - ramanujanThetaVec 2 a b x 2 := by
  have hv1 : dftMatrix 2 *ᵥ ramanujanThetaVec 2 a b x 0 = ramanujanThetaVec 2 a b x 0 := by
    simpa using dft_eigenvector_ramanujanThetaChar (by decide : 0 < 2) hab x 0
  have hv2 : dftMatrix 2 *ᵥ ramanujanThetaVec 2 a b x 2 = -ramanujanThetaVec 2 a b x 2 := by
    have h := dft_eigenvector_ramanujanThetaChar (by decide : 0 < 2) hab x 2
    have hI : Complex.I ^ (2 : ℤ) = (-1 : ℂ) := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Complex.I_sq]
    rwa [hI, neg_one_smul] at h
  rw [Matrix.mulVec_add, hv1, hv2, sub_eq_add_neg]

/-- First functional identity arising from the `n = 2` DFT eigenvector decomposition:
`2 f_{(0, 0, 2)}(a, b, x) + f_{(1/2, 0, 2)}(a, b, x) + f_{(-1/2, 0, 2)}(a, b, x) =`
`2 f_{(0, 0, 1)}(a^{1/4}, b^{1/4}, x / 2)`. -/
theorem lemma_T1_one {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    2 * ramanujanThetaChar 0 0 2 a b x + ramanujanThetaChar (1 / 2) 0 2 a b x +
        ramanujanThetaChar (-(1 / 2)) 0 2 a b x =
      2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) := by
  have hrow := congrFun (dft2_sum_sub_relation hab x) 0
  rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two] at hrow
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.row_apply, dftMatrix_apply,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div,
    Complex.exp_zero, mul_one, Nat.cast_ofNat] at hrow
  rw [ramanujanThetaVec_two_zero_even, ramanujanThetaVec_two_zero_odd,
    ramanujanThetaVec_two_one_even, ramanujanThetaVec_two_one_odd] at hrow
  have hlhs :
      (1 / (Real.sqrt 2 : ℂ)) *
            ((2 * ramanujanThetaChar 0 0 2 a b x +
                1 / (Real.sqrt 2 : ℂ) *
                  (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) +
              (2 * ramanujanThetaChar 0 0 2 a b x -
                1 / (Real.sqrt 2 : ℂ) *
                  (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)))) +
          (1 / (Real.sqrt 2 : ℂ)) *
            (((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) +
                1 / (Real.sqrt 2 : ℂ) *
                  (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
                    ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ))
                      (b ^ (1 / 4 : ℂ)) (x / 2))) +
              ((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) -
                1 / (Real.sqrt 2 : ℂ) *
                  (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
                    ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ))
                      (b ^ (1 / 4 : ℂ)) (x / 2)))) =
        (2 / (Real.sqrt 2 : ℂ)) *
          (2 * ramanujanThetaChar 0 0 2 a b x +
            ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) := by
    ring
  have hrhs :
      (2 * ramanujanThetaChar 0 0 2 a b x +
          1 / (Real.sqrt 2 : ℂ) *
            (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) -
        (2 * ramanujanThetaChar 0 0 2 a b x -
          1 / (Real.sqrt 2 : ℂ) *
            (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) =
        (2 / (Real.sqrt 2 : ℂ)) *
          (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
    ring
  rw [hlhs, hrhs] at hrow
  exact mul_left_cancel₀ (div_ne_zero (by norm_num) sqrt_two_ne_zero) hrow

/-- Second functional identity arising from the `n = 2` DFT eigenvector decomposition:
`2 f_{(0, 0, 2)}(a, b, x) - (f_{(1/2, 0, 2)}(a, b, x) + f_{(-1/2, 0, 2)}(a, b, x)) =`
`f_{(0, 1/2, 1)}(a^{1/4}, b^{1/4}, x / 2) + f_{(0, -1/2, 1)}(a^{1/4}, b^{1/4}, x / 2)`. -/
theorem lemma_T1_two {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    2 * ramanujanThetaChar 0 0 2 a b x -
        (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) =
      ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
        ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) := by
  have hrow := congrFun (dft2_sum_sub_relation hab x) 1
  rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two] at hrow
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.row_apply, dftMatrix_apply,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div,
    Complex.exp_zero, mul_one, Nat.cast_ofNat] at hrow
  have hexp_pi : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [hexp_pi, ramanujanThetaVec_two_zero_even, ramanujanThetaVec_two_zero_odd,
    ramanujanThetaVec_two_one_even, ramanujanThetaVec_two_one_odd] at hrow
  have hlhs :
      (1 / (Real.sqrt 2 : ℂ)) *
            ((2 * ramanujanThetaChar 0 0 2 a b x +
                1 / (Real.sqrt 2 : ℂ) *
                  (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) +
              (2 * ramanujanThetaChar 0 0 2 a b x -
                1 / (Real.sqrt 2 : ℂ) *
                  (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)))) +
          (1 / (Real.sqrt 2 : ℂ)) * -1 *
            (((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) +
                1 / (Real.sqrt 2 : ℂ) *
                  (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
                    ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ))
                      (b ^ (1 / 4 : ℂ)) (x / 2))) +
              ((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) -
                1 / (Real.sqrt 2 : ℂ) *
                  (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
                    ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ))
                      (b ^ (1 / 4 : ℂ)) (x / 2)))) =
        (2 / (Real.sqrt 2 : ℂ)) *
          (2 * ramanujanThetaChar 0 0 2 a b x -
            (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x)) := by
    ring
  have hrhs :
      ((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) +
          1 / (Real.sqrt 2 : ℂ) *
            (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
              ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) -
        ((ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) -
          1 / (Real.sqrt 2 : ℂ) *
            (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
              ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2))) =
        (2 / (Real.sqrt 2 : ℂ)) *
          (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
            ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
    ring
  rw [hlhs, hrhs] at hrow
  exact mul_left_cancel₀ (div_ne_zero (by norm_num) sqrt_two_ne_zero) hrow

/-! ### Corollary r4: linear combinations and quadratic product identity -/

/-- First linear combination of the size-2 functional equations:
`4 f_{(0, 0, 2)}(a, b, x) = 2 f_{(0, 0, 1)}(a^{1/4}, b^{1/4}, x / 2) +`
`f_{(0, 1/2, 1)}(a^{1/4}, b^{1/4}, x / 2) + f_{(0, -1/2, 1)}(a^{1/4}, b^{1/4}, x / 2)`. -/
theorem corollary_r4_one {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    4 * ramanujanThetaChar 0 0 2 a b x =
      2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
        ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
        ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) := by
  linear_combination lemma_T1_one hab x + lemma_T1_two hab x

/-- Second linear combination of the size-2 functional equations:
`2 (f_{(1/2, 0, 2)}(a, b, x) + f_{(-1/2, 0, 2)}(a, b, x)) =`
`2 f_{(0, 0, 1)}(a^{1/4}, b^{1/4}, x / 2) -`
`(f_{(0, 1/2, 1)}(a^{1/4}, b^{1/4}, x / 2) + f_{(0, -1/2, 1)}(a^{1/4}, b^{1/4}, x / 2))`. -/
theorem corollary_r4_two {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    2 * (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) =
      2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) -
        (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
          ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  linear_combination lemma_T1_one hab x - lemma_T1_two hab x

/-- Quadratic product identity for Ramanujan theta functions with characteristics:
`4 f_{(0, 0, 2)}(a, b, x)^2 - (f_{(1/2, 0, 2)}(a, b, x) + f_{(-1/2, 0, 2)}(a, b, x))^2 =`
`2 f_{(0, 0, 1)}(a^{1/4}, b^{1/4}, x / 2) *`
`(f_{(0, 1/2, 1)}(a^{1/4}, b^{1/4}, x / 2) + f_{(0, -1/2, 1)}(a^{1/4}, b^{1/4}, x / 2))`. -/
theorem corollary_r4_three {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    4 * ramanujanThetaChar 0 0 2 a b x ^ 2 -
        (ramanujanThetaChar (1 / 2) 0 2 a b x + ramanujanThetaChar (-(1 / 2)) 0 2 a b x) ^ 2 =
      2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) *
        (ramanujanThetaChar 0 (1 / 2) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2) +
          ramanujanThetaChar 0 (-(1 / 2)) 1 (a ^ (1 / 4 : ℂ)) (b ^ (1 / 4 : ℂ)) (x / 2)) := by
  have h1 := lemma_T1_one hab x
  have h2 := lemma_T1_two hab x
  have hmul := congrArg₂ (· * ·) h1 h2
  linear_combination hmul

/-! ### Order-3 DFT eigenvector relations and Eq. R2:5 -/

private lemma sqrt_three_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma one_add_sqrt_three_ne_zero : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  exact_mod_cast hpos.ne'

private lemma sqrt_three_sq_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma exp_two_pi_I_div_three :
    Complex.exp (2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have harg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

private lemma exp_neg_two_pi_I_div_three :
    Complex.exp (-2 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have hmul :
      Complex.exp (-2 * Real.pi * Complex.I / 3) *
          Complex.exp (2 * Real.pi * Complex.I / 3) = 1 := by
    rw [← Complex.exp_add,
      show -2 * Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I / 3 = 0 by ring,
      Complex.exp_zero]
  rw [exp_two_pi_I_div_three] at hmul
  have hsq :
      (-(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          (-(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) =
        1 := by
    calc (-(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          (-(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I)
        = (1 / 4 : ℂ) - (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
      _ = (1 / 4 : ℂ) - 3 / 4 * (-1) := by rw [sqrt_three_sq_complex, Complex.I_sq]
      _ = 1 := by norm_num
  have hne : -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  exact mul_right_cancel₀ hne (hmul.trans hsq.symm)

private lemma exp_four_pi_I_div_three :
    Complex.exp (4 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have harg :
      4 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I / 3) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, exp_neg_two_pi_I_div_three]

private lemma exp_eight_pi_I_div_three :
    Complex.exp (8 * Real.pi * Complex.I / 3) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  have harg :
      8 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I + (2 * Real.pi * Complex.I / 3) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, exp_two_pi_I_div_three]

/-- Any eigenvector `v : Fin 3 → ℂ` of `dftMatrix 3` with eigenvalue `1` satisfies
`v 1 = v 2` and `v 0 = (1 + √3) * v 1`. -/
theorem dftMatrix_three_eigenvector_relations {v : Fin 3 → ℂ}
    (hv : dftMatrix 3 *ᵥ v = v) :
    v 1 = v 2 ∧ v 0 = (1 + (Real.sqrt 3 : ℂ)) * v 1 := by
  have hrow0 := congrFun hv 0
  have hrow1 := congrFun hv 1
  have hrow2 := congrFun hv 2
  rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] at hrow0 hrow1 hrow2
  simp only [Matrix.row_apply, dftMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_mul, zero_div,
    Complex.exp_zero, mul_one] at hrow0 hrow1 hrow2
  have he11 :
      Complex.exp (2 * Real.pi * Complex.I / 3) =
        -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I :=
    exp_two_pi_I_div_three
  have he12 :
      Complex.exp (2 * Real.pi * Complex.I * 2 / 3) =
        -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (2 * Real.pi * Complex.I * 2 / 3 : ℂ) = 4 * Real.pi * Complex.I / 3 by ring,
      exp_four_pi_I_div_three]
  have he22 :
      Complex.exp (2 * Real.pi * Complex.I * 2 * 2 / 3) =
        -(1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (2 * Real.pi * Complex.I * 2 * 2 / 3 : ℂ) = 8 * Real.pi * Complex.I / 3 by ring,
      exp_eight_pi_I_div_three]
  rw [he11, he12] at hrow1
  rw [he12, he22] at hrow2
  have hdiff : v 1 - v 2 = Complex.I * (v 1 - v 2) := by
    have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_ne_zero
    have hsub := congrArg₂ (· - ·) hrow1 hrow2
    field_simp [hs3] at hsub
    apply mul_left_cancel₀ hs3
    linear_combination -hsub / 2
  have hI_sub : Complex.I - 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hv12 : v 1 = v 2 := by
    have hmul : (Complex.I - 1) * (v 1 - v 2) = 0 := by linear_combination -hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hI_sub)
  refine ⟨hv12, ?_⟩
  rw [hv12] at hrow0
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_ne_zero
  field_simp [hs3] at hrow0
  have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt_three_sq_complex
  have h2eq : 2 * v 0 = 2 * ((1 + (Real.sqrt 3 : ℂ)) * v 2) := by
    linear_combination -(1 + (Real.sqrt 3 : ℂ)) * hrow0 - v 0 * h3sq
  rw [← hv12] at h2eq
  linear_combination h2eq / 2

/-- Functional identity obtained from the `n = 3` DFT eigenvector of eigenvalue `1`:
`(2 √3 / (1 + √3)) f_{(0, 0, 3)}(a, b, x) -`
`√3 (f_{(1/3, 0, 3)}(a, b, x) + f_{(-1/3, 0, 3)}(a, b, x)) =`
`f_{(0, 1/3, 1)}(a^{1/9}, b^{1/9}, x / 3) + f_{(0, -1/3, 1)}(a^{1/9}, b^{1/9}, x / 3) -`
`(2 / (1 + √3)) f_{(0, 0, 1)}(a^{1/9}, b^{1/9}, x / 3)`. -/
theorem eq_R2_5 {a b : ℂ} (hab : ‖a * b‖ < 1) (x : ℂ) :
    (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * ramanujanThetaChar 0 0 3 a b x -
        (Real.sqrt 3 : ℂ) *
          (ramanujanThetaChar (1 / 3) 0 3 a b x + ramanujanThetaChar (-(1 / 3)) 0 3 a b x) =
      ramanujanThetaChar 0 (1 / 3) 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3) +
        ramanujanThetaChar 0 (-(1 / 3)) 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3) -
        (2 / (1 + Real.sqrt 3) : ℂ) *
          ramanujanThetaChar 0 0 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3) := by
  have hv : dftMatrix 3 *ᵥ ramanujanThetaVec 3 a b x 0 = ramanujanThetaVec 3 a b x 0 := by
    simpa using dft_eigenvector_ramanujanThetaChar (by decide : 0 < 3) hab x 0
  obtain ⟨_, hv01⟩ := dftMatrix_three_eigenvector_relations hv
  have hpow : (1 / (3 : ℂ) ^ 2) = (1 / 9 : ℂ) := by norm_num
  have hv0 :
      ramanujanThetaVec 3 a b x 0 0 =
        2 * ramanujanThetaChar 0 0 3 a b x +
          (1 / (Real.sqrt 3 : ℂ)) *
            (2 * ramanujanThetaChar 0 0 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3)) := by
    rw [ramanujanThetaVec_apply]
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, neg_zero, zpow_zero, one_mul, mul_zero,
      Nat.cast_ofNat, hpow]
    ring
  have hv1 :
      ramanujanThetaVec 3 a b x 0 1 =
        (ramanujanThetaChar (1 / 3) 0 3 a b x + ramanujanThetaChar (-(1 / 3)) 0 3 a b x) +
          (1 / (Real.sqrt 3 : ℂ)) *
            (ramanujanThetaChar 0 (1 / 3) 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3) +
              ramanujanThetaChar 0 (-(1 / 3)) 1 (a ^ (1 / 9 : ℂ)) (b ^ (1 / 9 : ℂ)) (x / 3)) := by
    rw [ramanujanThetaVec_apply]
    simp only [Fin.val_one, Nat.cast_one, neg_div, zpow_zero, one_mul, mul_zero,
      Nat.cast_ofNat, hpow]
  rw [hv0, hv1] at hv01
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_three_ne_zero
  have hd : (1 + (Real.sqrt 3 : ℂ)) ≠ 0 := one_add_sqrt_three_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ ((Real.sqrt 3 : ℂ) / (1 + (Real.sqrt 3 : ℂ))) * z) hv01
  field_simp [hs3, hd] at hmul ⊢
  linear_combination hmul

/-- Non-vacuity specialization witness for Corollary `r4` and Eq. `R2:5` at
`(a, b, x) = (1 / 2, 1 / 2, 0)`. -/
theorem functionalIdentities_witness :
    ‖(1 / 2 : ℂ) * (1 / 2)‖ < 1 ∧
      4 * ramanujanThetaChar 0 0 2 (1 / 2) (1 / 2) 0 =
        2 * ramanujanThetaChar 0 0 1 ((1 / 2 : ℂ) ^ (1 / 4 : ℂ)) ((1 / 2 : ℂ) ^ (1 / 4 : ℂ)) 0 +
          ramanujanThetaChar 0 (1 / 2) 1 ((1 / 2 : ℂ) ^ (1 / 4 : ℂ))
            ((1 / 2 : ℂ) ^ (1 / 4 : ℂ)) 0 +
          ramanujanThetaChar 0 (-(1 / 2)) 1 ((1 / 2 : ℂ) ^ (1 / 4 : ℂ))
            ((1 / 2 : ℂ) ^ (1 / 4 : ℂ)) 0 ∧
      (2 * (Real.sqrt 3 : ℂ) / (1 + Real.sqrt 3)) * ramanujanThetaChar 0 0 3 (1 / 2) (1 / 2) 0 -
          (Real.sqrt 3 : ℂ) *
            (ramanujanThetaChar (1 / 3) 0 3 (1 / 2) (1 / 2) 0 +
              ramanujanThetaChar (-(1 / 3)) 0 3 (1 / 2) (1 / 2) 0) =
        ramanujanThetaChar 0 (1 / 3) 1 ((1 / 2 : ℂ) ^ (1 / 9 : ℂ)) ((1 / 2 : ℂ) ^ (1 / 9 : ℂ)) 0 +
          ramanujanThetaChar 0 (-(1 / 3)) 1 ((1 / 2 : ℂ) ^ (1 / 9 : ℂ))
            ((1 / 2 : ℂ) ^ (1 / 9 : ℂ)) 0 -
          (2 / (1 + Real.sqrt 3) : ℂ) *
            ramanujanThetaChar 0 0 1 ((1 / 2 : ℂ) ^ (1 / 9 : ℂ)) ((1 / 2 : ℂ) ^ (1 / 9 : ℂ)) 0 := by
  have hab : ‖(1 / 2 : ℂ) * (1 / 2)‖ < 1 := by norm_num
  have hr4 := corollary_r4_one hab 0
  have hR25 := eq_R2_5 hab 0
  simp only [zero_div] at hr4 hR25
  exact ⟨hab, hr4, hR25⟩

end Papers.arxiv_2301_08879
