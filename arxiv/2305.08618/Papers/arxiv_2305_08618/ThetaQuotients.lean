module

public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import Papers.arxiv_2305_08618.Defs

import Papers.arxiv_2305_08618.Osp32Specializations
import Papers.arxiv_2305_08618.Sl21Specializations

/-!
# Closed-Form Theta-Quotient Formulas for $f_i, g_i, h_i$

This module formalizes the twelve closed-form theta-quotient identities for Wakimoto's functions
$f_1(\tau, z), \dots, f_4(\tau, z)$, $g_1(\tau, z), \dots, g_4(\tau, z)$, and
$h_1(\tau, z), \dots, h_4(\tau, z)$ in Section 4 of Minoru Wakimoto's paper *A note on Appell's
functions related to the denominators of affine Lie superalgebras $\widehat{sl}(2|1)$ and
$\widehat{osp}(3|2)$* (`arXiv:2305.08618`), obtained by setting $n = 0$ in the specialization
formulas of Sections 2 and 3.

## Main declarations

- **Closed-form theta-quotient identities for $f_1, \dots, f_4$**:
  `Papers.arxiv_2305_08618.wakimotoF1_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoF2_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoF3_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoF4_eq_theta`.
- **Closed-form theta-quotient identities for $g_1, \dots, g_4$**:
  `Papers.arxiv_2305_08618.wakimotoG1_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoG2_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoG3_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoG4_eq_theta`.
- **Closed-form theta-quotient identities for $h_1, \dots, h_4$**:
  `Papers.arxiv_2305_08618.wakimotoH1_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoH2_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoH3_eq_theta`,
  `Papers.arxiv_2305_08618.wakimotoH4_eq_theta`.
- **Concrete Gaussian witness**:
  `Papers.arxiv_2305_08618.wakimoto_thetaQuotients_I_witness` at $(\tau, z) = (i, 1/3)$.

## Source correspondence

- Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{\mathfrak{sl}}(2|1)$ and $\widehat{\mathfrak{osp}}(3|2)$*,
  `main.tex` (`arXiv:2305.08618`), Section `\label{sec:fi:gi:hi}`
  (lines 1164–1315).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex PeriodPair UpperHalfPlane PaperLib.UpperHalfPlane
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Theta-Quotient Formulas for $f_1, \dots, f_4$ -/

/-- Closed-form theta-quotient formula for $f_1(\tau, z)$ when
$z \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1170):
$f_1(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{00}(\tau, 0)\,
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{11}(\tau, z)} +
\vartheta_{00}(\tau, z)\right)$. -/
theorem wakimotoF1_eq_theta (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoF1 τ z =
      1 / 2 * (-Complex.I * τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta11 z) +
        τ.theta00 z) := by
  have h := two_mul_tsum_sl21_pos_int τ 0 hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, Finset.range_one, Finset.sum_singleton,
    sub_zero, one_mul] at h
  rw [wakimotoF1_def, ← h]; ring

/-- Closed-form theta-quotient formula for $f_2(\tau, z)$ when
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1180):
$f_2(\tau, z) = \frac{1}{2}\left(\vartheta_{00}(\tau, 0)\,
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{00}(\tau, z)} -
i\,\vartheta_{11}(\tau, z)\right)$. -/
theorem wakimotoF2_eq_theta (τ : ℍ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoF2 τ z =
      1 / 2 * (τ.theta00 0 * (τ.theta01 z * τ.theta10 z / τ.theta00 z) -
        Complex.I * τ.theta11 z) := by
  have h := two_mul_tsum_sl21_alt_half_shift_half_tau τ 0 hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, Finset.range_one, Finset.sum_singleton,
    sub_zero, one_mul] at h
  rw [wakimotoF2_def, ← h]; ring

/-- Closed-form theta-quotient formula for $f_3(\tau, z)$ when
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1192):
$f_3(\tau, z) = \frac{1}{2}\left(i\,\vartheta_{00}(\tau, 0)\,
\frac{\vartheta_{00}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{10}(\tau, z)} +
\vartheta_{01}(\tau, z)\right)$. -/
theorem wakimotoF3_eq_theta (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoF3 τ z =
      1 / 2 * (Complex.I * τ.theta00 0 * (τ.theta00 z * τ.theta11 z / τ.theta10 z) +
        τ.theta01 z) := by
  have h := two_mul_tsum_sl21_alt_int τ 0 hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, Finset.range_one, Finset.sum_singleton,
    sub_zero, one_mul] at h
  rw [wakimotoF3_def, ← h]; ring

/-- Closed-form theta-quotient formula for $f_4(\tau, z)$ when
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1204):
$f_4(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{00}(\tau, 0)\,
\frac{\vartheta_{00}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{01}(\tau, z)} +
\vartheta_{10}(\tau, z)\right)$. -/
theorem wakimotoF4_eq_theta (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoF4 τ z =
      1 / 2 * (-Complex.I * τ.theta00 0 * (τ.theta00 z * τ.theta11 z / τ.theta01 z) +
        τ.theta10 z) := by
  have h := two_mul_tsum_sl21_pos_half_shift_half_tau τ 0 hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, Finset.range_one, Finset.sum_singleton,
    sub_zero, one_mul] at h
  rw [wakimotoF4_def, ← h]; ring

/-! ### 2. Theta-Quotient Formulas for $g_1, \dots, g_4$ -/

private lemma wakimotoG_exp_factor (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * (τ : ℂ) / 4) *
        cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
          π * Complex.I * ((j : ℂ) * ((j : ℂ) - 1)) * (τ : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma wakimotoG34_exp_factor (τ : ℍ) (z : ℂ) (j : ℤ) :
    cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) =
      cexp (π * Complex.I * (τ : ℂ) / 4) *
        cexp (2 * π * Complex.I * (j : ℂ) * z +
          π * Complex.I * ((j : ℂ) ^ 2 - 1 / 4) * (τ : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma wakimotoG_cancel_quarter_exp (τ : ℍ) (G A B : ℂ)
    (h : 2 * (cexp (π * Complex.I * (τ : ℂ) / 4) * G) =
      cexp (π * Complex.I * (1 / 2 : ℂ) ^ 2 * (τ : ℂ)) * (A + B)) :
    G = 1 / 2 * (A + B) := by
  have hmul := congrArg (cexp (-π * Complex.I * (τ : ℂ) / 4) * ·) h
  rw [show cexp (-π * Complex.I * (τ : ℂ) / 4) * (2 * (cexp (π * Complex.I * (τ : ℂ) / 4) * G)) =
      2 * (cexp (-π * Complex.I * (τ : ℂ) / 4) * cexp (π * Complex.I * (τ : ℂ) / 4)) * G by ring,
    ← Complex.exp_add, show -π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (τ : ℂ) / 4 = 0 by ring,
    Complex.exp_zero, mul_one, ← mul_assoc, ← Complex.exp_add,
    show -π * Complex.I * (τ : ℂ) / 4 + π * Complex.I * (1 / 2 : ℂ) ^ 2 * (τ : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul] at hmul
  rw [← hmul]; ring

private lemma quarter_exp_sum_eq (τ : ℍ) (w : ℂ) :
    cexp (-π * Complex.I * (-(1 / 2 : ℂ)) ^ 2 * (τ : ℂ)) * w +
      cexp (-π * Complex.I * ((1 : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) * w =
    2 * cexp (-π * Complex.I * (τ : ℂ) / 4) * w := by
  have he1 : -π * Complex.I * (-(1 / 2 : ℂ)) ^ 2 * (τ : ℂ) = -π * Complex.I * (τ : ℂ) / 4 := by
    ring
  have he2 : -π * Complex.I * ((1 : ℂ) - 1 / 2) ^ 2 * (τ : ℂ) = -π * Complex.I * (τ : ℂ) / 4 := by
    ring
  rw [he1, he2]; ring

/-- Closed-form theta-quotient formula for $g_1(\tau, z)$ when
$z \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1217):
$g_1(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{10}(\tau, 0)\,
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{00}(\tau, z)}{\vartheta_{11}(\tau, z)} +
2\,q^{-1/8}\,\vartheta_{10}(\tau, z)\right)$. -/
theorem wakimotoG1_eq_theta (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoG1 τ z =
      1 / 2 * (-Complex.I * τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta11 z) +
        2 * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta10 z) := by
  have h := two_mul_tsum_sl21_pos_half_shift τ 0 hz
  simp only [Nat.cast_zero, zero_add, add_zero, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, sub_zero, zero_sub, Nat.cast_one] at h
  have hlhs : (∑' j : ℤ, cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
      π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * wakimotoG1 τ z := by
    rw [wakimotoG1_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [wakimotoG_exp_factor, mul_div_assoc]
  rw [hlhs, quarter_exp_sum_eq] at h
  exact wakimotoG_cancel_quarter_exp τ _ _ _ h

/-- Closed-form theta-quotient formula for $g_2(\tau, z)$ when
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1230):
$g_2(\tau, z) = \frac{1}{2}\left(-\vartheta_{10}(\tau, 0)\,
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{00}(\tau, z)}{\vartheta_{10}(\tau, z)} +
2 i\,q^{-1/8}\,\vartheta_{11}(\tau, z)\right)$. -/
theorem wakimotoG2_eq_theta (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoG2 τ z =
      1 / 2 * (-τ.theta10 0 * (τ.theta01 z * τ.theta00 z / τ.theta10 z) +
        2 * Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta11 z) := by
  have h := two_mul_tsum_sl21_alt_half_shift τ 0 hz
  simp only [Nat.cast_zero, zero_add, add_zero, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, sub_zero, zero_sub, Nat.cast_one] at h
  have hlhs : (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * ((j : ℂ) - 1 / 2) * z +
        π * Complex.I * ((j : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * wakimotoG2 τ z := by
    rw [wakimotoG2_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [wakimotoG_exp_factor, mul_div_assoc]; ring
  have hsum_k : Complex.I *
      (cexp (-π * Complex.I * (-(1 / 2 : ℂ)) ^ 2 * (τ : ℂ)) * τ.theta11 z +
        cexp (-π * Complex.I * ((1 : ℂ) - 1 / 2) ^ 2 * (τ : ℂ)) * τ.theta11 z) =
      2 * Complex.I * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta11 z := by
    rw [quarter_exp_sum_eq]; ring
  rw [hlhs, hsum_k] at h
  exact wakimotoG_cancel_quarter_exp τ _ _ _ h

/-- Closed-form theta-quotient formula for $g_3(\tau, z)$ when
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1245):
$g_3(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{10}(\tau, 0)\,
\frac{\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{01}(\tau, z)} +
2\,q^{-1/8}\,\vartheta_{00}(\tau, z)\right)$. -/
theorem wakimotoG3_eq_theta (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoG3 τ z =
      1 / 2 * (-Complex.I * τ.theta10 0 * (τ.theta10 z * τ.theta11 z / τ.theta01 z) +
        2 * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta00 z) := by
  have h := two_mul_tsum_sl21_pos_half_tau τ 0 hz
  simp only [Nat.cast_zero, zero_add, add_zero, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, sub_zero, zero_sub, Nat.cast_one] at h
  have hlhs : (∑' j : ℤ,
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 - cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * wakimotoG3 τ z := by
    rw [wakimotoG3_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [wakimotoG34_exp_factor, mul_div_assoc]
  rw [hlhs, quarter_exp_sum_eq] at h
  exact wakimotoG_cancel_quarter_exp τ _ _ _ h

/-- Closed-form theta-quotient formula for $g_4(\tau, z)$ when
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1258):
$g_4(\tau, z) = \frac{1}{2}\left(i\,\vartheta_{10}(\tau, 0)\,
\frac{\vartheta_{11}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{00}(\tau, z)} +
2\,q^{-1/8}\,\vartheta_{01}(\tau, z)\right)$. -/
theorem wakimotoG4_eq_theta (τ : ℍ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoG4 τ z =
      1 / 2 * (Complex.I * τ.theta10 0 * (τ.theta11 z * τ.theta10 z / τ.theta00 z) +
        2 * cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta01 z) := by
  have h := two_mul_tsum_sl21_alt_half_tau τ 0 hz
  simp only [Nat.cast_zero, zero_add, add_zero, mul_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, sub_zero, zero_sub, Nat.cast_one] at h
  have hlhs : (∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (j : ℂ) * z + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
      (1 + cexp (2 * π * Complex.I * z) *
        cexp (2 * π * Complex.I * ((j : ℂ) + 1 / 2) * (τ : ℂ)))) =
      cexp (π * Complex.I * (τ : ℂ) / 4) * wakimotoG4 τ z := by
    rw [wakimotoG4_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [wakimotoG34_exp_factor, mul_div_assoc]; ring
  rw [hlhs, quarter_exp_sum_eq] at h
  exact wakimotoG_cancel_quarter_exp τ _ _ _ h

/-! ### 3. Theta-Quotient Formulas for $h_1, \dots, h_4$ -/

/-- Closed-form theta-quotient formula for $h_1(\tau, z)$ when
$z \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1270):
$h_1(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{01}(\tau, 0)\,
\frac{\vartheta_{10}(\tau, z)\,\vartheta_{00}(\tau, z)}{\vartheta_{11}(\tau, z)} +
\vartheta_{01}(\tau, z)\right)$. -/
theorem wakimotoH1_eq_theta (τ : ℍ) {z : ℂ} (hz : z ∉ τ.periodPair.lattice) :
    wakimotoH1 τ z =
      1 / 2 * (-Complex.I * τ.theta01 0 * (τ.theta10 z * τ.theta00 z / τ.theta11 z) +
        τ.theta01 z) := by
  have h := tsum_osp32_alt_int 0 τ hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, pow_zero, Finset.range_one,
    Finset.sum_singleton, sub_zero, one_mul, mul_one] at h
  rwa [wakimotoH1_def]

/-- Closed-form theta-quotient formula for $h_2(\tau, z)$ when
$z + \frac{\tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1281):
$h_2(\tau, z) = \frac{1}{2}\left(\vartheta_{01}(\tau, 0)\,
\frac{\vartheta_{00}(\tau, z)\,\vartheta_{10}(\tau, z)}{\vartheta_{01}(\tau, z)} -
i\,\vartheta_{11}(\tau, z)\right)$. -/
theorem wakimotoH2_eq_theta (τ : ℍ) {z : ℂ} (hz : z + (τ : ℂ) / 2 ∉ τ.periodPair.lattice) :
    wakimotoH2 τ z =
      1 / 2 * (τ.theta01 0 * (τ.theta00 z * τ.theta10 z / τ.theta01 z) -
        Complex.I * τ.theta11 z) := by
  have h := tsum_osp32_alt_half_shift 0 τ hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, mul_one, pow_zero, Finset.range_one,
    Finset.sum_singleton, sub_zero, one_mul] at h
  rwa [wakimotoH2_def]

/-- Closed-form theta-quotient formula for $h_3(\tau, z)$ when
$z + \frac{1}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1294):
$h_3(\tau, z) = \frac{1}{2}\left(i\,\vartheta_{01}(\tau, 0)\,
\frac{\vartheta_{11}(\tau, z)\,\vartheta_{01}(\tau, z)}{\vartheta_{10}(\tau, z)} +
\vartheta_{00}(\tau, z)\right)$. -/
theorem wakimotoH3_eq_theta (τ : ℍ) {z : ℂ} (hz : z + 1 / 2 ∉ τ.periodPair.lattice) :
    wakimotoH3 τ z =
      1 / 2 * (Complex.I * τ.theta01 0 * (τ.theta11 z * τ.theta01 z / τ.theta10 z) +
        τ.theta00 z) := by
  have h := tsum_osp32_pos_int 0 τ hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, pow_zero, Finset.range_one,
    Finset.sum_singleton, sub_zero, one_mul, mul_one] at h
  rwa [wakimotoH3_def]

/-- Closed-form theta-quotient formula for $h_4(\tau, z)$ when
$z + \frac{1 + \tau}{2} \notin \mathbb{Z}\tau + \mathbb{Z}$ (Section 4, line 1305):
$h_4(\tau, z) = \frac{1}{2}\left(-i\,\vartheta_{01}(\tau, 0)\,
\frac{\vartheta_{01}(\tau, z)\,\vartheta_{11}(\tau, z)}{\vartheta_{00}(\tau, z)} +
\vartheta_{10}(\tau, z)\right)$. -/
theorem wakimotoH4_eq_theta (τ : ℍ) {z : ℂ}
    (hz : z + (1 + (τ : ℂ)) / 2 ∉ τ.periodPair.lattice) :
    wakimotoH4 τ z =
      1 / 2 * (-Complex.I * τ.theta01 0 * (τ.theta01 z * τ.theta11 z / τ.theta00 z) +
        τ.theta10 z) := by
  have h := tsum_osp32_pos_half_shift 0 τ hz
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_add,
    mul_zero, zero_mul, add_zero, Complex.exp_zero, pow_zero, Finset.range_one,
    Finset.sum_singleton, sub_zero, one_mul, mul_one] at h
  rwa [wakimotoH4_def]

/-! ### 4. Concrete Gaussian Non-Vacuity Witness at $(\tau, z) = (i, 1/3)$ -/

private lemma notMem_I_lattice_of_re {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    w ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hab
  have hre : w.re = (b : ℝ) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using
      (congrArg Complex.re hab).symm
  rw [hre] at h0 h1
  have hb0 : (0 : ℤ) < b := by exact_mod_cast h0
  have hb1 : b < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Concrete non-vacuity witness at $(\tau, z) = (i, 1/3)$ verifying that all four half-period
shifts avoid the Gaussian period lattice $\mathbb{Z}i + \mathbb{Z}$ and all twelve closed-form
theta-quotient formulas hold simultaneously. -/
theorem wakimoto_thetaQuotients_I_witness :
    wakimotoF1 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta00 0 *
        (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta10 (1 / 3) /
          UpperHalfPlane.I.theta11 (1 / 3)) + UpperHalfPlane.I.theta00 (1 / 3)) ∧
    wakimotoF2 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (UpperHalfPlane.I.theta00 0 *
        (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta10 (1 / 3) /
          UpperHalfPlane.I.theta00 (1 / 3)) - Complex.I * UpperHalfPlane.I.theta11 (1 / 3)) ∧
    wakimotoF3 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (Complex.I * UpperHalfPlane.I.theta00 0 *
        (UpperHalfPlane.I.theta00 (1 / 3) * UpperHalfPlane.I.theta11 (1 / 3) /
          UpperHalfPlane.I.theta10 (1 / 3)) + UpperHalfPlane.I.theta01 (1 / 3)) ∧
    wakimotoF4 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta00 0 *
        (UpperHalfPlane.I.theta00 (1 / 3) * UpperHalfPlane.I.theta11 (1 / 3) /
          UpperHalfPlane.I.theta01 (1 / 3)) + UpperHalfPlane.I.theta10 (1 / 3)) ∧
    wakimotoG1 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta10 0 *
        (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta00 (1 / 3) /
          UpperHalfPlane.I.theta11 (1 / 3)) +
        2 * cexp (-π * Complex.I * (UpperHalfPlane.I : ℂ) / 4) *
          UpperHalfPlane.I.theta10 (1 / 3)) ∧
    wakimotoG2 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-UpperHalfPlane.I.theta10 0 *
        (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta00 (1 / 3) /
          UpperHalfPlane.I.theta10 (1 / 3)) +
        2 * Complex.I * cexp (-π * Complex.I * (UpperHalfPlane.I : ℂ) / 4) *
          UpperHalfPlane.I.theta11 (1 / 3)) ∧
    wakimotoG3 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta10 0 *
        (UpperHalfPlane.I.theta10 (1 / 3) * UpperHalfPlane.I.theta11 (1 / 3) /
          UpperHalfPlane.I.theta01 (1 / 3)) +
        2 * cexp (-π * Complex.I * (UpperHalfPlane.I : ℂ) / 4) *
          UpperHalfPlane.I.theta00 (1 / 3)) ∧
    wakimotoG4 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (Complex.I * UpperHalfPlane.I.theta10 0 *
        (UpperHalfPlane.I.theta11 (1 / 3) * UpperHalfPlane.I.theta10 (1 / 3) /
          UpperHalfPlane.I.theta00 (1 / 3)) +
        2 * cexp (-π * Complex.I * (UpperHalfPlane.I : ℂ) / 4) *
          UpperHalfPlane.I.theta01 (1 / 3)) ∧
    wakimotoH1 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta01 0 *
        (UpperHalfPlane.I.theta10 (1 / 3) * UpperHalfPlane.I.theta00 (1 / 3) /
          UpperHalfPlane.I.theta11 (1 / 3)) + UpperHalfPlane.I.theta01 (1 / 3)) ∧
    wakimotoH2 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (UpperHalfPlane.I.theta01 0 *
        (UpperHalfPlane.I.theta00 (1 / 3) * UpperHalfPlane.I.theta10 (1 / 3) /
          UpperHalfPlane.I.theta01 (1 / 3)) - Complex.I * UpperHalfPlane.I.theta11 (1 / 3)) ∧
    wakimotoH3 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (Complex.I * UpperHalfPlane.I.theta01 0 *
        (UpperHalfPlane.I.theta11 (1 / 3) * UpperHalfPlane.I.theta01 (1 / 3) /
          UpperHalfPlane.I.theta10 (1 / 3)) + UpperHalfPlane.I.theta00 (1 / 3)) ∧
    wakimotoH4 UpperHalfPlane.I (1 / 3) =
      1 / 2 * (-Complex.I * UpperHalfPlane.I.theta01 0 *
        (UpperHalfPlane.I.theta01 (1 / 3) * UpperHalfPlane.I.theta11 (1 / 3) /
          UpperHalfPlane.I.theta00 (1 / 3)) + UpperHalfPlane.I.theta10 (1 / 3)) := by
  have hz0 : (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by norm_num) (by norm_num)
  have hz1 : (1 / 3 : ℂ) + 1 / 2 ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by norm_num) (by norm_num)
  have hz2 : (1 / 3 : ℂ) + (UpperHalfPlane.I : ℂ) / 2 ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by simp) (by simp; norm_num)
  have hz3 : (1 / 3 : ℂ) + (1 + (UpperHalfPlane.I : ℂ)) / 2 ∉
      UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re (by simp; norm_num) (by simp; norm_num)
  exact ⟨wakimotoF1_eq_theta UpperHalfPlane.I hz0,
    wakimotoF2_eq_theta UpperHalfPlane.I hz3,
    wakimotoF3_eq_theta UpperHalfPlane.I hz1,
    wakimotoF4_eq_theta UpperHalfPlane.I hz2,
    wakimotoG1_eq_theta UpperHalfPlane.I hz0,
    wakimotoG2_eq_theta UpperHalfPlane.I hz1,
    wakimotoG3_eq_theta UpperHalfPlane.I hz2,
    wakimotoG4_eq_theta UpperHalfPlane.I hz3,
    wakimotoH1_eq_theta UpperHalfPlane.I hz0,
    wakimotoH2_eq_theta UpperHalfPlane.I hz2,
    wakimotoH3_eq_theta UpperHalfPlane.I hz1,
    wakimotoH4_eq_theta UpperHalfPlane.I hz3⟩

end Papers.arxiv_2305_08618

end
