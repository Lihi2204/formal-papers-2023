module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shibsankar Das, Adrish Banerjee, and Zilong Liu, "Root Cross Z-Complementary Pairs with Large ZCZ
Width", arXiv:2308.06687 (v1), https://arxiv.org/abs/2308.06687v1, published in 2022 IEEE
International Symposium on Information Theory (ISIT), Espoo, Finland, 2022, pp. 522-527,
https://doi.org/10.1109/ISIT50566.2022.9834651. Original paper copyright (c) 2022-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_06687.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked 6-ary Examples for Root Cross $Z$-Complementary Pairs (`arXiv:2308.06687v1`)

This module formalizes Section III-A Examples 1 and 2 (Eqs. (5)–(12), Figures 1 and 2) of
Shibsankar Das, Adrish Banerjee, and Zilong Liu, *"Root Cross $Z$-Complementary Pairs with Large
ZCZ Width"* (`arXiv:2308.06687v1`), under standard Lean axioms on canonical `InformationTheory`
carriers from `Papers.arxiv_2308_06687.Defs`.

## Main declarations

* `Papers.arxiv_2308_06687.rootOfUnity_six_eq`, `Papers.arxiv_2308_06687.eisensteinA`,
  `Papers.arxiv_2308_06687.eisensteinB`, `Papers.arxiv_2308_06687.norm_sq_eisenstein`,
  `Papers.arxiv_2308_06687.zmodCrossCorr_six_nat_eq`: $\mathbb{Z}[\omega_6]$ reduction and
  exact integer norm-squared formulas for $6$-ary correlations.
* `Papers.arxiv_2308_06687.example1F`, `Papers.arxiv_2308_06687.example1G`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_example1F`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_example1G`,
  `Papers.arxiv_2308_06687.norm_aacf_sum_example1`,
  `Papers.arxiv_2308_06687.norm_aacf_sum_example1_int`,
  `Papers.arxiv_2308_06687.norm_sq_accf_sum_example1`,
  `Papers.arxiv_2308_06687.norm_sq_accf_sum_example1_int`,
  `Papers.arxiv_2308_06687.norm_accf_sum_example1_tau7_eq`,
  `Papers.arxiv_2308_06687.norm_accf_sum_example1_tau7_bounds`,
  `Papers.arxiv_2308_06687.norm_accf_sum_example1_ne7`,
  `Papers.arxiv_2308_06687.isCrossZComplementaryPair_example1`,
  `Papers.arxiv_2308_06687.isCrossZComplementaryPair_gbfTruncSeq_example1`,
  `Papers.arxiv_2308_06687.not_exists_unit_mul_binary_accf_sum_example1`,
  `Papers.arxiv_2308_06687.not_exists_real_mul_binary_aacf_sum_example1`,
  `Papers.arxiv_2308_06687.not_exists_complex_mul_binary_aacf_sum_example1`: Example 1 (Eqs.
  (5)–(8), Figs. 1–2), exact irrationality/bounds at $\tau = 7$, and direct refutations of
  Appendix Eqs. `\label{C1:aacf:sum:alg:2}` ($\tau = 6, 8$) and `\label{accf:sum:cross:alg:2}`
  ($\tau = 7$).
* `Papers.arxiv_2308_06687.example2F`, `Papers.arxiv_2308_06687.example2G`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_example2F`,
  `Papers.arxiv_2308_06687.gbfTruncSeq_example2G`,
  `Papers.arxiv_2308_06687.norm_aacf_sum_example2`,
  `Papers.arxiv_2308_06687.norm_sq_accf_sum_example2`,
  `Papers.arxiv_2308_06687.norm_accf_sum_example2_tau1_bounds`,
  `Papers.arxiv_2308_06687.norm_accf_sum_example2_tau3_bounds`,
  `Papers.arxiv_2308_06687.not_exists_int_sq_eq_192`,
  `Papers.arxiv_2308_06687.isCrossZComplementaryPair_example2`,
  `Papers.arxiv_2308_06687.isCrossZComplementaryPair_gbfTruncSeq_example2`: Example 2 (Eqs.
  (9)–(12)) and exact bounds refuting the rounded magnitudes $11$ ($\tau = 1$) and $14$
  ($\tau = 3$).

## Source correspondence

* Section III-A, Example 1 (`\label{example:non:power:two}`, lines 233–266, Figs. 1–2) ->
  `example1Perm`, `example1Bipartition`, `example1F`, `example1G`, `example1F_eq_poly`,
  `example1G_eq_poly`, `example1TruncFVec`, `example1TruncGVec`, `truncateSeq_example1F`,
  `truncateSeq_example1G`, `gbfTruncSeq_example1F`, `gbfTruncSeq_example1G`,
  `aacf_sum_example1`, `norm_sq_aacf_sum_example1`, `norm_aacf_sum_example1`,
  `norm_aacf_sum_example1_int`, `norm_sq_accf_sum_example1`, `norm_sq_accf_sum_example1_int`,
  `norm_accf_sum_example1_tau7_eq`, `norm_accf_sum_example1_tau7_bounds`,
  `norm_accf_sum_example1_ne7`, `not_exists_int_sq_eq_112`,
  `isCrossZComplementaryPair_example1`, `isCrossZComplementaryPair_gbfTruncSeq_example1`,
  `not_exists_unit_mul_binary_accf_sum_example1`,
  `not_exists_real_mul_binary_aacf_sum_example1`,
  `not_exists_complex_mul_binary_aacf_sum_example1`
* Section III-A, Example 2 (lines 268–287) -> `example2Bipartition`, `example2F`, `example2G`,
  `example2F_eq_poly`, `example2G_eq_poly`, `example2TruncFVec`, `example2TruncGVec`,
  `truncateSeq_example2F`, `truncateSeq_example2G`, `gbfTruncSeq_example2F`,
  `gbfTruncSeq_example2G`, `example1TruncFVec_ne_example2TruncFVec`,
  `example1TruncGVec_ne_example2TruncGVec`, `norm_sq_aacf_sum_example2`,
  `norm_aacf_sum_example2`, `norm_sq_accf_sum_example2`,
  `norm_accf_sum_example2_tau1_bounds`, `norm_accf_sum_example2_tau3_bounds`,
  `not_exists_int_sq_eq_192`, `isCrossZComplementaryPair_example2`,
  `isCrossZComplementaryPair_gbfTruncSeq_example2`
-/

public section

namespace Papers.arxiv_2308_06687

open PaperLib.InformationTheory

/-! ## Section 1: $\mathbb{Z}[\omega_6]$ Arithmetic for $6$-ary Correlation Evaluation -/

/-- Explicit Euler representation of the primitive sixth root of unity:
$\omega_6 = \cos(\pi/3) + i \sin(\pi/3) = \frac{1}{2} + i \frac{\sqrt{3}}{2}$. -/
theorem rootOfUnity_six_eq :
    rootOfUnity 6 (by decide : 0 < 6) 1 =
      ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 : (1 : ZMod 6) = ((1 : ℤ) : ZMod 6) := by norm_num
  rw [h1, rootOfUnity_intCast]
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((6 : ℕ) : ℂ)) =
      (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]

/-- Real part of $\omega_6$: $\mathrm{Re}(\omega_6) = 1/2$. -/
@[scoped simp]
theorem rootOfUnity_six_re : (rootOfUnity 6 (by decide : 0 < 6) 1).re = 1 / 2 := by
  rw [rootOfUnity_six_eq]; simp

/-- Imaginary part of $\omega_6$: $\mathrm{Im}(\omega_6) = \sqrt{3}/2$. -/
@[scoped simp]
theorem rootOfUnity_six_im : (rootOfUnity 6 (by decide : 0 < 6) 1).im = Real.sqrt 3 / 2 := by
  rw [rootOfUnity_six_eq]; simp

/-- Cyclotomic relation $\omega_6^2 = \omega_6 - 1$ for the primitive sixth root of unity. -/
theorem rootOfUnity_six_sq :
    rootOfUnity 6 (by decide : 0 < 6) 1 ^ 2 = rootOfUnity 6 (by decide : 0 < 6) 1 - 1 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, rootOfUnity_six_re, rootOfUnity_six_im, Complex.sub_re,
      Complex.one_re]
    calc (1 / 2 : ℝ) * (1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)
      _ = 1 / 4 - (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      _ = 1 / 2 - 1 := by rw [hsq3]; ring
  · simp only [sq, Complex.mul_im, rootOfUnity_six_re, rootOfUnity_six_im, Complex.sub_im,
      Complex.one_im]
    ring

/-- Cube of the primitive sixth root of unity: $\omega_6^3 = -1$. -/
theorem rootOfUnity_six_cube : rootOfUnity 6 (by decide : 0 < 6) 1 ^ 3 = -1 := by
  calc rootOfUnity 6 (by decide : 0 < 6) 1 ^ 3
    _ = rootOfUnity 6 (by decide : 0 < 6) 1 ^ 2 * rootOfUnity 6 (by decide : 0 < 6) 1 := by ring
    _ = (rootOfUnity 6 (by decide : 0 < 6) 1 - 1) * rootOfUnity 6 (by decide : 0 < 6) 1 := by
      rw [rootOfUnity_six_sq]
    _ = rootOfUnity 6 (by decide : 0 < 6) 1 ^ 2 - rootOfUnity 6 (by decide : 0 < 6) 1 := by ring
    _ = -1 := by rw [rootOfUnity_six_sq]; ring

/-- Fourth power $\omega_6^4 = -\omega_6$. -/
theorem rootOfUnity_six_pow_four :
    rootOfUnity 6 (by decide : 0 < 6) 1 ^ 4 = -rootOfUnity 6 (by decide : 0 < 6) 1 := by
  calc rootOfUnity 6 (by decide : 0 < 6) 1 ^ 4
    _ = rootOfUnity 6 (by decide : 0 < 6) 1 ^ 3 * rootOfUnity 6 (by decide : 0 < 6) 1 := by ring
    _ = -rootOfUnity 6 (by decide : 0 < 6) 1 := by rw [rootOfUnity_six_cube]; ring

/-- Fifth power $\omega_6^5 = 1 - \omega_6$. -/
theorem rootOfUnity_six_pow_five :
    rootOfUnity 6 (by decide : 0 < 6) 1 ^ 5 = 1 - rootOfUnity 6 (by decide : 0 < 6) 1 := by
  calc rootOfUnity 6 (by decide : 0 < 6) 1 ^ 5
    _ = rootOfUnity 6 (by decide : 0 < 6) 1 ^ 3 *
          rootOfUnity 6 (by decide : 0 < 6) 1 ^ 2 := by ring
    _ = 1 - rootOfUnity 6 (by decide : 0 < 6) 1 := by
      rw [rootOfUnity_six_cube, rootOfUnity_six_sq]; ring

/-- First $\mathbb{Z}[\omega_6]$-coordinate $a(d) \in \mathbb{Z}$ in $\omega_6^d = a(d) +
b(d)\omega_6$ for $d \in \mathbb{Z}_6$. -/
def eisensteinA (d : ZMod 6) : ℤ := ![1, 0, -1, -1, 0, 1] d

/-- Second $\mathbb{Z}[\omega_6]$-coordinate $b(d) \in \mathbb{Z}$ in $\omega_6^d = a(d) +
b(d)\omega_6$ for $d \in \mathbb{Z}_6$. -/
def eisensteinB (d : ZMod 6) : ℤ := ![0, 1, 1, 0, -1, -1] d

/-- Every sixth root of unity $\omega_6^d$ ($d \in \mathbb{Z}_6$) expands in the integral basis
$\{1, \omega_6\}$ as $\mathrm{eisensteinA}(d) + \mathrm{eisensteinB}(d)\omega_6$. -/
theorem rootOfUnity_six_zpow_val (d : ZMod 6) :
    rootOfUnity 6 (by decide : 0 < 6) d =
      (eisensteinA d : ℂ) + (eisensteinB d : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 := by
  have hpow : rootOfUnity 6 (by decide : 0 < 6) d =
      rootOfUnity 6 (by decide : 0 < 6) 1 ^ d.val := by
    have hd : ((d.val : ZMod 6) * 1) = d := by simp
    conv_lhs => rw [← hd]
    exact rootOfUnity_natCast_mul (by decide : 0 < 6) d.val 1
  rw [hpow]
  fin_cases d
  · change rootOfUnity 6 (by decide) 1 ^ 0 = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * _; simp
  · change rootOfUnity 6 (by decide) 1 ^ 1 = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * _; simp
  · change rootOfUnity 6 (by decide) 1 ^ 2 = ((-1 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * _
    rw [rootOfUnity_six_sq]; push_cast; ring
  · change rootOfUnity 6 (by decide) 1 ^ 3 = ((-1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * _
    rw [rootOfUnity_six_cube]; push_cast; ring
  · change rootOfUnity 6 (by decide) 1 ^ 4 = ((0 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * _
    rw [rootOfUnity_six_pow_four]; push_cast; ring
  · change rootOfUnity 6 (by decide) 1 ^ 5 = ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * _
    rw [rootOfUnity_six_pow_five]; push_cast; ring

/-- Decomposition of $\omega_6^{u - v}$ into the $\mathbb{Z}$-basis $\{1, \omega_6\}$. -/
theorem rootOfUnity_six_sub (u v : ZMod 6) :
    rootOfUnity 6 (by decide : 0 < 6) (u - v) =
      (eisensteinA (u - v) : ℂ) +
        (eisensteinB (u - v) : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 :=
  rootOfUnity_six_zpow_val (u - v)

/-- Squared Euclidean norm in $\mathbb{Z}[\omega_6]$:
$\|a + b\omega_6\|^2 = a^2 + ab + b^2$ for all $a, b \in \mathbb{Z}$. -/
theorem norm_sq_eisenstein (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1‖ ^ 2 =
      ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) := by
  have hre : ((a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1).re =
      (a : ℝ) + (b : ℝ) * (1 / 2) := by simp
  have him : ((a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1).im =
      (b : ℝ) * (Real.sqrt 3 / 2) := by simp
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  push_cast
  calc ((a : ℝ) + (b : ℝ) * (1 / 2)) * ((a : ℝ) + (b : ℝ) * (1 / 2)) +
        (b : ℝ) * (Real.sqrt 3 / 2) * ((b : ℝ) * (Real.sqrt 3 / 2))
    _ = ((a : ℝ) + (b : ℝ) * (1 / 2)) ^ 2 +
          (b : ℝ) ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
    _ = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by rw [hsq3]; ring

/-- Linear independence of $\{1, \omega_6\}$ over $\mathbb{Z}$:
$a + b\omega_6 = 0 \iff a = 0 \wedge b = 0$ for all $a, b \in \mathbb{Z}$. -/
theorem eisenstein_eq_zero_iff (a b : ℤ) :
    (a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have him : ((a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1).im = 0 := by
      rw [h, Complex.zero_im]
    have hre : ((a : ℂ) + (b : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1).re = 0 := by
      rw [h, Complex.zero_re]
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      rootOfUnity_six_im, rootOfUnity_six_re, zero_mul, add_zero, zero_add] at him
    have hsqrt3 : 0 < Real.sqrt 3 / 2 := by positivity
    have hb : b = 0 := Int.cast_eq_zero.mp (by nlinarith : (b : ℝ) = 0)
    subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.intCast_re, Int.cast_eq_zero] at hre
    exact ⟨hre, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- First $\mathbb{Z}[\omega_6]$-coordinate ($1$-component) of the non-negative-shift ACCF
$\rho_{\mathbf{x},\mathbf{y}}(\tau)$ for $6$-ary sequences. -/
def accfSixA {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) : ℤ :=
  if hτ : τ < N then
    ∑ k : Fin (N - τ), eisensteinA (x ⟨k.val, by omega⟩ - y ⟨k.val + τ, by omega⟩)
  else 0

/-- Second $\mathbb{Z}[\omega_6]$-coordinate ($\omega_6$-component) of the non-negative-shift ACCF
$\rho_{\mathbf{x},\mathbf{y}}(\tau)$ for $6$-ary sequences. -/
def accfSixB {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) : ℤ :=
  if hτ : τ < N then
    ∑ k : Fin (N - τ), eisensteinB (x ⟨k.val, by omega⟩ - y ⟨k.val + τ, by omega⟩)
  else 0

/-- For any $6$-ary sequences $\mathbf{x}, \mathbf{y} \in \mathbb{Z}_6^N$ and non-negative shift
$\tau \in \mathbb{N}$, `zmodCrossCorr` decomposes into integer coordinates in
$\mathbb{Z}[\omega_6]$. -/
theorem zmodCrossCorr_six_nat_eq {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) :
    zmodCrossCorr (by decide : 0 < 6) x y (τ : ℤ) =
      (accfSixA x y τ : ℂ) +
        (accfSixB x y τ : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 := by
  by_cases hτ : τ < N
  · rw [zmodCrossCorr_of_nonneg_fin (by decide : 0 < 6) x y hτ]
    simp only [accfSixA, accfSixB, hτ, ↓reduceDIte]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rootOfUnity_six_sub _ _
  · have hge : (N : ℤ) ≤ |(τ : ℤ)| := by rw [Nat.abs_cast]; omega
    rw [zmodCrossCorr_eq_zero_of_le (by decide : 0 < 6) x y hge]
    simp [accfSixA, accfSixB, hτ]

/-- Decomposition of the AACF sum $\rho_{\mathbf{x}}(\tau) + \rho_{\mathbf{y}}(\tau)$ in
$\mathbb{Z}[\omega_6]$ for non-negative shift $\tau \in \mathbb{N}$. -/
theorem aacf_six_sum_nat_eq {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) :
    zmodAutoCorr (by decide : 0 < 6) x (τ : ℤ) + zmodAutoCorr (by decide : 0 < 6) y (τ : ℤ) =
      ((accfSixA x x τ + accfSixA y y τ : ℤ) : ℂ) +
        ((accfSixB x x τ + accfSixB y y τ : ℤ) : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 := by
  rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_six_nat_eq, zmodCrossCorr_six_nat_eq]
  push_cast; ring

/-- Exact integer formula for the squared magnitude
$|\rho_{\mathbf{x}}(\tau) + \rho_{\mathbf{y}}(\tau)|^2$ of a $6$-ary sequence pair. -/
theorem norm_sq_aacf_six_sum_nat {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) :
    ‖zmodAutoCorr (by decide : 0 < 6) x (τ : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) y (τ : ℤ)‖ ^ 2 =
      (((accfSixA x x τ + accfSixA y y τ) ^ 2 +
        (accfSixA x x τ + accfSixA y y τ) * (accfSixB x x τ + accfSixB y y τ) +
        (accfSixB x x τ + accfSixB y y τ) ^ 2 : ℤ) : ℝ) := by
  rw [aacf_six_sum_nat_eq, norm_sq_eisenstein]

/-- Decomposition of the ACCF sum $\rho_{\mathbf{x},\mathbf{y}}(\tau) +
\rho_{\mathbf{y},\mathbf{x}}(\tau)$ in $\mathbb{Z}[\omega_6]$ for $\tau \in \mathbb{N}$. -/
theorem accf_six_sum_nat_eq {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) :
    zmodCrossCorr (by decide : 0 < 6) x y (τ : ℤ) +
        zmodCrossCorr (by decide : 0 < 6) y x (τ : ℤ) =
      ((accfSixA x y τ + accfSixA y x τ : ℤ) : ℂ) +
        ((accfSixB x y τ + accfSixB y x τ : ℤ) : ℂ) * rootOfUnity 6 (by decide : 0 < 6) 1 := by
  rw [zmodCrossCorr_six_nat_eq, zmodCrossCorr_six_nat_eq]
  push_cast; ring

/-- Exact integer formula for the squared magnitude
$|\rho_{\mathbf{x},\mathbf{y}}(\tau) + \rho_{\mathbf{y},\mathbf{x}}(\tau)|^2$ of a $6$-ary
sequence pair at non-negative shift $\tau \in \mathbb{N}$. -/
theorem norm_sq_accf_six_sum_nat {N : ℕ} (x y : Fin N → ZMod 6) (τ : ℕ) :
    ‖zmodCrossCorr (by decide : 0 < 6) x y (τ : ℤ) +
        zmodCrossCorr (by decide : 0 < 6) y x (τ : ℤ)‖ ^ 2 =
      (((accfSixA x y τ + accfSixA y x τ) ^ 2 +
        (accfSixA x y τ + accfSixA y x τ) * (accfSixB x y τ + accfSixB y x τ) +
        (accfSixB x y τ + accfSixB y x τ) ^ 2 : ℤ) : ℝ) := by
  rw [accf_six_sum_nat_eq, norm_sq_eisenstein]

private theorem isCrossZComplementaryPair_20_5_of_profiles (u v : Fin 20 → ZMod 6)
    (pA pC : Fin 20 → ℤ)
    (hA : ∀ τ : Fin 20,
      ‖zmodAutoCorr (by decide : 0 < 6) u (τ.val : ℤ) +
          zmodAutoCorr (by decide : 0 < 6) v (τ.val : ℤ)‖ ^ 2 = (pA τ : ℝ))
    (hC : ∀ τ : Fin 20,
      ‖zmodCrossCorr (by decide : 0 < 6) u v (τ.val : ℤ) +
          zmodCrossCorr (by decide : 0 < 6) v u (τ.val : ℤ)‖ ^ 2 = (pC τ : ℝ))
    (hAz : ∀ τ : Fin 20, (1 ≤ τ.val ∧ τ.val ≤ 5) ∨ (15 ≤ τ.val ∧ τ.val < 20) → pA τ = 0)
    (hCz : ∀ τ : Fin 20, 15 ≤ τ.val ∧ τ.val < 20 → pC τ = 0) :
    IsCrossZComplementaryPair 20 5
      (psiQ (by decide : 0 < 6) u) (psiQ (by decide : 0 < 6) v) := by
  rw [isCrossZComplementaryPair_psiQ_iff_nat (by decide : 0 < 6) (by decide : 5 ≤ 20)]
  constructor
  · intro τ hτ
    have hsq := hA ⟨τ, by omega⟩
    rw [hAz ⟨τ, by omega⟩ hτ, Int.cast_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  · intro τ hτ
    have hsq := hC ⟨τ, hτ.2⟩
    rw [hCz ⟨τ, hτ.2⟩ hτ, Int.cast_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq

/-! ## Section 2: Section III-A Example 1 (Eqs. (5)–(8), Figures 1 and 2) -/

/-- Underlying map of the permutation $\pi = (1, 3, 2)$ on $\mathrm{Fin}\ 3$ ($0 \mapsto 0$,
$1 \mapsto 2$, $2 \mapsto 1$) from Section III-A, Examples 1 and 2 (lines 235 and 270). -/
def example1PermFun : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The permutation $\pi = (1, 3, 2)$ is an involution on $\mathrm{Fin}\ 3$. -/
theorem example1PermFun_involutive : Function.Involutive example1PermFun := by
  intro i; fin_cases i <;> rfl

/-- The permutation $\pi = (1, 3, 2)$ of $\{1, 2, 3\}$ (modeled on `Fin 3`) from Section III-A,
Examples 1 and 2 (lines 235 and 270). -/
def example1Perm : Equiv.Perm (Fin 3) := example1PermFun_involutive.toPerm example1PermFun

/-- Evaluation of `example1Perm`. -/
@[simp, grind =]
theorem example1Perm_apply (i : Fin 3) : example1Perm i = example1PermFun i :=
  congr_fun example1PermFun_involutive.coe_toPerm i

/-- The permutation $\pi = (1, 3, 2)$ satisfies `IsPrefixPerm 1` for $\nu = 1$. -/
theorem isPrefixPerm_example1Perm : IsPrefixPerm 1 example1Perm := by
  rw [isPrefixPerm_iff]; intro i hi; revert hi; fin_cases i <;> decide

/-- In Examples 1 and 2 ($n = 5, \nu = 1$), $L = 2^{5-2} - 2^1 = 6$ (line 235). -/
theorem rczcpTruncLen_example1 : rczcpTruncLen 5 1 = 6 := rfl

/-- In Examples 1 and 2 ($n = 5, \nu = 1$), $N = 2^{5-1} + 2^{1+1} = 20$ (line 241). -/
theorem rczcpSeqLen_example1 : rczcpSeqLen 5 1 = 20 := rfl

/-- In Examples 1 and 2 ($n = 5, \nu = 1, \pi = (1, 3, 2)$), $Z = 2^{\pi(2)-1} + 2^1 - 1 = 5$
(line 251). -/
theorem rczcpZCZWidth_example1 :
    rczcpZCZWidth (by decide : 4 ≤ 5) 1 (by decide) example1Perm = 5 := by
  rw [rczcpZCZWidth_def, example1Perm_apply]; decide

/-- In Examples 1 and 2 ($k_1 = 2, k_2 = 3$), $q = \mathrm{lcm}(2, 2, 3) = 6$ (line 235). -/
theorem rczcpModulus_example1 : rczcpModulus 2 3 = 6 := rfl

/-- The bipartition $P = (R_2, R_3)$ with $R_2 = \{1, 4\}$ (`{0, 3}`) and $R_3 = \{2, 3, 5\}$
(`{1, 2, 4}`) from Example 1 (line 235). -/
def example1Bipartition : Bipartition 5 where
  part1 := {0, 3}
  part2 := {1, 2, 4}
  disjoint := by decide
  union_eq := by decide

/-- The Example 1 bipartition $P = (\{1, 4\}, \{2, 3, 5\})$ has non-empty parts. -/
theorem isProper_example1Bipartition : example1Bipartition.IsProper := by
  rw [Bipartition.isProper_iff]; decide

/-- Linear coefficients $[c_1, c_2, c_3, c_4] = [2, 3, 0, 5] \in \mathbb{Z}_6^4$ of Examples 1
and 2 (lines 235 and 270). -/
def example1Coeff : Fin 4 → ZMod 6 := ![2, 3, 0, 5]

/-- Constant term $c_0 = 4 \in \mathbb{Z}_6$ of Examples 1 and 2 (lines 235 and 270). -/
def example1C0 : ZMod 6 := 4

/-- The first $6$-ary GBF $f_P : \mathbb{Z}_2^5 \to \mathbb{Z}_6$ of Example 1 (lines 235–238). -/
def example1F : GBF 5 6 :=
  rczcpF (by decide : 4 ≤ 5) 2 3 example1Bipartition example1Perm example1Coeff example1C0

/-- The second $6$-ary GBF $g_P : \mathbb{Z}_2^5 \to \mathbb{Z}_6$ of Example 1 (lines 235–240). -/
def example1G : GBF 5 6 :=
  rczcpG (by decide : 4 ≤ 5) 2 3 example1Bipartition example1Perm example1Coeff example1C0

/-- Equation (5) (lines 237–238): explicit algebraic normal form of $f_P$ in Example 1. -/
theorem example1F_eq_poly (x : Fin 5 → ZMod 2) :
    example1F x =
      3 * ((bitComp (x 2)).val : ZMod 6) * ((bitComp (x 4)).val : ZMod 6) *
          (((bitComp (x 0)).val : ZMod 6) + ((bitComp (x 1)).val : ZMod 6)) +
        3 * ((x 2).val : ZMod 6) * ((x 4).val : ZMod 6) *
          (((x 0).val : ZMod 6) + ((x 1).val : ZMod 6)) +
        3 * ((x 0).val : ZMod 6) * ((x 4).val : ZMod 6) +
        3 * ((x 0).val : ZMod 6) + 5 * ((x 1).val : ZMod 6) +
        2 * (((x 2).val : ZMod 6) + ((x 4).val : ZMod 6)) := by revert x; decide

/-- Equation (6) (lines 239–240): explicit algebraic normal form of $g_P$ in Example 1. -/
theorem example1G_eq_poly (x : Fin 5 → ZMod 2) :
    example1G x =
      3 * ((bitComp (x 2)).val : ZMod 6) * ((bitComp (x 4)).val : ZMod 6) *
          (((bitComp (x 0)).val : ZMod 6) + ((bitComp (x 1)).val : ZMod 6)) +
        3 * ((x 2).val : ZMod 6) * ((x 4).val : ZMod 6) *
          (((x 0).val : ZMod 6) + ((x 1).val : ZMod 6)) +
        3 * ((x 0).val : ZMod 6) * ((x 4).val : ZMod 6) +
        3 * ((x 0).val : ZMod 6) + 5 * ((x 1).val : ZMod 6) +
        2 * ((x 2).val : ZMod 6) + 5 * ((x 4).val : ZMod 6) := by revert x; decide

/-- The explicit length-$20$ truncated $6$-ary sequence $\mathbf{f}_P^{(6)}$ of Example 1,
Eq. (7) (line 244). -/
def example1TruncFVec : Fin 20 → ZMod 6 :=
  ![1, 4, 0, 0, 2, 2, 2, 5, 1, 4, 2, 2, 1, 1, 4, 1, 0, 3, 2, 2]

/-- The explicit length-$20$ truncated $6$-ary sequence $\mathbf{g}_P^{(6)}$ of Example 1,
Eq. (8) (line 245). -/
def example1TruncGVec : Fin 20 → ZMod 6 :=
  ![1, 4, 0, 0, 2, 2, 2, 5, 1, 4, 5, 5, 4, 4, 1, 4, 3, 0, 5, 5]

/-- Verification of Eq. (7) (line 244): truncating `gbfSeq example1F` by $L = 6$ yields
`example1TruncFVec`. -/
theorem truncateSeq_example1F (i : Fin 20) :
    truncateSeq 6 (by decide) (gbfSeq example1F) ⟨i.val, by omega⟩ = example1TruncFVec i := by
  have hbin : binVec 5 (i.val + 6) = fun l ↦ (((i.val + 6) / 2 ^ l.val % 2 : ℕ) : ZMod 2) :=
    funext fun l ↦ by simp [binVec, littleEndianBit_val]
  rw [truncateSeq_apply, gbfSeq_apply, hbin]
  clear hbin; revert i; decide

/-- Verification of Eq. (8) (line 245): truncating `gbfSeq example1G` by $L = 6$ yields
`example1TruncGVec`. -/
theorem truncateSeq_example1G (i : Fin 20) :
    truncateSeq 6 (by decide) (gbfSeq example1G) ⟨i.val, by omega⟩ = example1TruncGVec i := by
  have hbin : binVec 5 (i.val + 6) = fun l ↦ (((i.val + 6) / 2 ^ l.val % 2 : ℕ) : ZMod 2) :=
    funext fun l ↦ by simp [binVec, littleEndianBit_val]
  rw [truncateSeq_apply, gbfSeq_apply, hbin]
  clear hbin; revert i; decide

/-- Truncating `gbfSeq example1F` by $L = 6$ equals `example1TruncFVec` (Eq. (7), line 244). -/
theorem gbfTruncSeq_example1F :
    gbfTruncSeq example1F 6 (by decide) = example1TruncFVec := by
  ext i
  exact truncateSeq_example1F i

/-- Truncating `gbfSeq example1G` by $L = 6$ equals `example1TruncGVec` (Eq. (8), line 245). -/
theorem gbfTruncSeq_example1G :
    gbfTruncSeq example1G 6 (by decide) = example1TruncGVec := by
  ext i
  exact truncateSeq_example1G i

/-- Exact complex AACF sum profile of Example 1 across all shifts $\tau \in \{0, \dots, 19\}$. -/
noncomputable def example1AACFSumProfile : Fin 20 → ℂ :=
  ![40, 0, 0, 0, 0, 0, 8 - 8 * rootOfUnity 6 (by decide : 0 < 6) 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]

/-- Exact AACF sum magnitude profile
$(40, \mathbf{0}_{1\times 5}, 8, 0, 8, \mathbf{0}_{1\times 11})$ of Example 1 (line 248 and
Figure 1 `\label{fig:AACF:sum:RCZCP}`). -/
def example1AACFSumNormProfile : Fin 20 → ℝ :=
  ![40, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact integer ACCF sum squared-magnitude profile of Example 1. -/
def example1ACCFSumNormSqIntProfile : Fin 20 → ℤ :=
  ![0, 144, 0, 64, 0, 16, 0, 112, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact real ACCF sum squared-magnitude profile of Example 1 (lines 249–250 and Figure 2
`\label{fig:ACCF:sum:RCZCP}`, where $\sqrt{112} = 4\sqrt{7} \approx 10.583$ at $\tau = 7$ is
rounded to `11` in line 250). -/
def example1ACCFSumNormSqProfile : Fin 20 → ℝ :=
  ![0, 144, 0, 64, 0, 16, 0, 112, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem accfSixA_aacf_sum_example1 (τ : Fin 20) :
    accfSixA example1TruncFVec example1TruncFVec τ.val +
      accfSixA example1TruncGVec example1TruncGVec τ.val =
      (![40, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) τ := by
  fin_cases τ <;> decide

private theorem accfSixB_aacf_sum_example1 (τ : Fin 20) :
    accfSixB example1TruncFVec example1TruncFVec τ.val +
      accfSixB example1TruncGVec example1TruncGVec τ.val =
      (![0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) τ := by
  fin_cases τ <;> decide

/-- Exact evaluation of the AACF sum $\rho_{\mathbf{f}_P^{(6)}}(\tau) +
\rho_{\mathbf{g}_P^{(6)}}(\tau)$ across all shifts $\tau \in \{0, \dots, 19\}$ in Example 1. -/
theorem aacf_sum_example1 (τ : Fin 20) :
    zmodAutoCorr (by decide : 0 < 6) example1TruncFVec (τ.val : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) example1TruncGVec (τ.val : ℤ) =
      example1AACFSumProfile τ := by
  rw [aacf_six_sum_nat_eq, accfSixA_aacf_sum_example1, accfSixB_aacf_sum_example1]
  fin_cases τ <;> simp [example1AACFSumProfile, sub_eq_add_neg]

private theorem int_norm_sq_aacf_sum_example1 (τ : Fin 20) :
    (accfSixA example1TruncFVec example1TruncFVec τ.val +
        accfSixA example1TruncGVec example1TruncGVec τ.val) ^ 2 +
      (accfSixA example1TruncFVec example1TruncFVec τ.val +
        accfSixA example1TruncGVec example1TruncGVec τ.val) *
        (accfSixB example1TruncFVec example1TruncFVec τ.val +
          accfSixB example1TruncGVec example1TruncGVec τ.val) +
      (accfSixB example1TruncFVec example1TruncFVec τ.val +
        accfSixB example1TruncGVec example1TruncGVec τ.val) ^ 2 =
      (![1600, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) τ := by
  fin_cases τ <;> decide

/-- Exact squared-magnitude profile of the AACF sum in Example 1 across all shifts
$\tau \in \{0, \dots, 19\}$. -/
theorem norm_sq_aacf_sum_example1 (τ : Fin 20) :
    ‖zmodAutoCorr (by decide : 0 < 6) example1TruncFVec (τ.val : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) example1TruncGVec (τ.val : ℤ)‖ ^ 2 =
      (example1AACFSumNormProfile τ) ^ 2 := by
  rw [norm_sq_aacf_six_sum_nat, int_norm_sq_aacf_sum_example1]
  fin_cases τ <;> simp [example1AACFSumNormProfile] <;> norm_num

/-- Verification of the $C_1$ AACF sum magnitude profile of Example 1 (line 248 and Figure 1
`\label{fig:AACF:sum:RCZCP}`). -/
theorem norm_aacf_sum_example1 (τ : Fin 20) :
    ‖zmodAutoCorr (by decide : 0 < 6) example1TruncFVec (τ.val : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) example1TruncGVec (τ.val : ℤ)‖ =
      example1AACFSumNormProfile τ := by
  have hnonneg : 0 ≤ example1AACFSumNormProfile τ := by
    fin_cases τ <;> simp [example1AACFSumNormProfile]
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp (norm_sq_aacf_sum_example1 τ)

/-- Full two-sided AACF sum magnitude profile of Example 1 across all integer shifts
$\tau \in \{-19, \dots, 19\}$ ($|\tau| < 20$), matching Figure 1 `\label{fig:AACF:sum:RCZCP}`. -/
theorem norm_aacf_sum_example1_int (τ : ℤ) (hτ : |τ| < 20) :
    ‖zmodAutoCorr (by decide : 0 < 6) example1TruncFVec τ +
        zmodAutoCorr (by decide : 0 < 6) example1TruncGVec τ‖ =
      example1AACFSumNormProfile ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩ := by
  rcases Int.natAbs_eq τ with hpos | hneg
  · conv_lhs => rw [hpos]
    exact norm_aacf_sum_example1 ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩
  · conv_lhs => rw [hneg, zmodAutoCorr_neg, zmodAutoCorr_neg, ← star_add, norm_star]
    exact norm_aacf_sum_example1 ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩

private theorem int_norm_sq_accf_sum_example1 (τ : Fin 20) :
    (accfSixA example1TruncFVec example1TruncGVec τ.val +
        accfSixA example1TruncGVec example1TruncFVec τ.val) ^ 2 +
      (accfSixA example1TruncFVec example1TruncGVec τ.val +
        accfSixA example1TruncGVec example1TruncFVec τ.val) *
        (accfSixB example1TruncFVec example1TruncGVec τ.val +
          accfSixB example1TruncGVec example1TruncFVec τ.val) +
      (accfSixB example1TruncFVec example1TruncGVec τ.val +
        accfSixB example1TruncGVec example1TruncFVec τ.val) ^ 2 =
      example1ACCFSumNormSqIntProfile τ := by
  fin_cases τ <;> decide

/-- Verification of the $C_2$ ACCF sum squared-magnitude profile of Example 1 (lines 249–250 and
Figure 2 `\label{fig:ACCF:sum:RCZCP}`). -/
theorem norm_sq_accf_sum_example1 (τ : Fin 20) :
    ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec (τ.val : ℤ) +
        zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec (τ.val : ℤ)‖ ^ 2 =
      example1ACCFSumNormSqProfile τ := by
  rw [norm_sq_accf_six_sum_nat, int_norm_sq_accf_sum_example1]
  fin_cases τ <;> simp [example1ACCFSumNormSqIntProfile, example1ACCFSumNormSqProfile]

/-- Full two-sided ACCF sum squared-magnitude profile of Example 1 across all integer shifts
$\tau \in \{-19, \dots, 19\}$ ($|\tau| < 20$), matching Figure 2 `\label{fig:ACCF:sum:RCZCP}`. -/
theorem norm_sq_accf_sum_example1_int (τ : ℤ) (hτ : |τ| < 20) :
    ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec τ +
        zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec τ‖ ^ 2 =
      example1ACCFSumNormSqProfile
        ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩ := by
  rcases Int.natAbs_eq τ with hpos | hneg
  · conv_lhs => rw [hpos]
    exact norm_sq_accf_sum_example1 ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩
  · conv_lhs =>
      rw [hneg, zmodCrossCorr_neg, zmodCrossCorr_neg, add_comm (star _), ← star_add, norm_star]
    exact norm_sq_accf_sum_example1 ⟨τ.natAbs, by rw [Int.abs_eq_natAbs] at hτ; omega⟩

/-- Exact ACCF sum magnitude $\sqrt{112} = 4\sqrt{7}$ at shift $\tau = 7$ in Example 1
(lines 249–250 and Figure 2 `\label{fig:ACCF:sum:RCZCP}`). -/
theorem norm_accf_sum_example1_tau7_eq :
    ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
        zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ =
      Real.sqrt 112 := by
  have h := norm_sq_accf_sum_example1 ⟨7, by decide⟩
  simp only [example1ACCFSumNormSqProfile] at h
  change ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
      zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ ^ 2 = 112 at h
  rw [← Real.sqrt_sq (norm_nonneg _), h]

/-- Exact bounds $10.5 < \sqrt{112} < 10.6$ refuting the rounded integer `11` printed in line 250
for Example 1 at $\tau = 7$. -/
theorem norm_accf_sum_example1_tau7_bounds :
    (10.5 : ℝ) <
        ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
          zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
          zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ < 10.6 ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
          zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ ≠ 11 := by
  rw [norm_accf_sum_example1_tau7_eq]
  have hsq : (Real.sqrt 112) ^ 2 = 112 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 112 := Real.sqrt_nonneg _
  have h1 : (10.5 : ℝ) < Real.sqrt 112 := by nlinarith
  have h2 : Real.sqrt 112 < 10.6 := by nlinarith
  exact ⟨h1, h2, by linarith⟩

/-- Exact integer ACCF sum magnitudes (`0`, `12`, `8`, `4`) for Example 1 across all shifts
$\tau \in \{0, \dots, 19\}$ with $\tau \ne 7$ (line 250 and Figure 2 `\label{fig:ACCF:sum:RCZCP}`).
-/
theorem norm_accf_sum_example1_ne7 (τ : Fin 20) (hτ : τ ≠ 7) :
    ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec (τ.val : ℤ) +
        zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec (τ.val : ℤ)‖ =
      if τ = 1 then 12
      else if τ = 3 then 8
      else if τ = 5 then 4
      else if τ = 9 then 4
      else 0 := by
  have hsq := norm_sq_accf_sum_example1 τ
  have hnonneg :
      0 ≤ (if τ = 1 then (12 : ℝ) else if τ = 3 then 8
        else if τ = 5 then 4 else if τ = 9 then 4 else 0) := by
    split_ifs <;> norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp ?_
  rw [hsq]
  split_ifs with h1 h3 h5 h9
  · subst h1; simp [example1ACCFSumNormSqProfile]; norm_num
  · subst h3; simp [example1ACCFSumNormSqProfile]; norm_num
  · subst h5; simp [example1ACCFSumNormSqProfile]; norm_num
  · subst h9; simp [example1ACCFSumNormSqProfile]; norm_num
  · rw [zero_pow (by norm_num)]
    fin_cases τ <;> simp_all [example1ACCFSumNormSqProfile]

/-- The integer $112 = 16 \cdot 7$ is not a perfect square in $\mathbb{Z}$; hence the exact ACCF
sum magnitude $\sqrt{112} = 4\sqrt{7}$ at shift $\tau = 7$ in Example 1 is irrational. -/
theorem not_exists_int_sq_eq_112 : ¬ ∃ m : ℤ, m ^ 2 = 112 := by
  rintro ⟨m, hm⟩
  have hbound : m ∈ Finset.Icc (-10 : ℤ) 10 := by rw [Finset.mem_Icc]; constructor <;> nlinarith
  exact (by decide : ∀ k ∈ Finset.Icc (-10 : ℤ) 10, k ^ 2 ≠ 112) m hbound hm

/-- The truncated sequence pair $(\mathbf{f}_P^{(6)}, \mathbf{g}_P^{(6)})$ of Example 1 forms a
$6$-ary $(20, 5)$-CZCP on `InformationTheory.IsCrossZComplementaryPair` (line 251). -/
theorem isCrossZComplementaryPair_example1 :
    IsCrossZComplementaryPair 20 5
      (psiQ (by decide : 0 < 6) example1TruncFVec)
      (psiQ (by decide : 0 < 6) example1TruncGVec) :=
  isCrossZComplementaryPair_20_5_of_profiles example1TruncFVec example1TruncGVec
    ![1600, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    example1ACCFSumNormSqIntProfile
    (fun τ ↦ by rw [norm_sq_aacf_six_sum_nat, int_norm_sq_aacf_sum_example1])
    (fun τ ↦ by rw [norm_sq_accf_six_sum_nat, int_norm_sq_accf_sum_example1])
    (by decide) (by decide)

/-- The truncated GBF sequence pair `(gbfTruncSeq example1F 6 _, gbfTruncSeq example1G 6 _)` of
Example 1 forms a $6$-ary $(20, 5)$-CZCP on `InformationTheory.IsCrossZComplementaryPair`
(line 251). -/
theorem isCrossZComplementaryPair_gbfTruncSeq_example1 :
    IsCrossZComplementaryPair 20 5
      (psiQ (by decide : 0 < 6) (gbfTruncSeq example1F 6 (by decide)))
      (psiQ (by decide : 0 < 6) (gbfTruncSeq example1G 6 (by decide))) := by
  rw [gbfTruncSeq_example1F, gbfTruncSeq_example1G]
  exact isCrossZComplementaryPair_example1

/-- Binary reduction $[c_1 \bmod 2, \dots, c_4 \bmod 2] \in \mathbb{Z}_2^4$ of `example1Coeff`. -/
def example1BinCoeff : Fin 4 → ZMod 2 := fun i ↦ ((example1Coeff i).val : ZMod 2)

/-- Binary reduction $c_0 \bmod 2 \in \mathbb{Z}_2$ of `example1C0`. -/
def example1BinC0 : ZMod 2 := ((example1C0).val : ZMod 2)

private theorem rootOfUnity_two_eq_intCast (x : ZMod 2) :
    ∃ m : ℤ, rootOfUnity 2 (by decide : 0 < 2) x = (m : ℂ) := by
  have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hx with rfl | rfl
  · exact ⟨1, by rw [rootOfUnity_zero]; simp⟩
  · refine ⟨-1, ?_⟩
    have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by norm_num
    rw [h1, rootOfUnity_intCast]
    have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) =
        Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]; simp

private theorem zmodCrossCorr_two_eq_intCast {N : ℕ} (u v : Fin N → ZMod 2) {τ : ℕ} (hτ : τ < N) :
    ∃ m : ℤ, zmodCrossCorr (by decide : 0 < 2) u v (τ : ℤ) = (m : ℂ) := by
  rw [zmodCrossCorr_of_nonneg_fin (by decide : 0 < 2) u v hτ]
  choose f hf using fun k : Fin (N - τ) ↦
    rootOfUnity_two_eq_intCast (u ⟨k.val, by omega⟩ - v ⟨k.val + τ, by omega⟩)
  refine ⟨∑ k : Fin (N - τ), f k, ?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hf k

/-- **Direct refutation of Appendix Eq. `\label{accf:sum:cross:alg:2}` at $\tau = 7$**:
for Example 1 ($n = 5, \nu = 1, q = 6$), the $6$-ary ACCF sum at $\tau = 7$ cannot equal any
unit-modulus scalar $w$ times the binary ACCF sum of ANY Huang pair
$(\mathbf{f}^{(6)}, \mathbf{g}^{(6)})$ using $\pi = (1, 3, 2)$ and arbitrary binary linear terms
$(c_B, c_{B,0})$, because the left-hand side has squared norm $112$ whereas the right-hand side
has squared norm $m^2$ for an integer $m \in \mathbb{Z}$. -/
theorem not_exists_unit_mul_binary_accf_sum_example1 (cB : Fin 4 → ZMod 2) (cB₀ : ZMod 2) :
    ¬ ∃ w : ℂ, ‖w‖ = 1 ∧
      zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
        zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7 =
      w * (zmodCrossCorr (by decide : 0 < 2)
            (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
            (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6
              (by decide)) 7 +
          zmodCrossCorr (by decide : 0 < 2)
            (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6
              (by decide))
            (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide)) 7) := by
  rintro ⟨w, hw, heq⟩
  obtain ⟨m₁, hm₁⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 7) (by decide)
  obtain ⟨m₂, hm₂⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 7) (by decide)
  have hnorm := norm_sq_accf_sum_example1 ⟨7, by decide⟩
  simp only [example1ACCFSumNormSqProfile] at hnorm
  have hsq : ‖zmodCrossCorr (by decide : 0 < 6) example1TruncFVec example1TruncGVec 7 +
      zmodCrossCorr (by decide : 0 < 6) example1TruncGVec example1TruncFVec 7‖ ^ 2 =
      (((m₁ + m₂) ^ 2 : ℤ) : ℝ) := by
    rw [heq]
    change ‖w * (zmodCrossCorr (by decide : 0 < 2) _ _ ((7 : ℕ) : ℤ) +
        zmodCrossCorr (by decide : 0 < 2) _ _ ((7 : ℕ) : ℤ))‖ ^ 2 = _
    rw [hm₁, hm₂, ← Int.cast_add, norm_mul, hw, one_mul, Complex.norm_intCast, sq_abs]
    norm_cast
  have heqR : (((m₁ + m₂) ^ 2 : ℤ) : ℝ) = ((112 : ℤ) : ℝ) := by rw [← hsq]; simpa using hnorm
  exact not_exists_int_sq_eq_112 ⟨m₁ + m₂, Int.cast_injective heqR⟩

/-- **Real-scalar refutation of Appendix Eq. (24) at $\tau = 6$**:
for Example 1 ($n = 5, \nu = 1, q = 6$), the $6$-ary AACF sum at $\tau = 6$ cannot equal any
real scalar $w \in \mathbb{R}$ (such as $\omega_2^c = \pm 1$ for integer $c$ from Lemma 2's
Cases I–IV) times the binary AACF sum of ANY Huang pair $(\mathbf{f}^{(6)}, \mathbf{g}^{(6)})$
using $\pi = (1, 3, 2)$ and arbitrary binary linear terms $(c_B, c_{B,0})$, because the left-hand
side equals $8 - 8\omega_6$ with imaginary part $-4\sqrt{3} \ne 0$, whereas any binary AACF sum is
an integer $m \in \mathbb{Z}$ so $(w : \mathbb{C}) m$ has imaginary part $0$. -/
theorem not_exists_real_mul_binary_aacf_sum_example1 (cB : Fin 4 → ZMod 2) (cB₀ : ZMod 2) :
    ¬ ∃ w : ℝ,
      zmodAutoCorr (by decide : 0 < 6) example1TruncFVec 6 +
        zmodAutoCorr (by decide : 0 < 6) example1TruncGVec 6 =
      (w : ℂ) * (zmodAutoCorr (by decide : 0 < 2)
            (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide)) 6 +
          zmodAutoCorr (by decide : 0 < 2)
            (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6
              (by decide)) 6) := by
  rintro ⟨w, heq⟩
  obtain ⟨m₁, hm₁⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 6) (by decide)
  obtain ⟨m₂, hm₂⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 6) (by decide)
  have hlhs : zmodAutoCorr (by decide : 0 < 6) example1TruncFVec 6 +
      zmodAutoCorr (by decide : 0 < 6) example1TruncGVec 6 =
      8 - 8 * rootOfUnity 6 (by decide : 0 < 6) 1 := by
    simpa [example1AACFSumProfile] using aacf_sum_example1 ⟨6, by decide⟩
  simp only [Nat.cast_ofNat] at hm₁ hm₂
  rw [hlhs, zmodAutoCorr_def, zmodAutoCorr_def, hm₁, hm₂] at heq
  have him := congrArg Complex.im heq
  simp at him

/-- **Direct complex-scalar refutation of Appendix Eq. (24) across
shifts $\tau = 6, 8$**: for Example 1 ($n = 5, \nu = 1, q = 6$), there does not exist ANY complex
scalar $w \in \mathbb{C}$ (in particular no $w = \omega_2^c = e^{i\pi c}$ for any $c \in
\mathbb{R}$)
simultaneously relating the $6$-ary AACF sums at $\tau = 6$ and $\tau = 8$ to those of ANY binary
Huang pair $(\mathbf{f}^{(6)}, \mathbf{g}^{(6)})$ using $\pi = (1, 3, 2)$ and arbitrary binary
linear terms $(c_B, c_{B,0})$, because the $\tau = 8$ sum equals $8 \in \mathbb{R} \setminus \{0\}$
(forcing $w \in \mathbb{R}$), contradicting `not_exists_real_mul_binary_aacf_sum_example1` at
$\tau = 6$. -/
theorem not_exists_complex_mul_binary_aacf_sum_example1 (cB : Fin 4 → ZMod 2) (cB₀ : ZMod 2) :
    ¬ ∃ w : ℂ,
      (zmodAutoCorr (by decide : 0 < 6) example1TruncFVec 6 +
          zmodAutoCorr (by decide : 0 < 6) example1TruncGVec 6 =
        w * (zmodAutoCorr (by decide : 0 < 2)
              (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide)) 6 +
            zmodAutoCorr (by decide : 0 < 2)
              (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6
                (by decide)) 6)) ∧
      (zmodAutoCorr (by decide : 0 < 6) example1TruncFVec 8 +
          zmodAutoCorr (by decide : 0 < 6) example1TruncGVec 8 =
        w * (zmodAutoCorr (by decide : 0 < 2)
              (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide)) 8 +
            zmodAutoCorr (by decide : 0 < 2)
              (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6
                (by decide)) 8)) := by
  rintro ⟨w, h6, h8⟩
  obtain ⟨m₁, hm₁⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 8) (by decide)
  obtain ⟨m₂, hm₂⟩ := zmodCrossCorr_two_eq_intCast
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (gbfTruncSeq (huangCompanionGBF (by decide : 4 ≤ 5) example1Perm cB cB₀) 6 (by decide))
    (τ := 8) (by decide)
  have hlhs8 : zmodAutoCorr (by decide : 0 < 6) example1TruncFVec 8 +
      zmodAutoCorr (by decide : 0 < 6) example1TruncGVec 8 = 8 := by
    simpa [example1AACFSumProfile] using aacf_sum_example1 ⟨8, by decide⟩
  simp only [Nat.cast_ofNat] at hm₁ hm₂
  rw [hlhs8, zmodAutoCorr_def, zmodAutoCorr_def, hm₁, hm₂, ← Int.cast_add] at h8
  have hmne : ((m₁ + m₂ : ℤ) : ℝ) ≠ 0 := by
    intro h0
    have h0C : ((m₁ + m₂ : ℤ) : ℂ) = 0 := by exact_mod_cast h0
    rw [h0C, mul_zero] at h8
    norm_num at h8
  have hwim : w.im = 0 := by
    have him := congrArg Complex.im h8
    simp only [Complex.im_ofNat, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hmne
  have hwreal : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim])
  rw [hwreal] at h6
  exact not_exists_real_mul_binary_aacf_sum_example1 cB cB₀ ⟨w.re, h6⟩

/-! ## Section 3: Section III-A Example 2 (lines 268–287, Eqs. (9)–(12)) -/

/-- The bipartition $P = (R_2, R_3)$ with $R_2 = \{1, 3\}$ (`{0, 2}`) and $R_3 = \{2, 4, 5\}$
(`{1, 3, 4}`) from Example 2 (line 270). -/
def example2Bipartition : Bipartition 5 where
  part1 := {0, 2}
  part2 := {1, 3, 4}
  disjoint := by decide
  union_eq := by decide

/-- The Example 2 bipartition $P = (\{1, 3\}, \{2, 4, 5\})$ has non-empty parts. -/
theorem isProper_example2Bipartition : example2Bipartition.IsProper := by
  rw [Bipartition.isProper_iff]; decide

/-- The bipartitions of Examples 1 and 2 are distinct (line 268). -/
theorem example2Bipartition_ne_example1Bipartition :
    example2Bipartition ≠ example1Bipartition := by
  intro h
  have h1 : (2 : Fin 5) ∈ example2Bipartition.part1 := by decide
  rw [h] at h1; revert h1; decide

/-- The first $6$-ary GBF $f_P : \mathbb{Z}_2^5 \to \mathbb{Z}_6$ of Example 2 (lines 270–273). -/
def example2F : GBF 5 6 :=
  rczcpF (by decide : 4 ≤ 5) 2 3 example2Bipartition example1Perm example1Coeff example1C0

/-- The second $6$-ary GBF $g_P : \mathbb{Z}_2^5 \to \mathbb{Z}_6$ of Example 2 (lines 270–275). -/
def example2G : GBF 5 6 :=
  rczcpG (by decide : 4 ≤ 5) 2 3 example2Bipartition example1Perm example1Coeff example1C0

/-- Equation (9) (lines 272–273): explicit algebraic normal form of $f_P$ in Example 2. -/
theorem example2F_eq_poly (x : Fin 5 → ZMod 2) :
    example2F x =
      3 * ((bitComp (x 2)).val : ZMod 6) * ((bitComp (x 4)).val : ZMod 6) *
          (((bitComp (x 0)).val : ZMod 6) + ((bitComp (x 1)).val : ZMod 6)) +
        3 * ((x 2).val : ZMod 6) * ((x 4).val : ZMod 6) *
          (((x 0).val : ZMod 6) + ((x 1).val : ZMod 6)) +
        3 * ((x 0).val : ZMod 6) * ((x 4).val : ZMod 6) +
        3 * ((x 0).val : ZMod 6) +
        5 * (((x 1).val : ZMod 6) + ((x 3).val : ZMod 6)) +
        3 * ((x 2).val : ZMod 6) + 2 * ((x 4).val : ZMod 6) := by revert x; decide

/-- Equation (10) (lines 274–275): explicit algebraic normal form of $g_P$ in Example 2. -/
theorem example2G_eq_poly (x : Fin 5 → ZMod 2) :
    example2G x =
      3 * ((bitComp (x 2)).val : ZMod 6) * ((bitComp (x 4)).val : ZMod 6) *
          (((bitComp (x 0)).val : ZMod 6) + ((bitComp (x 1)).val : ZMod 6)) +
        3 * ((x 2).val : ZMod 6) * ((x 4).val : ZMod 6) *
          (((x 0).val : ZMod 6) + ((x 1).val : ZMod 6)) +
        3 * ((x 0).val : ZMod 6) * ((x 4).val : ZMod 6) +
        3 * ((x 0).val : ZMod 6) + 5 * ((x 1).val : ZMod 6) +
        3 * ((x 2).val : ZMod 6) +
        5 * (((x 3).val : ZMod 6) + ((x 4).val : ZMod 6)) := by revert x; decide

/-- The explicit length-$20$ truncated $6$-ary sequence $\mathbf{f}_P^{(6)}$ of Example 2,
Eq. (11) (line 279). -/
def example2TruncFVec : Fin 20 → ZMod 6 :=
  ![2, 5, 5, 5, 1, 1, 2, 5, 1, 4, 2, 2, 1, 1, 5, 2, 1, 4, 1, 1]

/-- The explicit length-$20$ truncated $6$-ary sequence $\mathbf{g}_P^{(6)}$ of Example 2,
Eq. (12) (line 280). -/
def example2TruncGVec : Fin 20 → ZMod 6 :=
  ![2, 5, 5, 5, 1, 1, 2, 5, 1, 4, 5, 5, 4, 4, 2, 5, 4, 1, 4, 4]

/-- Verification of Eq. (11) (line 279): truncating `gbfSeq example2F` by $L = 6$ yields
`example2TruncFVec`. -/
theorem truncateSeq_example2F (i : Fin 20) :
    truncateSeq 6 (by decide) (gbfSeq example2F) ⟨i.val, by omega⟩ = example2TruncFVec i := by
  have hbin : binVec 5 (i.val + 6) = fun l ↦ (((i.val + 6) / 2 ^ l.val % 2 : ℕ) : ZMod 2) :=
    funext fun l ↦ by simp [binVec, littleEndianBit_val]
  rw [truncateSeq_apply, gbfSeq_apply, hbin]
  clear hbin; revert i; decide

/-- Verification of Eq. (12) (line 280): truncating `gbfSeq example2G` by $L = 6$ yields
`example2TruncGVec`. -/
theorem truncateSeq_example2G (i : Fin 20) :
    truncateSeq 6 (by decide) (gbfSeq example2G) ⟨i.val, by omega⟩ = example2TruncGVec i := by
  have hbin : binVec 5 (i.val + 6) = fun l ↦ (((i.val + 6) / 2 ^ l.val % 2 : ℕ) : ZMod 2) :=
    funext fun l ↦ by simp [binVec, littleEndianBit_val]
  rw [truncateSeq_apply, gbfSeq_apply, hbin]
  clear hbin; revert i; decide

/-- Truncating `gbfSeq example2F` by $L = 6$ equals `example2TruncFVec` (Eq. (11), line 279). -/
theorem gbfTruncSeq_example2F :
    gbfTruncSeq example2F 6 (by decide) = example2TruncFVec := by
  ext i
  exact truncateSeq_example2F i

/-- Truncating `gbfSeq example2G` by $L = 6$ equals `example2TruncGVec` (Eq. (12), line 280). -/
theorem gbfTruncSeq_example2G :
    gbfTruncSeq example2G 6 (by decide) = example2TruncGVec := by
  ext i
  exact truncateSeq_example2G i

/-- The truncated sequence $\mathbf{f}_P^{(6)}$ of Example 2 differs from Example 1 (line 286). -/
theorem example1TruncFVec_ne_example2TruncFVec : example1TruncFVec ≠ example2TruncFVec := by
  intro h; have h0 := congr_fun h 0; revert h0; decide

/-- The truncated sequence $\mathbf{g}_P^{(6)}$ of Example 2 differs from Example 1 (line 286). -/
theorem example1TruncGVec_ne_example2TruncGVec : example1TruncGVec ≠ example2TruncGVec := by
  intro h; have h0 := congr_fun h 0; revert h0; decide

/-- Exact integer ACCF sum squared-magnitude profile of Example 2. -/
def example2ACCFSumNormSqIntProfile : Fin 20 → ℤ :=
  ![0, 112, 0, 192, 0, 16, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact real ACCF sum squared-magnitude profile of Example 2 (lines 284–285, where
$\sqrt{112} = 4\sqrt{7} \approx 10.583$ at $\tau = 1$ and $\sqrt{192} = 8\sqrt{3} \approx 13.856$
at $\tau = 3$ are rounded to `11` and `14` in line 285). -/
def example2ACCFSumNormSqProfile : Fin 20 → ℝ :=
  ![0, 112, 0, 192, 0, 16, 0, 16, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem int_norm_sq_aacf_sum_example2 (τ : Fin 20) :
    (accfSixA example2TruncFVec example2TruncFVec τ.val +
        accfSixA example2TruncGVec example2TruncGVec τ.val) ^ 2 +
      (accfSixA example2TruncFVec example2TruncFVec τ.val +
        accfSixA example2TruncGVec example2TruncGVec τ.val) *
        (accfSixB example2TruncFVec example2TruncFVec τ.val +
          accfSixB example2TruncGVec example2TruncGVec τ.val) +
      (accfSixB example2TruncFVec example2TruncFVec τ.val +
        accfSixB example2TruncGVec example2TruncGVec τ.val) ^ 2 =
      (![1600, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 20 → ℤ) τ := by
  fin_cases τ <;> decide

/-- Exact squared-magnitude profile of the AACF sum in Example 2 across all shifts
$\tau \in \{0, \dots, 19\}$. -/
theorem norm_sq_aacf_sum_example2 (τ : Fin 20) :
    ‖zmodAutoCorr (by decide : 0 < 6) example2TruncFVec (τ.val : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) example2TruncGVec (τ.val : ℤ)‖ ^ 2 =
      (example1AACFSumNormProfile τ) ^ 2 := by
  rw [norm_sq_aacf_six_sum_nat, int_norm_sq_aacf_sum_example2]
  fin_cases τ <;> simp [example1AACFSumNormProfile] <;> norm_num

/-- Verification of the $C_1$ AACF sum magnitude profile of Example 2 (line 283). -/
theorem norm_aacf_sum_example2 (τ : Fin 20) :
    ‖zmodAutoCorr (by decide : 0 < 6) example2TruncFVec (τ.val : ℤ) +
        zmodAutoCorr (by decide : 0 < 6) example2TruncGVec (τ.val : ℤ)‖ =
      example1AACFSumNormProfile τ := by
  have hnonneg : 0 ≤ example1AACFSumNormProfile τ := by
    fin_cases τ <;> simp [example1AACFSumNormProfile]
  exact (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp (norm_sq_aacf_sum_example2 τ)

private theorem int_norm_sq_accf_sum_example2 (τ : Fin 20) :
    (accfSixA example2TruncFVec example2TruncGVec τ.val +
        accfSixA example2TruncGVec example2TruncFVec τ.val) ^ 2 +
      (accfSixA example2TruncFVec example2TruncGVec τ.val +
        accfSixA example2TruncGVec example2TruncFVec τ.val) *
        (accfSixB example2TruncFVec example2TruncGVec τ.val +
          accfSixB example2TruncGVec example2TruncFVec τ.val) +
      (accfSixB example2TruncFVec example2TruncGVec τ.val +
        accfSixB example2TruncGVec example2TruncFVec τ.val) ^ 2 =
      example2ACCFSumNormSqIntProfile τ := by
  fin_cases τ <;> decide

/-- Verification of the $C_2$ ACCF sum squared-magnitude profile of Example 2 (lines 284–285). -/
theorem norm_sq_accf_sum_example2 (τ : Fin 20) :
    ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec (τ.val : ℤ) +
        zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec (τ.val : ℤ)‖ ^ 2 =
      example2ACCFSumNormSqProfile τ := by
  rw [norm_sq_accf_six_sum_nat, int_norm_sq_accf_sum_example2]
  fin_cases τ <;> simp [example2ACCFSumNormSqIntProfile, example2ACCFSumNormSqProfile]

/-- Exact bounds $10.5 < \sqrt{112} < 10.6$ refuting the rounded integer `11` printed in line 285
for Example 2 at $\tau = 1$. -/
theorem norm_accf_sum_example2_tau1_bounds :
    (10.5 : ℝ) <
        ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 1 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 1‖ ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 1 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 1‖ < 10.6 ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 1 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 1‖ ≠ 11 := by
  set x := ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 1 +
      zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 1‖
  have hsq : x ^ 2 = 112 := by
    have h := norm_sq_accf_sum_example2 ⟨1, by decide⟩
    simpa [example2ACCFSumNormSqProfile] using h
  have hnn : 0 ≤ x := norm_nonneg _
  have h1 : (10.5 : ℝ) < x := by nlinarith
  have h2 : x < 10.6 := by nlinarith
  exact ⟨h1, h2, by linarith⟩

/-- Exact bounds $13.8 < \sqrt{192} < 13.9$ refuting the rounded integer `14` printed in line 285
for Example 2 at $\tau = 3$. -/
theorem norm_accf_sum_example2_tau3_bounds :
    (13.8 : ℝ) <
        ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 3 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 3‖ ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 3 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 3‖ < 13.9 ∧
      ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 3 +
          zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 3‖ ≠ 14 := by
  set x := ‖zmodCrossCorr (by decide : 0 < 6) example2TruncFVec example2TruncGVec 3 +
      zmodCrossCorr (by decide : 0 < 6) example2TruncGVec example2TruncFVec 3‖
  have hsq : x ^ 2 = 192 := by
    have h := norm_sq_accf_sum_example2 ⟨3, by decide⟩
    simpa [example2ACCFSumNormSqProfile] using h
  have hnn : 0 ≤ x := norm_nonneg _
  have h1 : (13.8 : ℝ) < x := by nlinarith
  have h2 : x < 13.9 := by nlinarith
  exact ⟨h1, h2, by linarith⟩

/-- The integer $192 = 64 \cdot 3$ is not a perfect square in $\mathbb{Z}$; hence the exact ACCF
sum magnitude $\sqrt{192} = 8\sqrt{3} \approx 13.856$ at shift $\tau = 3$ in Example 2 (rounded
to `14` on line 285) is irrational. -/
theorem not_exists_int_sq_eq_192 : ¬ ∃ m : ℤ, m ^ 2 = 192 := by
  rintro ⟨m, hm⟩
  have hbound : m ∈ Finset.Icc (-13 : ℤ) 13 := by rw [Finset.mem_Icc]; constructor <;> nlinarith
  exact (by decide : ∀ k ∈ Finset.Icc (-13 : ℤ) 13, k ^ 2 ≠ 192) m hbound hm

/-- The truncated sequence pair $(\mathbf{f}_P^{(6)}, \mathbf{g}_P^{(6)})$ of Example 2 forms a
$6$-ary $(20, 5)$-CZCP on `InformationTheory.IsCrossZComplementaryPair` (line 286). -/
theorem isCrossZComplementaryPair_example2 :
    IsCrossZComplementaryPair 20 5
      (psiQ (by decide : 0 < 6) example2TruncFVec)
      (psiQ (by decide : 0 < 6) example2TruncGVec) :=
  isCrossZComplementaryPair_20_5_of_profiles example2TruncFVec example2TruncGVec
    ![1600, 0, 0, 0, 0, 0, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    example2ACCFSumNormSqIntProfile
    (fun τ ↦ by rw [norm_sq_aacf_six_sum_nat, int_norm_sq_aacf_sum_example2])
    (fun τ ↦ by rw [norm_sq_accf_six_sum_nat, int_norm_sq_accf_sum_example2])
    (by decide) (by decide)

/-- The truncated GBF sequence pair `(gbfTruncSeq example2F 6 _, gbfTruncSeq example2G 6 _)` of
Example 2 forms a $6$-ary $(20, 5)$-CZCP on `InformationTheory.IsCrossZComplementaryPair`
(line 286). -/
theorem isCrossZComplementaryPair_gbfTruncSeq_example2 :
    IsCrossZComplementaryPair 20 5
      (psiQ (by decide : 0 < 6) (gbfTruncSeq example2F 6 (by decide)))
      (psiQ (by decide : 0 < 6) (gbfTruncSeq example2G 6 (by decide))) := by
  rw [gbfTruncSeq_example2F, gbfTruncSeq_example2G]
  exact isCrossZComplementaryPair_example2

end Papers.arxiv_2308_06687
