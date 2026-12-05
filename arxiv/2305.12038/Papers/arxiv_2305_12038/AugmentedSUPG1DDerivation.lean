/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.AugmentedSUPG1DParams
public import Papers.arxiv_2305_12038.OneDimExact

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Sqrt

/-!
# Appendix C Derivation, Characteristic Factorization, and Non-Singularity for 1D ASU

This module formalizes the full algebraic derivation of the augmented SUPG (ASU) modified
parameters from Appendix C of Esmaily and Jia (`arXiv:2305.12038v1`),
together with branch-cut-free factorization of the discrete characteristic polynomial and
non-singularity of the ASU denominator on $|\beta| < \pi^2 / 3$.

## Main declarations

* Appendix C derivation: `asu_charRootPlus_mul_step_div`, `asu_charRootMinus_mul_step_div`,
  `asu_cexp_charRootPlus_node`, `asu_cexp_charRootMinus_node`, `asu_cexp_sum_eq_cosh`,
  `asu_cexp_sub_eq_sinh`, `asu_derivation_B9`, `asu_derivation_B10_poly_factor`,
  `asu_derivation_B10`, `asu_derivation_inadmissible_root`, `asu_derivation_unique_roots`.
* Factorization and non-singularity: `discreteCharPoly_asu_factor`,
  `discreteCharPoly_asu_exp_plus`, `discreteCharPoly_asu_exp_minus`, `asu_stencil_den_eq`,
  `cosh_asuGamma_add_two_cosh_ne_zero`, `asuAlphaHat_ofReal_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`):
  * Appendix C, –: `asu_charRootPlus_mul_step_div`
    through `asu_derivation_unique_roots`.
  * Section 2.8: `discreteCharPoly_asu_factor`,
    `discreteCharPoly_asu_exp_plus`, `discreteCharPoly_asu_exp_minus`, `asu_stencil_den_eq`,
    `cosh_asuGamma_add_two_cosh_ne_zero`, `asuAlphaHat_ofReal_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_12038

/-! ### 1. Appendix C Derivation of Modified ASU Parameters -/

section AppendixCDerivation

private lemma complex_sqrt_mul_ofReal_nonneg (z : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    Complex.sqrt z * (c : ℂ) = Complex.sqrt (z * (c : ℂ) ^ 2) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · set w₁ : ℂ := Complex.sqrt z * (c : ℂ)
    set w₂ : ℂ := Complex.sqrt (z * (c : ℂ) ^ 2)
    have hsq : w₁ ^ 2 = w₂ ^ 2 := by
      dsimp [w₁, w₂]
      rw [mul_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · have hre1 : 0 ≤ w₁.re := by
        dsimp [w₁]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonneg (Complex.sqrt_re_nonneg z) hpos.le
      have hre2 : 0 ≤ w₂.re := Complex.sqrt_re_nonneg _
      have hre_eq : w₁.re = -w₂.re := by rw [h, Complex.neg_re]
      have hw1_re : w₁.re = 0 := by linarith
      have hw2_re : w₂.re = 0 := by linarith
      have hz_re : (Complex.sqrt z).re = 0 := by
        dsimp [w₁] at hw1_re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hw1_re
        exact (mul_eq_zero.mp hw1_re).resolve_right hpos.ne'
      have hz_im_nonneg : 0 ≤ (Complex.sqrt z).im := by
        have hsq_z : Complex.sqrt z ^ 2 = z := Complex.sq_sqrt z
        have hzim0 : 0 ≤ z.im := by
          have h := congrArg Complex.im hsq_z
          simp only [sq, Complex.mul_im] at h
          rw [hz_re, zero_mul, mul_zero, add_zero] at h
          linarith
        exact Complex.sqrt_im_nonneg hzim0
      have him1 : 0 ≤ w₁.im := by
        dsimp [w₁]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        exact mul_nonneg hz_im_nonneg hpos.le
      have him2 : 0 ≤ w₂.im := by
        have hsq_w2 : w₂ ^ 2 = z * (c : ℂ) ^ 2 := Complex.sq_sqrt _
        have hw2_im0 : (z * (c : ℂ) ^ 2).im = 0 := by
          have h := congrArg Complex.im hsq_w2
          rw [sq, Complex.mul_im, hw2_re, zero_mul, mul_zero, add_zero] at h
          exact h.symm
        exact Complex.sqrt_im_nonneg hw2_im0.ge
      have him_eq : w₁.im = -w₂.im := by rw [h, Complex.neg_im]
      have hw1_im : w₁.im = 0 := by linarith
      have hw2_im : w₂.im = 0 := by linarith
      exact Complex.ext (hw1_re.trans hw2_re.symm) (hw1_im.trans hw2_im.symm)

private lemma step_div_P_W (a ω L κ h : ℝ) (hL : 0 < L) :
    (pecletNumber a L κ : ℂ) * ((h / L : ℝ) : ℂ) = elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) ∧
      ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq ω L κ : ℂ)) *
          ((h / L : ℝ) : ℂ) ^ 2 =
        elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) ^ 2 +
          6 * Complex.I * elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ) := by
  constructor
  · rw [pecletNumber_def, elemPeclet_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  · rw [pecletNumber_def, womersleySq_def, elemPeclet_def, elemWomersley_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

/-- Scaling of `charRootPlus` by element step ratio `h / L` (`h ≥ 0`, `L > 0`):
$r_1 (h / L) = \alpha + \gamma$. -/
theorem asu_charRootPlus_mul_step_div {a ω L κ h : ℝ} (hL : 0 < L) (hh : 0 ≤ h) :
    charRootPlus a ω L κ * ((h / L : ℝ) : ℂ) =
      elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) +
        asuGamma (elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ)) := by
  have ⟨hP, hW⟩ := step_div_P_W a ω L κ h hL
  rw [charRootPlus_def, add_mul, complex_sqrt_mul_ofReal_nonneg _ (div_nonneg hh hL.le),
    asuGamma_def, hP, hW]

/-- Scaling of `charRootMinus` by element step ratio `h / L` (`h ≥ 0`, `L > 0`):
$r_2 (h / L) = \alpha - \gamma$. -/
theorem asu_charRootMinus_mul_step_div {a ω L κ h : ℝ} (hL : 0 < L) (hh : 0 ≤ h) :
    charRootMinus a ω L κ * ((h / L : ℝ) : ℂ) =
      elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) -
        asuGamma (elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ)) := by
  have ⟨hP, hW⟩ := step_div_P_W a ω L κ h hL
  rw [charRootMinus_def, sub_mul, complex_sqrt_mul_ofReal_nonneg _ (div_nonneg hh hL.le),
    asuGamma_def, hP, hW]

/-- Exponential identity at mesh node `x_A`:
$\exp(r_1 x_A / L) = \exp(\alpha + \gamma)^A$. -/
theorem asu_cexp_charRootPlus_node (a ω κ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A : ℕ) :
    Complex.exp (charRootPlus a ω L κ * ((Real.uniformMeshNode 0 L N A / L : ℝ) : ℂ)) =
      Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) +
        asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ A := by
  have hh : 0 ≤ L / N := div_nonneg hL.le (Nat.cast_nonneg N)
  have _ := hN
  rw [uniformMeshNode_zero_left, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    show charRootPlus a ω L κ * ((A : ℂ) * ((L / N : ℝ) : ℂ) / (L : ℂ)) =
      (A : ℂ) * (charRootPlus a ω L κ * (((L / N : ℝ) / L : ℝ) : ℂ)) by
      push_cast; ring,
    asu_charRootPlus_mul_step_div hL hh, Complex.exp_nat_mul]

/-- Exponential identity at mesh node `x_A`:
$\exp(r_2 x_A / L) = \exp(\alpha - \gamma)^A$. -/
theorem asu_cexp_charRootMinus_node (a ω κ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A : ℕ) :
    Complex.exp (charRootMinus a ω L κ * ((Real.uniformMeshNode 0 L N A / L : ℝ) : ℂ)) =
      Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) -
        asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ A := by
  have hh : 0 ≤ L / N := div_nonneg hL.le (Nat.cast_nonneg N)
  have _ := hN
  rw [uniformMeshNode_zero_left, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    show charRootMinus a ω L κ * ((A : ℂ) * ((L / N : ℝ) : ℂ) / (L : ℂ)) =
      (A : ℂ) * (charRootMinus a ω L κ * (((L / N : ℝ) / L : ℝ) : ℂ)) by
      push_cast; ring,
    asu_charRootMinus_mul_step_div hL hh, Complex.exp_nat_mul]

/-- Hyperbolic sum identity
$\exp(\alpha + \gamma) + \exp(\alpha - \gamma) = 2 \exp(\alpha) \cosh(\gamma)$. -/
theorem asu_cexp_sum_eq_cosh (α γ : ℂ) :
    Complex.exp (α + γ) + Complex.exp (α - γ) = 2 * Complex.exp α * Complex.cosh γ := by
  have h := Complex.two_cosh γ
  have hinv : (Complex.exp γ)⁻¹ = Complex.exp (-γ) := (Complex.exp_neg γ).symm
  rw [Complex.exp_add, Complex.exp_sub]
  calc
    Complex.exp α * Complex.exp γ + Complex.exp α / Complex.exp γ
      = Complex.exp α * (Complex.exp γ + Complex.exp (-γ)) := by
          rw [div_eq_mul_inv, hinv, mul_add]
    _ = Complex.exp α * (2 * Complex.cosh γ) := by rw [h]
    _ = 2 * Complex.exp α * Complex.cosh γ := by ring

/-- Hyperbolic difference identity
$\exp(\alpha + \gamma) - \exp(\alpha - \gamma) = 2 \exp(\alpha) \sinh(\gamma)$. -/
theorem asu_cexp_sub_eq_sinh (α γ : ℂ) :
    Complex.exp (α + γ) - Complex.exp (α - γ) = 2 * Complex.exp α * Complex.sinh γ := by
  have h := Complex.two_sinh γ
  have hinv : (Complex.exp γ)⁻¹ = Complex.exp (-γ) := (Complex.exp_neg γ).symm
  rw [Complex.exp_add, Complex.exp_sub]
  calc
    Complex.exp α * Complex.exp γ - Complex.exp α / Complex.exp γ
      = Complex.exp α * (Complex.exp γ - Complex.exp (-γ)) := by
          rw [div_eq_mul_inv, hinv, mul_sub]
    _ = Complex.exp α * (2 * Complex.sinh γ) := by rw [h]
    _ = 2 * Complex.exp α * Complex.sinh γ := by ring

/-- Rearrangement of the trace matching equation to solve for $\hat\alpha$ in terms of
$i \hat\beta$. -/
theorem asu_derivation_B9 {α γ αHat βHat : ℂ}
    (hB7 : (1 + 2 * Complex.I * βHat) / (1 - αHat - Complex.I * βHat) =
      Complex.exp α * Complex.cosh γ)
    (hden : 1 - αHat - Complex.I * βHat ≠ 0) (hcosh : Complex.cosh γ ≠ 0) :
    αHat = 1 - Complex.I * βHat -
      (1 + 2 * Complex.I * βHat) / (Complex.exp α * Complex.cosh γ) := by
  have hexp : Complex.exp α * Complex.cosh γ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero α) hcosh
  have hmul := (div_eq_iff hden).mp hB7
  have h1 : 1 - αHat - Complex.I * βHat =
      (1 + 2 * Complex.I * βHat) / (Complex.exp α * Complex.cosh γ) := by
    rw [eq_div_iff hexp]
    linear_combination -hmul
  linear_combination -h1

/-- Factorization of the quadratic in $y = i \hat\beta$ arising in Appendix C. -/
theorem asu_derivation_B10_poly_factor (Cα Cγ y : ℂ) :
    (4 * Cα + 2 * Cγ) * y ^ 2 + (4 * Cα - Cγ) * y + (Cα - Cγ) =
      (2 * y + 1) * ((2 * Cα + Cγ) * y + (Cα - Cγ)) := by
  ring

/-- Derivation of the quadratic equation in $i \hat\beta$ from the trace and discriminant matching
conditions. -/
theorem asu_derivation_B10 {α γ αHat βHat : ℂ}
    (hB9 : αHat = 1 - Complex.I * βHat -
      (1 + 2 * Complex.I * βHat) / (Complex.exp α * Complex.cosh γ))
    (hB8sq : (αHat ^ 2 - 3 * βHat ^ 2 + 6 * Complex.I * βHat) /
      (1 - αHat - Complex.I * βHat) ^ 2 = (Complex.exp α * Complex.sinh γ) ^ 2)
    (hden : 1 - αHat - Complex.I * βHat ≠ 0) (hcosh : Complex.cosh γ ≠ 0) :
    (4 * Complex.cosh α + 2 * Complex.cosh γ) * (Complex.I * βHat) ^ 2 +
        (4 * Complex.cosh α - Complex.cosh γ) * (Complex.I * βHat) +
        (Complex.cosh α - Complex.cosh γ) =
      0 := by
  set y : ℂ := Complex.I * βHat
  set e : ℂ := Complex.exp α
  set Cγ : ℂ := Complex.cosh γ
  have he : e ≠ 0 := Complex.exp_ne_zero α
  have hy2 : -βHat ^ 2 = y ^ 2 := by dsimp [y]; rw [mul_pow, Complex.I_sq]; ring
  have h1_eq : 1 - αHat - y = (1 + 2 * y) / (e * Cγ) := by rw [hB9]; dsimp [y]; ring
  have hcleared : αHat ^ 2 + 3 * y ^ 2 + 6 * y =
      ((1 + 2 * y) ^ 2 / (e * Cγ) ^ 2) * (e ^ 2 * (Cγ ^ 2 - 1)) := by
    have hmul := (div_eq_iff (pow_ne_zero 2 hden)).mp hB8sq
    rw [← div_pow, ← h1_eq, ← Complex.sinh_sq, ← mul_pow]
    calc
      αHat ^ 2 + 3 * y ^ 2 + 6 * y
        = αHat ^ 2 - 3 * βHat ^ 2 + 6 * Complex.I * βHat := by
            rw [← hy2]; dsimp [y]; ring
      _ = (e * Complex.sinh γ) ^ 2 * (1 - αHat - Complex.I * βHat) ^ 2 := hmul
      _ = (1 - αHat - y) ^ 2 * (e * Complex.sinh γ) ^ 2 := by dsimp [y]; ring
  have hcosh_α : 2 * e * Complex.cosh α = e ^ 2 + 1 := by
    have h2 : 2 * Complex.cosh α = Complex.exp α + Complex.exp (-α) := Complex.two_cosh α
    rw [Complex.exp_neg] at h2
    calc
      2 * e * Complex.cosh α = e * (2 * Complex.cosh α) := by ring
      _ = e * (e + e⁻¹) := by rw [h2]
      _ = e ^ 2 + 1 := by field_simp [he]
  have hB9' : αHat = 1 - y - (1 + 2 * y) / (e * Cγ) := by rw [hB9]; dsimp [y]; ring
  have hmain :
      e * Cγ ^ 2 * ((1 - y - (1 + 2 * y) / (e * Cγ)) ^ 2 + 3 * y ^ 2 + 6 * y -
          ((1 + 2 * y) ^ 2 / (e * Cγ) ^ 2) * (e ^ 2 * (Cγ ^ 2 - 1))) =
        2 * ((1 + 2 * y) * (((e ^ 2 + 1) / e + Cγ) * y + ((e ^ 2 + 1) / (2 * e) - Cγ))) := by
    field_simp [he, hcosh]; ring
  have hCα1 : (e ^ 2 + 1) / e = 2 * Complex.cosh α := by
    rw [div_eq_iff he]; linear_combination -hcosh_α
  have hCα2 : (e ^ 2 + 1) / (2 * e) = Complex.cosh α := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero he)]; linear_combination -hcosh_α
  have hscaled :
      2 * ((1 + 2 * y) * ((2 * Complex.cosh α + Cγ) * y + (Complex.cosh α - Cγ))) = 0 := by
    rw [← hCα1, ← hCα2, ← hmain, ← hB9', hcleared, sub_self, mul_zero]
  rw [asu_derivation_B10_poly_factor]
  dsimp only [y, Cγ] at hscaled
  linear_combination hscaled / 2

/-- Inadmissibility of the spurious root $i \hat\beta = -1 / 2$ when $\cosh \gamma \ne 0$:
substituting it into the trace matching equation gives $0 = \exp(\alpha) \cosh(\gamma) \ne 0$. -/
theorem asu_derivation_inadmissible_root {α γ αHat βHat : ℂ}
    (hy : Complex.I * βHat = -(1 / 2 : ℂ)) (hcosh : Complex.cosh γ ≠ 0) :
    (1 + 2 * Complex.I * βHat) / (1 - αHat - Complex.I * βHat) ≠
      Complex.exp α * Complex.cosh γ := by
  rw [mul_assoc (2 : ℂ) Complex.I βHat, hy, show (1 + 2 * -(1 / 2 : ℂ)) = 0 by ring, zero_div]
  exact (mul_ne_zero (Complex.exp_ne_zero α) hcosh).symm

/-- Unique determination of $\hat\alpha$ and $\hat\beta$ from the trace and squared discriminant
equations when $\cosh \gamma \ne 0$ and $\cosh \gamma + 2 \cosh \alpha \ne 0$. -/
theorem asu_derivation_unique_roots {α β αHat βHat : ℂ}
    (hB7 : (1 + 2 * Complex.I * βHat) / (1 - αHat - Complex.I * βHat) =
      Complex.exp α * Complex.cosh (asuGamma α β))
    (hB8sq : (αHat ^ 2 - 3 * βHat ^ 2 + 6 * Complex.I * βHat) /
      (1 - αHat - Complex.I * βHat) ^ 2 =
      (Complex.exp α * Complex.sinh (asuGamma α β)) ^ 2)
    (hden : 1 - αHat - Complex.I * βHat ≠ 0)
    (hcosh : Complex.cosh (asuGamma α β) ≠ 0)
    (hsum : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    αHat = asuAlphaHat α β ∧ βHat = asuBetaHat α β := by
  have hB9 := asu_derivation_B9 hB7 hden hcosh
  have hB10 := asu_derivation_B10 hB9 hB8sq hden hcosh
  rw [asu_derivation_B10_poly_factor, mul_eq_zero] at hB10
  have hnot : 2 * (Complex.I * βHat) + 1 ≠ 0 := by
    intro h0
    have hy : Complex.I * βHat = -(1 / 2 : ℂ) := by linear_combination h0 / 2
    exact asu_derivation_inadmissible_root hy hcosh hB7
  have hlin : (2 * Complex.cosh α + Complex.cosh (asuGamma α β)) * (Complex.I * βHat) +
      (Complex.cosh α - Complex.cosh (asuGamma α β)) = 0 := hB10.resolve_left hnot
  have hy_val : Complex.I * βHat =
      (Complex.cosh (asuGamma α β) - Complex.cosh α) /
        (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by
    rw [eq_div_iff hsum]
    linear_combination hlin
  have hβ_val : βHat = asuBetaHat α β := by
    rw [asuBetaHat_def]
    calc
      βHat = -Complex.I * (Complex.I * βHat) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * ((Complex.cosh (asuGamma α β) - Complex.cosh α) /
            (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α)) := by rw [hy_val]
      _ = -Complex.I * (Complex.cosh (asuGamma α β) - Complex.cosh α) /
            (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by ring
  have hα_val : αHat = asuAlphaHat α β := by
    rw [hB9, mul_assoc (2 : ℂ) Complex.I βHat, hy_val, asuAlphaHat_def]
    have hexp_sub : Complex.exp (-α) = 2 * Complex.cosh α - Complex.exp α := by
      have h2 := Complex.two_cosh α
      linear_combination -h2
    have hsinh_eq : 2 * Complex.sinh α = 2 * Complex.exp α - 2 * Complex.cosh α := by
      have h2s := Complex.two_sinh α
      have h2c := Complex.two_cosh α
      linear_combination h2s + h2c
    set Cγ := Complex.cosh (asuGamma α β)
    set Cα := Complex.cosh α
    have hpart1 : 1 - (Cγ - Cα) / (Cγ + 2 * Cα) = (3 * Cα) / (Cγ + 2 * Cα) := by
      rw [one_sub_div hsum]; ring_nf
    have hpart2 : (1 + 2 * ((Cγ - Cα) / (Cγ + 2 * Cα))) / (Complex.exp α * Cγ) =
        (3 * (Complex.exp α)⁻¹) / (Cγ + 2 * Cα) := by
      have hnum : 1 + 2 * ((Cγ - Cα) / (Cγ + 2 * Cα)) = (3 * Cγ) / (Cγ + 2 * Cα) := by
        field_simp [hsum]; ring
      rw [hnum, div_div, show (Cγ + 2 * Cα) * (Complex.exp α * Cγ) =
          (Complex.exp α * (Cγ + 2 * Cα)) * Cγ by ring, mul_div_mul_right _ _ hcosh,
        mul_comm (Complex.exp α) _, ← div_div, div_eq_mul_inv]
      ring
    calc
      1 - (Cγ - Cα) / (Cγ + 2 * Cα) -
        (1 + 2 * ((Cγ - Cα) / (Cγ + 2 * Cα))) / (Complex.exp α * Cγ)
        = (3 * Cα) / (Cγ + 2 * Cα) - (3 * (Complex.exp α)⁻¹) / (Cγ + 2 * Cα) := by
          rw [hpart1, hpart2]
      _ = (3 * Cα - 3 * Complex.exp (-α)) / (Cγ + 2 * Cα) := by
          rw [← sub_div, Complex.exp_neg]
      _ = 3 * Complex.sinh α / (Cγ + 2 * Cα) := by
          rw [hexp_sub]
          congr 1
          linear_combination -3 * hsinh_eq / 2
  exact ⟨hα_val, hβ_val⟩

end AppendixCDerivation

/-! ### 2. Branch-Cut-Free Factorization and Non-Singularity on `|β| < π² / 3` -/

section FactorizationAndNonSingularity

/-- Exact branch-cut-free factorization of `discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β) ρ`
whenever `cosh (asuGamma α β) + 2 cosh α ≠ 0`. -/
theorem discreteCharPoly_asu_factor {α β : ℂ}
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) (ρ : ℂ) :
    discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β) ρ =
      (-3 * Complex.exp (-α) / (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α)) *
        (ρ - Complex.exp (α + asuGamma α β)) * (ρ - Complex.exp (α - asuGamma α β)) := by
  rw [discreteCharPoly_def, asuAlphaHat_def, mul_assoc (4 : ℂ) Complex.I (asuBetaHat α β),
    I_mul_asuBetaHat]
  set γ := asuGamma α β
  set D := Complex.cosh γ + 2 * Complex.cosh α
  have hsum : Complex.exp (α + γ) + Complex.exp (α - γ) = 2 * Complex.exp α * Complex.cosh γ :=
    asu_cexp_sum_eq_cosh α γ
  have hprod : Complex.exp (α + γ) * Complex.exp (α - γ) = Complex.exp (2 * α) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h_em : Complex.exp (-α) = Complex.cosh α - Complex.sinh α :=
    (Complex.cosh_sub_sinh α).symm
  have h_ep : Complex.exp α = Complex.cosh α + Complex.sinh α :=
    (Complex.cosh_add_sinh α).symm
  have h_e2 : Complex.exp (-α) * Complex.exp (2 * α) = Complex.exp α := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h_e1 : Complex.exp (-α) * Complex.exp α = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hrhs :
      (-3 * Complex.exp (-α) / D) * (ρ - Complex.exp (α + γ)) * (ρ - Complex.exp (α - γ)) =
        (-3 * Complex.exp (-α) * ρ ^ 2 + 6 * Complex.cosh γ * ρ - 3 * Complex.exp α) / D := by
    calc
      (-3 * Complex.exp (-α) / D) * (ρ - Complex.exp (α + γ)) * (ρ - Complex.exp (α - γ))
        = (-3 * Complex.exp (-α) * (ρ ^ 2 - (Complex.exp (α + γ) + Complex.exp (α - γ)) * ρ +
            Complex.exp (α + γ) * Complex.exp (α - γ))) / D := by ring
      _ = (-3 * Complex.exp (-α) * ρ ^ 2 +
            6 * (Complex.exp (-α) * Complex.exp α) * Complex.cosh γ * ρ -
            3 * (Complex.exp (-α) * Complex.exp (2 * α))) / D := by
          rw [hsum, hprod]; ring
      _ = (-3 * Complex.exp (-α) * ρ ^ 2 + 6 * Complex.cosh γ * ρ - 3 * Complex.exp α) / D := by
          rw [h_e1, h_e2, mul_one]
  rw [hrhs, h_em, h_ep]
  field_simp [hden]
  ring

/-- $\exp(\alpha + \gamma)$ is a root of `discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β)`
when `cosh (asuGamma α β) + 2 cosh α ≠ 0`. -/
theorem discreteCharPoly_asu_exp_plus {α β : ℂ}
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β) (Complex.exp (α + asuGamma α β)) = 0 := by
  rw [discreteCharPoly_asu_factor hden, sub_self, mul_zero, zero_mul]

/-- $\exp(\alpha - \gamma)$ is a root of `discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β)`
when `cosh (asuGamma α β) + 2 cosh α ≠ 0`. -/
theorem discreteCharPoly_asu_exp_minus {α β : ℂ}
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    discreteCharPoly (asuAlphaHat α β) (asuBetaHat α β) (Complex.exp (α - asuGamma α β)) = 0 := by
  rw [discreteCharPoly_asu_factor hden, sub_self, mul_zero]

/-- Explicit identity for the discrete stencil denominator:
$1 - \hat\alpha - i \hat\beta = 3 \exp(-\alpha) / (\cosh \gamma + 2 \cosh \alpha)$. -/
theorem asu_stencil_den_eq {α β : ℂ}
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    1 - asuAlphaHat α β - Complex.I * asuBetaHat α β =
      3 * Complex.exp (-α) / (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by
  rw [asuAlphaHat_def, I_mul_asuBetaHat, ← Complex.cosh_sub_sinh α]
  field_simp [hden]
  ring

private lemma complex_cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
      (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : Complex.cosh z = Complex.cosh ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im]
  rw [hz, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cosh_ofReal_im, Complex.sinh_ofReal_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rfl
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cosh_ofReal_im, Complex.sinh_ofReal_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, mul_zero, zero_mul, add_zero, mul_one, zero_add]
    rfl

/-- Non-singularity of the ASU denominator for all real element Péclet numbers `α : ℝ` and all
real element Womersley parameters `β : ℝ` with $| \beta | < \pi^2 / 3$. -/
theorem cosh_asuGamma_add_two_cosh_ne_zero (α : ℝ) {β : ℝ} (hβ : |β| < Real.pi ^ 2 / 3) :
    Complex.cosh (asuGamma (α : ℂ) (β : ℂ)) + 2 * Complex.cosh (α : ℂ) ≠ 0 := by
  set γ : ℂ := asuGamma (α : ℂ) (β : ℂ)
  set u : ℝ := γ.re
  set v : ℝ := γ.im
  have hsq : γ ^ 2 = (α : ℂ) ^ 2 + 6 * Complex.I * (β : ℂ) := asuGamma_sq (α : ℂ) (β : ℂ)
  have hre_sq : u ^ 2 - v ^ 2 = α ^ 2 := by
    have h := congrArg Complex.re hsq
    simpa [u, v, sq, Complex.mul_re] using h
  have him_sq : 2 * u * v = 6 * β := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_zero, add_zero, zero_add, Complex.re_ofNat,
      Complex.im_ofNat] at h
    dsimp [u, v]
    linarith
  have hv_le_u : v ^ 2 ≤ u ^ 2 := by linarith [sq_nonneg α]
  have huv : u * v = 3 * β := by linarith
  have hv4_le : v ^ 4 ≤ 9 * β ^ 2 := by
    calc
      v ^ 4 = v ^ 2 * v ^ 2 := by ring
      _ ≤ u ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_right hv_le_u (sq_nonneg v)
      _ = (u * v) ^ 2 := by ring
      _ = 9 * β ^ 2 := by rw [huv]; ring
  have hβ_sq : 9 * β ^ 2 < Real.pi ^ 4 := by
    have h1 : β ^ 2 < (Real.pi ^ 2 / 3) ^ 2 := by
      have habs : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
      rw [habs]
      exact sq_lt_sq' (by linarith [abs_nonneg β, Real.pi_pos]) hβ
    linarith
  have hv4_lt : v ^ 4 < Real.pi ^ 4 := lt_of_le_of_lt hv4_le hβ_sq
  have hv_abs_lt : |v| < Real.pi := by
    by_contra hnot
    have hle : Real.pi ≤ |v| := le_of_not_gt hnot
    have hpow : Real.pi ^ 4 ≤ |v| ^ 4 := pow_le_pow_left₀ Real.pi_pos.le hle 4
    rw [show |v| ^ 4 = v ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
      at hpow
    linarith
  intro hzero
  have him0 : (Complex.cosh γ + 2 * Complex.cosh (α : ℂ)).im = 0 := by
    rw [hzero, Complex.zero_im]
  rw [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.cosh_ofReal_im, mul_zero, zero_mul, add_zero, add_zero,
    (complex_cosh_re_im γ).2] at him0
  have hv0 : v = 0 := by
    rcases mul_eq_zero.mp him0 with hsinh | hsin
    · have hu0 : u = 0 := Real.sinh_eq_zero.mp hsinh
      have hv2 : v ^ 2 ≤ 0 := by
        dsimp [u, v] at hu0 hv_le_u
        nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hv2 (sq_nonneg v))
    · rcases abs_lt.mp hv_abs_lt with ⟨hneg, hpos⟩
      by_contra hvne
      rcases lt_or_gt_of_ne hvne with hvneg | hvpos
      · have hpos_sin : 0 < Real.sin (-v) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos_sin
        dsimp [v] at hpos_sin
        linarith
      · have hpos_sin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hvpos hpos
        dsimp [v] at hpos_sin
        linarith
  have hre0 : (Complex.cosh γ + 2 * Complex.cosh (α : ℂ)).re = 0 := by
    rw [hzero, Complex.zero_re]
  rw [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, mul_zero, sub_zero,
    (complex_cosh_re_im γ).1] at hre0
  change Real.cosh u * Real.cos v + 2 * Real.cosh α = 0 at hre0
  rw [hv0, Real.cos_zero, mul_one] at hre0
  linarith [Real.one_le_cosh u, Real.one_le_cosh α]

/-- Nonvanishing of `asuAlphaHat (α : ℂ) (β : ℂ)` when `α ≠ 0` and
`cosh (asuGamma (α : ℂ) (β : ℂ)) + 2 cosh (α : ℂ) ≠ 0`. -/
theorem asuAlphaHat_ofReal_ne_zero {α : ℝ} (hα : α ≠ 0) (β : ℂ)
    (hden : Complex.cosh (asuGamma (α : ℂ) β) + 2 * Complex.cosh (α : ℂ) ≠ 0) :
    asuAlphaHat (α : ℂ) β ≠ 0 := by
  have hsinh : Complex.sinh (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hα)
  rw [asuAlphaHat_def]
  exact div_ne_zero (mul_ne_zero (by norm_num) hsinh) hden

end FactorizationAndNonSingularity

end Papers.arxiv_2305_12038

end
