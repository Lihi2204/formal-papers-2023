module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Subhash Kendre, Hemant Bhate,
   "Theta function identities and q series", arXiv:2312.05844, https://arxiv.org/abs/2312.05844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generalized Theta Functions with Characteristics

This module defines the generalized theta functions $\theta(x, \tau, \nu)$ and
$\theta_{a, b}(x, \tau, \nu)$ with characteristics $(a, b)$, along with their $\nu = 1$
specializations $\theta_{a, b}(x, \tau)$ and $\theta(x, \tau)$, and establishes their
foundational convergence, symmetry, periodicity, quasi-periodicity, modular shift, and
nonvanishing properties.

## Main declarations

- `genThetaCharTerm`, `genThetaChar`, `genTheta`, `thetaChar`, `theta`: generalized theta series
  and their $\nu = 1$ specializations, together with definitional unfolding lemmas.
- `summable_norm_genThetaCharTerm`, `summable_genThetaCharTerm`, `hasSum_genThetaCharTerm`,
  `summable_thetaCharTerm`: absolute convergence for $\nu \ge 1$ and $\mathrm{Im}\,\tau > 0$.
- `theta_eq_jacobiTheta₂`, `theta_zero_eq_jacobiTheta`, `theta_zero_ne_zero`,
  `thetaChar_half_left_eq_mul_jacobiTheta₂`: bridges to Mathlib's `jacobiTheta₂` and `jacobiTheta`.
- `genThetaChar_int_add_left`, `genThetaChar_add_int_right`, `genThetaChar_add_int_x`,
  `genThetaChar_neg`, `thetaChar_add_tau`: characteristic shift, integer periodicity, parity,
  and quasi-periodicity identities.
- `theta_add_two_tau`, `thetaChar_zero_half_add_one_tau`, `thetaChar_zero_half_add_two_tau`,
  `thetaChar_half_zero_add_two_tau`, `thetaChar_half_half_add_two_tau`,
  `thetaChar_half_zero_add_one_tau_double`: modular $\tau$-shift identities.
- `thetaChar_zero_half_zero_ne_zero`, `thetaChar_half_zero_zero_ne_zero`,
  `thetaChar_half_half_half_ne_zero`, `thetaChar_zero_half_half_ne_zero`,
  `thetaChar_half_zero_quarter_ne_zero`, `thetaChar_half_half_quarter_ne_zero`,
  `theta_quarter_ne_zero`, `theta_zero_sq_ne_thetaChar_zero_half_zero_sq`,
  `thetaChar_neg_half_half_half_eq_neg`, `thetaChar_half_zero_zero_imag_pos`: exact nonvanishing
  and imaginary-axis real-series positivity witnesses.

## Source correspondence

- `JRMS.tex`:
  - Section 1, Eqs. (1)–(2) (lines 122–130): `genThetaChar`, `genTheta`.
  - Section 3 (line 198): `thetaChar`, `theta`.
  - Section 4 (lines 329–335, 355–360): modular $\tau$-shift identities.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_05844

open Complex Filter
open scoped Real

/-! ### Definitions and Basic Bridges -/

/-- Summand of the generalized theta function with characteristics `(a, b)`. -/
def genThetaCharTerm (a b x τ : ℂ) (ν : ℕ) (m : ℤ) : ℂ :=
  Complex.exp
    (Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
      2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b))

/-- Definitional unfolding of `genThetaCharTerm`. -/
lemma genThetaCharTerm_def (a b x τ : ℂ) (ν : ℕ) (m : ℤ) :
    genThetaCharTerm a b x τ ν m =
      Complex.exp
        (Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
          2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)) := rfl

/-- Generalized theta function with characteristics `(a, b)` of order `ν`. -/
def genThetaChar (a b x τ : ℂ) (ν : ℕ) : ℂ :=
  ∑' m : ℤ, genThetaCharTerm a b x τ ν m

/-- Definitional unfolding of `genThetaChar`. -/
lemma genThetaChar_def (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar a b x τ ν = ∑' m : ℤ, genThetaCharTerm a b x τ ν m := rfl

/-- Generalized theta function of order `ν` with zero characteristics. -/
def genTheta (x τ : ℂ) (ν : ℕ) : ℂ :=
  genThetaChar 0 0 x τ ν

/-- Definitional unfolding of `genTheta`. -/
lemma genTheta_def (x τ : ℂ) (ν : ℕ) :
    genTheta x τ ν = genThetaChar 0 0 x τ ν := rfl

/-- Series expansion of `genTheta`. -/
lemma genTheta_eq_tsum (x τ : ℂ) (ν : ℕ) :
    genTheta x τ ν =
      ∑' m : ℤ,
        Complex.exp
          (Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * ν) +
            2 * Real.pi * Complex.I * (m : ℂ) * x) := by
  simp only [genTheta_def, genThetaChar_def, genThetaCharTerm_def, add_zero]

/-- Classical theta function with characteristics `(a, b)` (`ν = 1`). -/
def thetaChar (a b x τ : ℂ) : ℂ :=
  genThetaChar a b x τ 1

/-- Definitional unfolding of `thetaChar`. -/
lemma thetaChar_def (a b x τ : ℂ) :
    thetaChar a b x τ = genThetaChar a b x τ 1 := rfl

/-- Specialization of `genTheta` at `ν = 1`. -/
lemma genTheta_one (x τ : ℂ) :
    genTheta x τ 1 = thetaChar 0 0 x τ := rfl

/-- Classical two-variable Jacobi theta function (`a = b = 0`, `ν = 1`). -/
def theta (x τ : ℂ) : ℂ :=
  thetaChar 0 0 x τ

/-- Definitional unfolding of `theta`. -/
lemma theta_def (x τ : ℂ) :
    theta x τ = thetaChar 0 0 x τ := rfl

/-- Series expansion of `thetaChar`. -/
lemma thetaChar_eq_tsum (a b x τ : ℂ) :
    thetaChar a b x τ = ∑' m : ℤ, genThetaCharTerm a b x τ 1 m := rfl

/-- Bridge from `theta` to Mathlib's `jacobiTheta₂`. -/
lemma theta_eq_jacobiTheta₂ (x τ : ℂ) : theta x τ = jacobiTheta₂ x τ := by
  rw [theta_def, thetaChar_def, genThetaChar_def, jacobiTheta₂]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, jacobiTheta₂_term, add_zero, mul_one, pow_two]
  congr 1
  ring

/-- Bridge from `theta 0` to Mathlib's one-variable `jacobiTheta`. -/
lemma theta_zero_eq_jacobiTheta (τ : ℂ) : theta 0 τ = jacobiTheta τ := by
  rw [theta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]

/-- Nonvanishing of `theta 0 τ` on the upper half-plane. -/
theorem theta_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta 0 τ ≠ 0 := by
  rw [theta_eq_jacobiTheta₂]
  exact jacobiTheta₂_zero_ne_zero hτ

/-! ### Absolute Convergence for `1 ≤ ν` and `0 < τ.im` -/

private lemma norm_pow_sub_pow_le (u v : ℂ) :
    ∀ k : ℕ, ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * ‖u - v‖ * (max ‖u‖ ‖v‖) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := norm_pow_sub_pow_le u v k
    set R := max ‖u‖ ‖v‖
    have hu : ‖u‖ ≤ R := le_max_left _ _
    have hv : ‖v‖ ≤ R := le_max_right _ _
    have hR : 0 ≤ R := le_trans (norm_nonneg _) hu
    have hdecomp : u ^ (k + 1) - v ^ (k + 1) = (u - v) * u ^ k + v * (u ^ k - v ^ k) := by ring
    calc
      ‖u ^ (k + 1) - v ^ (k + 1)‖
          ≤ ‖(u - v) * u ^ k‖ + ‖v * (u ^ k - v ^ k)‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖u - v‖ * ‖u‖ ^ k + ‖v‖ * ‖u ^ k - v ^ k‖ := by simp only [norm_mul, norm_pow]
      _ ≤ ‖u - v‖ * R ^ k + R * ((k : ℝ) * ‖u - v‖ * R ^ (k - 1)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
        · exact mul_le_mul hv ih (norm_nonneg _) hR
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖u - v‖ * R ^ k := by
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hpow : R * ((k' + 1 : ℝ) * ‖u - v‖ * R ^ k') =
              (k' + 1 : ℝ) * ‖u - v‖ * R ^ (k' + 1) := by
            rw [pow_succ']
            ring
          rw [hpow]
          linarith

private lemma norm_genThetaCharTerm_re_bound (a b x τ : ℂ) {ν : ℕ} (hν : 1 ≤ ν) (m : ℤ) :
    (Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
      2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)).re ≤
      -Real.pi * τ.im * (m : ℝ) ^ (2 * ν) +
        (Real.pi * ‖τ‖ * (2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) +
          2 * Real.pi * (1 + ‖a‖) * ‖x + b‖) * max 1 |(m : ℝ)| ^ (2 * ν - 1) := by
  set d : ℂ := ((m : ℂ) + a) ^ (2 * ν) - (m : ℂ) ^ (2 * ν)
  have hmain_re : (Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * ν)).re =
      -Real.pi * τ.im * (m : ℝ) ^ (2 * ν) := by
    have hcast : Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * ν) =
        ((Real.pi * (m : ℝ) ^ (2 * ν) : ℝ) : ℂ) * (τ * Complex.I) := by
      push_cast
      ring
    rw [hcast, Complex.re_ofReal_mul, Complex.mul_I_re]
    ring
  have hsplit : Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
      2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b) =
      Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * ν) +
        (Real.pi * Complex.I * τ * d + 2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)) := by
    simp only [d]
    ring
  rw [hsplit, Complex.add_re, hmain_re]
  refine add_le_add le_rfl ?_
  set M : ℝ := max 1 |(m : ℝ)|
  have hM1 : 1 ≤ M := le_max_left _ _
  have hmM : |(m : ℝ)| ≤ M := le_max_right _ _
  have hR_le : max ‖(m : ℂ) + a‖ ‖(m : ℂ)‖ ≤ (1 + ‖a‖) * M := by
    refine max_le ?_ ?_
    · calc
        ‖(m : ℂ) + a‖ ≤ ‖(m : ℂ)‖ + ‖a‖ := norm_add_le _ _
        _ = |(m : ℝ)| + ‖a‖ := by rw [Complex.norm_intCast]
        _ ≤ M + ‖a‖ * M := by nlinarith [norm_nonneg a]
        _ = (1 + ‖a‖) * M := by ring
    · calc
        ‖(m : ℂ)‖ = |(m : ℝ)| := Complex.norm_intCast m
        _ ≤ 1 * M := by linarith
        _ ≤ (1 + ‖a‖) * M := by nlinarith [norm_nonneg a]
  have hd_norm : ‖d‖ ≤ (2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) * M ^ (2 * ν - 1) := by
    have h1 := norm_pow_sub_pow_le ((m : ℂ) + a) (m : ℂ) (2 * ν)
    have hdiff : (m : ℂ) + a - (m : ℂ) = a := by ring
    rw [hdiff] at h1
    have h2 : (max ‖(m : ℂ) + a‖ ‖(m : ℂ)‖) ^ (2 * ν - 1) ≤ ((1 + ‖a‖) * M) ^ (2 * ν - 1) :=
      pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_right _ _)) hR_le _
    rw [mul_pow] at h2
    calc
      ‖d‖ ≤ ((2 * ν : ℕ) : ℝ) * ‖a‖ * (max ‖(m : ℂ) + a‖ ‖(m : ℂ)‖) ^ (2 * ν - 1) := h1
      _ ≤ (2 * ν : ℝ) * ‖a‖ * ((1 + ‖a‖) ^ (2 * ν - 1) * M ^ (2 * ν - 1)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) * M ^ (2 * ν - 1) := by ring
  have hlin_norm : ‖(m : ℂ) + a‖ ≤ (1 + ‖a‖) * M ^ (2 * ν - 1) := by
    have hM_le_pow : M ≤ M ^ (2 * ν - 1) := by
      have hexp : 1 ≤ 2 * ν - 1 := by omega
      exact le_self_pow₀ hM1 (by omega)
    calc
      ‖(m : ℂ) + a‖ ≤ |(m : ℝ)| + ‖a‖ := by
        simpa [Complex.norm_intCast] using norm_add_le (m : ℂ) a
      _ ≤ (1 + ‖a‖) * M := by nlinarith [norm_nonneg a]
      _ ≤ (1 + ‖a‖) * M ^ (2 * ν - 1) := mul_le_mul_of_nonneg_left hM_le_pow (by positivity)
  calc
    (Real.pi * Complex.I * τ * d + 2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)).re
        ≤ ‖Real.pi * Complex.I * τ * d + 2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)‖ :=
      Complex.re_le_norm _
    _ ≤ ‖Real.pi * Complex.I * τ * d‖ + ‖2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)‖ :=
      norm_add_le _ _
    _ = Real.pi * ‖τ‖ * ‖d‖ + 2 * Real.pi * ‖(m : ℂ) + a‖ * ‖x + b‖ := by
      simp only [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_two]
    _ ≤ Real.pi * ‖τ‖ * ((2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) * M ^ (2 * ν - 1)) +
          2 * Real.pi * ((1 + ‖a‖) * M ^ (2 * ν - 1)) * ‖x + b‖ := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left hd_norm (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin_norm (by positivity))
          (norm_nonneg _)
    _ = (Real.pi * ‖τ‖ * (2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) +
          2 * Real.pi * (1 + ‖a‖) * ‖x + b‖) * M ^ (2 * ν - 1) := by
      simp only [M]
      ring

private lemma summable_exp_neg_pi_mul_add_mul_max (τim C : ℝ) (hτ : 0 < τim)
    {ν : ℕ} (hν : 1 ≤ ν) :
    Summable fun m : ℤ ↦
      Real.exp (-Real.pi * τim * (m : ℝ) ^ (2 * ν) + C * max 1 |(m : ℝ)| ^ (2 * ν - 1)) := by
  set R₀ : ℝ := max 1 (2 * C / (Real.pi * τim))
  have hbase : Summable fun m : ℤ ↦ Real.exp (-Real.pi * (τim / 2 * (m : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hτ) 0).congr fun m ↦ ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  have hfin : Set.Finite {m : ℤ | |(m : ℝ)| ≤ R₀} := by
    have hsub : {m : ℤ | |(m : ℝ)| ≤ R₀} ⊆ Set.Icc (-⌈R₀⌉) ⌈R₀⌉ := by
      intro m hm
      rw [Set.mem_ofPred_eq, abs_le] at hm
      rw [Set.mem_Icc]
      constructor
      · rw [← Int.cast_le (R := ℝ), Int.cast_neg]
        linarith [Int.le_ceil R₀]
      · rw [← Int.cast_le (R := ℝ)]
        linarith [Int.le_ceil R₀]
    exact (Set.finite_Icc (-⌈R₀⌉) ⌈R₀⌉).subset hsub
  have hgt : ∀ᶠ m : ℤ in cofinite, R₀ < |(m : ℝ)| := by
    rw [Filter.eventually_cofinite]
    simpa only [not_lt] using hfin
  have hev : ∀ᶠ m : ℤ in cofinite,
      ‖Real.exp (-Real.pi * τim * (m : ℝ) ^ (2 * ν) + C * max 1 |(m : ℝ)| ^ (2 * ν - 1))‖ ≤
        Real.exp (-Real.pi * (τim / 2 * (m : ℝ) ^ 2)) := by
    filter_upwards [hgt] with m hm
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hm1 : (1 : ℝ) < |(m : ℝ)| := lt_of_le_of_lt (le_max_left _ _) hm
    have hmC : 2 * C / (Real.pi * τim) < |(m : ℝ)| := lt_of_le_of_lt (le_max_right _ _) hm
    rw [max_eq_right hm1.le]
    have hm_pow : (m : ℝ) ^ (2 * ν) = |(m : ℝ)| ^ (2 * ν) := by
      rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by simp) _)]
    have hsq_le : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (2 * ν) := by
      rw [hm_pow, ← sq_abs]
      exact pow_le_pow_right₀ hm1.le (by omega)
    have hpow_split : |(m : ℝ)| ^ (2 * ν) = |(m : ℝ)| * |(m : ℝ)| ^ (2 * ν - 1) := by
      have hexp : 2 * ν = 1 + (2 * ν - 1) := by omega
      conv_lhs => rw [hexp, pow_add, pow_one]
    have hpiτ : 0 < Real.pi * τim := mul_pos Real.pi_pos hτ
    have h1 : C ≤ (Real.pi * τim / 2) * |(m : ℝ)| := by
      rw [div_lt_iff₀ hpiτ] at hmC
      linarith
    have hC_bound : C * |(m : ℝ)| ^ (2 * ν - 1) ≤ (Real.pi * τim / 2) * (m : ℝ) ^ (2 * ν) := by
      rw [hm_pow, hpow_split]
      calc
        C * |(m : ℝ)| ^ (2 * ν - 1)
            ≤ ((Real.pi * τim / 2) * |(m : ℝ)|) * |(m : ℝ)| ^ (2 * ν - 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg _) _)
        _ = (Real.pi * τim / 2) * (|(m : ℝ)| * |(m : ℝ)| ^ (2 * ν - 1)) := by ring
    have hle1 : -Real.pi * τim * (m : ℝ) ^ (2 * ν) + C * |(m : ℝ)| ^ (2 * ν - 1) ≤
        -Real.pi * (τim / 2 * (m : ℝ) ^ (2 * ν)) := by linarith
    have hle2 : -Real.pi * (τim / 2 * (m : ℝ) ^ (2 * ν)) ≤
        -Real.pi * (τim / 2 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hsq_le (half_pos hτ).le)
        (neg_nonpos.mpr Real.pi_pos.le)
    exact hle1.trans hle2
  exact hbase.of_norm_bounded_eventually hev

/-- Absolute summability of the series defining `genThetaChar` for `1 ≤ ν` and `0 < τ.im`. -/
theorem summable_norm_genThetaCharTerm (a b x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    Summable fun m : ℤ ↦ ‖genThetaCharTerm a b x τ ν m‖ := by
  set C : ℝ :=
    Real.pi * ‖τ‖ * (2 * ν : ℝ) * ‖a‖ * (1 + ‖a‖) ^ (2 * ν - 1) +
      2 * Real.pi * (1 + ‖a‖) * ‖x + b‖
  refine (summable_exp_neg_pi_mul_add_mul_max τ.im C hτ hν).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [genThetaCharTerm_def, Complex.norm_exp, Real.exp_le_exp]
  exact norm_genThetaCharTerm_re_bound a b x τ hν m

/-- Summability of `genThetaCharTerm` for `1 ≤ ν` and `0 < τ.im`. -/
theorem summable_genThetaCharTerm (a b x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    Summable fun m : ℤ ↦ genThetaCharTerm a b x τ ν m :=
  (summable_norm_genThetaCharTerm a b x hτ hν).of_norm

/-- `HasSum` witness for `genThetaChar` when `1 ≤ ν` and `0 < τ.im`. -/
lemma hasSum_genThetaCharTerm (a b x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {ν : ℕ} (hν : 1 ≤ ν) :
    HasSum (fun m : ℤ ↦ genThetaCharTerm a b x τ ν m) (genThetaChar a b x τ ν) :=
  (summable_genThetaCharTerm a b x hτ hν).hasSum

/-- Summability of the `ν = 1` theta characteristic series for `0 < τ.im`. -/
theorem summable_thetaCharTerm (a b x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun m : ℤ ↦ genThetaCharTerm a b x τ 1 m :=
  summable_genThetaCharTerm a b x hτ le_rfl

/-! ### Characteristic Shifts, Parity, and Quasi-Periodicity -/

/-- Shifting `a = 0` to `b` shifts the argument `x` by `b`. -/
@[simp]
lemma genThetaChar_zero_left (b x τ : ℂ) (ν : ℕ) :
    genThetaChar 0 b x τ ν = genTheta (x + b) τ ν := by
  simp only [genThetaChar_def, genTheta_def, genThetaCharTerm_def, add_zero]

/-- Specialization of `genThetaChar_zero_left` at `ν = 1`. -/
@[simp]
lemma thetaChar_zero_left (b x τ : ℂ) :
    thetaChar 0 b x τ = theta (x + b) τ := by
  rw [thetaChar_def, genThetaChar_zero_left, genTheta_one, theta_def]

/-- Integer shifts in the first characteristic leave `genThetaChar` invariant. -/
lemma genThetaChar_int_add_left (k : ℤ) (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar (a + k) b x τ ν = genThetaChar a b x τ ν := by
  rw [genThetaChar_def, genThetaChar_def, ← (Equiv.subRight k).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.subRight_apply, genThetaCharTerm_def, Int.cast_sub]
  have hm : ((m : ℂ) - (k : ℂ)) + (a + (k : ℂ)) = (m : ℂ) + a := by ring
  rw [hm]

/-- Adding `1` to the first characteristic leaves `genThetaChar` invariant. -/
lemma genThetaChar_add_one_left (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar (a + 1) b x τ ν = genThetaChar a b x τ ν := by
  simpa using genThetaChar_int_add_left 1 a b x τ ν

/-- Subtracting `1` from the first characteristic leaves `genThetaChar` invariant. -/
lemma genThetaChar_sub_one_left (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar (a - 1) b x τ ν = genThetaChar a b x τ ν := by
  simpa [sub_eq_add_neg] using genThetaChar_int_add_left (-1) a b x τ ν

/-- Integer shifts in the first characteristic leave `thetaChar` invariant. -/
lemma thetaChar_int_add_left (k : ℤ) (a b x τ : ℂ) :
    thetaChar (a + k) b x τ = thetaChar a b x τ :=
  genThetaChar_int_add_left k a b x τ 1

/-- Negating the first characteristic equals shifting by `1`. -/
lemma genThetaChar_neg_eq_one_sub_left (c b x τ : ℂ) (ν : ℕ) :
    genThetaChar (-c) b x τ ν = genThetaChar (1 - c) b x τ ν := by
  simpa [sub_eq_add_neg, add_comm] using (genThetaChar_int_add_left 1 (-c) b x τ ν).symm

/-- Equivalence of characteristics `(-1/2, b)` and `(1/2, b)`. -/
lemma thetaChar_half_eq_neg_half (b x τ : ℂ) :
    thetaChar (-1 / 2) b x τ = thetaChar (1 / 2) b x τ := by
  have h := thetaChar_int_add_left 1 (-1 / 2) b x τ
  rw [show (-1 / 2 : ℂ) + ((1 : ℤ) : ℂ) = 1 / 2 by norm_num] at h
  exact h.symm

/-- Integer shifts in the second characteristic multiply `genThetaChar` by an explicit phase. -/
lemma genThetaChar_add_int_right (k : ℤ) (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar a (b + k) x τ ν =
      Complex.exp (2 * Real.pi * Complex.I * a * k) * genThetaChar a b x τ ν := by
  rw [genThetaChar_def, genThetaChar_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, ← Complex.exp_add]
  have hexp :
      Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
        2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + (b + (k : ℂ))) =
        2 * Real.pi * Complex.I * a * k +
          (Real.pi * Complex.I * τ * ((m : ℂ) + a) ^ (2 * ν) +
            2 * Real.pi * Complex.I * ((m : ℂ) + a) * (x + b)) +
          ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting `b` by `1` multiplies `genThetaChar` by `exp (2 * π * I * a)`. -/
lemma genThetaChar_add_one_right (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar a (b + 1) x τ ν =
      Complex.exp (2 * Real.pi * Complex.I * a) * genThetaChar a b x τ ν := by
  simpa using genThetaChar_add_int_right 1 a b x τ ν

/-- Integer shifts in `b` for `thetaChar`. -/
lemma thetaChar_add_int_right (k : ℤ) (a b x τ : ℂ) :
    thetaChar a (b + k) x τ =
      Complex.exp (2 * Real.pi * Complex.I * a * k) * thetaChar a b x τ :=
  genThetaChar_add_int_right k a b x τ 1

/-- Shifting `b` by `1` in `thetaChar`. -/
lemma thetaChar_add_one_right (a b x τ : ℂ) :
    thetaChar a (b + 1) x τ =
      Complex.exp (2 * Real.pi * Complex.I * a) * thetaChar a b x τ :=
  genThetaChar_add_one_right a b x τ 1

/-- Negating the second characteristic `1/2` flips the sign when `a = 1/2`. -/
lemma thetaChar_half_sub_half_eq_neg (x τ : ℂ) :
    thetaChar (1 / 2) (-1 / 2) x τ = -thetaChar (1 / 2) (1 / 2) x τ := by
  have h := thetaChar_add_one_right (1 / 2) (-1 / 2) x τ
  have harg : (-1 / 2 : ℂ) + 1 = 1 / 2 := by norm_num
  have hphase : Complex.exp (2 * Real.pi * Complex.I * (1 / 2)) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  rw [harg, hphase, neg_one_mul] at h
  rw [h, neg_neg]

/-- `thetaChar (-1/2) (1/2)` equals `thetaChar (1/2) (1/2)`. -/
lemma thetaChar_neg_half_half_eq (x τ : ℂ) :
    thetaChar (-1 / 2) (1 / 2) x τ = thetaChar (1 / 2) (1 / 2) x τ :=
  thetaChar_half_eq_neg_half (1 / 2) x τ

/-- Integer shifts in `x` multiply `genThetaChar` by `exp (2 * π * I * a * k)`. -/
lemma genThetaChar_add_int_x (k : ℤ) (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar a b (x + k) τ ν =
      Complex.exp (2 * Real.pi * Complex.I * a * k) * genThetaChar a b x τ ν := by
  have harg : genThetaChar a b (x + k) τ ν = genThetaChar a (b + k) x τ ν := by
    simp only [genThetaChar_def, genThetaCharTerm_def, add_assoc, add_comm (k : ℂ) b]
  rw [harg, genThetaChar_add_int_right]

/-- Periodicity in `x` by `1` for `genTheta`. -/
lemma genTheta_add_one_x (x τ : ℂ) (ν : ℕ) :
    genTheta (x + 1) τ ν = genTheta x τ ν := by
  have h := genThetaChar_add_int_x 1 0 0 x τ ν
  simp only [Int.cast_one, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [genTheta_def, h, ← genTheta_def]

/-- Periodicity in `x` by `1` for `theta`. -/
lemma theta_add_one_x (x τ : ℂ) :
    theta (x + 1) τ = theta x τ := by
  rw [theta_def, theta_def, ← genTheta_one, ← genTheta_one, genTheta_add_one_x]

/-- Anti-periodicity in `x` by `1` for `thetaChar (1/2) b`. -/
lemma thetaChar_half_add_one_x (b x τ : ℂ) :
    thetaChar (1 / 2) b (x + 1) τ = -thetaChar (1 / 2) b x τ := by
  have h := genThetaChar_add_int_x 1 (1 / 2) b x τ 1
  have hphase : Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * ((1 : ℤ) : ℂ)) = -1 := by
    rw [Int.cast_one, mul_one, show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I
      by ring, Complex.exp_pi_mul_I]
  rw [Int.cast_one] at h hphase
  rw [thetaChar_def, h, hphase, neg_one_mul, ← thetaChar_def]

/-- Parity identity: simultaneously negating `(a, b, x)` preserves `genThetaChar`. -/
lemma genThetaChar_neg (a b x τ : ℂ) (ν : ℕ) :
    genThetaChar (-a) (-b) (-x) τ ν = genThetaChar a b x τ ν := by
  rw [genThetaChar_def, genThetaChar_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, genThetaCharTerm_def, Int.cast_neg]
  have hpow : (-(m : ℂ) + -a) ^ (2 * ν) = ((m : ℂ) + a) ^ (2 * ν) := by
    rw [show -(m : ℂ) + -a = -((m : ℂ) + a) by ring, (even_two_mul ν).neg_pow]
  congr 1
  rw [hpow]
  ring

/-- Parity of `genTheta` in `x`. -/
lemma genTheta_neg (x τ : ℂ) (ν : ℕ) :
    genTheta (-x) τ ν = genTheta x τ ν := by
  rw [genTheta_def, genTheta_def]
  convert genThetaChar_neg 0 0 x τ ν using 2 <;> simp

/-- Parity identity for `thetaChar`. -/
lemma thetaChar_neg_params (a b x τ : ℂ) :
    thetaChar (-a) (-b) (-x) τ = thetaChar a b x τ :=
  genThetaChar_neg a b x τ 1

/-- Evenness of `theta` in `x`. -/
lemma theta_neg (x τ : ℂ) :
    theta (-x) τ = theta x τ := by
  rw [theta_def, theta_def, ← genTheta_one, ← genTheta_one, genTheta_neg]

/-- Oddness of `thetaChar (1/2) (1/2)` in `x`. -/
lemma thetaChar_half_half_neg (x τ : ℂ) :
    thetaChar (1 / 2) (1 / 2) (-x) τ = -thetaChar (1 / 2) (1 / 2) x τ := by
  conv_lhs => rw [show (1 / 2 : ℂ) = -(-1 / 2) by norm_num]
  rw [thetaChar_neg_params, thetaChar_half_eq_neg_half, thetaChar_half_sub_half_eq_neg]

/-- Vanishing of the odd theta function `thetaChar (1/2) (1/2)` at `x = 0`. -/
lemma thetaChar_half_half_zero (τ : ℂ) :
    thetaChar (1 / 2) (1 / 2) 0 τ = 0 := by
  have h := thetaChar_half_half_neg 0 τ
  rw [neg_zero] at h
  have h2 : (2 : ℂ) * thetaChar (1 / 2) (1 / 2) 0 τ = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing of `thetaChar (-1/2) (1/2)` at `x = 0`. -/
lemma thetaChar_neg_half_half_zero (τ : ℂ) :
    thetaChar (-1 / 2) (1 / 2) 0 τ = 0 := by
  rw [thetaChar_neg_half_half_eq, thetaChar_half_half_zero]

/-- Evenness of `thetaChar (1/2) 0` in `x`. -/
lemma thetaChar_half_zero_neg (x τ : ℂ) :
    thetaChar (1 / 2) 0 (-x) τ = thetaChar (1 / 2) 0 x τ := by
  have h := thetaChar_neg_params (1 / 2) 0 x τ
  rw [neg_zero, show -(1 / 2 : ℂ) = -1 / 2 by ring, thetaChar_half_eq_neg_half] at h
  exact h

/-- Evenness of `thetaChar 0 (1/2)` in `x`. -/
lemma thetaChar_zero_half_neg (x τ : ℂ) :
    thetaChar 0 (1 / 2) (-x) τ = thetaChar 0 (1 / 2) x τ := by
  have h := thetaChar_neg_params 0 (1 / 2) x τ
  rw [neg_zero, show -(1 / 2 : ℂ) = -1 / 2 by ring] at h
  have hadd := thetaChar_add_one_right 0 (-1 / 2) (-x) τ
  simp only [mul_zero, Complex.exp_zero, one_mul, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hadd
  exact hadd.trans h

/-- Vanishing of `thetaChar (1/2) 0` at `x = 1/2`. -/
lemma thetaChar_half_zero_half_eq_zero (τ : ℂ) :
    thetaChar (1 / 2) 0 (1 / 2) τ = 0 := by
  have h1 : thetaChar (1 / 2) 0 (-(1 / 2 : ℂ)) τ = thetaChar (1 / 2) 0 (1 / 2) τ :=
    thetaChar_half_zero_neg (1 / 2) τ
  have h2 : thetaChar (1 / 2) 0 (-(1 / 2 : ℂ) + 1) τ =
      -thetaChar (1 / 2) 0 (-(1 / 2 : ℂ)) τ :=
    thetaChar_half_add_one_x 0 (-(1 / 2 : ℂ)) τ
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, h1] at h2
  have h3 : (2 : ℂ) * thetaChar (1 / 2) 0 (1 / 2) τ = 0 := by linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- Quasi-periodicity of `thetaChar` under `x ↦ x + τ`. -/
lemma thetaChar_add_tau (a b x τ : ℂ) :
    thetaChar a b (x + τ) τ =
      Complex.exp (-Real.pi * Complex.I * (τ + 2 * (x + b))) * thetaChar a b x τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_mul_left, ← (Equiv.subRight 1).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.subRight_apply, genThetaCharTerm_def, Int.cast_sub, Int.cast_one,
    ← Complex.exp_add, mul_one, pow_two]
  congr 1
  ring

/-- Quasi-periodicity of `theta` under `x ↦ x + τ`. -/
lemma theta_add_tau (x τ : ℂ) :
    theta (x + τ) τ = Complex.exp (-Real.pi * Complex.I * (τ + 2 * x)) * theta x τ := by
  rw [theta_def, thetaChar_add_tau]
  simp

/-- Quasi-periodicity of `thetaChar 0 (1/2)` under `x ↦ x + τ`. -/
lemma thetaChar_zero_half_add_tau (x τ : ℂ) :
    thetaChar 0 (1 / 2) (x + τ) τ =
      -Complex.exp (-Real.pi * Complex.I * (τ + 2 * x)) * thetaChar 0 (1 / 2) x τ := by
  rw [thetaChar_add_tau]
  have hphase : Complex.exp (-Real.pi * Complex.I * (τ + 2 * (x + 1 / 2))) =
      -Complex.exp (-Real.pi * Complex.I * (τ + 2 * x)) := by
    rw [show -Real.pi * Complex.I * (τ + 2 * (x + 1 / 2)) =
        -Real.pi * Complex.I * (τ + 2 * x) + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  rw [hphase]

/-! ### Modular `τ`-Shift Identities -/

private lemma exp_pi_I_mul_int_sq_add_int (m : ℤ) :
    Complex.exp (Real.pi * Complex.I * ((m : ℂ) ^ 2 + m)) = 1 := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self m
  have hsq : m ^ 2 + m = 2 * k := by linarith [hk]
  have hcast : Real.pi * Complex.I * ((m : ℂ) ^ 2 + m) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have : ((m : ℂ) ^ 2 + m) = 2 * (k : ℂ) := by exact_mod_cast hsq
    rw [this]
    ring
  rw [hcast, Complex.exp_int_mul_two_pi_mul_I]

/-- Shifting `τ` by `2` leaves `theta` invariant. -/
lemma theta_add_two_tau (x τ : ℂ) :
    theta x (τ + 2) = theta x τ := by
  rw [theta_eq_jacobiTheta₂, theta_eq_jacobiTheta₂, jacobiTheta₂_add_right]

/-- Shifting `τ` by `1` relates `theta` and `thetaChar 0 (1/2)`. -/
lemma theta_add_one_tau (x τ : ℂ) :
    theta x (τ + 1) = thetaChar 0 (1 / 2) x τ := by
  rw [theta_def, thetaChar_eq_tsum, thetaChar_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_one]
  have hexp :
      Real.pi * Complex.I * (τ + 1) * (m : ℂ) ^ 2 + 2 * Real.pi * Complex.I * m * x =
        (Real.pi * Complex.I * τ * (m : ℂ) ^ 2 + 2 * Real.pi * Complex.I * m * (x + 1 / 2)) +
          Real.pi * Complex.I * ((m : ℂ) ^ 2 - m) := by ring
  have hsq : Real.pi * Complex.I * ((m : ℂ) ^ 2 - m) =
      Real.pi * Complex.I * ((m : ℂ) ^ 2 + m) - (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp, Complex.exp_add, hsq, Complex.exp_sub, exp_pi_I_mul_int_sq_add_int,
    Complex.exp_int_mul_two_pi_mul_I, div_one, mul_one]

/-- Shifting `τ` by `1` takes `thetaChar 0 (1/2)` to `theta`. -/
lemma thetaChar_zero_half_add_one_tau (x τ : ℂ) :
    thetaChar 0 (1 / 2) x (τ + 1) = theta x τ := by
  rw [thetaChar_eq_tsum, theta_def, thetaChar_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_one]
  have hexp :
      Real.pi * Complex.I * (τ + 1) * (m : ℂ) ^ 2 + 2 * Real.pi * Complex.I * m * (x + 1 / 2) =
        (Real.pi * Complex.I * τ * (m : ℂ) ^ 2 + 2 * Real.pi * Complex.I * m * x) +
          Real.pi * Complex.I * ((m : ℂ) ^ 2 + m) := by ring
  rw [hexp, Complex.exp_add, exp_pi_I_mul_int_sq_add_int, mul_one]

/-- Shifting `τ` by `2` leaves `thetaChar 0 (1/2)` invariant. -/
lemma thetaChar_zero_half_add_two_tau (x τ : ℂ) :
    thetaChar 0 (1 / 2) x (τ + 2) = thetaChar 0 (1 / 2) x τ := by
  rw [show τ + 2 = (τ + 1) + 1 by ring, thetaChar_zero_half_add_one_tau, theta_add_one_tau]

/-- Shifting `τ` by `2` multiplies `thetaChar (1/2) b` by `I`. -/
lemma thetaChar_half_b_add_two_tau (b x τ : ℂ) :
    thetaChar (1 / 2) b x (τ + 2) = Complex.I * thetaChar (1 / 2) b x τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, mul_one]
  have hexp :
      Real.pi * Complex.I * (τ + 2) * ((m : ℂ) + 1 / 2) ^ 2 +
        2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 2) * (x + b) =
        Real.pi * Complex.I / 2 + 2 * Real.pi * Complex.I * ((m : ℂ) ^ 2 + m) +
          (Real.pi * Complex.I * τ * ((m : ℂ) + 1 / 2) ^ 2 +
            2 * Real.pi * Complex.I * ((m : ℂ) + 1 / 2) * (x + b)) := by ring
  have h2m : 2 * Real.pi * Complex.I * ((m : ℂ) ^ 2 + m) =
      ((m ^ 2 + m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, h2m, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    show Real.pi * Complex.I / 2 = (Real.pi / 2) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- Shifting `τ` by `2` multiplies `thetaChar (1/2) 0` by `I`. -/
lemma thetaChar_half_zero_add_two_tau (x τ : ℂ) :
    thetaChar (1 / 2) 0 x (τ + 2) = Complex.I * thetaChar (1 / 2) 0 x τ :=
  thetaChar_half_b_add_two_tau 0 x τ

/-- Shifting `τ` by `2` multiplies `thetaChar (1/2) (1/2)` by `I`. -/
lemma thetaChar_half_half_add_two_tau (x τ : ℂ) :
    thetaChar (1 / 2) (1 / 2) x (τ + 2) = Complex.I * thetaChar (1 / 2) (1 / 2) x τ :=
  thetaChar_half_b_add_two_tau (1 / 2) x τ

/-- Shifting `τ` by `1` in `thetaChar (1/2) 0 x (2 * τ)` multiplies by `I`. -/
lemma thetaChar_half_zero_add_one_tau_double (x τ : ℂ) :
    thetaChar (1 / 2) 0 x (2 * (τ + 1)) = Complex.I * thetaChar (1 / 2) 0 x (2 * τ) := by
  rw [mul_add, mul_one]
  exact thetaChar_half_zero_add_two_tau x (2 * τ)

/-- Shifting `τ` by `1` leaves `theta x (2 * τ)` invariant. -/
lemma theta_add_one_tau_double (x τ : ℂ) :
    theta x (2 * (τ + 1)) = theta x (2 * τ) := by
  rw [mul_add, mul_one]
  exact theta_add_two_tau x (2 * τ)

/-! ### Bridge to `jacobiTheta₂` for `a = 1/2` and Exact Nonvanishing -/

/-- Expresses `thetaChar (1/2) b x τ` as an exponential prefactor times `jacobiTheta₂`. -/
lemma thetaChar_half_left_eq_mul_jacobiTheta₂ (b x τ : ℂ) :
    thetaChar (1 / 2) b x τ =
      Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * (x + b)) *
        jacobiTheta₂ (x + b + τ / 2) τ := by
  rw [thetaChar_eq_tsum, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, jacobiTheta₂_term, mul_one, pow_two, ← Complex.exp_add]
  congr 1
  ring

private lemma jacobiTheta₂_div_ne_zero (N : ℕ) [NeZero N] (b : Fin 2 → ℤ)
    (hodd : (b 0 : ZMod N) ≠ 0 ∨ (b 1 : ZMod N) ≠ 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    (hz : z + (1 + τ) / 2 = ((b 0 : ℂ) * τ + b 1) / N) :
    jacobiTheta₂ z τ ≠ 0 := by
  rw [ne_eq, jacobiTheta₂_eq_zero_iff hτ, hz]
  intro hmem
  have hzero :=
    UpperHalfPlane.intCast_comp_eq_zero_of_div_mem_lattice_periodPair (N := N) (b := b)
      (z := ⟨τ, hτ⟩) hmem
  rcases hodd with h0 | h1
  · exact h0 (congrFun hzero 0)
  · exact h1 (congrFun hzero 1)

/-- Nonvanishing of `thetaChar 0 (1/2) 0 τ` on the upper half-plane. -/
theorem thetaChar_zero_half_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar 0 (1 / 2) 0 τ ≠ 0 := by
  rw [thetaChar_zero_left, theta_eq_jacobiTheta₂]
  refine jacobiTheta₂_div_ne_zero 2 ![1, 2] (Or.inl (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `thetaChar (1/2) 0 0 τ` on the upper half-plane. -/
theorem thetaChar_half_zero_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) 0 0 τ ≠ 0 := by
  rw [thetaChar_half_left_eq_mul_jacobiTheta₂]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine jacobiTheta₂_div_ne_zero 2 ![2, 1] (Or.inr (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `thetaChar (1/2) (1/2) (1/2) τ` on the upper half-plane. -/
theorem thetaChar_half_half_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) (1 / 2) (1 / 2) τ ≠ 0 := by
  rw [thetaChar_half_left_eq_mul_jacobiTheta₂]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine jacobiTheta₂_div_ne_zero 2 ![2, 3] (Or.inr (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `thetaChar 0 (1/2) (1/2) τ` on the upper half-plane. -/
theorem thetaChar_zero_half_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar 0 (1 / 2) (1 / 2) τ ≠ 0 := by
  rw [thetaChar_zero_left, theta_eq_jacobiTheta₂]
  refine jacobiTheta₂_div_ne_zero 2 ![1, 3] (Or.inl (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `thetaChar (1/2) 0 (1/4) τ` on the upper half-plane. -/
theorem thetaChar_half_zero_quarter_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) 0 (1 / 4) τ ≠ 0 := by
  rw [thetaChar_half_left_eq_mul_jacobiTheta₂]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine jacobiTheta₂_div_ne_zero 4 ![4, 3] (Or.inr (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `thetaChar (1/2) (1/2) (1/4) τ` on the upper half-plane. -/
theorem thetaChar_half_half_quarter_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) (1 / 2) (1 / 4) τ ≠ 0 := by
  rw [thetaChar_half_left_eq_mul_jacobiTheta₂]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  refine jacobiTheta₂_div_ne_zero 4 ![4, 5] (Or.inr (by decide)) hτ _ ?_
  push_cast
  ring

/-- Nonvanishing of `theta (1/4) τ` on the upper half-plane. -/
theorem theta_quarter_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    theta (1 / 4) τ ≠ 0 := by
  rw [theta_eq_jacobiTheta₂]
  refine jacobiTheta₂_div_ne_zero 4 ![2, 3] (Or.inl (by decide)) hτ _ ?_
  push_cast
  ring

/-! ### Real-Series Comparisons on the Imaginary Axis -/

private lemma summable_real_exp_neg_pi_mul_sq {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ ↦ Real.exp (-Real.pi * t * (m : ℝ) ^ 2) := by
  have h := summable_norm_genThetaCharTerm 0 0 0 (τ := (t : ℂ) * Complex.I)
    (by simp [ht]) le_rfl
  refine h.congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_zero, Complex.norm_exp]
  congr 1
  have hcast : Real.pi * Complex.I * ((t : ℂ) * Complex.I) * (m : ℂ) ^ 2 =
      ((-Real.pi * t * (m : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (Real.pi * t * (m : ℝ) ^ 2 : ℂ) * Complex.I_sq
  rw [hcast, Complex.ofReal_re]

private lemma theta_zero_pure_imag (t : ℝ) :
    theta 0 ((t : ℂ) * Complex.I) =
      ((∑' m : ℤ, Real.exp (-Real.pi * t * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [theta_def, thetaChar_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_zero, mul_one, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (Real.pi * t * (m : ℝ) ^ 2 : ℂ) * Complex.I_sq

private lemma thetaChar_zero_half_zero_pure_imag (t : ℝ) :
    thetaChar 0 (1 / 2) 0 ((t : ℂ) * Complex.I) =
      ((∑' m : ℤ, (-1 : ℝ) ^ m * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [thetaChar_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_one]
  have hsplit : Real.pi * Complex.I * ((t : ℂ) * Complex.I) * (m : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (m : ℂ) * (0 + 1 / 2) =
      ((-Real.pi * t * (m : ℝ) ^ 2 : ℝ) : ℂ) + (m : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    linear_combination (Real.pi * t * (m : ℝ) ^ 2 : ℂ) * Complex.I_sq
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Along the imaginary axis `τ = t * I` (`0 < t`), `theta 0 τ ^ 2 ≠ thetaChar 0 (1/2) 0 τ ^ 2`. -/
theorem theta_zero_sq_ne_thetaChar_zero_half_zero_sq {t : ℝ} (ht : 0 < t) :
    theta 0 ((t : ℂ) * Complex.I) ^ 2 ≠ thetaChar 0 (1 / 2) 0 ((t : ℂ) * Complex.I) ^ 2 := by
  set S₁ : ℝ := ∑' m : ℤ, Real.exp (-Real.pi * t * (m : ℝ) ^ 2)
  set S₂ : ℝ := ∑' m : ℤ, (-1 : ℝ) ^ m * Real.exp (-Real.pi * t * (m : ℝ) ^ 2)
  have hsum1 : Summable fun m : ℤ ↦ Real.exp (-Real.pi * t * (m : ℝ) ^ 2) :=
    summable_real_exp_neg_pi_mul_sq ht
  have hsum2 : Summable fun m : ℤ ↦ (-1 : ℝ) ^ m * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded hsum1 fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _)]
  have hdiff_pos : 0 < S₁ - S₂ := by
    have hsub : S₁ - S₂ =
        ∑' m : ℤ, (1 - (-1 : ℝ) ^ m) * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) := by
      rw [← hsum1.tsum_sub hsum2]
      refine tsum_congr fun m ↦ by ring
    rw [hsub]
    have hsum_diff :
        Summable fun m : ℤ ↦ (1 - (-1 : ℝ) ^ m) * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) :=
      (hsum1.sub hsum2).congr fun m ↦ by ring
    refine hsum_diff.tsum_pos (fun m ↦ ?_) (1 : ℤ) ?_
    · have hle : (-1 : ℝ) ^ m ≤ 1 := by
        rcases Int.even_or_odd m with hm | hm
        · rw [hm.neg_one_zpow]
        · rw [hm.neg_one_zpow]; norm_num
      exact mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
    · norm_num [Real.exp_pos]
  have hadd_pos : 0 < S₁ + S₂ := by
    have hadd : S₁ + S₂ =
        ∑' m : ℤ, (1 + (-1 : ℝ) ^ m) * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) := by
      rw [← hsum1.tsum_add hsum2]
      refine tsum_congr fun m ↦ by ring
    rw [hadd]
    have hsum_add :
        Summable fun m : ℤ ↦ (1 + (-1 : ℝ) ^ m) * Real.exp (-Real.pi * t * (m : ℝ) ^ 2) :=
      (hsum1.add hsum2).congr fun m ↦ by ring
    refine hsum_add.tsum_pos (fun m ↦ ?_) (0 : ℤ) ?_
    · have hge : -1 ≤ (-1 : ℝ) ^ m := by
        rcases Int.even_or_odd m with hm | hm
        · rw [hm.neg_one_zpow]; norm_num
        · rw [hm.neg_one_zpow]
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · norm_num
  have hmul : (S₁ ^ 2 - S₂ ^ 2) ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hadd_pos.ne' hdiff_pos.ne'
  rw [theta_zero_pure_imag, thetaChar_zero_half_zero_pure_imag]
  intro heq
  apply hmul
  have hcast : ((S₁ ^ 2 - S₂ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  exact Complex.ofReal_eq_zero.mp hcast

/-- Expresses `thetaChar (-1/2) (1/2) (1/2) τ` as `-thetaChar (1/2) 0 0 τ`. -/
lemma thetaChar_neg_half_half_half_eq_neg (τ : ℂ) :
    thetaChar (-1 / 2) (1 / 2) (1 / 2) τ = -thetaChar (1 / 2) 0 0 τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_neg, ← (Equiv.addRight 1).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, genThetaCharTerm_def, Int.cast_add, Int.cast_one, add_zero,
    mul_zero, mul_one]
  have hexp :
      Real.pi * Complex.I * τ * ((m : ℂ) + 1 + -1 / 2) ^ 2 +
        2 * Real.pi * Complex.I * ((m : ℂ) + 1 + -1 / 2) * (1 / 2 + 1 / 2) =
        Real.pi * Complex.I * τ * ((m : ℂ) + 1 / 2) ^ 2 +
          ((m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I, one_mul, mul_neg_one]

/-- Along the imaginary axis `τ = t * I` (`0 < t`), `thetaChar (1/2) 0 0 τ` is real and
strictly positive. -/
theorem thetaChar_half_zero_zero_imag_pos {t : ℝ} (ht : 0 < t) :
    0 < (thetaChar (1 / 2) 0 0 ((t : ℂ) * Complex.I)).re ∧
      (thetaChar (1 / 2) 0 0 ((t : ℂ) * Complex.I)).im = 0 := by
  have hsum : Summable fun m : ℤ ↦ Real.exp (-Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2) := by
    have h := summable_norm_genThetaCharTerm (1 / 2) 0 0 (τ := (t : ℂ) * Complex.I)
      (by simp [ht]) le_rfl
    refine h.congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_zero, Complex.norm_exp]
    congr 1
    have hcast : Real.pi * Complex.I * ((t : ℂ) * Complex.I) * ((m : ℂ) + 1 / 2) ^ 2 =
        ((-Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2 : ℂ) * Complex.I_sq
    rw [hcast, Complex.ofReal_re]
  have heq : thetaChar (1 / 2) 0 0 ((t : ℂ) * Complex.I) =
      ((∑' m : ℤ, Real.exp (-Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) := by
    rw [thetaChar_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_zero, mul_one, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2 : ℂ) * Complex.I_sq
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hsum.tsum_pos (fun m ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _), rfl⟩

end Papers.arxiv_2312_05844

end
