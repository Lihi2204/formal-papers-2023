/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12488.IntegralRepresentation

import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Power-Series Partial Sums and Tilted-Ray Contour Remainders

This module defines the large-`|x|` power-series partial sums, Gamma remainder upper bounds, and
truncated approximation `G_N`, proves the
rotated-ray Laplace-Gamma formula, establishes the closed left
half-plane complex exponential Taylor remainder bound, and proves the universal tilted-ray integral
representation and remainder estimate for strictly stable densities in parameterization ``C''.

## Main declarations

* `Papers.arxiv_2303_12488.stableFormCPDFSeriesSum`: partial sum `g_N^\infty`.
* `Papers.arxiv_2303_12488.stableFormCCDFSeriesSum`: partial sum `G_N^\infty`.
* `Papers.arxiv_2303_12488.stableFormCPDFRemainderBound`,
  `Papers.arxiv_2303_12488.stableFormCCDFRemainderBound`: explicit Gamma remainder bounds
  (`\label{theor:pdfExpansion}` and `\label{eq:RG_NInf}`).
* `Papers.arxiv_2303_12488.stableFormCCDFApprox`: truncated series approximation `G_N`.
* `Papers.arxiv_2303_12488.integral_rpow_sub_one_mul_exp_neg_mul_cexp_I`: rotated Laplace-Gamma
  identity.
* `Papers.arxiv_2303_12488.norm_exp_sub_sum_le_of_re_nonpos`: complex exponential integral Taylor
  remainder bound in the closed left half-plane.
* `Papers.arxiv_2303_12488.abs_stableFormCPDF_sub_seriesSum_le_ray`: universal tilted-ray
  remainder estimate for `stableFormCPDF`.

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * `\label{eq:g_NInf}`: `Papers.arxiv_2303_12488.stableFormCPDFSeriesSum`.
  * `\label{eq:G_NInf}`: `Papers.arxiv_2303_12488.stableFormCCDFSeriesSum`.
  * `\label{eq:RG_NInf}`: `Papers.arxiv_2303_12488.stableFormCCDFRemainderBound`.
  * `\label{eq:cdfCalcExpr}`: `Papers.arxiv_2303_12488.stableFormCCDFApprox`.
  * `\label{eq:Gamma_intRepr1}`:
    `Papers.arxiv_2303_12488.integral_rpow_sub_one_mul_exp_neg_mul_cexp_I`.

## Formalization Notes

* In `\label{theor:cdfExpansion}`, rotating the contour to the ray
  `δ = π / 2 * (1 - θ)` yields phase `exp(-i α π / 2)` inside `exp(-z^α exp(i π α θ / 2))`,
  whose real part is negative for `α < 1` but positive for `1 < α ≤ 2`. For general `α ∈ (0, 2]`
  with `θ ≠ ±1`, rotating through `δ = min(π/4, (π/2 - α π |θ| / 2)/(2 α))` ensures decay of
  both factors simultaneously.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Interval NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Partial sums, remainder bounds, and calculation formulas -/

/-- Partial sum `g_N^\infty(x, α, θ)` of the large-`x` expansion of the Form ``C'' PDF. -/
def stableFormCPDFSeriesSum (x α θ : ℝ) (N : ℕ) : ℝ :=
  Real.pi⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
    Real.Gamma (α * (n : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
    x ^ (-(α * (n : ℝ) + 1))

theorem stableFormCPDFSeriesSum_def (x α θ : ℝ) (N : ℕ) :
    stableFormCPDFSeriesSum x α θ N =
      Real.pi⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
        Real.Gamma (α * (n : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
        x ^ (-(α * (n : ℝ) + 1)) := by
  rw [stableFormCPDFSeriesSum]

/-- Partial sum `G_N^\infty(x, α, θ)` of the large-`x` expansion of the Form ``C'' CDF. -/
def stableFormCCDFSeriesSum (x α θ : ℝ) (N : ℕ) : ℝ :=
  Real.pi⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
    Real.Gamma (α * (n : ℝ)) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
    x ^ (-(α * (n : ℝ)))

theorem stableFormCCDFSeriesSum_def (x α θ : ℝ) (N : ℕ) :
    stableFormCCDFSeriesSum x α θ N =
      Real.pi⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
        Real.Gamma (α * (n : ℝ)) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
        x ^ (-(α * (n : ℝ))) := by
  rw [stableFormCCDFSeriesSum]

/-- Remainder upper bound for `\label{theor:pdfExpansion}`:
`x ^ (-(α * N + 1)) / (π * N!) * (Γ(α N + 1) + x ^ (-α) * Γ(α (N + 1) + 1))`. -/
def stableFormCPDFRemainderBound (x α : ℝ) (N : ℕ) : ℝ :=
  x ^ (-(α * (N : ℝ) + 1)) / (Real.pi * (N.factorial : ℝ)) *
    (Real.Gamma (α * (N : ℝ) + 1) + x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1) + 1))

theorem stableFormCPDFRemainderBound_def (x α : ℝ) (N : ℕ) :
    stableFormCPDFRemainderBound x α N =
      x ^ (-(α * (N : ℝ) + 1)) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (α * (N : ℝ) + 1) + x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1) + 1)) := by
  rw [stableFormCPDFRemainderBound]

/-- Remainder upper bound for `\label{theor:cdfExpansion}`:
`x ^ (-α N) / (π * N!) * (Γ(α N) + x ^ (-α) * Γ(α (N + 1)))`. -/
def stableFormCCDFRemainderBound (x α : ℝ) (N : ℕ) : ℝ :=
  x ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
    (Real.Gamma (α * (N : ℝ)) + x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)))

theorem stableFormCCDFRemainderBound_def (x α : ℝ) (N : ℕ) :
    stableFormCCDFRemainderBound x α N =
      x ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (α * (N : ℝ)) + x ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1))) := by
  rw [stableFormCCDFRemainderBound]

/-- Large-`|x|` truncated series approximation `G_N(x, α, θ)`:
`(1 + sign x) / 2 - sign x * G_N^\infty(|x|, α, θ * sign x)`. -/
def stableFormCCDFApprox (x α θ : ℝ) (N : ℕ) : ℝ :=
  1 / 2 * (1 + Real.sign x) - Real.sign x * stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N

theorem stableFormCCDFApprox_def (x α θ : ℝ) (N : ℕ) :
    stableFormCCDFApprox x α θ N =
      1 / 2 * (1 + Real.sign x) -
        Real.sign x * stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N := by
  rw [stableFormCCDFApprox]

@[simp]
theorem stableFormCCDFSeriesSum_zero (x α θ : ℝ) : stableFormCCDFSeriesSum x α θ 0 = 0 := by
  simp [stableFormCCDFSeriesSum]

@[simp]
theorem stableFormCCDFSeriesSum_one (x α θ : ℝ) : stableFormCCDFSeriesSum x α θ 1 = 0 := by
  simp [stableFormCCDFSeriesSum]

theorem stableFormCCDFSeriesSum_succ {N : ℕ} (hN : 1 ≤ N) (x α θ : ℝ) :
    stableFormCCDFSeriesSum x α θ (N + 1) =
      stableFormCCDFSeriesSum x α θ N +
        Real.pi⁻¹ * ((-1 : ℝ) ^ (N + 1) / (N.factorial : ℝ) *
          Real.Gamma (α * (N : ℝ)) * Real.sin (Real.pi / 2 * α * (N : ℝ) * (1 + θ)) *
          x ^ (-(α * (N : ℝ)))) := by
  rw [stableFormCCDFSeriesSum_def, stableFormCCDFSeriesSum_def,
    Finset.sum_Ico_succ_top hN, mul_add]

theorem stableFormCPDFSeriesSum_one_eq (x θ : ℝ) (N : ℕ) :
    stableFormCPDFSeriesSum x 1 θ N =
      Real.pi⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        Real.sin (Real.pi / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1)) := by
  rw [stableFormCPDFSeriesSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hG : Real.Gamma (1 * (n : ℝ) + 1) = (n.factorial : ℝ) := by
    rw [one_mul]; exact Real.Gamma_nat_eq_factorial n
  rw [hG, one_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

theorem stableFormCCDFSeriesSum_one_eq (x θ : ℝ) (N : ℕ) :
    stableFormCCDFSeriesSum x 1 θ N =
      Real.pi⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
        Real.sin (Real.pi / 2 * (n : ℝ) * (1 + θ)) * x ^ (-(n : ℝ)) := by
  rw [stableFormCCDFSeriesSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hG : Real.Gamma (1 * (n : ℝ)) = ((n - 1).factorial : ℝ) := by
    rw [one_mul, show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn1, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  rw [hG, hfac, mul_one, one_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))]

/-! ### Rotated-ray Laplace-Gamma identity -/

/-- **Equation (10)**: for `0 < γ`, `0 < c`, and `|β| < π / 2`,
`∫ t in Ioi 0, t^(γ - 1) * exp (-c t exp (i β)) = Γ(γ) * c^(-γ) * exp (-i γ β)`. -/
theorem integral_rpow_sub_one_mul_exp_neg_mul_cexp_I {γ c β : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hβ : |β| < Real.pi / 2) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) *
        Complex.exp (-((c : ℂ) * (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      (Real.Gamma γ : ℂ) * ((c ^ (-γ) : ℝ) : ℂ) *
        Complex.exp (-((γ * β : ℝ) : ℂ) * Complex.I) := by
  let z : ℂ := (c : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo (abs_lt.mp hβ)
  have hzre : 0 < z.re := by
    dsimp [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact mul_pos hc hcos
  have hint := Complex.integral_exp_neg_mul_rpow_eq hγ hzre
  have hcongr :
      (∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) *
          Complex.exp (-((c : ℂ) * (t : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u ^ (γ - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [z]
    rw [mul_comm ((t ^ (γ - 1) : ℝ) : ℂ)]
    congr 2
    ring
  have harg := abs_lt.mp hβ
  have hlogc : Complex.log (c : ℂ) = (Real.log c : ℂ) := (Complex.ofReal_log hc.le).symm
  have hlog_cexp : Complex.log (Complex.exp ((β : ℂ) * Complex.I)) = (β : ℂ) * Complex.I :=
    Complex.log_exp (by simp; linarith [harg.1, Real.pi_pos])
      (by simp; linarith [harg.2, Real.pi_pos])
  have harg_c : (c : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hc.le
  have harg_cexp : (Complex.exp ((β : ℂ) * Complex.I)).arg = β := by
    rw [Complex.arg_exp_mul_I]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
  have hsum_im :
      (c : ℂ).arg + (Complex.exp ((β : ℂ) * Complex.I)).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [harg_c, harg_cexp, zero_add]
    exact ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
  have hlog : Complex.log z = ((Real.log c : ℝ) : ℂ) + (β : ℂ) * Complex.I := by
    dsimp [z]
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.exp_ne_zero _) hsum_im,
      hlogc, hlog_cexp]
  have hpow : Complex.exp (-(γ : ℂ) * Complex.log z) =
      ((c ^ (-γ) : ℝ) : ℂ) * Complex.exp (-((γ * β : ℝ) : ℂ) * Complex.I) := by
    have hrpow_log : Real.exp (Real.log c * (-γ)) = c ^ (-γ) := by
      rw [Real.rpow_def_of_pos hc]
    rw [hlog, mul_add, Complex.exp_add,
      show -(γ : ℂ) * (Real.log c : ℂ) = ((Real.log c * (-γ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, hrpow_log]
    congr 2
    push_cast
    ring
  rw [hcongr, hint, hpow]
  ring

/-! ### Complex exponential integral Taylor remainder bound -/

private def expRemIntegral (w : ℂ) : ℕ → ℂ
  | 0 => Complex.exp w
  | k + 1 => w ^ (k + 1) / (k.factorial : ℂ) *
      ∫ s in (0 : ℝ)..1, (((1 - s) ^ k : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)

private lemma expRemIntegral_step {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    (∫ s in (0 : ℝ)..1, (((1 - s) ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)) =
      -(1 / w) + ((m + 1 : ℕ) : ℂ) / w *
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ m : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w) := by
  have hderiv_u : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (((1 - s) ^ (m + 1) : ℝ) : ℂ))
        (-(((m + 1 : ℕ) : ℂ) * (((1 - s) ^ m : ℝ) : ℂ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - s) ^ m * (-1)) s :=
      ((hasDerivAt_id' s).const_sub 1).pow (m + 1)
    refine h1.ofReal_comp.congr_deriv ?_
    push_cast; ring
  have hderiv_v : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w) / w) (Complex.exp ((s : ℂ) * w)) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w s := by
        simpa using (hasDerivAt_id' s).ofReal_comp.mul_const w
      convert h1.cexp.div_const w using 1
      field_simp [hw]
  have hu'_int : IntervalIntegrable
      (fun s : ℝ ↦ -(((m + 1 : ℕ) : ℂ) * (((1 - s) ^ m : ℝ) : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦
      -(((m + 1 : ℕ) : ℂ) * (((1 - s) ^ m : ℝ) : ℂ))).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v hu'_int hv'_int]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), Complex.ofReal_zero, zero_mul, sub_zero,
    one_pow, Complex.ofReal_one, Complex.exp_zero, one_mul, zero_sub]
  have hpull :
      (∫ x : ℝ in (0 : ℝ)..1,
          -(((m + 1 : ℕ) : ℂ) * (((1 - x) ^ m : ℝ) : ℂ)) * (Complex.exp ((x : ℂ) * w) / w)) =
        -(((m + 1 : ℕ) : ℂ) / w *
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ m : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)) := by
    have heq :
        (fun x : ℝ ↦ -(((m + 1 : ℕ) : ℂ) * (((1 - x) ^ m : ℝ) : ℂ)) *
            (Complex.exp ((x : ℂ) * w) / w)) =
          fun x : ℝ ↦ -(((m + 1 : ℕ) : ℂ) / w) *
            ((((1 - x) ^ m : ℝ) : ℂ) * Complex.exp ((x : ℂ) * w)) := by
      funext x; ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [hpull]
  ring

private lemma integral_exp_taylor_remainder (w : ℂ) (N : ℕ) :
    Complex.exp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℂ) = expRemIntegral w N := by
  induction N with
  | zero => simp [expRemIntegral]
  | succ k ih =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [Finset.sum_range_succ, expRemIntegral, Complex.exp_zero,
        zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul]
      cases k with
      | zero => simp
      | succ m =>
        have hsum0 : (∑ n ∈ Finset.range (m + 1), (0 : ℂ) ^ n / (n.factorial : ℂ)) = 1 := by
          rw [Finset.sum_range_succ', Finset.sum_eq_zero]
          · simp
          · intro x _; simp [zero_pow (Nat.succ_ne_zero x)]
        rw [hsum0, zero_pow (Nat.succ_ne_zero m), zero_div, add_zero, sub_self]
    · cases k with
      | zero =>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, expRemIntegral, pow_one]
        have hderiv_v : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w) / w)
              (Complex.exp ((s : ℂ) * w)) s := fun s _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w s := by
            simpa using (hasDerivAt_id' s).ofReal_comp.mul_const w
          convert h1.cexp.div_const w using 1; field_simp [hw]
        have hv'_int : IntervalIntegrable (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) volume 0 1 :=
          (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hv'_int
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero] at hftc
        have hi1 : (∫ s in (0 : ℝ)..1, ((1 : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)) =
            (Complex.exp w - 1) / w := by
          simp_rw [Complex.ofReal_one, one_mul, hftc]; ring
        rw [hi1]; field_simp [hw]
      | succ j =>
        rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
        simp only [expRemIntegral]
        have hfac : ((j + 1 : ℕ).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ j
        have hcongr :
            (∫ (s : ℝ) in (0 : ℝ)..1, (((1 - s) ^ j : ℝ) : ℂ) * Complex.exp (w * (s : ℂ))) =
              ∫ (s : ℝ) in (0 : ℝ)..1, (((1 - s) ^ j : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w) :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [mul_comm w (s : ℂ)]
        rw [expRemIntegral_step hw j, hfac, ← hcongr]
        field_simp [hw, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)]
        ring

/-- For any `w : ℂ` with `w.re ≤ 0` and any `N : ℕ`, the `N`-th exponential Taylor remainder
satisfies `‖exp w - ∑ n ∈ range N, w^n / n!‖ ≤ ‖w‖^N / N!`. -/
theorem norm_exp_sub_sum_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) (N : ℕ) :
    ‖Complex.exp w - ∑ n ∈ Finset.range N, w ^ n / (n.factorial : ℂ)‖ ≤
      ‖w‖ ^ N / (N.factorial : ℝ) := by
  rw [integral_exp_taylor_remainder w N]
  rcases N with _ | k
  · simp [expRemIntegral, Complex.norm_exp, Real.exp_le_one_iff.mpr hw]
  · simp only [expRemIntegral]
    have hbound :
        ‖∫ s in (0 : ℝ)..1, (((1 - s) ^ k : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)‖ ≤
          ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hle : ∀ s ∈ Ioc (0 : ℝ) 1,
          ‖(((1 - s) ^ k : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)‖ ≤ (1 - s) ^ k := by
        intro s hs
        have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h1s k),
          Complex.norm_exp]
        have hre : ((s : ℂ) * w).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos hs.1.le hw
        exact mul_le_of_le_one_right (pow_nonneg h1s k) (Real.exp_le_one_iff.mpr hre)
      have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ k) volume 0 1 :=
        (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) ^ k).intervalIntegrable _ _
      have hi1 : ∫ s in (0 : ℝ)..1, (1 - s) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ k) (1 : ℝ)
          (a := 0) (b := 1)
        simp only [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k),
          one_pow] at hcomp
        simpa [Nat.cast_add, Nat.cast_one] using hcomp
      refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint).trans_eq hi1
      filter_upwards with s hs
      exact hle s hs
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hfac : ((k + 1 : ℕ).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    calc ‖w‖ ^ (k + 1) / (k.factorial : ℝ) *
          ‖∫ s in (0 : ℝ)..1, (((1 - s) ^ k : ℝ) : ℂ) * Complex.exp ((s : ℂ) * w)‖
        ≤ ‖w‖ ^ (k + 1) / (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ‖w‖ ^ (k + 1) / ((k + 1 : ℕ).factorial : ℝ) := by
          rw [hfac]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
            Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

/-! ### Rotated-ray Fourier inversion and arc-contour Cauchy theorem -/

private lemma ofReal_mul_cexp_re (r φ : ℝ) :
    ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = r * Real.cos φ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]

private lemma ray_phase_pos {α θ δ φ : ℝ} (hα : 0 < α) (hδ1 : δ ≤ Real.pi / 2)
    (hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2) (hφ : φ ∈ Icc 0 δ) :
    0 ≤ Real.sin φ ∧ 0 < Real.cos (α * (φ + Real.pi / 2 * θ)) := by
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (hδ1.trans (by linarith [Real.pi_pos])))
  have h1 : |φ + Real.pi / 2 * θ| ≤ δ + Real.pi / 2 * |θ| := by
    calc |φ + Real.pi / 2 * θ| ≤ |φ| + |Real.pi / 2 * θ| := abs_add_le _ _
      _ = φ + Real.pi / 2 * |θ| := by
          rw [abs_of_nonneg hφ.1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      _ ≤ δ + Real.pi / 2 * |θ| := by linarith [hφ.2]
  have h2 : |α * (φ + Real.pi / 2 * θ)| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hα]
    exact (mul_le_mul_of_nonneg_left h1 hα.le).trans_lt hδ2
  exact ⟨hsin, Real.cos_pos_of_mem_Ioo (abs_lt.mp h2)⟩

private def rayPDFKernel (α θ x φ r : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * Complex.I) *
    Complex.exp (Complex.I * (r : ℂ) * (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
      ((r ^ α : ℝ) : ℂ) * Complex.exp (((α * (φ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))

private def rayPDFHol (α θ x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp w * Complex.exp (Complex.I * (x : ℂ) * Complex.exp w -
    Complex.exp ((α : ℂ) * w + ((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I))

private lemma rayPDFKernel_zero (α θ x r : ℝ) (hr : 0 < r) :
    rayPDFKernel α θ x 0 r =
      Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) * stableFormCCharFun α (-θ) 1 r := by
  rw [rayPDFKernel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    stableFormCCharFun_def, abs_of_pos hr, Real.sign_of_pos hr, ← Complex.exp_add]
  congr 1
  have hphase : -((Real.pi / 2 * α * -θ * 1 : ℝ) : ℂ) * Complex.I =
      ((α * (0 + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hphase]
  push_cast; ring

private lemma rayPDFHol_eq_kernel {α θ x u φ : ℝ} :
    rayPDFHol α θ x ((u : ℂ) + (φ : ℂ) * Complex.I) =
      (Real.exp u : ℂ) * rayPDFKernel α θ x φ (Real.exp u) := by
  have hr_pos : 0 < Real.exp u := Real.exp_pos u
  have hr_pow : (Real.exp u : ℝ) ^ α = Real.exp (α * u) := by
    rw [Real.rpow_def_of_pos hr_pos, Real.log_exp, mul_comm]
  have h1 : Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) =
      (Real.exp u : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp]
  have h2 : Complex.exp ((α : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I) +
      ((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I) =
      (((Real.exp u) ^ α : ℝ) : ℂ) *
        Complex.exp (((α * (φ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I) := by
    rw [hr_pow, show (α : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I) +
        ((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I =
        ((α * u : ℝ) : ℂ) + ((α * (φ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
  rw [rayPDFHol, rayPDFKernel, h1, h2]
  simp only [mul_assoc]
  congr 3; push_cast; ring

private lemma norm_rayPDFKernel {α θ x φ r : ℝ} (_hr : 0 ≤ r) :
    ‖rayPDFKernel α θ x φ r‖ =
      Real.exp (-(x * r * Real.sin φ + r ^ α * Real.cos (α * (φ + Real.pi / 2 * θ)))) := by
  rw [rayPDFKernel, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
  congr 1
  have hre1 : (Complex.I * (r : ℂ) * (x : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re =
      -(x * r * Real.sin φ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      mul_zero, zero_mul, sub_zero, zero_add, one_mul]
    ring
  have hre2 : (((r ^ α : ℝ) : ℂ) *
      Complex.exp (((α * (φ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I)).re =
      r ^ α * Real.cos (α * (φ + Real.pi / 2 * θ)) :=
    ofReal_mul_cexp_re (r ^ α) (α * (φ + Real.pi / 2 * θ))
  rw [Complex.sub_re, hre1, hre2]; ring

private lemma integrableOn_exp_neg_cos_mul_rpow_mul {c β : ℝ} (hc : 0 < c) (hβ : -1 < β) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ β * Real.exp (-(c * τ))) (Ioi 0) := by
  simpa [Real.rpow_one, neg_mul] using
    (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β) (b := c) hβ zero_lt_one hc)

private lemma setIntegral_Ioi_tendsto_of_Ioc {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun M : ℝ ↦ ∫ r in (Real.exp (-M))..(Real.exp M), g r) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := by
  have hev : ∀ M ≥ (0 : ℝ), (∫ r in (Real.exp (-M))..(Real.exp M), g r) =
      ∫ r in Ioi (0 : ℝ), (Ioc (Real.exp (-M)) (Real.exp M)).indicator g r := by
    intro M hM
    have hle : Real.exp (-M) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith)
    have hsub : Ioc (Real.exp (-M)) (Real.exp M) ⊆ Ioi (0 : ℝ) :=
      fun r hr ↦ (Real.exp_pos (-M)).trans hr.1
    rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hsub]
  refine (tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖g r‖)
    (Eventually.of_forall fun M ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun M ↦ ae_of_all _ fun r ↦ norm_indicator_le_norm_self g r)
    hg.norm ?_).congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun M hM ↦ (hev M hM).symm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have h1 : ∀ᶠ M in atTop, Real.exp (-M) < r :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds hr)
  have h2 : ∀ᶠ M in atTop, r ≤ Real.exp M :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop r)
  exact tendsto_const_nhds.congr' ((h1.and h2).mono fun M h ↦ (indicator_of_mem h g).symm)

private lemma ray_cauchy_rotation {α θ x δ : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2)
    (hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2) :
    (∫ r in Ioi (0 : ℝ), Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) *
        stableFormCCharFun α (-θ) 1 r) =
      ∫ r in Ioi (0 : ℝ), rayPDFKernel α θ x δ r := by
  let S : ℝ := δ + Real.pi / 2 * |θ|
  have hc₀ : 0 < Real.cos (α * S) := by
    have h1 : |α * S| < Real.pi / 2 := by
      rw [abs_of_nonneg (mul_nonneg hα.le (by positivity : 0 ≤ S))]
      exact hδ2
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp h1)
  have hcos_ge : ∀ φ ∈ Icc 0 δ, Real.cos (α * S) ≤ Real.cos (α * (φ + Real.pi / 2 * θ)) := by
    intro φ hφ
    have hle1 : |α * (φ + Real.pi / 2 * θ)| ≤ α * S := by
      rw [abs_mul, abs_of_pos hα]
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      calc |φ + Real.pi / 2 * θ| ≤ |φ| + |Real.pi / 2 * θ| := abs_add_le _ _
        _ = φ + Real.pi / 2 * |θ| := by
            rw [abs_of_nonneg hφ.1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
        _ ≤ δ + Real.pi / 2 * |θ| := by linarith [hφ.2]
    rw [← Real.cos_abs (α * (φ + Real.pi / 2 * θ))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hle1.trans (hδ2.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨mul_nonneg hα.le (by positivity : 0 ≤ S), hδ2.le.trans (by linarith [Real.pi_pos])⟩ hle1
  have hnorm_le : ∀ φ ∈ Icc 0 δ, ∀ r : ℝ, 0 ≤ r →
      ‖rayPDFKernel α θ x φ r‖ ≤ Real.exp (-(Real.cos (α * S) * r ^ α)) := by
    intro φ hφ r hr
    rw [norm_rayPDFKernel hr, Real.exp_le_exp]
    have hsin : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (hδ1.trans (by linarith [Real.pi_pos])))
    have hxr : 0 ≤ x * r * Real.sin φ := mul_nonneg (mul_nonneg hx.le hr) hsin
    have hrα : Real.cos (α * S) * r ^ α ≤ r ^ α * Real.cos (α * (φ + Real.pi / 2 * θ)) := by
      rw [mul_comm (Real.cos (α * S))]
      exact mul_le_mul_of_nonneg_left (hcos_ge φ hφ) (Real.rpow_nonneg hr α)
    linarith
  have hint_dom : IntegrableOn (fun r : ℝ ↦ Real.exp (-(Real.cos (α * S) * r ^ α))) (Ioi 0) := by
    simpa [Real.rpow_zero, one_mul, neg_mul] using
      (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := Real.cos (α * S))
        (by norm_num) hα hc₀)
  have hint_zero : IntegrableOn (fun r : ℝ ↦
      Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) * stableFormCCharFun α (-θ) 1 r) (Ioi 0) := by
    refine hint_dom.mono' ?_ (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦ ?_)
    · have hcont : ContinuousOn (fun r : ℝ ↦
          Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) * stableFormCCharFun α (-θ) 1 r)
          (Ioi 0) := by
        refine (by fun_prop : Continuous fun r : ℝ ↦
            Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).continuousOn.mul ?_
        simp_rw [funext (stableFormCCharFun_def α (-θ) 1)]
        refine Complex.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
        refine (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _))).mul ?_
        · exact continuousOn_id.abs.rpow_const fun r (hr : 0 < r) ↦ Or.inl (abs_pos.mpr hr.ne').ne'
        · refine Complex.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
          refine (ContinuousOn.neg (Complex.continuous_ofReal.continuousOn.comp ?_
            (mapsTo_univ _ _))).mul continuousOn_const
          have hsgn : ContinuousOn Real.sign (Ioi 0) :=
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0)).congr
              fun r (hr : 0 < r) ↦ Real.sign_of_pos hr
          exact continuousOn_const.mul hsgn
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · rw [← rayPDFKernel_zero α θ x r hr]
      exact hnorm_le 0 ⟨le_rfl, hδ0.le⟩ r hr.le
  have hint_delta : IntegrableOn (fun r : ℝ ↦ rayPDFKernel α θ x δ r) (Ioi 0) := by
    refine hint_dom.mono' ?_ (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
      hnorm_le δ ⟨hδ0.le, le_rfl⟩ r hr.le)
    have hcont : ContinuousOn (fun r : ℝ ↦ rayPDFKernel α θ x δ r) (Ioi 0) := by
      unfold rayPDFKernel
      refine ContinuousOn.mul continuousOn_const (Complex.continuous_exp.continuousOn.comp
        ((by fun_prop : Continuous fun r : ℝ ↦
          Complex.I * (r : ℂ) * (x : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)).continuousOn.sub
          ((Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_id.rpow_const fun _ (hr : 0 < _) ↦ Or.inl hr.ne')
            (mapsTo_univ _ _)).mul continuousOn_const))
        (mapsTo_univ _ _))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hcauchy : ∀ M : ℝ,
      (∫ u in (-M)..M, rayPDFHol α θ x (u : ℂ)) -
        ∫ u in (-M)..M, rayPDFHol α θ x ((u : ℂ) + (δ : ℂ) * Complex.I) =
      (Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x (-(M : ℂ) + (φ : ℂ) * Complex.I)) -
        (Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x ((M : ℂ) + (φ : ℂ) * Complex.I)) := by
    intro M
    have hdiff : Differentiable ℂ (rayPDFHol α θ x) := by unfold rayPDFHol; fun_prop
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (rayPDFHol α θ x) ((-M : ℝ) : ℂ) ((M : ℂ) + (δ : ℂ) * Complex.I) hdiff.differentiableOn
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at hrect
    have heq1 : ((-M : ℝ) : ℂ) = -(M : ℂ) := by push_cast; rfl
    simp_rw [heq1] at hrect
    linear_combination hrect
  have hsubst : ∀ (M : ℝ) (φ : ℝ),
      ∫ u in (-M)..M, rayPDFHol α θ x ((u : ℂ) + (φ : ℂ) * Complex.I) =
        ∫ r in (Real.exp (-M))..(Real.exp M), rayPDFKernel α θ x φ r := by
    intro M φ
    have hcomp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := -M) (b := M)
      (f := Real.exp) (f' := Real.exp) (g := rayPDFKernel α θ x φ)
      Real.continuous_exp.continuousOn (fun u _ ↦ Real.hasDerivAt_exp u)
      (fun u _ ↦ (Real.exp_pos u).le)
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.real_smul, rayPDFHol_eq_kernel]
  have hleft_lim : Tendsto (fun M : ℝ ↦
      Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x (-(M : ℂ) + (φ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have hnorm : ∀ M : ℝ,
        ‖Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x (-(M : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
          δ * Real.exp (-M) := by
      intro M
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd : ∀ φ ∈ uIoc (0 : ℝ) δ,
          ‖rayPDFHol α θ x (-(M : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ Real.exp (-M) := fun φ hφ ↦ by
        rw [uIoc_of_le hδ0.le] at hφ
        have hcast : -(M : ℂ) + (φ : ℂ) * Complex.I = (((-M : ℝ) : ℂ) + (φ : ℂ) * Complex.I) := by
          push_cast; rfl
        rw [hcast, rayPDFHol_eq_kernel, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : ‖rayPDFKernel α θ x φ (Real.exp (-M))‖ ≤ 1 :=
          (hnorm_le φ ⟨hφ.1.le, hφ.2⟩ _ (Real.exp_pos _).le).trans
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg hc₀.le (Real.rpow_nonneg (Real.exp_pos _).le α))))
        simpa using mul_le_of_le_one_right (Real.exp_pos _).le h1
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos hδ0] at hi
      linarith
    have hlim_rhs : Tendsto (fun M : ℝ ↦ δ * Real.exp (-M)) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := δ)).mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    exact squeeze_zero_norm hnorm hlim_rhs
  have hright_lim : Tendsto (fun M : ℝ ↦
      Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x ((M : ℂ) + (φ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have hnorm : ∀ M : ℝ,
        ‖Complex.I * ∫ φ in (0 : ℝ)..δ, rayPDFHol α θ x ((M : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
          δ * (Real.exp M * Real.exp (-(Real.cos (α * S) * Real.exp M ^ α))) := by
      intro M
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd : ∀ φ ∈ uIoc (0 : ℝ) δ,
          ‖rayPDFHol α θ x ((M : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
            Real.exp M * Real.exp (-(Real.cos (α * S) * Real.exp M ^ α)) := fun φ hφ ↦ by
        rw [uIoc_of_le hδ0.le] at hφ
        rw [rayPDFHol_eq_kernel, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hnorm_le φ ⟨hφ.1.le, hφ.2⟩ _ (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos hδ0] at hi
      linarith
    have hlim_rhs : Tendsto (fun M : ℝ ↦
        δ * (Real.exp M * Real.exp (-(Real.cos (α * S) * Real.exp M ^ α)))) atTop (𝓝 0) := by
      have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α⁻¹ (Real.cos (α * S)) hc₀).comp
        ((tendsto_rpow_atTop hα).comp Real.tendsto_exp_atTop)
      have heq :
          (fun M : ℝ ↦ Real.exp M * Real.exp (-(Real.cos (α * S) * Real.exp M ^ α))) =
          fun M : ℝ ↦ (Real.exp M ^ α) ^ α⁻¹ * Real.exp (-Real.cos (α * S) * (Real.exp M ^ α)) := by
        funext M
        rw [← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
        congr 2; ring
      have hlim' : Tendsto (fun M : ℝ ↦
          Real.exp M * Real.exp (-(Real.cos (α * S) * Real.exp M ^ α))) atTop (𝓝 0) := by
        rw [heq]; exact hpow
      simpa using (tendsto_const_nhds (x := δ)).mul hlim'
    exact squeeze_zero_norm hnorm hlim_rhs
  have hlim_zero : Tendsto (fun M : ℝ ↦ ∫ u in (-M)..M, rayPDFHol α θ x (u : ℂ)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) *
        stableFormCCharFun α (-θ) 1 r)) := by
    have hcongr : ∀ M ≥ (0 : ℝ), (∫ u in (-M)..M, rayPDFHol α θ x (u : ℂ)) =
        ∫ r in (Real.exp (-M))..(Real.exp M),
          Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) * stableFormCCharFun α (-θ) 1 r := by
      intro M _
      have h0 : (fun u : ℝ ↦ rayPDFHol α θ x (u : ℂ)) =
          fun u : ℝ ↦ rayPDFHol α θ x ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
        funext u; simp
      rw [h0, hsubst M 0]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (Real.exp_le_exp.mpr (by linarith))] at hr
      exact rayPDFKernel_zero α θ x r (lt_of_lt_of_le (Real.exp_pos _) hr.1)
    exact (setIntegral_Ioi_tendsto_of_Ioc hint_zero).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun M hM ↦ (hcongr M hM).symm)
  have hlim_delta :
      Tendsto (fun M : ℝ ↦ ∫ u in (-M)..M, rayPDFHol α θ x ((u : ℂ) + (δ : ℂ) * Complex.I))
        atTop (𝓝 (∫ r in Ioi (0 : ℝ), rayPDFKernel α θ x δ r)) := by
    simp_rw [hsubst _ δ]
    exact setIntegral_Ioi_tendsto_of_Ioc hint_delta
  have hsub_lim : Tendsto (fun M : ℝ ↦
      (∫ u in (-M)..M, rayPDFHol α θ x (u : ℂ)) -
        ∫ u in (-M)..M, rayPDFHol α θ x ((u : ℂ) + (δ : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hsub0 := hleft_lim.sub hright_lim
    rw [sub_zero] at hsub0
    exact hsub0.congr fun M ↦ (hcauchy M).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_zero.sub hlim_delta) hsub_lim)

/-! ### Tilted-ray PDF integral representation and remainder estimate -/

/-- Canonical tilt angle `δ` for rotating `(0, ∞)` into the upper half-plane so that both
`exp (i x z)` and `exp (-z^α exp(i π α θ / 2))` decay exponentially along `z = τ exp(i δ)`. -/
def canonicalTiltAngle (α θ : ℝ) : ℝ :=
  min (Real.pi / 4) ((Real.pi / 2 - α * (Real.pi / 2 * |θ|)) / (2 * α))

theorem canonicalTiltAngle_pos {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) :
    0 < canonicalTiltAngle α θ := by
  have hαθ : α * (Real.pi / 2 * |θ|) < Real.pi / 2 := by
    have h1 := abs_pi_mul_alpha_mul_theta_div_two_lt hα hθ hreg
    rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα.1,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h1
    linarith
  exact lt_min (by positivity) (div_pos (sub_pos.mpr hαθ) (mul_pos zero_lt_two hα.1))

theorem canonicalTiltAngle_bounds {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) :
    canonicalTiltAngle α θ ≤ Real.pi / 2 ∧
      α * (canonicalTiltAngle α θ + Real.pi / 2 * |θ|) < Real.pi / 2 := by
  have h1 : canonicalTiltAngle α θ ≤ Real.pi / 4 := min_le_left _ _
  have h2 : canonicalTiltAngle α θ ≤ (Real.pi / 2 - α * (Real.pi / 2 * |θ|)) / (2 * α) :=
    min_le_right _ _
  refine ⟨h1.trans (by linarith [Real.pi_pos]), ?_⟩
  have hmul : 2 * α * canonicalTiltAngle α θ ≤ Real.pi / 2 - α * (Real.pi / 2 * |θ|) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_pos zero_lt_two hα.1).le
    rwa [mul_div_cancel₀ _ (mul_pos zero_lt_two hα.1).ne'] at this
  nlinarith [canonicalTiltAngle_pos hα hθ hreg, hα.1]

private lemma tilted_linear_phase_eq (δ τ : ℝ) :
    Complex.I * (τ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) =
      -((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
  have hni : -Complex.I = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  calc Complex.I * (τ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)
      = -((τ : ℂ) * ((-Complex.I) * Complex.exp ((δ : ℂ) * Complex.I))) := by ring
    _ = -((τ : ℂ) * (Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((δ : ℂ) * Complex.I))) := by rw [hni]
    _ = -((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 3; push_cast; ring

private lemma tilted_w_re_nonpos {α θ x δ τ : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2)
    (hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2) (hτ : 0 ≤ τ) :
    (-((((τ / x) ^ α : ℝ) : ℂ) *
      Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))).re ≤ 0 := by
  have hphase := ray_phase_pos hα hδ1 hδ2 ⟨hδ0.le, le_rfl⟩
  rw [Complex.neg_re, ofReal_mul_cexp_re, neg_nonpos]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hτ hx.le) α) hphase.2.le

private lemma norm_cexp_tilted_lin {δ τ : ℝ} :
    ‖Complex.exp (-((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)))‖ =
      Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)) := by
  rw [Complex.norm_exp, Complex.neg_re, ofReal_mul_cexp_re, mul_comm]

private lemma continuousOn_tilted_w {α θ x δ : ℝ} (hx : 0 < x) :
    ContinuousOn (fun τ : ℝ ↦ -((((τ / x) ^ α : ℝ) : ℂ) *
      Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) (Ioi 0) := by
  have hdiv : ContinuousOn (fun τ : ℝ ↦ τ / x) (Ioi 0) := continuousOn_id.div_const x
  have hrpow : ContinuousOn (fun τ : ℝ ↦ (τ / x) ^ α) (Ioi 0) :=
    hdiv.rpow_const fun τ (hτ : 0 < τ) ↦ Or.inl (div_pos hτ hx).ne'
  have hmul : ContinuousOn (fun τ : ℝ ↦ (((τ / x) ^ α : ℝ) : ℂ) *
      Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I)) (Ioi 0) :=
    (Complex.continuous_ofReal.continuousOn.comp hrpow (mapsTo_univ _ _)).mul continuousOn_const
  exact hmul.neg

private lemma rotated_series_term_eq {α θ x δ : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2) (n : ℕ) :
    Real.pi⁻¹ * ((x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
        ∫ τ in Ioi (0 : ℝ),
          Complex.exp (-((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))) *
            ((-((((τ / x) ^ α : ℝ) : ℂ) *
              Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) ^ n /
                (n.factorial : ℂ))).re =
      Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
        Real.Gamma (α * (n : ℝ) + 1) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
        x ^ (-(α * (n : ℝ) + 1))) := by
  have hβ : |δ - Real.pi / 2| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hγ : 0 < α * (n : ℝ) + 1 := by positivity
  have hGamma := integral_rpow_sub_one_mul_exp_neg_mul_cexp_I hγ one_pos hβ
  have hint_eq :
      (∫ τ in Ioi (0 : ℝ),
          Complex.exp (-((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))) *
            ((-((((τ / x) ^ α : ℝ) : ℂ) *
              Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) ^ n /
                (n.factorial : ℂ))) =
        ((-1 : ℂ) ^ n / (n.factorial : ℂ) * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) * Complex.I)) *
        ∫ τ in Ioi (0 : ℝ), ((τ ^ (α * (n : ℝ) + 1 - 1) : ℝ) : ℂ) *
          Complex.exp (-(((1 : ℝ) : ℂ) * (τ : ℂ) *
            Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hpow : ((((τ / x) ^ α : ℝ) : ℂ)) ^ n =
        ((τ ^ (α * (n : ℝ) + 1 - 1) : ℝ) : ℂ) * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ) := by
      have h1 : ((τ / x) ^ α) ^ n = (τ / x) ^ (α * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((τ / x) ^ α) n, ← Real.rpow_mul (div_nonneg hτ.le hx.le)]
      have h2 : (τ / x) ^ (α * (n : ℝ)) = τ ^ (α * (n : ℝ)) * x ^ (-(α * (n : ℝ))) := by
        rw [Real.div_rpow hτ.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le]
      rw [← Complex.ofReal_pow, h1, h2, show α * (n : ℝ) + 1 - 1 = α * (n : ℝ) by ring]
      push_cast; rfl
    have hcexp_pow :
        (Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I)) ^ n =
          Complex.exp (((((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hneg_pow :
        (-((((τ / x) ^ α : ℝ) : ℂ) *
          Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) ^ n =
          (-1 : ℂ) ^ n * (((((τ / x) ^ α : ℝ) : ℂ)) ^ n *
            (Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I)) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
    rw [hneg_pow, hpow, hcexp_pow, Complex.ofReal_one, one_mul]
    ring
  rw [hint_eq, hGamma, Real.one_rpow, Complex.ofReal_one, mul_one]
  have hxpow : (x : ℂ)⁻¹ * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ) =
      ((x ^ (-(α * (n : ℝ) + 1)) : ℝ) : ℂ) := by
    have heq : x⁻¹ * x ^ (-(α * (n : ℝ))) = x ^ (-(α * (n : ℝ) + 1)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
    rw [← heq]; push_cast; rfl
  have hang :
      Complex.exp ((δ : ℂ) * Complex.I) *
        Complex.exp ((((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((α * (n : ℝ) + 1) * (δ - Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((Real.pi / 2 * α * (n : ℝ) * (1 + θ) + Real.pi / 2 : ℝ) : ℂ)) *
        Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hprod :
      (x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
        ((-1 : ℂ) ^ n / (n.factorial : ℂ) * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp ((((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) : ℂ) * Complex.I) *
          ((Real.Gamma (α * (n : ℝ) + 1) : ℂ) *
            Complex.exp (-(((α * (n : ℝ) + 1) * (δ - Real.pi / 2) : ℝ) : ℂ) * Complex.I))) =
      ((((-1 : ℝ) ^ n / (n.factorial : ℝ) * Real.Gamma (α * (n : ℝ) + 1) *
          x ^ (-(α * (n : ℝ) + 1)) : ℝ) : ℂ)) *
        Complex.exp ((((Real.pi / 2 * α * (n : ℝ) * (1 + θ) + Real.pi / 2 : ℝ) : ℂ)) *
          Complex.I) := by
    calc (x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
          ((-1 : ℂ) ^ n / (n.factorial : ℂ) * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp ((((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) : ℂ) * Complex.I) *
            ((Real.Gamma (α * (n : ℝ) + 1) : ℂ) *
              Complex.exp (-(((α * (n : ℝ) + 1) * (δ - Real.pi / 2) : ℝ) : ℂ) * Complex.I)))
        = (((-1 : ℂ) ^ n / (n.factorial : ℂ) * (Real.Gamma (α * (n : ℝ) + 1) : ℂ)) *
            ((x : ℂ)⁻¹ * ((x ^ (-(α * (n : ℝ))) : ℝ) : ℂ))) *
          (Complex.exp ((δ : ℂ) * Complex.I) *
            Complex.exp ((((n : ℝ) * (α * (δ + Real.pi / 2 * θ)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((α * (n : ℝ) + 1) * (δ - Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
            ring
      _ = ((((-1 : ℝ) ^ n / (n.factorial : ℝ) * Real.Gamma (α * (n : ℝ) + 1) *
            x ^ (-(α * (n : ℝ) + 1)) : ℝ) : ℂ)) *
          Complex.exp ((((Real.pi / 2 * α * (n : ℝ) * (1 + θ) + Real.pi / 2 : ℝ) : ℂ)) *
            Complex.I) := by
          rw [hxpow, hang]; push_cast; ring
  rw [hprod, ofReal_mul_cexp_re, Real.cos_add_pi_div_two, pow_succ (-1 : ℝ) n]
  ring

/-- Integral representation of the `N`-th remainder of `stableFormCPDF α θ 1 x` (`x > 0`)
along any valid tilt angle `δ ∈ (0, π / 2]` satisfying `α (δ + π |θ| / 2) < π / 2`. -/
private lemma stableFormCPDF_sub_seriesSum_eq_ray {α θ x δ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2)
    (hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2) (N : ℕ) :
    stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N =
      Real.pi⁻¹ * ((x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
        ∫ τ in Ioi (0 : ℝ),
          Complex.exp (-((τ : ℂ) * Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))) *
            (Complex.exp (-((((τ / x) ^ α : ℝ) : ℂ) *
              Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) -
             ∑ n ∈ Finset.range N, (-((((τ / x) ^ α : ℝ) : ℂ) *
              Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))) ^ n /
                (n.factorial : ℂ))).re := by
  let zlin : ℂ := Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  let w : ℝ → ℂ := fun τ ↦ -((((τ / x) ^ α : ℝ) : ℂ) *
    Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))
  have hcos_lin : 0 < Real.cos (δ - Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hint_full : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-((τ : ℂ) * zlin)) * Complex.exp (w τ)) (Ioi 0) := by
    refine (integrableOn_exp_neg_cos_mul_rpow_mul hcos_lin (by norm_num : (-1 : ℝ) < 0)).mono'
      ?_ (ae_restrict_mem measurableSet_Ioi |>.mono fun τ (hτ : 0 < τ) ↦ ?_)
    · exact ((by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (-((τ : ℂ) * zlin))).continuousOn.mul
        (Complex.continuous_exp.continuousOn.comp (continuousOn_tilted_w hx)
          (mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi
    · rw [norm_mul, norm_cexp_tilted_lin, Real.rpow_zero, one_mul, Complex.norm_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (tilted_w_re_nonpos hα.1 hx hδ0 hδ1 hδ2 hτ.le))
  have hint_term : ∀ n : ℕ, IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-((τ : ℂ) * zlin)) * ((w τ) ^ n / (n.factorial : ℂ))) (Ioi 0) := by
    intro n
    refine ((integrableOn_exp_neg_cos_mul_rpow_mul hcos_lin
        (by linarith [mul_nonneg hα.1.le (Nat.cast_nonneg n)] : (-1 : ℝ) < α * (n : ℝ))).const_mul
        (x ^ (-(α * (n : ℝ))) / (n.factorial : ℝ))).mono' ?_
      (ae_restrict_mem measurableSet_Ioi |>.mono fun τ (hτ : 0 < τ) ↦ ?_)
    · exact ((by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (-((τ : ℂ) * zlin))).continuousOn.mul
        (((continuousOn_tilted_w hx).pow n).div_const _)).aestronglyMeasurable measurableSet_Ioi
    · rw [norm_mul, norm_cexp_tilted_lin, norm_div, norm_pow, Complex.norm_natCast]
      have hwn : ‖w τ‖ = (τ / x) ^ α := by
        dsimp [w]
        rw [norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hτ.le hx.le) α),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpow : ((τ / x) ^ α) ^ n = x ^ (-(α * (n : ℝ))) * τ ^ (α * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((τ / x) ^ α) n, ← Real.rpow_mul (div_nonneg hτ.le hx.le),
          Real.div_rpow hτ.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm]
      rw [hwn, hpow]; ring_nf; rfl
  have hint_sum : IntegrableOn (fun τ : ℝ ↦
      Complex.exp (-((τ : ℂ) * zlin)) *
        ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)) (Ioi 0) := by
    have heq : (fun τ : ℝ ↦ Complex.exp (-((τ : ℂ) * zlin)) *
          ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)) =
        fun τ : ℝ ↦ ∑ n ∈ Finset.range N,
          Complex.exp (-((τ : ℂ) * zlin)) * ((w τ) ^ n / (n.factorial : ℂ)) := by
      funext τ; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun n _ ↦ hint_term n
  have hpdf_eq : stableFormCPDF α θ 1 x =
      Real.pi⁻¹ * ((x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
        ∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Complex.exp (w τ)).re := by
    rw [stableFormCPDF_eq_halfLine_re_integral_neg_theta hα hθ one_pos hreg x,
      ray_cauchy_rotation hα.1 hx hδ0 hδ1 hδ2]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' (fun r : ℝ ↦ rayPDFKernel α θ x δ r)
      (0 : ℝ) (inv_pos.mpr hx)
    rw [mul_zero] at hcomp
    have hker :
        (∫ τ in Ioi (0 : ℝ), rayPDFKernel α θ x δ (x⁻¹ * τ)) =
          Complex.exp ((δ : ℂ) * Complex.I) *
            ∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Complex.exp (w τ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      rw [rayPDFKernel, sub_eq_add_neg, Complex.exp_add]
      have hce : Complex.I * ((x⁻¹ * τ : ℝ) : ℂ) * (x : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) =
          -((τ : ℂ) * zlin) := by
        have hmul_c : Complex.I * ((x⁻¹ * τ : ℝ) : ℂ) * (x : ℂ) = Complex.I * (τ : ℂ) := by
          push_cast; field_simp [hx.ne']
        rw [hmul_c]
        exact tilted_linear_phase_eq δ τ
      have hw_eq : -((((x⁻¹ * τ) ^ α : ℝ) : ℂ) *
          Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I)) = w τ := by
        dsimp [w]; rw [inv_mul_eq_div]
      rw [hce, hw_eq]
    rw [← hcomp, hker, Complex.real_smul, show ((x⁻¹ : ℝ) : ℂ) = (x : ℂ)⁻¹ by push_cast; rfl]
    congr 2
    ring
  have hsum_eq : stableFormCPDFSeriesSum x α θ N =
      Real.pi⁻¹ * ((x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
        ∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) *
          ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)).re := by
    have hsplit : (fun τ : ℝ ↦ Complex.exp (-((τ : ℂ) * zlin)) *
          ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)) =
        fun τ : ℝ ↦ ∑ n ∈ Finset.range N,
          Complex.exp (-((τ : ℂ) * zlin)) * ((w τ) ^ n / (n.factorial : ℂ)) := by
      funext τ; rw [Finset.mul_sum]
    rw [hsplit, integral_finsetSum _ fun n _ ↦ hint_term n,
      Finset.mul_sum, Complex.re_sum, Finset.mul_sum, stableFormCPDFSeriesSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (rotated_series_term_eq hα.1 hx hδ0 hδ1 n).symm
  rw [hpdf_eq, hsum_eq, ← mul_sub, ← Complex.sub_re, ← mul_sub,
    ← MeasureTheory.integral_sub hint_full hint_sum]
  congr 3
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  dsimp only [zlin, w]; ring

/-- Universal tilted-ray remainder bound for the Form ``C'' PDF (`x > 0`): for any valid tilt angle
`δ ∈ (0, π / 2]` satisfying `α (δ + π |θ| / 2) < π / 2`, the `N`-th remainder is bounded by
`cos(δ - π / 2) ^ (-(α * N + 1)) * Γ(α * N + 1) / (π * N!) * x ^ (-(α * N + 1))`. -/
theorem abs_stableFormCPDF_sub_seriesSum_le_ray {α θ x δ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi / 2)
    (hδ2 : α * (δ + Real.pi / 2 * |θ|) < Real.pi / 2) (N : ℕ) :
    |stableFormCPDF α θ 1 x - stableFormCPDFSeriesSum x α θ N| ≤
      Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ) + 1) /
        (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ) + 1)) := by
  let zlin : ℂ := Complex.exp (((δ - Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  let w : ℝ → ℂ := fun τ ↦ -((((τ / x) ^ α : ℝ) : ℂ) *
    Complex.exp (((α * (δ + Real.pi / 2 * θ) : ℝ) : ℂ) * Complex.I))
  let Rexp : ℝ → ℂ := fun τ ↦
    Complex.exp (w τ) - ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)
  have hcos_lin : 0 < Real.cos (δ - Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hbound_pt : ∀ τ ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ ≤
        (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
          (τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) := by
    intro τ (hτ : 0 < τ)
    rw [norm_mul, norm_cexp_tilted_lin]
    have hrem := norm_exp_sub_sum_le_of_re_nonpos
      (tilted_w_re_nonpos hα.1 hx hδ0 hδ1 hδ2 hτ.le) N
    have hwn : ‖w τ‖ = (τ / x) ^ α := by
      dsimp [w]
      rw [norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hτ.le hx.le) α),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpow : ((τ / x) ^ α) ^ N = x ^ (-(α * (N : ℝ))) * τ ^ (α * (N : ℝ)) := by
      rw [← Real.rpow_natCast ((τ / x) ^ α) N, ← Real.rpow_mul (div_nonneg hτ.le hx.le),
        Real.div_rpow hτ.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm]
    change Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)) *
        ‖Complex.exp (w τ) - ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)‖ ≤ _
    rw [hwn, hpow] at hrem
    calc Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)) *
          ‖Complex.exp (w τ) - ∑ n ∈ Finset.range N, (w τ) ^ n / (n.factorial : ℂ)‖
        ≤ Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)) *
            ((x ^ (-(α * (N : ℝ))) * τ ^ (α * (N : ℝ))) / (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hrem (Real.exp_pos _).le
      _ = (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
            (τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) := by ring
  have hint_rhs : IntegrableOn (fun τ : ℝ ↦
      (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
        (τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)))) (Ioi 0) :=
    (integrableOn_exp_neg_cos_mul_rpow_mul hcos_lin
      (by linarith [mul_nonneg hα.1.le (Nat.cast_nonneg N)] : (-1 : ℝ) < α * (N : ℝ))).const_mul _
  have hval_rhs :
      (∫ τ in Ioi (0 : ℝ), τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) =
        Real.Gamma (α * (N : ℝ) + 1) *
          Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1)) := by
    have hγ : 0 < α * (N : ℝ) + 1 := by linarith [mul_nonneg hα.1.le (Nat.cast_nonneg N)]
    have hgamma := integral_rpow_sub_one_mul_exp_neg_mul_cexp_I hγ hcos_lin
      (by simpa [abs_zero] using div_pos Real.pi_pos zero_lt_two : |(0 : ℝ)| < Real.pi / 2)
    have hre := congrArg Complex.re hgamma
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul] at hre
    rw [show -(((α * (N : ℝ) + 1) * 0 : ℝ) : ℂ) * Complex.I = 0 by simp, Complex.exp_zero,
      mul_one, Complex.ofReal_re] at hre
    have hc_eq : (∫ t in Ioi (0 : ℝ), ((t ^ (α * (N : ℝ) + 1 - 1) : ℝ) : ℂ) *
        Complex.exp (-((Real.cos (δ - Real.pi / 2) * t : ℝ) : ℂ))) =
        (((∫ τ in Ioi (0 : ℝ),
          τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show α * (N : ℝ) + 1 - 1 = α * (N : ℝ) by ring]
      push_cast; rfl
    have hre' : (∫ t in Ioi (0 : ℝ), ((t ^ (α * (N : ℝ) + 1 - 1) : ℝ) : ℂ) *
        Complex.exp (-((Real.cos (δ - Real.pi / 2) * t : ℝ) : ℂ))).re =
        ∫ τ in Ioi (0 : ℝ),
          τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ)) := by
      rw [hc_eq, Complex.ofReal_re]
    exact hre'.symm.trans hre
  rw [stableFormCPDF_sub_seriesSum_eq_ray hα hθ hreg hx hδ0 hδ1 hδ2 N]
  have hnorm_fac : ‖(x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I)‖ = x⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_norm_le :
      ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ ≤
        (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
          (Real.Gamma (α * (N : ℝ) + 1) *
            Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1))) := by
    have hnorm_int :
        ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ ≤
          ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hae_R : AEStronglyMeasurable
        (fun τ : ℝ ↦ Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ) (volume.restrict (Ioi 0)) := by
      have hcont : ContinuousOn
          (fun τ : ℝ ↦ Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ) (Ioi 0) :=
        (by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (-((τ : ℂ) * zlin))).continuousOn.mul
          ((Complex.continuous_exp.continuousOn.comp (continuousOn_tilted_w hx)
            (mapsTo_univ _ _)).sub (continuousOn_finsetSum _ fun n _ ↦
              ((continuousOn_tilted_w hx).pow n).div_const _))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hle_int :
        ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ ≤
          ∫ τ in Ioi (0 : ℝ),
            (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
              (τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) := by
      have hmono_fn : ∀ᵐ τ : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
          ‖Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖ ≤
            (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ)) *
              (τ ^ (α * (N : ℝ)) * Real.exp (-(Real.cos (δ - Real.pi / 2) * τ))) :=
        ae_restrict_mem measurableSet_Ioi |>.mono fun τ hτ ↦ hbound_pt τ hτ
      have hint_lhs : IntegrableOn (fun τ : ℝ ↦ ‖Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖)
          (Ioi 0) :=
        (hint_rhs.mono' hae_R (hmono_fn.mono fun τ hτ ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hτ)).norm
      exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hbound_pt
    rw [MeasureTheory.integral_const_mul, hval_rhs] at hle_int
    exact hnorm_int.trans hle_int
  have hpi_nn : 0 ≤ Real.pi⁻¹ := (inv_pos.mpr Real.pi_pos).le
  have h1 :
      |Real.pi⁻¹ * ((x : ℂ)⁻¹ * Complex.exp ((δ : ℂ) * Complex.I) *
          ∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ).re| ≤
        Real.pi⁻¹ * (x⁻¹ * ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-((τ : ℂ) * zlin)) * Rexp τ‖) := by
    rw [abs_mul, abs_of_nonneg hpi_nn]
    refine mul_le_mul_of_nonneg_left ?_ hpi_nn
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hnorm_fac]
  refine h1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_norm_le (inv_pos.mpr hx).le) hpi_nn).trans_eq ?_)
  have hxpow : x⁻¹ * x ^ (-(α * (N : ℝ))) = x ^ (-(α * (N : ℝ) + 1)) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  calc Real.pi⁻¹ * (x⁻¹ * (x ^ (-(α * (N : ℝ))) / (N.factorial : ℝ) *
        (Real.Gamma (α * (N : ℝ) + 1) * Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1)))))
      = Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ) + 1) /
          (Real.pi * (N.factorial : ℝ)) * (x⁻¹ * x ^ (-(α * (N : ℝ)))) := by
          rw [div_eq_mul_inv (x ^ (-(α * (N : ℝ))))]
          field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]
    _ = Real.cos (δ - Real.pi / 2) ^ (-(α * (N : ℝ) + 1)) * Real.Gamma (α * (N : ℝ) + 1) /
          (Real.pi * (N.factorial : ℝ)) * x ^ (-(α * (N : ℝ) + 1)) := by rw [hxpow]

end Papers.arxiv_2303_12488
