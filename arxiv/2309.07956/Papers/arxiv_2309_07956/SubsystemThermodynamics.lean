module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_07956.ProductStatesAndBell
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subsystem Thermodynamic Limits and Logarithmic-Derivative Identities

This module formalizes the thermodynamic limit analysis in the second part of Appendix D
(`\label{app:bell_therm_purity}`, line 616 & Eqs. (40)–(44)) of *Classifying fermionic states via
many-body correlation measures* (`arXiv:2309.07956v1`):
- The Stirling local Gaussian asymptotic (`stirling_binomial_gaussian_tendsto_one`) for each
  binomial factor $(1 + p_i \beta^2)^{l/d}$ (Eqs. (41)–(42)).
- Binary Gaussian convolution (`gaussianKernel_conv`, `gaussianWeight_conv`) and its inductive
  $r$-factor fold (`multiConv_gaussianKernel`, `multiConv_gaussianWeight`,
  `multiConv_binomialFactorWeight`) yielding summed rates, summed means, and summed inverse
  curvatures (Eq. (43)).
- Complex-root logarithmic-derivative identities with corrected lower summation index $k = 0$
  (`subsystemLogDeriv_pow_rate`, `subsystemLogDeriv_mean`, `subsystemLogDeriv_invCurv`),
  positive and nonzero real-root specializations (`subsystemLogDeriv_exp_rate`,
  `subsystemLogDeriv_mean_real`, `subsystemLogDeriv_invCurv_real`), direct instantiation on
  `bellLikeState` via the complex roots `bellFactorRoots`
  (`subsystemLogDeriv_pow_rate_bellLikeState`, `subsystemLogDeriv_mean_bellLikeState`,
  `subsystemLogDeriv_invCurv_bellLikeState`), and explicit counterexamples to the printed
  $k = 1$ lower index (`subsystemLogDerivPrinted_ne_factor`,
  `subsystemLogDerivPrinted_ne_bellLikeState`).

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators Topology

/-! ### 1. Stirling local Gaussian limit and Gaussian convolution (Eqs. (41)–(43)) -/

section StirlingAndGaussian

/-- Gaussian prefactor $a_i = \frac{1 + p}{\sqrt{2 \pi l}} \sqrt{\frac{d}{p}}$ (Eq. (42)). -/
noncomputable def binomialFactorAmp (d p l : ℝ) : ℝ :=
  (1 + p) / Real.sqrt (2 * Real.pi * l) * Real.sqrt (d / p)

theorem binomialFactorAmp_def (d p l : ℝ) :
    binomialFactorAmp d p l =
      (1 + p) / Real.sqrt (2 * Real.pi * l) * Real.sqrt (d / p) := by rfl

/-- Exponential growth rate $b_i = \frac{\log(1 + p)}{d}$ (Eq. (42)). -/
noncomputable def binomialFactorRate (d p : ℝ) : ℝ := Real.log (1 + p) / d

theorem binomialFactorRate_def (d p : ℝ) :
    binomialFactorRate d p = Real.log (1 + p) / d := by rfl

/-- Gaussian curvature $c_i = \frac{d (1 + p)^2}{2 p}$ (Eq. (42)). -/
noncomputable def binomialFactorCurv (d p : ℝ) : ℝ := d * (1 + p) ^ 2 / (2 * p)

theorem binomialFactorCurv_def (d p : ℝ) :
    binomialFactorCurv d p = d * (1 + p) ^ 2 / (2 * p) := by rfl

/-- Gaussian mean $\varkappa_i = \frac{p}{d (1 + p)}$ (Eq. (42)). -/
noncomputable def binomialFactorMean (d p : ℝ) : ℝ := p / (d * (1 + p))

theorem binomialFactorMean_def (d p : ℝ) :
    binomialFactorMean d p = p / (d * (1 + p)) := by rfl

private lemma abs_log_one_add_sub_quadratic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (by rw [abs_neg]; linarith : |-u| < 1) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.cast_zero,
    Nat.cast_one, div_one, sub_neg_eq_add, abs_neg] at h
  rw [show -u + (-u) ^ 2 / (1 + 1) + Real.log (1 + u) =
    Real.log (1 + u) - (u - u ^ 2 / 2) by ring, show (2 : ℕ) + 1 = 3 by rfl] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - |u|)]
  have : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
  nlinarith

private lemma stirling_factorial_eq {j : ℕ} (hj : 0 < j) :
    (j.factorial : ℝ) =
      Stirling.stirlingSeq j * Real.sqrt (2 * (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hpos_st : 0 < Stirling.stirlingSeq j := by
    cases j with | zero => omega | succ j' => exact Stirling.stirlingSeq'_pos j'
  have hpos_rhs : 0 < Stirling.stirlingSeq j * Real.sqrt (2 * (j : ℝ)) *
      ((j : ℝ) / Real.exp 1) ^ j :=
    mul_pos (mul_pos hpos_st (Real.sqrt_pos.mpr (by positivity)))
      (pow_pos (div_pos hjR (Real.exp_pos 1)) j)
  apply Real.log_injOn_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) hpos_rhs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hpos_st.ne' (by positivity),
    Real.log_sqrt (by positivity), Real.log_pow, Stirling.log_stirlingSeq_formula j]; ring

private lemma stirling_log_err_bound {m k : ℕ} {q r Δ : ℝ} (hkm : k ≤ m) (hm : 0 < m)
    (hq : 0 < q) (hr : 0 < r) (hqr : q + r = 1) (hΔ : Δ = (k : ℝ) - (m : ℝ) * q)
    (hu : |Δ / ((m : ℝ) * q)| ≤ 1 / 2) (hv : |(-Δ) / ((m : ℝ) * r)| ≤ 1 / 2) :
    |(k : ℝ) * Real.log (1 + Δ / ((m : ℝ) * q)) +
      ((m - k : ℕ) : ℝ) * Real.log (1 + (-Δ) / ((m : ℝ) * r)) -
      Δ ^ 2 / (2 * (m : ℝ) * q * r)| ≤
      (4 * (1 / q ^ 2 + 1 / r ^ 2)) * (|Δ| ^ 3 / (m : ℝ) ^ 2) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set u := Δ / ((m : ℝ) * q); set v := (-Δ) / ((m : ℝ) * r)
  have hterm : ∀ {a x : ℝ}, 0 < a → |x| ≤ 1 / 2 →
      |a * (1 + x) * (Real.log (1 + x) - (x - x ^ 2 / 2))| ≤ 3 * (a * |x| ^ 3) := by
    intro a x ha hx
    have h1x : |1 + x| ≤ 3 / 2 := by have := abs_le.mp hx; rw [abs_le]; constructor <;> linarith
    have hbx := abs_log_one_add_sub_quadratic_le hx
    rw [abs_mul, abs_mul, abs_of_pos ha]
    calc a * |1 + x| * |Real.log (1 + x) - (x - x ^ 2 / 2)|
        ≤ a * (3 / 2) * (2 * |x| ^ 3) := by gcongr
      _ = 3 * (a * |x| ^ 3) := by ring
  have hkeq : (k : ℝ) = (m : ℝ) * q * (1 + u) := by simp only [u, hΔ]; field_simp; ring
  have hmkeq : ((m - k : ℕ) : ℝ) = (m : ℝ) * r * (1 + v) := by
    rw [Nat.cast_sub hkm]; simp only [v, hΔ]
    have : (m : ℝ) * q + (m : ℝ) * r = (m : ℝ) := by rw [← mul_add, hqr, mul_one]
    field_simp; linarith
  have hquad : (m : ℝ) * q * (1 + u) * (u - u ^ 2 / 2) +
      (m : ℝ) * r * (1 + v) * (v - v ^ 2 / 2) +
      ((m : ℝ) * q * u ^ 3 / 2 + (m : ℝ) * r * v ^ 3 / 2) =
      Δ ^ 2 / (2 * (m : ℝ) * q * r) := by
    simp only [u, v]
    have : Δ ^ 2 * (q + r) = Δ ^ 2 := by rw [hqr, mul_one]
    field_simp; linear_combination (m : ℝ) * q * r * this
  rw [show (k : ℝ) * Real.log (1 + u) + ((m - k : ℕ) : ℝ) * Real.log (1 + v) -
      Δ ^ 2 / (2 * (m : ℝ) * q * r) =
      (m : ℝ) * q * (1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)) +
      (m : ℝ) * r * (1 + v) * (Real.log (1 + v) - (v - v ^ 2 / 2)) -
      ((m : ℝ) * q * u ^ 3 / 2 + (m : ℝ) * r * v ^ 3 / 2) by rw [hkeq, hmkeq]; linarith]
  have habsu : (m : ℝ) * q * |u| ^ 3 = (1 / q ^ 2) * (|Δ| ^ 3 / (m : ℝ) ^ 2) := by
    simp only [u, abs_div, abs_mul, abs_of_pos hmR, abs_of_pos hq]; field_simp
  have habsv : (m : ℝ) * r * |v| ^ 3 = (1 / r ^ 2) * (|Δ| ^ 3 / (m : ℝ) ^ 2) := by
    simp only [v, abs_div, abs_neg, abs_mul, abs_of_pos hmR, abs_of_pos hr]; field_simp
  have htri1 := hterm (mul_pos hmR hq) hu; have htri2 := hterm (mul_pos hmR hr) hv
  have htri3 : |(m : ℝ) * q * u ^ 3 / 2 + (m : ℝ) * r * v ^ 3 / 2| ≤
      (m : ℝ) * q * |u| ^ 3 / 2 + (m : ℝ) * r * |v| ^ 3 / 2 :=
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_div, abs_mul, abs_mul, abs_of_pos hmR, abs_of_pos hq, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)])
      (by rw [abs_div, abs_mul, abs_mul, abs_of_pos hmR, abs_of_pos hr, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
  have hsub := abs_sub
    ((m : ℝ) * q * (1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)) +
      (m : ℝ) * r * (1 + v) * (Real.log (1 + v) - (v - v ^ 2 / 2)))
    ((m : ℝ) * q * u ^ 3 / 2 + (m : ℝ) * r * v ^ 3 / 2)
  have hadd := abs_add_le
    ((m : ℝ) * q * (1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2)))
    ((m : ℝ) * r * (1 + v) * (Real.log (1 + v) - (v - v ^ 2 / 2)))
  have hnn : 0 ≤ (m : ℝ) * q * |u| ^ 3 + (m : ℝ) * r * |v| ^ 3 := by positivity
  calc _ ≤ 4 * ((m : ℝ) * q * |u| ^ 3 + (m : ℝ) * r * |v| ^ 3) := by linarith
    _ = (4 * (1 / q ^ 2 + 1 / r ^ 2)) * (|Δ| ^ 3 / (m : ℝ) ^ 2) := by rw [habsu, habsv]; ring

private lemma stirling_binomial_pointwise {d m k : ℕ} {p : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hm : 0 < m) (hk : 0 < k) (hmk : 0 < m - k) :
    let q := p / (1 + p); let r := 1 / (1 + p); let Δ := (k : ℝ) - (m : ℝ) * q
    (Stirling.stirlingSeq m / (Stirling.stirlingSeq k * Stirling.stirlingSeq (m - k)) *
        Real.sqrt Real.pi) *
      (Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) * Real.sqrt ((m : ℝ) * q * r)) *
      Real.exp (-((k : ℝ) * Real.log (1 + Δ / ((m : ℝ) * q)) +
        ((m - k : ℕ) : ℝ) * Real.log (1 + (-Δ) / ((m : ℝ) * r)) -
        Δ ^ 2 / (2 * (m : ℝ) * q * r))) =
    (m.choose k : ℝ) * p ^ k /
      (binomialFactorAmp d p ((m * d : ℕ) : ℝ) *
        Real.exp (((m * d : ℕ) : ℝ) * binomialFactorRate d p -
          ((m * d : ℕ) : ℝ) * binomialFactorCurv d p *
            ((k : ℝ) / ((m * d : ℕ) : ℝ) - binomialFactorMean d p) ^ 2)) := by
  dsimp only
  set q : ℝ := p / (1 + p); set r : ℝ := 1 / (1 + p); set Δ : ℝ := (k : ℝ) - (m : ℝ) * q
  have h1p : 0 < 1 + p := by linarith
  have hq : 0 < q := div_pos hp h1p; have hr : 0 < r := div_pos one_pos h1p
  have hqr : q + r = 1 := by simp only [q, r]; field_simp; ring
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmkR : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk
  have hkm : k ≤ m := by omega
  have hchoose : (m.choose k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hkm)
    push_cast at h; field_simp; linarith
  have hamp : binomialFactorAmp d p ((m * d : ℕ) : ℝ) =
      1 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((m : ℝ) * q * r)) := by
    rw [binomialFactorAmp_def, Nat.cast_mul, mul_assoc (m : ℝ) q r,
      show q * r = p / (1 + p) ^ 2 by simp only [q, r]; field_simp,
      Real.sqrt_div hdR.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul hmR.le, Real.sqrt_mul hmR.le, Real.sqrt_div hp.le, Real.sqrt_sq h1p.le]
    field_simp
  have hexp_g : ((m * d : ℕ) : ℝ) * binomialFactorRate d p -
        ((m * d : ℕ) : ℝ) * binomialFactorCurv d p *
          ((k : ℝ) / ((m * d : ℕ) : ℝ) - binomialFactorMean d p) ^ 2 =
      (m : ℝ) * Real.log (1 + p) - Δ ^ 2 / (2 * (m : ℝ) * q * r) := by
    simp only [Nat.cast_mul, binomialFactorRate_def, binomialFactorCurv_def,
      binomialFactorMean_def, Δ, q, r]; field_simp
  have hpow_fac : ((m : ℝ) / Real.exp 1) ^ m /
      (((k : ℝ) / Real.exp 1) ^ k * (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k)) * p ^ k =
      Real.exp ((m : ℝ) * Real.log (1 + p) - ((k : ℝ) * Real.log (1 + Δ / ((m : ℝ) * q)) +
        ((m - k : ℕ) : ℝ) * Real.log (1 + (-Δ) / ((m : ℝ) * r)))) := by
    have h1u : 1 + Δ / ((m : ℝ) * q) = (k : ℝ) / ((m : ℝ) * q) := by
      simp only [Δ]; field_simp; ring
    have h1v : 1 + (-Δ) / ((m : ℝ) * r) = ((m - k : ℕ) : ℝ) / ((m : ℝ) * r) := by
      rw [Nat.cast_sub hkm]; simp only [Δ]
      have : (m : ℝ) * q + (m : ℝ) * r = (m : ℝ) := by rw [← mul_add, hqr, mul_one]
      field_simp; linarith
    have hpos_l : 0 < ((m : ℝ) / Real.exp 1) ^ m /
        (((k : ℝ) / Real.exp 1) ^ k * (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k)) * p ^ k :=
      mul_pos (div_pos (pow_pos (div_pos hmR (Real.exp_pos 1)) m)
        (mul_pos (pow_pos (div_pos hkR (Real.exp_pos 1)) k)
          (pow_pos (div_pos hmkR (Real.exp_pos 1)) (m - k)))) (pow_pos hp k)
    apply Real.log_injOn_pos hpos_l (Real.exp_pos _)
    rw [Real.log_exp, h1u, h1v,
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_div hmR.ne' (Real.exp_pos 1).ne',
      Real.log_div hkR.ne' (Real.exp_pos 1).ne', Real.log_div hmkR.ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.log_div hkR.ne' (mul_pos hmR hq).ne',
      Real.log_div hmkR.ne' (mul_pos hmR hr).ne', Real.log_mul hmR.ne' hq.ne',
      Real.log_mul hmR.ne' hr.ne', Real.log_div hp.ne' h1p.ne', Real.log_div one_ne_zero h1p.ne',
      Real.log_one]
    have hsum : (k : ℝ) + ((m - k : ℕ) : ℝ) = (m : ℝ) := by rw [Nat.cast_sub hkm]; ring
    linear_combination (-(Real.log (m : ℝ)) + 1 + Real.log (1 + p)) * hsum
  have hsqrt2 : Real.sqrt (2 * (m : ℝ)) /
      (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((m - k : ℕ) : ℝ))) =
      Real.sqrt ((m : ℝ) / ((k : ℝ) * ((m - k : ℕ) : ℝ))) / Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hmR.le, Real.sqrt_mul hkR.le]
    field_simp
  rw [hchoose, stirling_factorial_eq hm, stirling_factorial_eq hk, stirling_factorial_eq hmk,
    hamp, hexp_g, show
      Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m /
        (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
          (Stirling.stirlingSeq (m - k) * Real.sqrt (2 * ((m - k : ℕ) : ℝ)) *
            (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k))) * p ^ k =
      (Stirling.stirlingSeq m / (Stirling.stirlingSeq k * Stirling.stirlingSeq (m - k))) *
        (Real.sqrt (2 * (m : ℝ)) /
          (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((m - k : ℕ) : ℝ)))) *
        (((m : ℝ) / Real.exp 1) ^ m /
          (((k : ℝ) / Real.exp 1) ^ k * (((m - k : ℕ) : ℝ) / Real.exp 1) ^ (m - k)) * p ^ k)
      by ring,
    hsqrt2, hpow_fac, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← show
      Real.exp ((m : ℝ) * Real.log (1 + p) - ((k : ℝ) * Real.log (1 + Δ / ((m : ℝ) * q)) +
        ((m - k : ℕ) : ℝ) * Real.log (1 + (-Δ) / ((m : ℝ) * r)))) /
      Real.exp ((m : ℝ) * Real.log (1 + p) - Δ ^ 2 / (2 * (m : ℝ) * q * r)) =
      Real.exp (-((k : ℝ) * Real.log (1 + Δ / ((m : ℝ) * q)) +
        ((m - k : ℕ) : ℝ) * Real.log (1 + (-Δ) / ((m : ℝ) * r)) -
        Δ ^ 2 / (2 * (m : ℝ) * q * r))) from by rw [← Real.exp_sub]; congr 1; ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) * q * r)).ne', (Real.exp_pos _).ne']

/-- Exact local Stirling–de Moivre–Laplace asymptotic for the coefficient $\binom{m}{k} p^k$ of
$(1 + p \beta^2)^m$ with $m = l / d$ (Eqs. (41)–(42)): along any sequence $m_n \to \infty$ and
$k_n$ with $(k_n - l_n \varkappa) / \sqrt{l_n} \to z$, the ratio to the Gaussian approximation
$a(l_n) \exp(l_n b - l_n c (k_n / l_n - \varkappa)^2)$ tends to $1$. -/
theorem stirling_binomial_gaussian_tendsto_one {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    {m k : ℕ → ℕ} {z : ℝ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hkz : Filter.Tendsto
      (fun n ↦ ((k n : ℝ) - ((m n * d : ℕ) : ℝ) * binomialFactorMean d p) /
        Real.sqrt ((m n * d : ℕ) : ℝ))
      Filter.atTop (𝓝 z)) :
    Filter.Tendsto
      (fun n ↦
        ((m n).choose (k n) : ℝ) * p ^ (k n) /
          (binomialFactorAmp d p ((m n * d : ℕ) : ℝ) *
            Real.exp (((m n * d : ℕ) : ℝ) * binomialFactorRate d p -
              ((m n * d : ℕ) : ℝ) * binomialFactorCurv d p *
                ((k n : ℝ) / ((m n * d : ℕ) : ℝ) - binomialFactorMean d p) ^ 2)))
      Filter.atTop (𝓝 1) := by
  set q : ℝ := p / (1 + p); set r : ℝ := 1 / (1 + p)
  have h1p : 0 < 1 + p := by linarith
  have hq : 0 < q := div_pos hp h1p; have hr : 0 < r := div_pos one_pos h1p
  have hqr : q + r = 1 := by simp only [q, r]; field_simp; ring
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set Δ : ℕ → ℝ := fun n ↦ (k n : ℝ) - (m n : ℝ) * q
  have hm_real : Filter.Tendsto (fun n ↦ (m n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsqrt_m : Filter.Tendsto (fun n ↦ Real.sqrt (m n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hm_real
  have hΔ_div : Filter.Tendsto (fun n ↦ Δ n / Real.sqrt (m n : ℝ)) Filter.atTop
      (𝓝 (z * Real.sqrt d)) := by
    refine (hkz.mul_const (Real.sqrt d)).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
      show ((m n * d : ℕ) : ℝ) * binomialFactorMean d p = (m n : ℝ) * q by
        simp only [Nat.cast_mul, binomialFactorMean_def, q]; field_simp]
    simp only [Δ]; field_simp [(Real.sqrt_pos.mpr hdR).ne']
  have hΔ_div_m : Filter.Tendsto (fun n ↦ Δ n / (m n : ℝ)) Filter.atTop (𝓝 0) := by
    have hprod := hΔ_div.mul (tendsto_inv_atTop_zero.comp hsqrt_m); rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), ← div_eq_mul_inv]
  have hu_tendsto : Filter.Tendsto (fun n ↦ Δ n / ((m n : ℝ) * q)) Filter.atTop (𝓝 0) := by
    simpa [div_div] using hΔ_div_m.div_const q
  have hv_tendsto : Filter.Tendsto (fun n ↦ -Δ n / ((m n : ℝ) * r)) Filter.atTop (𝓝 0) := by
    simpa [neg_div, div_div] using hΔ_div_m.neg.div_const r
  have hΔ_cube : Filter.Tendsto (fun n ↦ |Δ n| ^ 3 / (m n : ℝ) ^ 2) Filter.atTop (𝓝 0) := by
    have h1 := ((hΔ_div.abs).pow 3).mul (tendsto_inv_atTop_zero.comp hsqrt_m); rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hmn : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hmn), div_pow, div_eq_mul_inv, mul_assoc,
      ← mul_inv, show Real.sqrt (m n : ℝ) ^ 3 * Real.sqrt (m n : ℝ) = (m n : ℝ) ^ 2 by
        calc _ = (Real.sqrt (m n : ℝ) ^ 2) ^ 2 := by ring
          _ = (m n : ℝ) ^ 2 := by rw [Real.sq_sqrt hmn.le], ← div_eq_mul_inv]
  have hk_ratio : Filter.Tendsto (fun n ↦ (k n : ℝ) / ((m n : ℝ) * q)) Filter.atTop (𝓝 1) := by
    have h := hu_tendsto.const_add 1; rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    simp only [Δ]; field_simp [(Nat.cast_pos.mpr hn).ne', hq.ne']; ring
  have hmk_ratio : Filter.Tendsto
      (fun n ↦ ((m n : ℝ) - (k n : ℝ)) / ((m n : ℝ) * r)) Filter.atTop (𝓝 1) := by
    have h := hv_tendsto.const_add 1; rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    have hsub : (m n : ℝ) - (k n : ℝ) = (m n : ℝ) * r - Δ n := by
      simp only [Δ]; have : (m n : ℝ) * q + (m n : ℝ) * r = (m n : ℝ) := by
        rw [← mul_add, hqr, mul_one]
      linarith
    rw [hsub]; field_simp [(Nat.cast_pos.mpr hn).ne', hr.ne']; ring
  have h_div_atTop : ∀ {f : ℕ → ℝ} {c : ℝ}, 0 < c →
      Filter.Tendsto (fun n ↦ f n / ((m n : ℝ) * c)) Filter.atTop (𝓝 1) →
      Filter.Tendsto f Filter.atTop Filter.atTop := by
    intro f c hc hf; rw [Filter.tendsto_atTop_atTop]; intro B
    have hev := (hf.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
      ((hm_real.eventually_ge_atTop ((2 * max B 0) / c)).and (hm.eventually_gt_atTop 0))
    rcases hev.exists_forall_of_atTop with ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨h1, h2, h3⟩
    have h1' := (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr h3) hc)).mp h1
    have h2' := (div_le_iff₀ hc).mp h2; have := le_max_left B 0; linarith
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_iff.mp (h_div_atTop hq hk_ratio)
  have hmk_atTop : Filter.Tendsto (fun n ↦ m n - k n) Filter.atTop Filter.atTop := by
    have hR := h_div_atTop hr hmk_ratio; rw [Filter.tendsto_atTop_atTop] at hR ⊢
    intro B; rcases hR (B : ℝ) with ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff := hN n hn
    have hkm : k n ≤ m n := by exact_mod_cast sub_nonneg.mp (le_trans (Nat.cast_nonneg B) hdiff)
    rw [← Nat.cast_sub hkm] at hdiff; exact_mod_cast hdiff
  have hstirl_rat : Filter.Tendsto
      (fun n ↦ Stirling.stirlingSeq (m n) /
        (Stirling.stirlingSeq (k n) * Stirling.stirlingSeq (m n - k n)) * Real.sqrt Real.pi)
      Filter.atTop (𝓝 1) := by
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hq' := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm).div
      ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk_atTop).mul
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hmk_atTop))
      (mul_ne_zero hsqpi hsqpi)).mul_const (Real.sqrt Real.pi)
    rwa [show Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt Real.pi =
      1 by field_simp [hsqpi]] at hq'
  have hsqrt_rat : Filter.Tendsto
      (fun n ↦ Real.sqrt ((m n : ℝ) / ((k n : ℝ) * ((m n - k n : ℕ) : ℝ))) *
        Real.sqrt ((m n : ℝ) * q * r)) Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto
        (fun n ↦ Real.sqrt (1 / (((k n : ℝ) / ((m n : ℝ) * q)) *
          (((m n : ℝ) - (k n : ℝ)) / ((m n : ℝ) * r))))) Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div (hk_ratio.mul hmk_ratio)
        (by norm_num)).sqrt
    refine hinv.congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0, hk_atTop.eventually_gt_atTop 0,
      hmk_atTop.eventually_gt_atTop 0] with n hmn hkn hmkn
    have hkm : k n ≤ m n := by omega
    have hsub : (0 : ℝ) < (m n : ℝ) - (k n : ℝ) := by
      rw [← Nat.cast_sub hkm]; exact Nat.cast_pos.mpr hmkn
    rw [← Real.sqrt_mul (by positivity)]; congr 1; rw [Nat.cast_sub hkm]
    field_simp [(Nat.cast_pos.mpr hmn).ne', (Nat.cast_pos.mpr hkn).ne', hsub.ne', hq.ne', hr.ne']
  have hlog_err : Filter.Tendsto
      (fun n ↦ (k n : ℝ) * Real.log (1 + Δ n / ((m n : ℝ) * q)) +
        ((m n - k n : ℕ) : ℝ) * Real.log (1 + (-Δ n) / ((m n : ℝ) * r)) -
        Δ n ^ 2 / (2 * (m n : ℝ) * q * r)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa [mul_zero] using hΔ_cube.const_mul (4 * (1 / q ^ 2 + 1 / r ^ 2)))
    filter_upwards [hm.eventually_gt_atTop 0, hmk_atTop.eventually_gt_atTop 0,
      hu_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      hv_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hmn hmkn hu hv
    rw [Real.dist_eq, sub_zero] at hu hv; rw [Real.norm_eq_abs]
    exact stirling_log_err_bound (by omega) hmn hq hr hqr rfl hu.le hv.le
  have hexp_err : Filter.Tendsto
      (fun n ↦ Real.exp (-((k n : ℝ) * Real.log (1 + Δ n / ((m n : ℝ) * q)) +
        ((m n - k n : ℕ) : ℝ) * Real.log (1 + (-Δ n) / ((m n : ℝ) * r)) -
        Δ n ^ 2 / (2 * (m n : ℝ) * q * r)))) Filter.atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp
      ((show -(0 : ℝ) = 0 by norm_num) ▸ hlog_err.neg)
    rwa [Real.exp_zero] at h
  have hprod := (hstirl_rat.mul hsqrt_rat).mul hexp_err; rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hk_atTop.eventually_gt_atTop 0,
    hmk_atTop.eventually_gt_atTop 0] with n hmn hkn hmkn
  exact stirling_binomial_pointwise hd hp hmn hkn hmkn

/-- Normalized Gaussian kernel $G(c, \varkappa; x) = \sqrt{c / \pi} e^{-c (x - \varkappa)^2}$
used to model the convolution step from Eq. (41) to Eq. (43). -/
noncomputable def gaussianKernel (c κ x : ℝ) : ℝ :=
  Real.sqrt (c / Real.pi) * Real.exp (-c * (x - κ) ^ 2)

theorem gaussianKernel_def (c κ x : ℝ) :
    gaussianKernel c κ x = Real.sqrt (c / Real.pi) * Real.exp (-c * (x - κ) ^ 2) := by rfl

/-- Exact convolution of two Gaussian kernels (the continuum mechanism behind Eq. (43)):
convolving $G(c_1, \varkappa_1)$ and $G(c_2, \varkappa_2)$ adds means
$\tilde{\varkappa} = \varkappa_1 + \varkappa_2$ and inverse curvatures
$1/\tilde{c} = 1/c_1 + 1/c_2$. -/
theorem gaussianKernel_conv {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (κ₁ κ₂ x : ℝ) :
    (∫ y : ℝ, gaussianKernel c₁ κ₁ y * gaussianKernel c₂ κ₂ (x - y)) =
      gaussianKernel ((1 / c₁ + 1 / c₂)⁻¹) (κ₁ + κ₂) x := by
  set c : ℝ := (1 / c₁ + 1 / c₂)⁻¹
  have hc_eq : c = c₁ * c₂ / (c₁ + c₂) := by simp only [c]; field_simp; ring
  set y₀ : ℝ := (c₁ * κ₁ + c₂ * (x - κ₂)) / (c₁ + c₂)
  have hrewrite : ∀ y : ℝ, gaussianKernel c₁ κ₁ y * gaussianKernel c₂ κ₂ (x - y) =
      (Real.sqrt (c₁ / Real.pi) * Real.sqrt (c₂ / Real.pi) *
        Real.exp (-c * (x - (κ₁ + κ₂)) ^ 2)) * Real.exp (-(c₁ + c₂) * (y - y₀) ^ 2) := fun y ↦ by
    have hcomp : -c₁ * (y - κ₁) ^ 2 + -c₂ * (x - y - κ₂) ^ 2 =
        -(c₁ + c₂) * (y - y₀) ^ 2 + -c * (x - (κ₁ + κ₂)) ^ 2 := by
      rw [hc_eq]; simp only [y₀]; field_simp; ring
    simp only [gaussianKernel_def]
    calc _ = Real.sqrt (c₁ / Real.pi) * Real.sqrt (c₂ / Real.pi) *
            Real.exp (-c₁ * (y - κ₁) ^ 2 + -c₂ * (x - y - κ₂) ^ 2) := by rw [Real.exp_add]; ring
      _ = _ := by rw [hcomp, Real.exp_add]; ring
  simp_rw [hrewrite, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(c₁ + c₂) * y ^ 2)) y₀,
    integral_gaussian (c₁ + c₂), gaussianKernel_def]
  have hcoeff : Real.sqrt (c₁ / Real.pi) * Real.sqrt (c₂ / Real.pi) *
      Real.sqrt (Real.pi / (c₁ + c₂)) = Real.sqrt (c / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hc_eq]
    congr 1; field_simp
  calc _ = (Real.sqrt (c₁ / Real.pi) * Real.sqrt (c₂ / Real.pi) *
        Real.sqrt (Real.pi / (c₁ + c₂))) * Real.exp (-c * (x - (κ₁ + κ₂)) ^ 2) := by ring
    _ = _ := by rw [hcoeff]

/-- Single $l$-scaled Gaussian factor weight
$w(l, b, c, \varkappa; k) = \sqrt{\frac{c}{\pi l}} \exp\bigl(l b - l c (k / l - \varkappa)^2\bigr)$
from Eq. (41). -/
noncomputable def gaussianWeight (l b c κ k : ℝ) : ℝ :=
  Real.sqrt (c / (Real.pi * l)) * Real.exp (l * b - l * c * (k / l - κ) ^ 2)

theorem gaussianWeight_def (l b c κ k : ℝ) :
    gaussianWeight l b c κ k =
      Real.sqrt (c / (Real.pi * l)) * Real.exp (l * b - l * c * (k / l - κ) ^ 2) := by rfl

/-- Exact Gaussian convolution for the $l$-scaled weights of Eq. (41): convolving two factors
produces $\tilde{b} = b_1 + b_2$, $1/\tilde{c} = 1/c_1 + 1/c_2$, and
$\tilde{\varkappa} = \varkappa_1 + \varkappa_2$ (Eq. (43)). -/
theorem gaussianWeight_conv {l c₁ c₂ : ℝ} (hl : 0 < l) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (b₁ b₂ κ₁ κ₂ k : ℝ) :
    (∫ u : ℝ,
      (Real.sqrt (c₁ / (Real.pi * l)) * Real.exp (l * b₁ - l * c₁ * (u / l - κ₁) ^ 2)) *
      (Real.sqrt (c₂ / (Real.pi * l)) * Real.exp (l * b₂ - l * c₂ * ((k - u) / l - κ₂) ^ 2))) =
    Real.sqrt ((1 / c₁ + 1 / c₂)⁻¹ / (Real.pi * l)) *
      Real.exp (l * (b₁ + b₂) - l * (1 / c₁ + 1 / c₂)⁻¹ * (k / l - (κ₁ + κ₂)) ^ 2) := by
  have hconv := gaussianKernel_conv (div_pos hc₁ hl) (div_pos hc₂ hl) (l * κ₁) (l * κ₂) k
  have hfactor : ∀ (c b κ t : ℝ),
      Real.sqrt (c / (Real.pi * l)) * Real.exp (l * b - l * c * (t / l - κ) ^ 2) =
      Real.exp (l * b) * gaussianKernel (c / l) (l * κ) t := fun c b κ t ↦ by
    rw [gaussianKernel_def, show c / (Real.pi * l) = c / l / Real.pi by field_simp,
      show l * b - l * c * (t / l - κ) ^ 2 = l * b + -(c / l) * (t - l * κ) ^ 2 by
        field_simp; ring, Real.exp_add]; ring
  simp_rw [hfactor, show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦
    by ring, MeasureTheory.integral_const_mul, hconv, gaussianKernel_def]
  rw [show (1 / (c₁ / l) + 1 / (c₂ / l))⁻¹ = (1 / c₁ + 1 / c₂)⁻¹ / l by field_simp,
    show (1 / c₁ + 1 / c₂)⁻¹ / l / Real.pi = (1 / c₁ + 1 / c₂)⁻¹ / (Real.pi * l) by field_simp,
    show l * (b₁ + b₂) = l * b₁ + l * b₂ by ring, Real.exp_add,
    show l * κ₁ + l * κ₂ = l * (κ₁ + κ₂) by ring]

/-- Inductive convolution fold of a nonempty family `f : Fin (r + 1) → ℝ → ℝ` on $\mathbb{R}$. -/
noncomputable def multiConv : {r : ℕ} → (Fin (r + 1) → ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f 0 x
  | _ + 1, f, x => ∫ y : ℝ, f 0 y * multiConv (fun i ↦ f i.succ) (x - y)

@[simp] theorem multiConv_zero (f : Fin 1 → ℝ → ℝ) (x : ℝ) : multiConv f x = f 0 x := by rfl

theorem multiConv_succ {r : ℕ} (f : Fin (r + 2) → ℝ → ℝ) (x : ℝ) :
    multiConv f x = ∫ y : ℝ, f 0 y * multiConv (fun i ↦ f i.succ) (x - y) := by rfl

/-- Inductive $r$-factor Gaussian kernel convolution (Eq. (43)): recursively convolving $r + 1$
normalized Gaussian kernels $G(c_i, \varkappa_i)$ with $c_i > 0$ produces a single Gaussian kernel
with mean $\tilde{\varkappa} = \sum_i \varkappa_i$ and inverse curvature
$1 / \tilde{c} = \sum_i 1 / c_i$. -/
theorem multiConv_gaussianKernel :
    ∀ {r : ℕ} {c : Fin (r + 1) → ℝ} (_ : ∀ i, 0 < c i) (κ : Fin (r + 1) → ℝ) (x : ℝ),
      multiConv (fun i ↦ gaussianKernel (c i) (κ i)) x =
        gaussianKernel ((∑ i : Fin (r + 1), 1 / c i)⁻¹) (∑ i : Fin (r + 1), κ i) x
  | 0, c, _, κ, x => by
    rw [multiConv_zero, Fin.sum_univ_one, Fin.sum_univ_one, one_div, inv_inv]
  | r + 1, c, hc, κ, x => by
    rw [multiConv_succ]
    have ih := multiConv_gaussianKernel (fun i ↦ hc i.succ) (fun i ↦ κ i.succ)
    simp_rw [ih]
    have hsum_pos : 0 < ∑ i : Fin (r + 1), 1 / c i.succ :=
      Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hc i.succ)) ⟨0, Finset.mem_univ 0⟩
    rw [gaussianKernel_conv (hc 0) (inv_pos.mpr hsum_pos)]
    simp only [one_div, inv_inv, Fin.sum_univ_succ]

/-- Inductive $r$-factor $l$-scaled Gaussian convolution (Eq. (43)): recursively convolving $r + 1$
weights $w(l, b_i, c_i, \varkappa_i)$ with $l > 0$ and $c_i > 0$ produces
$w(l, \tilde{b}, \tilde{c}, \tilde{\varkappa})$ with $\tilde{b} = \sum_i b_i$,
$1 / \tilde{c} = \sum_i 1 / c_i$, and $\tilde{\varkappa} = \sum_i \varkappa_i$. -/
theorem multiConv_gaussianWeight {l : ℝ} (hl : 0 < l) :
    ∀ {r : ℕ} {c : Fin (r + 1) → ℝ} (_ : ∀ i, 0 < c i) (b κ : Fin (r + 1) → ℝ) (k : ℝ),
      multiConv (fun i ↦ gaussianWeight l (b i) (c i) (κ i)) k =
        gaussianWeight l (∑ i : Fin (r + 1), b i) ((∑ i : Fin (r + 1), 1 / c i)⁻¹)
          (∑ i : Fin (r + 1), κ i) k
  | 0, c, _, b, κ, k => by
    rw [multiConv_zero, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, one_div, inv_inv]
  | r + 1, c, hc, b, κ, k => by
    rw [multiConv_succ]
    have ih := multiConv_gaussianWeight hl (fun i ↦ hc i.succ) (fun i ↦ b i.succ)
      (fun i ↦ κ i.succ)
    simp_rw [ih, gaussianWeight_def]
    have hsum_pos : 0 < ∑ i : Fin (r + 1), 1 / c i.succ :=
      Finset.sum_pos (fun i _ ↦ one_div_pos.mpr (hc i.succ)) ⟨0, Finset.mem_univ 0⟩
    rw [gaussianWeight_conv hl (hc 0) (inv_pos.mpr hsum_pos)]
    simp only [one_div, inv_inv, Fin.sum_univ_succ]

end StirlingAndGaussian

/-! ### 2. Logarithmic derivative identities (Eq. (44)) and erratum counterexamples -/

section LogarithmicDerivatives

/-- Total exponential growth rate $\tilde{b} = \sum_{i=1}^r b_i$ (Eq. (43)). -/
noncomputable def totalRate {r : ℕ} (d : ℝ) (p : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, binomialFactorRate d (p i)

theorem totalRate_def {r : ℕ} (d : ℝ) (p : Fin r → ℝ) :
    totalRate d p = ∑ i : Fin r, binomialFactorRate d (p i) := by rfl

/-- Total Gaussian mean $\tilde{\varkappa} = \sum_{i=1}^r \frac{p_i}{d (1 + p_i)}$
for complex subsystem roots $p : \mathrm{Fin}\, r \to \mathbb{C}$ (Eqs. (43)–(44)). -/
noncomputable def totalMean {r : ℕ} (d : ℂ) (p : Fin r → ℂ) : ℂ :=
  ∑ i : Fin r, p i / (d * (1 + p i))

theorem totalMean_def {r : ℕ} (d : ℂ) (p : Fin r → ℂ) :
    totalMean d p = ∑ i : Fin r, p i / (d * (1 + p i)) := by rfl

/-- Total inverse Gaussian curvature
$1 / \tilde{c} = \sum_{i=1}^r \frac{2 p_i}{d (1 + p_i)^2}$ for complex subsystem roots
$p : \mathrm{Fin}\, r \to \mathbb{C}$ (Eqs. (43)–(44)). -/
noncomputable def totalInvCurv {r : ℕ} (d : ℂ) (p : Fin r → ℂ) : ℂ :=
  ∑ i : Fin r, (2 * p i) / (d * (1 + p i) ^ 2)

theorem totalInvCurv_def {r : ℕ} (d : ℂ) (p : Fin r → ℂ) :
    totalInvCurv d p = ∑ i : Fin r, (2 * p i) / (d * (1 + p i) ^ 2) := by rfl

/-- Real specialization of `totalMean` matching $\sum_{i=1}^r \varkappa_i$. -/
theorem totalMean_real {r : ℕ} (d : ℝ) (p : Fin r → ℝ) :
    totalMean (d : ℂ) (fun i ↦ (p i : ℂ)) =
      ((∑ i : Fin r, binomialFactorMean d (p i) : ℝ) : ℂ) := by
  rw [totalMean_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [binomialFactorMean_def]

/-- Real specialization of `totalInvCurv` matching $\sum_{i=1}^r 1 / c_i$. -/
theorem totalInvCurv_real {r : ℕ} (d : ℝ) (p : Fin r → ℝ) :
    totalInvCurv (d : ℂ) (fun i ↦ (p i : ℂ)) =
      ((∑ i : Fin r, 1 / binomialFactorCurv d (p i) : ℝ) : ℂ) := by
  rw [totalInvCurv_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [binomialFactorCurv_def, one_div_div]; push_cast; rfl

/-- Specialization of `multiConv_gaussianWeight` to the binomial factor parameters of Eqs. (42)–(43)
for positive real roots $p_i > 0$, $d > 0$, $l > 0$. -/
theorem multiConv_binomialFactorWeight {r : ℕ} {l d : ℝ} (hl : 0 < l) (hd : 0 < d)
    {p : Fin (r + 1) → ℝ} (hp : ∀ i, 0 < p i) (k : ℝ) :
    multiConv (fun i ↦ gaussianWeight l (binomialFactorRate d (p i))
        (binomialFactorCurv d (p i)) (binomialFactorMean d (p i))) k =
      gaussianWeight l (totalRate d p)
        ((totalInvCurv (d : ℂ) (fun i ↦ (p i : ℂ))).re⁻¹)
        (totalMean (d : ℂ) (fun i ↦ (p i : ℂ))).re k := by
  rw [multiConv_gaussianWeight hl (fun i ↦ by
        rw [binomialFactorCurv_def]; have := hp i; positivity),
    ← totalRate_def, totalInvCurv_real, totalMean_real, Complex.ofReal_re, Complex.ofReal_re]

private lemma hasDerivAt_poly_sum_complex (r : ℕ) (ω : ℕ → ℂ) (x : ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∑ k ∈ Finset.range (r + 1), ω k * t ^ k)
      (∑ k ∈ Finset.range (r + 1), ω k * ((k : ℂ) * x ^ (k - 1))) x := by
  simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (r + 1)) ↦ by
    simpa [mul_assoc] using (hasDerivAt_pow k x).const_mul (ω k)

private lemma eventually_ne_zero_linear_factors {r : ℕ} {p : Fin r → ℂ}
    (hp : ∀ i, 1 + p i ≠ 0) :
    ∀ᶠ x in 𝓝 (1 : ℂ), ∀ i : Fin r, 1 + p i * x ≠ 0 :=
  Filter.eventually_all.mpr fun i ↦
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (isOpen_ne.mem_nhds (by simpa using hp i))

private lemma poly_logDeriv_eq_sum_complex {r : ℕ} {p : Fin r → ℂ} {ω : ℕ → ℂ}
    (hZ : ∀ x : ℂ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x))
    {x : ℂ} (hx : ∀ i : Fin r, 1 + p i * x ≠ 0) :
    (∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k * x ^ k) /
        (∑ k ∈ Finset.range (r + 1), ω k * x ^ k) =
      ∑ i : Fin r, (p i * x) / (1 + p i * x) := by
  set Z : ℂ → ℂ := fun t ↦ ∑ k ∈ Finset.range (r + 1), ω k * t ^ k
  set Z₁ : ℂ → ℂ := fun t ↦ ∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k * t ^ k
  have hder_lhs : HasDerivAt (fun t : ℂ ↦ ∏ i : Fin r, (1 + p i * t))
      (∑ k ∈ Finset.range (r + 1), ω k * ((k : ℂ) * x ^ (k - 1))) x := by
    have h := hasDerivAt_poly_sum_complex r ω x
    rwa [show (fun t : ℂ ↦ ∑ k ∈ Finset.range (r + 1), ω k * t ^ k) =
      (fun t : ℂ ↦ ∏ i : Fin r, (1 + p i * t)) from funext hZ] at h
  have hder_rhs : HasDerivAt (fun t : ℂ ↦ ∏ i : Fin r, (1 + p i * t))
      (∑ i : Fin r, (∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (1 + p j * x)) * p i) x := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd
      fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦ by
        simpa using (hasDerivAt_id x).const_mul (p i) |>.const_add 1
  have hZ₁_eq : Z₁ x = x * (∑ k ∈ Finset.range (r + 1), ω k * ((k : ℂ) * x ^ (k - 1))) := by
    simp only [Z₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; ring
  change Z₁ x / Z x = _
  rw [hZ₁_eq, hder_lhs.unique hder_rhs, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set P : ℂ := ∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (1 + p j * x)
  have hZprod : Z x = (1 + p i * x) * P := by
    change (∑ k ∈ Finset.range (r + 1), ω k * x ^ k) = _
    rw [hZ x, Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + p j * x) (Finset.mem_univ i)]
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j
  rw [hZprod, show x * (P * p i) / ((1 + p i * x) * P) =
    (p i * x * P) / ((1 + p i * x) * P) by ring, mul_div_mul_right _ _ hPne]

/-- Algebraic power identity for Eq. (44) over $\mathbb{C}$:
$\prod_{i=1}^r (1 + p_i)^m = \left(\sum_{k=0}^r \omega_{0,k}\right)^m$. -/
theorem subsystemLogDeriv_prod_pow {r : ℕ} (m : ℕ) {p : Fin r → ℂ} {ω : ℕ → ℂ}
    (hZ : ∀ x : ℂ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    (∏ i : Fin r, (1 + p i)) ^ m = (∑ k ∈ Finset.range (r + 1), ω k) ^ m := by
  have hval : ∑ k ∈ Finset.range (r + 1), ω k = ∏ i : Fin r, (1 + p i) := by simpa using hZ 1
  rw [hval]

/-- Complex-root integer-power form of Eq. (44): if $Z_0(x) = \sum_{k=0}^r \omega_{0,k} x^k =
\prod_{i=1}^r (1 + p_i x)$ with $1 + p_i \neq 0$, then for any integer subsystem count
$m \in \mathbb{N}$ (representing $l = m d$ modes),
$\exp\bigl(m \sum_{i=1}^r \log(1 + p_i)\bigr) = \left(\sum_{k=0}^r \omega_{0,k}\right)^m$. -/
theorem subsystemLogDeriv_pow_rate {r : ℕ} (m : ℕ) {p : Fin r → ℂ} {ω : ℕ → ℂ}
    (hp : ∀ i, 1 + p i ≠ 0)
    (hZ : ∀ x : ℂ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    Complex.exp ((m : ℂ) * ∑ i : Fin r, Complex.log (1 + p i)) =
      (∑ k ∈ Finset.range (r + 1), ω k) ^ m := by
  rw [Complex.exp_nat_mul, Complex.exp_sum]
  simp_rw [Complex.exp_log (hp _)]
  exact subsystemLogDeriv_prod_pow m hZ

/-- First logarithmic-derivative identity (Eq. (44), corrected lower index $k = 0$) for
positive real roots $1 + p_i > 0$ and subsystem size $d \neq 0$:
$e^{l \tilde{b}} = \left(\sum_{k=0}^r \omega_{0,k}\right)^{l/d}$. -/
theorem subsystemLogDeriv_exp_rate {r : ℕ} {d l : ℝ} (hd : d ≠ 0) {p : Fin r → ℝ} {ω : ℕ → ℝ}
    (hp : ∀ i, 0 < 1 + p i)
    (hZ : ∀ x : ℝ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    Real.exp (l * totalRate d p) = (∑ k ∈ Finset.range (r + 1), ω k) ^ (l / d) := by
  have hval : ∑ k ∈ Finset.range (r + 1), ω k = ∏ i : Fin r, (1 + p i) := by simpa using hZ 1
  rw [hval, Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hp i),
    Real.log_prod (fun i _ ↦ (hp i).ne'), totalRate_def]
  congr 1; simp only [binomialFactorRate_def, ← Finset.sum_div]; field_simp

/-- Second logarithmic-derivative identity (Eq. (44), corrected lower index $k = 0$) for general
complex roots $p : \mathrm{Fin}\, r \to \mathbb{C}$ with $1 + p_i \neq 0$ and $d \neq 0$:
$\tilde{\varkappa} = \frac{1}{d} \frac{\sum_{k=0}^r k \omega_{0,k}}
{\sum_{k=0}^r \omega_{0,k}}$. -/
theorem subsystemLogDeriv_mean {r : ℕ} {d : ℂ} (hd : d ≠ 0) {p : Fin r → ℂ} {ω : ℕ → ℂ}
    (hp : ∀ i, 1 + p i ≠ 0)
    (hZ : ∀ x : ℂ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    totalMean d p =
      (1 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k) /
        (∑ k ∈ Finset.range (r + 1), ω k)) := by
  have hrat := poly_logDeriv_eq_sum_complex hZ (x := 1) (fun i ↦ by simpa using hp i)
  simp only [one_pow, mul_one] at hrat
  rw [totalMean_def]
  simp_rw [show ∀ i : Fin r, p i / (d * (1 + p i)) = (1 / d) * (p i / (1 + p i)) from fun i ↦ by
    field_simp]
  rw [← Finset.mul_sum, hrat]

/-- Third logarithmic-derivative identity (Eq. (44), corrected lower index $k = 0$) for general
complex roots $p : \mathrm{Fin}\, r \to \mathbb{C}$ with $1 + p_i \neq 0$ and $d \neq 0$:
$\frac{1}{\tilde{c}} = \frac{2}{d}\left(
  \frac{\sum_{k=0}^r k^2 \omega_{0,k}}{\sum_{k=0}^r \omega_{0,k}} -
  \left(\frac{\sum_{k=0}^r k \omega_{0,k}}{\sum_{k=0}^r \omega_{0,k}}\right)^2\right)$. -/
theorem subsystemLogDeriv_invCurv {r : ℕ} {d : ℂ} (hd : d ≠ 0) {p : Fin r → ℂ} {ω : ℕ → ℂ}
    (hp : ∀ i, 1 + p i ≠ 0)
    (hZ : ∀ x : ℂ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    totalInvCurv d p =
      (2 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℂ) ^ 2 * ω k) /
          (∑ k ∈ Finset.range (r + 1), ω k)) -
      (2 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k) /
          (∑ k ∈ Finset.range (r + 1), ω k)) ^ 2 := by
  have hval : ∑ k ∈ Finset.range (r + 1), ω k = ∏ i : Fin r, (1 + p i) := by simpa using hZ 1
  have hne : ∑ k ∈ Finset.range (r + 1), ω k ≠ 0 :=
    hval.symm ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i
  set Z : ℂ → ℂ := fun x ↦ ∑ k ∈ Finset.range (r + 1), ω k * x ^ k
  set Z₁ : ℂ → ℂ := fun x ↦ ∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k * x ^ k
  have hrat_eq : (fun x : ℂ ↦ Z₁ x / Z x) =ᶠ[𝓝 1]
      (fun x : ℂ ↦ ∑ i : Fin r, (p i * x) / (1 + p i * x)) := by
    filter_upwards [eventually_ne_zero_linear_factors hp] with x hx
    exact poly_logDeriv_eq_sum_complex hZ hx
  have hd_lhs : HasDerivAt (fun x : ℂ ↦ Z₁ x / Z x)
      (((∑ k ∈ Finset.range (r + 1), (k : ℂ) ^ 2 * ω k) * (∑ k ∈ Finset.range (r + 1), ω k) -
        (∑ k ∈ Finset.range (r + 1), (k : ℂ) * ω k) ^ 2) /
        (∑ k ∈ Finset.range (r + 1), ω k) ^ 2) 1 := by
    have hdZ₁ : HasDerivAt Z₁ (∑ k ∈ Finset.range (r + 1), (k : ℂ) ^ 2 * ω k) 1 := by
      simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (r + 1)) ↦ by
        convert (hasDerivAt_pow k (1 : ℂ)).const_mul ((k : ℂ) * ω k) using 1; simp; ring
    convert hdZ₁.div (hasDerivAt_poly_sum_complex r ω 1) (by simpa [Z] using hne) using 1
    dsimp only [Z₁, Z]; simp only [one_pow, mul_one, sq]; congr 1
    rw [Finset.sum_congr rfl fun k _ ↦ mul_comm (ω k) (k : ℂ)]
  have hd_rhs : HasDerivAt (fun x : ℂ ↦ ∑ i : Fin r, (p i * x) / (1 + p i * x))
      (∑ i : Fin r, p i / (1 + p i) ^ 2) 1 := by
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦ by
      have hnum : HasDerivAt (fun x : ℂ ↦ p i * x) (p i) 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).const_mul (p i)
      convert hnum.div (hnum.const_add 1) (by simpa using hp i) using 1; ring
  have heq := (hd_lhs.congr_of_eventuallyEq hrat_eq.symm).unique hd_rhs
  have hcurv : ∀ i : Fin r, (2 * p i) / (d * (1 + p i) ^ 2) =
      (2 / d) * (p i / (1 + p i) ^ 2) := fun i ↦ by field_simp
  rw [totalInvCurv_def]; simp_rw [hcurv]; rw [← Finset.mul_sum, ← heq]; field_simp

private lemma lift_poly_fact_real_to_complex {r : ℕ} {p : Fin r → ℝ} {ω : ℕ → ℝ}
    (hZ : ∀ x : ℝ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x))
    (z : ℂ) :
    ∑ k ∈ Finset.range (r + 1), (ω k : ℂ) * z ^ k = ∏ i : Fin r, (1 + (p i : ℂ) * z) := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (r + 1), Polynomial.C (ω k) * Polynomial.X ^ k
  let Q : Polynomial ℝ := ∏ i : Fin r, (1 + Polynomial.C (p i) * Polynomial.X)
  have hPQ : P = Q := Polynomial.funext fun x ↦ by
    change (Polynomial.evalRingHom x) P = (Polynomial.evalRingHom x) Q
    simp only [P, Q, map_sum, map_prod, map_add, map_mul, map_pow, map_one,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    exact hZ x
  simpa only [P, Q, map_sum, map_prod, map_add, map_mul, map_pow, map_one,
    Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap] using
    congrArg (Polynomial.aeval z) hPQ

/-- Real-root corollary of `subsystemLogDeriv_mean` for $1 + p_i \neq 0$ and $d \neq 0$. -/
theorem subsystemLogDeriv_mean_real {r : ℕ} {d : ℝ} (hd : d ≠ 0) {p : Fin r → ℝ} {ω : ℕ → ℝ}
    (hp : ∀ i, 1 + p i ≠ 0)
    (hZ : ∀ x : ℝ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    ∑ i : Fin r, binomialFactorMean d (p i) =
      (1 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℝ) * ω k) /
        (∑ k ∈ Finset.range (r + 1), ω k)) := by
  have hC := subsystemLogDeriv_mean (d := (d : ℂ)) (Complex.ofReal_ne_zero.mpr hd)
    (fun i ↦ by exact_mod_cast hp i) (lift_poly_fact_real_to_complex hZ)
  rw [totalMean_real] at hC
  apply Complex.ofReal_injective
  simpa using hC

/-- Real-root corollary of `subsystemLogDeriv_invCurv` for $1 + p_i \neq 0$ and $d \neq 0$. -/
theorem subsystemLogDeriv_invCurv_real {r : ℕ} {d : ℝ} (hd : d ≠ 0) {p : Fin r → ℝ} {ω : ℕ → ℝ}
    (hp : ∀ i, 1 + p i ≠ 0)
    (hZ : ∀ x : ℝ, ∑ k ∈ Finset.range (r + 1), ω k * x ^ k = ∏ i : Fin r, (1 + p i * x)) :
    ∑ i : Fin r, 1 / binomialFactorCurv d (p i) =
      (2 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℝ) ^ 2 * ω k) /
          (∑ k ∈ Finset.range (r + 1), ω k)) -
      (2 / d) * ((∑ k ∈ Finset.range (r + 1), (k : ℝ) * ω k) /
          (∑ k ∈ Finset.range (r + 1), ω k)) ^ 2 := by
  have hC := subsystemLogDeriv_invCurv (d := (d : ℂ)) (Complex.ofReal_ne_zero.mpr hd)
    (fun i ↦ by exact_mod_cast hp i) (lift_poly_fact_real_to_complex hZ)
  rw [totalInvCurv_real] at hC
  apply Complex.ofReal_injective
  simpa using hC

/-- Complex roots $p_{0,1} = \frac{1 \pm i\sqrt{3}}{2}$ factoring the Bell-like subsystem
generating polynomial $Z_0(x) = 1 + x + x^2 = (1 + p_0 x)(1 + p_1 x)$. -/
noncomputable def bellFactorRoots : Fin 2 → ℂ :=
  ![((1 : ℂ) + Complex.I * Real.sqrt 3) / 2, ((1 : ℂ) - Complex.I * Real.sqrt 3) / 2]

theorem bellFactorRoots_def :
    bellFactorRoots =
      ![((1 : ℂ) + Complex.I * Real.sqrt 3) / 2,
        ((1 : ℂ) - Complex.I * Real.sqrt 3) / 2] := by rfl

theorem one_add_bellFactorRoots_ne_zero (i : Fin 2) : 1 + bellFactorRoots i ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  fin_cases i <;> simp [bellFactorRoots_def] at hre <;> norm_num at hre

/-- Complex factorization of the Bell-like subsystem polynomial $Z_0(x) = 1 + x + x^2$. -/
theorem bellLikeState_poly_eq_prod (x : ℂ) :
    ∑ k ∈ Finset.range 3, (twistedPurity k bellLikeState : ℂ) * x ^ k =
      ∏ i : Fin 2, (1 + bellFactorRoots i * x) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Fin.prod_univ_two,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two]
  simp only [bellFactorRoots_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hprod :
      (1 + ((1 + Complex.I * Real.sqrt 3) / 2) * x) *
        (1 + ((1 - Complex.I * Real.sqrt 3) / 2) * x) =
      1 + x + (1 - Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 * x ^ 2 := by ring
  rw [hprod, Complex.I_sq, hsq]; push_cast; ring

/-- Factorization of `purityGenFunc bellLikeState β` over `bellFactorRoots`. -/
theorem purityGenFunc_bellLikeState_eq_prod (β : ℝ) :
    (purityGenFunc bellLikeState β : ℂ) =
      ∏ i : Fin 2, (1 + bellFactorRoots i * (β : ℂ) ^ 2) := by
  rw [purityGenFunc_bellLikeState, ← bellLikeState_poly_eq_prod ((β : ℂ) ^ 2),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two]
  push_cast; ring

/-- Instantiation of `subsystemLogDeriv_pow_rate` (Eq. (44)) on the $p$-fold wedge power
$\ket{\varphi}^{\wedge p}$ of `bellLikeState` ($d = 4$, $r = 2$). -/
theorem subsystemLogDeriv_pow_rate_bellLikeState (p : ℕ) :
    Complex.exp ((p : ℂ) * ∑ i : Fin 2, Complex.log (1 + bellFactorRoots i)) =
      (∑ k ∈ Finset.range 3, (twistedPurity k bellLikeState : ℂ)) ^ p :=
  subsystemLogDeriv_pow_rate p one_add_bellFactorRoots_ne_zero bellLikeState_poly_eq_prod

/-- Equality between the exponential complex-root rate sum and `purityGenFunc` at $\beta = 1$ for
$\ket{\varphi}^{\wedge p}$. -/
theorem subsystemLogDeriv_pow_rate_bellLikeState_eq_purityGenFunc (p : ℕ) :
    Complex.exp ((p : ℂ) * ∑ i : Fin 2, Complex.log (1 + bellFactorRoots i)) =
      (purityGenFunc (fockWedgePow p bellLikeState) 1 : ℂ) := by
  rw [subsystemLogDeriv_pow_rate_bellLikeState, purityGenFunc_bellLikeState_pow,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two]
  push_cast; norm_num

/-- Instantiation of `subsystemLogDeriv_mean` (Eq. (44)) on `bellLikeState` ($d = 4$):
$\tilde{\varkappa} = \frac{1}{4}$. -/
theorem subsystemLogDeriv_mean_bellLikeState : totalMean 4 bellFactorRoots = 1 / 4 := by
  rw [subsystemLogDeriv_mean (by norm_num : (4 : ℂ) ≠ 0) one_add_bellFactorRoots_ne_zero
    bellLikeState_poly_eq_prod, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two]
  norm_num

/-- Instantiation of `subsystemLogDeriv_invCurv` (Eq. (44)) on `bellLikeState` ($d = 4$):
$1 / \tilde{c} = \frac{1}{3}$. -/
theorem subsystemLogDeriv_invCurv_bellLikeState : totalInvCurv 4 bellFactorRoots = 1 / 3 := by
  rw [subsystemLogDeriv_invCurv (by norm_num : (4 : ℂ) ≠ 0) one_add_bellFactorRoots_ne_zero
    bellLikeState_poly_eq_prod, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    twistedPurity_bellLikeState_zero, twistedPurity_bellLikeState_one,
    twistedPurity_bellLikeState_two]
  norm_num

/-- Counterexample to the printed lower summation index $k = 1$ at line 616 and Eq. (44):
for $r = 1$, $p_1 = 1$, $d = 2$, $l = 2$ ($Z_0(x) = 1 + x$, $\omega_{0,0} = \omega_{0,1} = 1$),
all three formulas in Eq. (44) fail when the sums start at $k = 1$ instead of $k = 0$. -/
theorem subsystemLogDerivPrinted_ne_factor :
    let d : ℝ := 2
    let l : ℝ := 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let ω : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
    (∀ x : ℝ, ∑ k ∈ Finset.range 2, ω k * x ^ k = ∏ i : Fin 1, (1 + p i * x)) ∧
    Real.exp (l * totalRate d p) ≠ (∑ k ∈ Finset.Icc (1 : ℕ) 1, ω k) ^ (l / d) ∧
    totalMean (d : ℂ) (fun i ↦ (p i : ℂ)) ≠
      (1 / (d : ℂ)) * ((∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℂ) * (ω k : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 1, (ω k : ℂ))) ∧
    totalInvCurv (d : ℂ) (fun i ↦ (p i : ℂ)) ≠
      (2 / (d : ℂ)) * ((∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℂ) ^ 2 * (ω k : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 1, (ω k : ℂ))) -
      (2 / (d : ℂ)) * ((∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℂ) * (ω k : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 1, (ω k : ℂ))) ^ 2 := by
  dsimp only; refine ⟨fun x ↦ by simp [Finset.sum_range_succ], ?_, ?_, ?_⟩
  · rw [totalRate_def, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton, binomialFactorRate_def, Finset.Icc_self]
    rw [show (2 : ℝ) * (Real.log (1 + 1) / 2) = Real.log 2 by norm_num; ring,
      Real.exp_log (by norm_num)]; norm_num
  · simp only [totalMean_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.Icc_self]; norm_num
  · simp only [totalInvCurv_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.Icc_self]; norm_num

/-- Real-carrier counterexample to the printed $k = 1$ lower index at line 616 and Eq. (44) on the
4-mode Bell-like state $\ket{\varphi}$: $Z(\ket{\varphi}, 1) = 3$ whereas
$\sum_{k=1}^2 \omega_k(\ket{\varphi}) = 2$, the printed mean $3/8$ disagrees with
`totalMean 4 bellFactorRoots = 1 / 4`, and the printed inverse curvature $1/8$ disagrees with
`totalInvCurv 4 bellFactorRoots = 1 / 3`. -/
theorem subsystemLogDerivPrinted_ne_bellLikeState :
    purityGenFunc bellLikeState 1 ≠
      ∑ k ∈ Finset.Icc (1 : ℕ) 2, twistedPurity k bellLikeState ∧
    totalMean 4 bellFactorRoots ≠
      (1 / 4 : ℂ) * ((∑ k ∈ Finset.Icc (1 : ℕ) 2,
        (k : ℂ) * (twistedPurity k bellLikeState : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 2, (twistedPurity k bellLikeState : ℂ))) ∧
    totalInvCurv 4 bellFactorRoots ≠
      (2 / 4 : ℂ) * ((∑ k ∈ Finset.Icc (1 : ℕ) 2,
        (k : ℂ) ^ 2 * (twistedPurity k bellLikeState : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 2, (twistedPurity k bellLikeState : ℂ))) -
      (2 / 4 : ℂ) * ((∑ k ∈ Finset.Icc (1 : ℕ) 2,
        (k : ℂ) * (twistedPurity k bellLikeState : ℂ)) /
        (∑ k ∈ Finset.Icc (1 : ℕ) 2, (twistedPurity k bellLikeState : ℂ))) ^ 2 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [purityGenFunc_bellLikeState, subsystemLogDeriv_mean_bellLikeState,
    subsystemLogDeriv_invCurv_bellLikeState, hIcc]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    twistedPurity_bellLikeState_one, twistedPurity_bellLikeState_two]
  norm_num

end LogarithmicDerivatives

end Papers.arxiv_2309_07956
