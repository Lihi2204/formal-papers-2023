module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Papers.arxiv_2312_05089.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Factor Estimates and Regular Superoscillating Sequences

Formalizes the analytic estimates on $\mathrm{sinc}(w)$ and $\cos w + i a \sin w$, together with
Section 1, Example 1.4 of F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger,
*Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Complex sinc and oscillatory factor bounds**:
   entire-plane bound `norm_sinc_le_exp_abs_im`
   ($\|\mathrm{sinc}(w)\| \le e^{|\mathrm{Im} w|}$), exponential growth bound
   `norm_cos_add_I_mul_sin_le_exp` ($\|\cos w + i a \sin w\| \le e^{(|a|+1)\|w\|}$), second-order
   Taylor remainder estimate `norm_cos_add_I_mul_sin_sub_exp_le`, and helper bounds
   `norm_exp_sub_exp_le` and `norm_prod_fin_sub_prod_fin_le`.
2. **Regular superoscillating sequences**:
   `regularTrigPoly_isSuperoscillating` showing that $\{T_{n+1}^{\boldsymbol{\epsilon}}[\lambda]\}$
   is superoscillating on $U = \mathbb{R}$ for every null offset sequence $\boldsymbol{\epsilon}$.

## Main declarations

* `norm_sinc_le_exp_abs_im`, `norm_cos_add_I_mul_sin_le_exp`,
  `norm_cos_add_I_mul_sin_sub_exp_le`, `norm_exp_sub_exp_le`,
  `norm_prod_fin_sub_prod_fin_le`: complex analytic and finite-product estimates.
* `regularTrigPoly_isSuperoscillating`: Example 1.4.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 1, Example 1.4 — `regularTrigPoly_isSuperoscillating`.
* Section 2, Proposition 2.3 — `norm_sinc_le_exp_abs_im`,
  `norm_cos_add_I_mul_sin_le_exp`.

## Formalization notes

* In `main.tex:219`, the closed-form identity prints a positive prefactor
  $\exp(i \epsilon_N x)$, whereas the binomial sum equals $\exp(-i \epsilon_N x) (\dots)^N$
  (`regularTrigPoly_eq_mul_pow`, refuted by `regularTrigPoly_printed_phase_counterexample`);
  `regularTrigPoly_isSuperoscillating` remains valid because $\epsilon_N \to 0$.
-/

public section

open Filter MeasureTheory Metric Set Topology PaperLib
open scoped BigOperators Interval

namespace Papers.arxiv_2312_05089

/-! ### 1. Complex Sinc and Oscillatory Factor Estimates -/

/-- Entire-plane estimate $\|\mathrm{sinc}(w)\| \le \exp(|\mathrm{Im} w|)$ for all
$w \in \mathbb{C}$. -/
theorem norm_sinc_le_exp_abs_im (w : ℂ) : ‖Complex.sinc w‖ ≤ Real.exp |w.im| := by
  by_cases hw : w = 0
  · subst hw
    simp
  · have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * w))
          (Complex.I * w * Complex.exp (Complex.I * (t : ℂ) * w)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * w) (Complex.I * w) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const w
      simpa [mul_comm] using hlin.cexp
    have hint_cont :
        Continuous (fun s : ℝ ↦ Complex.I * w * Complex.exp (Complex.I * (s : ℂ) * w)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_cont.intervalIntegrable (-1) 1)
    have hsin_eq :
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * w) -
          Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * w) =
        2 * Complex.I * Complex.sin w := by
      rw [show Complex.I * ((1 : ℝ) : ℂ) * w = w * Complex.I by push_cast; ring,
        show Complex.I * ((-1 : ℝ) : ℂ) * w = (-w) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [intervalIntegral.integral_const_mul, hsin_eq] at hftc
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hsinc_eq : Complex.sinc w = (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (s : ℂ) * w) := by
      rw [Complex.sinc_of_ne_zero hw]
      have hmul := congrArg (fun z : ℂ ↦ (2 * Complex.I * w)⁻¹ * z) hftc
      have hleft : (2 * Complex.I * w)⁻¹ * (Complex.I * w *
          ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (s : ℂ) * w)) =
          (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (s : ℂ) * w) := by
        field_simp [hI_ne, hw]
      have hright : (2 * Complex.I * w)⁻¹ * (2 * Complex.I * Complex.sin w) =
          Complex.sin w / w := by
        field_simp [hI_ne, hw]
      rw [hleft, hright] at hmul
      exact hmul.symm
    have hbound : ∀ s ∈ uIoc (-1 : ℝ) 1,
        ‖Complex.exp (Complex.I * (s : ℂ) * w)‖ ≤ Real.exp |w.im| := by
      intro s hs
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Ioc] at hs
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.I * (s : ℂ) * w).re = -s * w.im := by
        simp [Complex.mul_re]
      rw [hre]
      calc
        -s * w.im ≤ |-s * w.im| := le_abs_self _
        _ = |s| * |w.im| := by rw [abs_mul, abs_neg]
        _ ≤ 1 * |w.im| := by
          gcongr
          exact abs_le.mpr ⟨hs.1.le, hs.2⟩
        _ = |w.im| := one_mul _
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hsinc_eq, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have hdiff : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [hdiff] at hint_norm
    linarith

private lemma real_cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- Exponential growth bound
$\|\cos w + i a \sin w\| \le \exp((|a| + 1) \|w\|)$ for all $a \in \mathbb{R}$ and
$w \in \mathbb{C}$. -/
theorem norm_cos_add_I_mul_sin_le_exp (a : ℝ) (w : ℂ) :
    ‖Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w‖ ≤ Real.exp ((|a| + 1) * ‖w‖) := by
  have hsin_eq : Complex.sin w = w * Complex.sinc w := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.sinc_of_ne_zero hw]
      field_simp [hw]
  have h1 : ‖Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w‖ ≤
      ‖Complex.cos w‖ + |a| * ‖w‖ * ‖Complex.sinc w‖ := by
    calc
      ‖Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w‖
          ≤ ‖Complex.cos w‖ + ‖Complex.I * (a : ℂ) * Complex.sin w‖ := norm_add_le _ _
      _ = ‖Complex.cos w‖ + |a| * ‖w‖ * ‖Complex.sinc w‖ := by
          rw [hsin_eq, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          ring
  have hcos : ‖Complex.cos w‖ ≤ Real.exp |w.im| :=
    (Complex.norm_cos_le_cosh_im w).trans (real_cosh_le_exp_abs w.im)
  have hsinc : ‖Complex.sinc w‖ ≤ Real.exp |w.im| := norm_sinc_le_exp_abs_im w
  have h2 : ‖Complex.cos w‖ + |a| * ‖w‖ * ‖Complex.sinc w‖ ≤
      (1 + |a| * ‖w‖) * Real.exp |w.im| := by
    have hnonneg : 0 ≤ |a| * ‖w‖ := by positivity
    nlinarith
  have h3 : 1 + |a| * ‖w‖ ≤ Real.exp (|a| * ‖w‖) := by
    linarith [Real.add_one_le_exp (|a| * ‖w‖)]
  have h4 : Real.exp |w.im| ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.mpr (Complex.abs_im_le_norm w)
  calc
    ‖Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w‖
        ≤ (1 + |a| * ‖w‖) * Real.exp |w.im| := h1.trans h2
    _ ≤ Real.exp (|a| * ‖w‖) * Real.exp ‖w‖ :=
        mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((|a| + 1) * ‖w‖) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Second-order Taylor remainder estimate
$\|(\cos w + i a \sin w) - e^{i a w}\| \le C(|a|, R) \|w\|^2$ for $\|w\| \le R$. -/
theorem norm_cos_add_I_mul_sin_sub_exp_le (a : ℝ) {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w) -
      Complex.exp (Complex.I * (a : ℂ) * w)‖ ≤
      (Real.cosh R + |a| * Real.cosh R + |a| ^ 2 * Real.exp (|a| * R)) * ‖w‖ ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  let f : ℂ → ℂ := fun u ↦
    Complex.cos u + Complex.I * (a : ℂ) * Complex.sin u - Complex.exp (Complex.I * (a : ℂ) * u)
  let f' : ℂ → ℂ := fun u ↦
    -Complex.sin u + Complex.I * (a : ℂ) * Complex.cos u -
      Complex.I * (a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * u)
  let f'' : ℂ → ℂ := fun u ↦
    -Complex.cos u - Complex.I * (a : ℂ) * Complex.sin u -
      (Complex.I * (a : ℂ)) ^ 2 * Complex.exp (Complex.I * (a : ℂ) * u)
  have hf_deriv : ∀ u : ℂ, HasDerivAt f (f' u) u := by
    intro u
    have h1 := Complex.hasDerivAt_cos u
    have h2 := (Complex.hasDerivAt_sin u).const_mul (Complex.I * (a : ℂ))
    have h3 : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * (a : ℂ) * z))
        (Complex.I * (a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * u)) u := by
      have hl : HasDerivAt (fun z : ℂ ↦ Complex.I * (a : ℂ) * z) (Complex.I * (a : ℂ)) u := by
        simpa using (hasDerivAt_id u).const_mul (Complex.I * (a : ℂ))
      simpa [mul_comm] using hl.cexp
    convert (h1.add h2).sub h3 using 1
  have hf'_deriv : ∀ u : ℂ, HasDerivAt f' (f'' u) u := by
    intro u
    have h1 := (Complex.hasDerivAt_sin u).neg
    have h2 := (Complex.hasDerivAt_cos u).const_mul (Complex.I * (a : ℂ))
    have h3 : HasDerivAt (fun z : ℂ ↦ Complex.I * (a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * z))
        ((Complex.I * (a : ℂ)) ^ 2 * Complex.exp (Complex.I * (a : ℂ) * u)) u := by
      have hl : HasDerivAt (fun z : ℂ ↦ Complex.I * (a : ℂ) * z) (Complex.I * (a : ℂ)) u := by
        simpa using (hasDerivAt_id u).const_mul (Complex.I * (a : ℂ))
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using
        (hl.cexp).const_mul (Complex.I * (a : ℂ))
    convert (h1.add h2).sub h3 using 1
    dsimp [f'']
    ring
  let M₂ : ℝ := Real.cosh R + |a| * Real.cosh R + |a| ^ 2 * Real.exp (|a| * R)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hf''_bound : ∀ u : ℂ, ‖u‖ ≤ R → ‖f'' u‖ ≤ M₂ := by
    intro u hu
    have him : |u.im| ≤ |R| := (Complex.abs_im_le_norm u).trans (hu.trans (le_abs_self R))
    have hcosh : Real.cosh u.im ≤ Real.cosh R := Real.cosh_le_cosh.mpr him
    have hexp : ‖Complex.exp (Complex.I * (a : ℂ) * u)‖ ≤ Real.exp (|a| * R) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        (Complex.I * (a : ℂ) * u).re ≤ ‖Complex.I * (a : ℂ) * u‖ := Complex.re_le_norm _
        _ = |a| * ‖u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |a| * R := by gcongr
    calc
      ‖f'' u‖ ≤ ‖-Complex.cos u - Complex.I * (a : ℂ) * Complex.sin u‖ +
          ‖(Complex.I * (a : ℂ)) ^ 2 * Complex.exp (Complex.I * (a : ℂ) * u)‖ := norm_sub_le _ _
      _ ≤ ‖-Complex.cos u‖ + ‖Complex.I * (a : ℂ) * Complex.sin u‖ +
          ‖(Complex.I * (a : ℂ)) ^ 2‖ * ‖Complex.exp (Complex.I * (a : ℂ) * u)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact (norm_mul _ _).le
      _ = ‖Complex.cos u‖ + |a| * ‖Complex.sin u‖ +
          |a| ^ 2 * ‖Complex.exp (Complex.I * (a : ℂ) * u)‖ := by
          rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.cosh R + |a| * Real.cosh R + |a| ^ 2 * Real.exp (|a| * R) := by
          have hc := (Complex.norm_cos_le_cosh_im u).trans hcosh
          have hs := (Complex.norm_sin_le_cosh_im u).trans hcosh
          gcongr
  have hf'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' ((t : ℂ) * w)‖ ≤ M₂ * ‖w‖ := by
    intro t ht
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := fun s : ℝ ↦ f' ((s : ℂ) * w))
      (f' := fun s : ℝ ↦ f'' ((s : ℂ) * w) * w)
      (fun s _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) w s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
        exact (hf'_deriv ((s : ℂ) * w)).comp s hlin)
      ((by fun_prop : Continuous fun s : ℝ ↦ f'' ((s : ℂ) * w) * w).intervalIntegrable 0 t)
    have hf'0 : f' 0 = 0 := by simp [f']
    rw [Complex.ofReal_zero, zero_mul, hf'0, sub_zero] at hftc1
    rw [← hftc1]
    have hsub_bound : ∀ s ∈ uIoc (0 : ℝ) t, ‖f'' ((s : ℂ) * w) * w‖ ≤ M₂ * ‖w‖ := by
      intro s hs
      rw [uIoc_of_le ht.1, mem_Ioc] at hs
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right (hf''_bound _ ?_) (norm_nonneg w)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      calc
        s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hs.2.trans ht.2) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ ≤ R := hw
    calc
      ‖∫ s in (0 : ℝ)..t, f'' ((s : ℂ) * w) * w‖ ≤ (M₂ * ‖w‖) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hsub_bound
      _ = (M₂ * ‖w‖) * t := by rw [sub_zero, abs_of_nonneg ht.1]
      _ ≤ (M₂ * ‖w‖) * 1 := by gcongr; exact ht.2
      _ = M₂ * ‖w‖ := mul_one _
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ f ((s : ℂ) * w))
    (f' := fun s : ℝ ↦ f' ((s : ℂ) * w) * w)
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * w) w s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      exact (hf_deriv ((s : ℂ) * w)).comp s hlin)
    ((by fun_prop : Continuous fun s : ℝ ↦ f' ((s : ℂ) * w) * w).intervalIntegrable 0 1)
  have hf0 : f 0 = 0 := by simp [f]
  rw [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0, sub_zero] at hftc2
  change ‖f w‖ ≤ M₂ * ‖w‖ ^ 2
  rw [← hftc2]
  have hint2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M₂ * ‖w‖ * ‖w‖) (fun s hs ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), mem_Ioc] at hs
      rw [norm_mul (f' ((s : ℂ) * w)) w]
      exact mul_le_mul_of_nonneg_right (hf'_bound s ⟨hs.1.le, hs.2⟩) (norm_nonneg w))
  have hdiff1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [hdiff1, mul_one] at hint2
  calc
    ‖∫ s in (0 : ℝ)..1, f' ((s : ℂ) * w) * w‖ ≤ M₂ * ‖w‖ * ‖w‖ := hint2
    _ = M₂ * ‖w‖ ^ 2 := by ring

/-- Line-segment exponential difference bound: for any $z_1, z_2 \in \mathbb{C}$,
$\|e^{z_1} - e^{z_2}\| \le e^{\max(\mathrm{Re} z_1, \mathrm{Re} z_2)} \|z_1 - z_2\|$. -/
theorem norm_exp_sub_exp_le (z₁ z₂ : ℂ) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Real.exp (max z₁.re z₂.re) * ‖z₁ - z₂‖ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ ↦ Complex.exp (z₂ + (s : ℂ) * (z₁ - z₂)))
    (f' := fun s : ℝ ↦ (z₁ - z₂) * Complex.exp (z₂ + (s : ℂ) * (z₁ - z₂)))
    (fun s _ ↦ by
      have hl : HasDerivAt (fun r : ℝ ↦ z₂ + (r : ℂ) * (z₁ - z₂)) (z₁ - z₂) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z₁ - z₂)).const_add z₂
      simpa [mul_comm] using hl.cexp)
    ((by fun_prop : Continuous fun s : ℝ ↦
      (z₁ - z₂) * Complex.exp (z₂ + (s : ℂ) * (z₁ - z₂))).intervalIntegrable 0 1)
  have h1 : z₂ + ((1 : ℝ) : ℂ) * (z₁ - z₂) = z₁ := by push_cast; ring
  have h0 : z₂ + ((0 : ℝ) : ℂ) * (z₁ - z₂) = z₂ := by push_cast; ring
  rw [h1, h0] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ uIoc (0 : ℝ) 1,
      ‖(z₁ - z₂) * Complex.exp (z₂ + (s : ℂ) * (z₁ - z₂))‖ ≤
        Real.exp (max z₁.re z₂.re) * ‖z₁ - z₂‖ := by
    intro s hs
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), mem_Ioc] at hs
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (z₂ + (s : ℂ) * (z₁ - z₂)).re = (1 - s) * z₂.re + s * z₁.re := by
      simp [Complex.add_re, Complex.sub_re]
      ring
    rw [hre]
    have hz₁ : z₁.re ≤ max z₁.re z₂.re := le_max_left _ _
    have hz₂ : z₂.re ≤ max z₁.re z₂.re := le_max_right _ _
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    nlinarith [hs.1.le]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hdiff : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [hdiff, mul_one] at hint
  exact hint

/-- Finite product perturbation estimate over `Fin m`. -/
theorem norm_prod_fin_sub_prod_fin_le :
    ∀ (m : ℕ) (u v : Fin m → ℂ) {B δ : ℝ}, 1 ≤ B → 0 ≤ δ →
      (∀ k, ‖u k‖ ≤ B) → (∀ k, ‖v k‖ ≤ B) → (∀ k, ‖u k - v k‖ ≤ δ) →
      ‖∏ k : Fin m, u k - ∏ k : Fin m, v k‖ ≤ (m : ℝ) * B ^ m * δ := by
  intro m
  induction m with
  | zero =>
    intro u v B δ _ _ _ _ _
    simp
  | succ m ih =>
    intro u v B δ hB hδ hu hv huv
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : u 0 * (∏ i : Fin m, u i.succ) - v 0 * (∏ i : Fin m, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin m, u i.succ) +
          v 0 * (∏ i : Fin m, u i.succ - ∏ i : Fin m, v i.succ) := by
      ring
    have hpu : ‖∏ i : Fin m, u i.succ‖ ≤ B ^ m := by
      calc
        ‖∏ i : Fin m, u i.succ‖ ≤ ∏ i : Fin m, ‖u i.succ‖ :=
          Finset.norm_prod_le Finset.univ (fun i : Fin m ↦ u i.succ)
        _ ≤ ∏ _i : Fin m, B := by
          gcongr
          exact hu (Fin.succ _)
        _ = B ^ m := by simp
    have hih := ih (fun i ↦ u i.succ) (fun i ↦ v i.succ) hB hδ
      (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) (fun i ↦ huv i.succ)
    have hB_nn : 0 ≤ B := zero_le_one.trans hB
    rw [hsplit]
    calc
      ‖(u 0 - v 0) * (∏ i : Fin m, u i.succ) +
          v 0 * (∏ i : Fin m, u i.succ - ∏ i : Fin m, v i.succ)‖
          ≤ ‖(u 0 - v 0) * (∏ i : Fin m, u i.succ)‖ +
              ‖v 0 * (∏ i : Fin m, u i.succ - ∏ i : Fin m, v i.succ)‖ := norm_add_le _ _
      _ = ‖u 0 - v 0‖ * ‖∏ i : Fin m, u i.succ‖ +
            ‖v 0‖ * ‖∏ i : Fin m, u i.succ - ∏ i : Fin m, v i.succ‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ δ * B ^ m + B * ((m : ℝ) * B ^ m * δ) := by
          gcongr
          · exact huv 0
          · exact hv 0
      _ = δ * B ^ m + (m : ℝ) * B ^ (m + 1) * δ := by
          rw [pow_succ]
          ring
      _ ≤ δ * B ^ (m + 1) + (m : ℝ) * B ^ (m + 1) * δ := by
          have hpow : B ^ m ≤ B ^ (m + 1) := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg hB_nn m) hB
          gcongr
      _ = ((m + 1 : ℕ) : ℝ) * B ^ (m + 1) * δ := by push_cast; ring

/-! ### 2. Superoscillation of Regular Sequences -/

/-- For any null offset sequence $\boldsymbol{\epsilon} \in [0, 1)^{\mathbb{N}^*}$, the regular
sequence $\{T_{n+1}^{\boldsymbol{\epsilon}}[\lambda] : \lambda \in \mathbb{R}\}$ is
superoscillating on $U = \mathbb{R}$ with $g(\lambda) = \lambda$ and $C(\lambda) = 1$. -/
theorem regularTrigPoly_isSuperoscillating {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    IsSuperoscillating univ univ (regularFreqArray hε.1) regularCoeff := by
  refine ⟨⟨isOpen_univ, fun n ν ↦ (continuous_regularCoeff n ν).continuousOn⟩,
    isOpen_univ, univ_nonempty, fun a ↦ (a : ℂ), fun _ ↦ (1 : ℝ),
    Complex.continuous_ofReal.continuousOn, continuous_const.continuousOn, ?_, ?_, ?_⟩
  · have hV : {a ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(a : ℂ)‖} = {a : ℝ | 1 < |a|} := by
      ext a
      simp [Real.norm_eq_abs]
    rw [hV]
    exact isOpen_lt continuous_const continuous_abs
  · refine ⟨2, mem_univ _, one_ne_zero, ?_⟩
    simp
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_univ.prod isOpen_univ)]
    intro K _ hK
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    let M : ℝ := max M₀ 1
    have hM_ge1 : 1 ≤ M := le_max_right M₀ 1
    have hK_bound : ∀ p ∈ K, |p.1| ≤ M ∧ |p.2| ≤ M := by
      intro p hp
      have hp_norm := (hM₀ p hp).trans (le_max_left M₀ 1)
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp_norm
      exact hp_norm
    let B : ℝ := Real.exp ((M + 1) * M)
    let C₂ : ℝ := Real.cosh M + M * Real.cosh M + M ^ 2 * Real.exp (M * M)
    have hC₂_nn : 0 ≤ C₂ := by positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h_eps : ∀ᶠ n in atTop, (M + 1) * M * ε n < δ / 2 := by
      have ht := hε.2.const_mul ((M + 1) * M)
      rw [mul_zero] at ht
      exact (tendsto_order.mp ht).2 (δ / 2) (half_pos hδ)
    have h_inv : ∀ᶠ n in atTop, B * C₂ * M ^ 2 / ((n + 1 : ℕ) : ℝ) < δ / 2 := by
      have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact (tendsto_order.mp (tendsto_const_nhds.div_atTop ht)).2 (δ / 2) (half_pos hδ)
    filter_upwards [h_eps, h_inv] with n hn_eps hn_inv p hp
    rw [dist_eq_norm, norm_sub_rev]
    have ha : |p.1| ≤ M := (hK_bound p hp).1
    have hx : |p.2| ≤ M := (hK_bound p hp).2
    have hgen : genTrigPoly (regularFreqArray hε.1) regularCoeff n p.1 p.2 =
        regularTrigPoly ε n p.1 p.2 := rfl
    rw [hgen, regularTrigPoly_eq_mul_pow, Complex.ofReal_one, one_mul]
    set N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    set w : ℂ := (p.2 : ℂ) * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)
    have h1m_nn : 0 ≤ 1 - ε n := sub_nonneg.mpr (hε.1 n).2.le
    have h1m_le : 1 - ε n ≤ 1 := by linarith [(hε.1 n).1]
    have hw_norm : ‖w‖ ≤ M / (N : ℝ) := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1m_nn]
      gcongr
      calc
        |p.2| * (1 - ε n) ≤ M * 1 := mul_le_mul hx h1m_le h1m_nn (zero_le_one.trans hM_ge1)
        _ = M := mul_one M
    have hw_le_M : ‖w‖ ≤ M := hw_norm.trans (div_le_self (zero_le_one.trans hM_ge1)
      (by exact_mod_cast Nat.le_add_left 1 n))
    let Bstep : ℝ := Real.exp ((M + 1) * M / (N : ℝ))
    have hBstep_ge1 : 1 ≤ Bstep := Real.one_le_exp (by positivity)
    have hBstep_pow : Bstep ^ N = B := by
      dsimp [Bstep, B]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [ne_of_gt hN_pos]
    let u : Fin N → ℂ := fun _ ↦ Complex.cos w + Complex.I * (p.1 : ℂ) * Complex.sin w
    let v : Fin N → ℂ := fun _ ↦ Complex.exp (Complex.I * (p.1 : ℂ) * w)
    have hu_bound : ∀ k : Fin N, ‖u k‖ ≤ Bstep := fun _ ↦ by
      refine (norm_cos_add_I_mul_sin_le_exp p.1 w).trans (Real.exp_le_exp.mpr ?_)
      calc
        (|p.1| + 1) * ‖w‖ ≤ (M + 1) * (M / (N : ℝ)) := by gcongr
        _ = (M + 1) * M / (N : ℝ) := by ring
    have hv_bound : ∀ k : Fin N, ‖v k‖ ≤ Bstep := fun _ ↦ by
      dsimp [v]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc
        (Complex.I * (p.1 : ℂ) * w).re ≤ ‖Complex.I * (p.1 : ℂ) * w‖ := Complex.re_le_norm _
        _ = |p.1| * ‖w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (M + 1) * (M / (N : ℝ)) := by
            calc
              |p.1| * ‖w‖ ≤ M * (M / (N : ℝ)) := mul_le_mul ha hw_norm (norm_nonneg w)
                (zero_le_one.trans hM_ge1)
              _ ≤ (M + 1) * (M / (N : ℝ)) := by gcongr; linarith
        _ = (M + 1) * M / (N : ℝ) := by ring
    have huv_bound : ∀ k : Fin N, ‖u k - v k‖ ≤ C₂ * (M / (N : ℝ)) ^ 2 := fun _ ↦ by
      refine (norm_cos_add_I_mul_sin_sub_exp_le p.1 hw_le_M).trans ?_
      have hM₂ : Real.cosh M + |p.1| * Real.cosh M + |p.1| ^ 2 * Real.exp (|p.1| * M) ≤ C₂ := by
        dsimp [C₂]
        gcongr
      exact mul_le_mul hM₂ (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (sq_nonneg _) hC₂_nn
    have hprod := norm_prod_fin_sub_prod_fin_le N u v hBstep_ge1 (by positivity)
      hu_bound hv_bound huv_bound
    have hprod_u : (∏ _k : Fin N, u _k) = (u 0) ^ N := by
      dsimp [u]
      simp
    have hprod_v : (∏ _k : Fin N, v _k) =
        Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ) * ((1 - ε n : ℝ) : ℂ)) := by
      simp only [v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
      congr 1
      dsimp [w]
      field_simp [hN_ne]
    rw [hprod_u, hprod_v, hBstep_pow] at hprod
    have hprod_simpl : (N : ℝ) * B * (C₂ * (M / (N : ℝ)) ^ 2) = B * C₂ * M ^ 2 / (N : ℝ) := by
      field_simp [ne_of_gt hN_pos]
    rw [hprod_simpl] at hprod
    have hphase : ‖Complex.exp (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ))).re = 0 := by simp [Complex.mul_re]
      rw [hre, Real.exp_zero]
    let z₁ : ℂ := -(Complex.I * (ε n : ℂ) * (p.2 : ℂ)) +
      Complex.I * (p.1 : ℂ) * (p.2 : ℂ) * ((1 - ε n : ℝ) : ℂ)
    let z₂ : ℂ := Complex.I * (p.1 : ℂ) * (p.2 : ℂ)
    have hre1 : z₁.re ≤ 0 := by
      dsimp [z₁]
      simp [Complex.sub_re, Complex.mul_re]
    have hre2 : z₂.re ≤ 0 := by
      dsimp [z₂]
      simp [Complex.mul_re]
    have hexp_diff : ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ (M + 1) * M * ε n := by
      refine (norm_exp_sub_exp_le z₁ z₂).trans ?_
      have hmax_le : Real.exp (max z₁.re z₂.re) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (max_le hre1 hre2)
      refine (mul_le_mul_of_nonneg_right hmax_le (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hdiff : z₁ - z₂ =
          -(Complex.I * ((ε n : ℝ) : ℂ) * (((p.1 + 1 : ℝ) : ℂ) * (p.2 : ℂ))) := by
        dsimp [z₁, z₂]
        push_cast
        ring
      rw [hdiff, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hε.1 n).1]
      have hp1 : |p.1 + 1| ≤ M + 1 := (abs_add_le p.1 1).trans (by norm_num; linarith)
      calc
        ε n * (|p.1 + 1| * |p.2|) ≤ ε n * ((M + 1) * M) := by
          gcongr
          exact (hε.1 n).1
        _ = (M + 1) * M * ε n := by ring
    have hsplit : Complex.exp (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ))) * (u 0) ^ N -
        Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) =
        Complex.exp (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ))) *
          ((u 0) ^ N - Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ) * ((1 - ε n : ℝ) : ℂ))) +
        (Complex.exp z₁ - Complex.exp z₂) := by
      dsimp [z₁, z₂]
      rw [Complex.exp_add]
      ring
    calc
      ‖Complex.exp (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ))) * (u 0) ^ N -
          Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))‖
          ≤ ‖Complex.exp (-(Complex.I * (ε n : ℂ) * (p.2 : ℂ)))‖ *
              ‖(u 0) ^ N - Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ) * ((1 - ε n : ℝ) : ℂ))‖ +
              ‖Complex.exp z₁ - Complex.exp z₂‖ := by
            rw [hsplit]
            exact (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 * (B * C₂ * M ^ 2 / (N : ℝ)) + (M + 1) * M * ε n := by
            rw [hphase]
            gcongr
      _ < δ / 2 + δ / 2 := by
            rw [one_mul]
            exact add_lt_add hn_inv hn_eps
      _ = δ := add_halves δ

end Papers.arxiv_2312_05089
