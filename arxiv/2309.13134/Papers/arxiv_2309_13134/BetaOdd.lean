module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomi Tanabe, Nawapan Wattanawanichkul, "An
   Alternative Approach to Computing $\beta(2k+1)$", arXiv:2309.13134,
   https://arxiv.org/abs/2309.13134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_13134.DirichletBeta
public import Papers.arxiv_2309_13134.EulerProperties

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2309_13134.SmoothQuotient

/-!
# Computing $\beta(2k+1)$ via Euler Polynomials and Telescoping Series

This module formalizes Section 3 and Theorem 1 of Tanabe and Wattanawanichkul
(`arXiv:2309.13134v1`), deriving the special-value formula for the Dirichlet $\beta$-function at
every positive odd integer $2k + 1$ ($k \in \mathbb{N}$):
$$\beta(2k + 1) = (-1)^{k + 1} \left(\frac{\pi}{2}\right)^{2k + 1}
  \frac{B_{2k + 1, \chi_4}}{(2k + 1)!}.$$

## Main declarations

- `auxIntegralI`, `auxIntegralI_zero`, `auxIntegralI_succ`, `auxIntegralI_eq`: the auxiliary
  integral $I(k, m) = \int_0^{1/2} E_{2k}(t) \sin((2m+1)\pi t)\,\mathrm{d}t$, its recurrence, and
  its closed form $\frac{(-1)^k (2k)!}{((2m+1)\pi)^{2k+1}}$
- `tendsto_sum_auxIntegralI`: partial-sum convergence
  $\sum_{m=0}^N (-1)^m I(k, m) \to \frac{(-1)^k (2k)!}{\pi^{2k+1}} \beta_{\mathbb{R}}(2k+1)$
- `modEulerFun`, `auxIntegralIStar`, `auxIntegralI_eq_auxIntegralIStar_add`,
  `sum_auxIntegralI_eq_sum_auxIntegralIStar_add`, `tendsto_sum_auxIntegralIStar_eq_zero`:
  modified integrand $E^*_{2k}(t) = E_{2k}(t) - \frac{E_{2k}}{2^{2k}} \sin(\pi t)$ and vanishing
  of $\sum_{m=0}^\infty (-1)^m I^*(k, m)$ via telescoping sine sums and integration by parts
- `dirichletBetaReal_two_mul_add_one`: real Euler-number evaluation
  $\beta_{\mathbb{R}}(2k + 1) = \frac{(-1)^k \pi^{2k + 1}}{2^{2k + 2} (2k)!} E_{2k}$
- `dirichletBeta_two_mul_add_one`, `dirichletLFunction_two_mul_add_one_of_mod_four`: Theorem 1
  evaluating $\beta(2k + 1)$ and $L(2k + 1, \chi)$ for any primitive character $\chi$ modulo $4$

## Source correspondence

- `main.tex`, Section 3, Eq., Eq., Eq.:
  `auxIntegralI`, `auxIntegralI_zero`, `auxIntegralI_succ`, `auxIntegralI_eq`,
  `tendsto_sum_auxIntegralI`
- `main.tex`, Section 3, Eq., Eq., Eq.,
  Eq.: `modEulerFun`, `auxIntegralIStar`,
  `auxIntegralI_eq_auxIntegralIStar_add`, `sum_auxIntegralI_eq_sum_auxIntegralIStar_add`,
  `tendsto_sum_auxIntegralIStar_eq_zero`
- `main.tex`, Section 1, Theorem 1 (`\label{thm:beta_odd}`, Eq.
  `\label{eq:thm_beta_odd}`): `dirichletBetaReal_two_mul_add_one`, `dirichletBeta_two_mul_add_one`,
  `dirichletLFunction_two_mul_add_one_of_mod_four`

## Formalization Notes

In Section 3, `arXiv:2309.13134v1` writes $(-1)^{N-1}$ in front of the
residual integral whereas `sum_neg_one_pow_sin_two_mul_add_one` produces $(-1)^N$;
`tendsto_sum_auxIntegralIStar_eq_zero` uses the exact identity and obtains the same limit $0$.
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Complex Filter Finset MeasureTheory Set Topology
open scoped Interval Real

private lemma cos_odd_pi_div_two (m : ℕ) :
    Real.cos ((2 * m + 1) * Real.pi * (1 / 2)) = 0 := by
  have harg : (2 * (m : ℝ) + 1) * Real.pi * (1 / 2) = (m : ℝ) * Real.pi + Real.pi / 2 := by
    ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
  ring

private lemma integral_mul_sin_eq {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (F' t) t)
    (hF' : IntervalIntegrable F' volume 0 (1 / 2)) {c : ℝ} (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(1 / 2), F t * Real.sin (c * t)) =
      (F 0 - F (1 / 2) * Real.cos (c * (1 / 2))) / c +
        (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.cos (c * t)) / c := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / c) (Real.sin (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).cos.neg.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.sin (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (c * t)).intervalIntegrable 0 (1 / 2)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv hF' hv'
  simp only [mul_zero, Real.cos_zero] at parts
  have hint : (∫ t in (0 : ℝ)..(1 / 2), F' t * (-Real.cos (c * t) / c)) =
      -(∫ t in (0 : ℝ)..(1 / 2), F' t * Real.cos (c * t)) / c := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [parts, hint]
  field_simp [hc]
  ring

private lemma integral_mul_cos_eq {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (F' t) t)
    (hF' : IntervalIntegrable F' volume 0 (1 / 2)) {c : ℝ} (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(1 / 2), F t * Real.cos (c * t)) =
      (F (1 / 2) * Real.sin (c * (1 / 2))) / c -
        (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.sin (c * t)) / c := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).sin.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).intervalIntegrable 0 (1 / 2)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv hF' hv'
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero] at parts
  have hint : (∫ t in (0 : ℝ)..(1 / 2), F' t * (Real.sin (c * t) / c)) =
      (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.sin (c * t)) / c := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [parts, hint]
  ring

/-- Auxiliary integral $I(k, m) = \int_0^{1/2} E_{2k}(t) \sin((2m+1)\pi t)\,\mathrm{d}t$ for
nonnegative integers $k, m \in \mathbb{N}$. -/
noncomputable def auxIntegralI (k m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k) t * Real.sin ((2 * m + 1) * Real.pi * t)

/-- Definitional formula for `auxIntegralI`. -/
theorem auxIntegralI_def (k m : ℕ) :
    auxIntegralI k m =
      ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k) t * Real.sin ((2 * m + 1) * Real.pi * t) :=
  rfl

/-- Base value $I(0, m) = \frac{1}{(2m + 1)\pi}$ for all $m \in \mathbb{N}$. -/
@[simp]
theorem auxIntegralI_zero (m : ℕ) :
    auxIntegralI 0 m = 1 / ((2 * m + 1) * Real.pi) := by
  rw [auxIntegralI_def]
  simp only [mul_zero, eulerFun_zero, one_mul]
  set c : ℝ := (2 * m + 1) * Real.pi
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / c) (Real.sin (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).cos.neg.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (c * t)).intervalIntegrable 0 (1 / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    cos_odd_pi_div_two m, mul_zero, Real.cos_zero]
  ring

/-- Recurrence relation $I(k + 1, m) = -\frac{(2k + 2)(2k + 1)}{((2m + 1)\pi)^2} I(k, m)$
obtained by integrating by parts twice. -/
theorem auxIntegralI_succ (k m : ℕ) :
    auxIntegralI (k + 1) m =
      -((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) / (((2 * m + 1) * Real.pi) ^ 2) *
        auxIntegralI k m := by
  rw [auxIntegralI_def (k + 1) m, auxIntegralI_def k m]
  set c : ℝ := (2 * m + 1) * Real.pi
  have hc : c ≠ 0 := by positivity
  have hF1 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (eulerFun (2 * (k + 1)))
        (((2 * (k + 1) : ℕ) : ℝ) * eulerFun (2 * k + 1) t) t := by
    intro t _
    simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
      hasDerivAt_eulerFun (by omega : 1 ≤ 2 * (k + 1)) t
  have hF1' : IntervalIntegrable
      (fun t : ℝ ↦ ((2 * (k + 1) : ℕ) : ℝ) * eulerFun (2 * k + 1) t) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_eulerFun (2 * k + 1))).intervalIntegrable 0 (1 / 2)
  have step1 := integral_mul_sin_eq hF1 hF1' hc
  have h0 : eulerFun (2 * (k + 1)) 0 = 0 := eulerFun_two_mul_zero (by omega : 1 ≤ k + 1)
  have hcos : Real.cos (c * (1 / 2)) = 0 := cos_odd_pi_div_two m
  rw [h0, hcos, mul_zero, sub_zero, zero_div, zero_add] at step1
  have hF2 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (eulerFun (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * eulerFun (2 * k) t) t := by
    intro t _
    simpa using hasDerivAt_eulerFun_succ (2 * k) t
  have hF2' : IntervalIntegrable
      (fun t : ℝ ↦ ((2 * k + 1 : ℕ) : ℝ) * eulerFun (2 * k) t) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_eulerFun (2 * k))).intervalIntegrable 0 (1 / 2)
  have step2 := integral_mul_cos_eq hF2 hF2' hc
  rw [eulerFun_two_mul_add_one_half k, zero_mul, zero_div, zero_sub] at step2
  have hint1 :
      (∫ t in (0 : ℝ)..(1 / 2),
        ((2 * (k + 1) : ℕ) : ℝ) * eulerFun (2 * k + 1) t * Real.cos (c * t)) =
      ((2 * (k + 1) : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k + 1) t * Real.cos (c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hint2 :
      (∫ t in (0 : ℝ)..(1 / 2),
        ((2 * k + 1 : ℕ) : ℝ) * eulerFun (2 * k) t * Real.sin (c * t)) =
      ((2 * k + 1 : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k) t * Real.sin (c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [step1, hint1, step2, hint2]
  push_cast
  field_simp [hc]

/-- Closed-form evaluation $I(k, m) = \frac{(-1)^k (2k)!}{((2m + 1)\pi)^{2k + 1}}$ for all
$k, m \in \mathbb{N}$. -/
theorem auxIntegralI_eq (k m : ℕ) :
    auxIntegralI k m =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / ((2 * m + 1) * Real.pi) ^ (2 * k + 1) := by
  induction k with
  | zero =>
    simp [auxIntegralI_zero]
  | succ k ih =>
    rw [auxIntegralI_succ, ih]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hc : ((2 * (m : ℝ) + 1) * Real.pi) ≠ 0 := by positivity
    rw [hfac, pow_succ', show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      pow_add ((2 * (m : ℝ) + 1) * Real.pi) (2 * k + 1) 2]
    field_simp [hc]
    ring

/-- Partial-sum convergence relating $\sum_{m=0}^N (-1)^m I(k, m)$ to $\beta_{\mathbb{R}}(2k + 1)$
for every $k \in \mathbb{N}$. -/
theorem tendsto_sum_auxIntegralI (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralI k m)
      atTop
      (𝓝 ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1) *
        dirichletBetaReal (2 * k + 1))) := by
  have hs : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hlim := (tendsto_sum_dirichletBetaReal hs).const_mul
    ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1))
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [auxIntegralI_eq k m, mul_pow, ← hcast, Real.rpow_natCast]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi, hm]

/-- Modified Euler integrand $E^*_{2k}(t) = E_{2k}(t) - \frac{E_{2k}}{2^{2k}} \sin(\pi t)$. -/
noncomputable def modEulerFun (k : ℕ) (t : ℝ) : ℝ :=
  eulerFun (2 * k) t - (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.sin (Real.pi * t)

/-- Definitional formula for `modEulerFun`. -/
theorem modEulerFun_def (k : ℕ) (t : ℝ) :
    modEulerFun k t =
      eulerFun (2 * k) t -
        (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.sin (Real.pi * t) :=
  rfl

/-- Modified auxiliary integral
$I^*(k, m) = \int_0^{1/2} E^*_{2k}(t) \sin((2m+1)\pi t)\,\mathrm{d}t$. -/
noncomputable def auxIntegralIStar (k m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 / 2), modEulerFun k t * Real.sin ((2 * m + 1) * Real.pi * t)

/-- Definitional formula for `auxIntegralIStar`. -/
theorem auxIntegralIStar_def (k m : ℕ) :
    auxIntegralIStar k m =
      ∫ t in (0 : ℝ)..(1 / 2), modEulerFun k t * Real.sin ((2 * m + 1) * Real.pi * t) :=
  rfl

private lemma integral_sin_pi_mul_sin_odd (m : ℕ) :
    (∫ t in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * t) * Real.sin ((2 * m + 1) * Real.pi * t)) =
      if m = 0 then 1 / 4 else 0 := by
  have htrig : ∀ t : ℝ,
      Real.sin (Real.pi * t) * Real.sin ((2 * m + 1) * Real.pi * t) =
        (Real.cos (2 * m * Real.pi * t) - Real.cos ((2 * m + 2) * Real.pi * t)) / 2 := by
    intro t
    have hc1 := Real.cos_sub ((2 * m + 1) * Real.pi * t) (Real.pi * t)
    have hc2 := Real.cos_add ((2 * m + 1) * Real.pi * t) (Real.pi * t)
    have ha1 : (2 * (m : ℝ) + 1) * Real.pi * t - Real.pi * t = 2 * (m : ℝ) * Real.pi * t := by
      ring
    have ha2 : (2 * (m : ℝ) + 1) * Real.pi * t + Real.pi * t =
        (2 * (m : ℝ) + 2) * Real.pi * t := by
      ring
    rw [ha1] at hc1
    rw [ha2] at hc2
    linarith
  simp_rw [htrig]
  rcases m with _ | m
  · simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, zero_add]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * Real.pi * t) / (4 * Real.pi))
          ((1 - Real.cos (2 * Real.pi * t)) / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (4 * Real.pi))
          (Real.cos (2 * Real.pi * t) / 2) t := by
        refine (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin.div_const
          (4 * Real.pi)).congr_deriv ?_
        simp only [id_eq]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (1 - Real.cos (2 * Real.pi * t)) / 2) volume 0 (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - Real.cos (2 * Real.pi * t)) / 2).intervalIntegrable
        0 (1 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    rw [hsin]
    norm_num
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    set a : ℝ := 2 * (m + 1 : ℕ) * Real.pi
    set b : ℝ := (2 * (m + 1 : ℕ) + 2) * Real.pi
    have ha : a ≠ 0 := by positivity
    have hb : b ≠ 0 := by positivity
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / (2 * a) - Real.sin (b * t) / (2 * b))
          ((Real.cos (2 * (m + 1 : ℕ) * Real.pi * t) -
            Real.cos ((2 * (m + 1 : ℕ) + 2) * Real.pi * t)) / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / (2 * a))
          (Real.cos (2 * (m + 1 : ℕ) * Real.pi * t) / 2) t := by
        refine (((hasDerivAt_id t).const_mul a).sin.div_const (2 * a)).congr_deriv ?_
        simp only [id_eq, a]
        field_simp [ha]
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t) / (2 * b))
          (Real.cos ((2 * (m + 1 : ℕ) + 2) * Real.pi * t) / 2) t := by
        refine (((hasDerivAt_id t).const_mul b).sin.div_const (2 * b)).congr_deriv ?_
        simp only [id_eq, b]
        field_simp [hb]
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (Real.cos (2 * (m + 1 : ℕ) * Real.pi * t) -
          Real.cos ((2 * (m + 1 : ℕ) + 2) * Real.pi * t)) / 2) volume 0 (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (Real.cos (2 * (m + 1 : ℕ) * Real.pi * t) -
          Real.cos ((2 * (m + 1 : ℕ) + 2) * Real.pi * t)) / 2).intervalIntegrable 0 (1 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hs1 : Real.sin (a * (1 / 2)) = 0 := by
      have harg : a * (1 / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi := by dsimp [a]; push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    have hs2 : Real.sin (b * (1 / 2)) = 0 := by
      have harg : b * (1 / 2) = ((m + 2 : ℕ) : ℝ) * Real.pi := by dsimp [b]; push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    rw [hs1, hs2]
    norm_num

/-- Relation between $I(k, m)$ and $I^*(k, m)$:
$I(k, 0) = I^*(k, 0) + \frac{E_{2k}}{2^{2k + 2}}$ and $I(k, m) = I^*(k, m)$ for $m \ge 1$. -/
theorem auxIntegralI_eq_auxIntegralIStar_add (k m : ℕ) :
    auxIntegralI k m =
      auxIntegralIStar k m +
        if m = 0 then (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k + 2) else 0 := by
  rw [auxIntegralI_def, auxIntegralIStar_def]
  set c : ℝ := (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k)
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ modEulerFun k t * Real.sin ((2 * m + 1) * Real.pi * t)) volume 0 (1 / 2) :=
    (((continuous_eulerFun (2 * k)).sub (continuous_const.mul (by fun_prop))).mul
      (by fun_prop)).intervalIntegrable 0 (1 / 2)
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ c * (Real.sin (Real.pi * t) * Real.sin ((2 * m + 1) * Real.pi * t)))
      volume 0 (1 / 2) :=
    (continuous_const.mul (by fun_prop)).intervalIntegrable 0 (1 / 2)
  have hsplit :
      (∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k) t * Real.sin ((2 * m + 1) * Real.pi * t)) =
      (∫ t in (0 : ℝ)..(1 / 2),
        (modEulerFun k t * Real.sin ((2 * m + 1) * Real.pi * t) +
          c * (Real.sin (Real.pi * t) * Real.sin ((2 * m + 1) * Real.pi * t)))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [modEulerFun_def]
    dsimp [c]
    ring
  rw [hsplit, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_sin_pi_mul_sin_odd m]
  split_ifs
  · dsimp [c]
    rw [pow_add]
    ring
  · ring

/-- Partial-sum relation between $I(k, m)$ and $I^*(k, m)$: for all $k, N \in \mathbb{N}$,
$\sum_{m=0}^N (-1)^m I(k, m) = \sum_{m=0}^N (-1)^m I^*(k, m) + \frac{E_{2k}}{2^{2k + 2}}$. -/
theorem sum_auxIntegralI_eq_sum_auxIntegralIStar_add (k N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralI k m) =
      (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralIStar k m) +
        (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k + 2) := by
  simp_rw [auxIntegralI_eq_auxIntegralIStar_add k, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ']
  simp

private noncomputable def modEulerDeriv (k : ℕ) (t : ℝ) : ℝ :=
  (if k = 0 then (0 : ℝ) else ((2 * k : ℕ) : ℝ) * eulerFun (2 * k - 1) t) -
    (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi * Real.cos (Real.pi * t)

private noncomputable def modEulerSecondDeriv (k : ℕ) (t : ℝ) : ℝ :=
  (if k = 0 then (0 : ℝ)
    else ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * eulerFun (2 * k - 2) t) +
    (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi ^ 2 * Real.sin (Real.pi * t)

private lemma hasDerivAt_modEulerFun (k : ℕ) (t : ℝ) :
    HasDerivAt (modEulerFun k) (modEulerDeriv k t) t := by
  have hsin : HasDerivAt
      (fun t : ℝ ↦ (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.sin (Real.pi * t))
      ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi * Real.cos (Real.pi * t)) t := by
    refine (((hasDerivAt_id t).const_mul Real.pi).sin.const_mul
      ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k))).congr_deriv ?_
    simp only [id_eq]
    ring
  rcases k with _ | k
  · have hfun : modEulerFun 0 = fun t : ℝ ↦
        1 - (eulerNumber 0 : ℝ) / (2 : ℝ) ^ 0 * Real.sin (Real.pi * t) := by
      funext x
      simp [modEulerFun_def]
    rw [hfun]
    refine ((hasDerivAt_const t (1 : ℝ)).sub hsin).congr_deriv ?_
    simp [modEulerDeriv]
  · have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hfun : modEulerFun (k + 1) = fun t : ℝ ↦
        eulerFun (2 * (k + 1)) t -
          (eulerNumber (2 * (k + 1)) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) * Real.sin (Real.pi * t) :=
      funext (modEulerFun_def (k + 1))
    rw [hfun]
    have hE := hasDerivAt_eulerFun (by omega : 1 ≤ 2 * (k + 1)) t
    refine (hE.sub hsin).congr_deriv ?_
    simp [modEulerDeriv, hsub]

private lemma hasDerivAt_modEulerDeriv (k : ℕ) (t : ℝ) :
    HasDerivAt (modEulerDeriv k) (modEulerSecondDeriv k t) t := by
  have hcos : HasDerivAt
      (fun t : ℝ ↦
        (eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi * Real.cos (Real.pi * t))
      (-((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi ^ 2 * Real.sin (Real.pi * t)))
      t := by
    refine (((hasDerivAt_id t).const_mul Real.pi).cos.const_mul
      ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k) * Real.pi)).congr_deriv ?_
    simp only [id_eq]
    ring
  rcases k with _ | k
  · have hfun : modEulerDeriv 0 = fun t : ℝ ↦
        0 - (eulerNumber 0 : ℝ) / (2 : ℝ) ^ 0 * Real.pi * Real.cos (Real.pi * t) := by
      funext x
      simp [modEulerDeriv]
    rw [hfun]
    refine ((hasDerivAt_const t (0 : ℝ)).sub hcos).congr_deriv ?_
    simp [modEulerSecondDeriv]
  · have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsub2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have hfun : modEulerDeriv (k + 1) = fun t : ℝ ↦
        ((2 * (k + 1) : ℕ) : ℝ) * eulerFun (2 * k + 1) t -
          (eulerNumber (2 * (k + 1)) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) * Real.pi *
            Real.cos (Real.pi * t) := by
      funext x
      simp [modEulerDeriv, hsub1]
    rw [hfun]
    have hE := (hasDerivAt_eulerFun_succ (2 * k) t).const_mul ((2 * (k + 1) : ℕ) : ℝ)
    refine (hE.sub hcos).congr_deriv ?_
    simp [modEulerSecondDeriv, hsub1, hsub2]
    ring

private lemma continuous_modEulerSecondDeriv (k : ℕ) : Continuous (modEulerSecondDeriv k) := by
  rcases k with _ | k
  · have hfun : modEulerSecondDeriv 0 = fun t : ℝ ↦
        (eulerNumber 0 : ℝ) / (2 : ℝ) ^ 0 * Real.pi ^ 2 * Real.sin (Real.pi * t) := by
      funext t
      simp [modEulerSecondDeriv]
    rw [hfun]
    fun_prop
  · have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsub2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have hfun : modEulerSecondDeriv (k + 1) = fun t : ℝ ↦
        ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * eulerFun (2 * k) t +
          (eulerNumber (2 * (k + 1)) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ 2 *
            Real.sin (Real.pi * t) := by
      funext t
      simp [modEulerSecondDeriv, hsub1, hsub2]
    rw [hfun]
    fun_prop

/-- Vanishing of the modified alternating series:
$\lim_{N \to \infty} \sum_{m=0}^N (-1)^m I^*(k, m) = 0$ for every $k \in \mathbb{N}$. -/
theorem tendsto_sum_auxIntegralIStar_eq_zero (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralIStar k m)
      atTop (𝓝 0) := by
  have hF_half : modEulerFun k (1 / 2) = 0 := by
    rw [modEulerFun_def, eulerNumber_eq (2 * k),
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    have h2 : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) two_ne_zero
    field_simp [h2]
    ring
  have hF'_cont : Continuous (modEulerDeriv k) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modEulerDeriv k t).continuousAt
  obtain ⟨Q', hQ'_cont, hQ'_deriv⟩ :=
    hasDerivAt_smoothHalfQuot (hasDerivAt_modEulerDeriv k) (continuous_modEulerSecondDeriv k)
  have hRL := tendsto_neg_one_pow_integral_mul_sin hQ'_deriv hQ'_cont
  refine hRL.congr fun N ↦ ?_
  have hint_m : ∀ m ∈ Finset.range (N + 1),
      IntervalIntegrable
        (fun t : ℝ ↦ (-1 : ℝ) ^ m * (modEulerFun k t * Real.sin ((2 * m + 1) * Real.pi * t)))
        volume 0 (1 / 2) := fun m _ ↦
    (continuous_const.mul
      (((continuous_eulerFun (2 * k)).sub (continuous_const.mul (by fun_prop))).mul
        (by fun_prop))).intervalIntegrable 0 (1 / 2)
  have hsum_int :
      (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralIStar k m) =
      ∫ t in (0 : ℝ)..(1 / 2),
        modEulerFun k t *
          (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.sin ((2 * m + 1) * Real.pi * t)) := by
    simp_rw [auxIntegralIStar_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum hint_m]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hrhs_int :
      (-1 : ℝ) ^ N *
          ∫ t in (0 : ℝ)..(1 / 2),
            smoothHalfQuot (modEulerDeriv k) t * Real.sin ((2 * N + 2) * Real.pi * t) =
      ∫ t in (0 : ℝ)..(1 / 2),
        smoothHalfQuot (modEulerDeriv k) t *
          ((-1 : ℝ) ^ N * Real.sin ((2 * N + 2) * Real.pi * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hsum_int, hrhs_int]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht_ne ht
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t < 1 / 2 := lt_of_le_of_ne ht.2 ht_ne
  rw [smoothHalfQuot_eq_div (hasDerivAt_modEulerFun k) hF'_cont hF_half ht0 ht1,
    sum_neg_one_pow_sin_two_mul_add_one ht0 ht1 N]
  ring

/-- Special values of the real Dirichlet $\beta$-function at odd integers in terms of Euler numbers:
$\beta_{\mathbb{R}}(2k + 1) = \frac{(-1)^k \pi^{2k + 1}}{2^{2k + 2} (2k)!} E_{2k}$ for every
$k \in \mathbb{N}$. -/
theorem dirichletBetaReal_two_mul_add_one (k : ℕ) :
    dirichletBetaReal (2 * k + 1) =
      (-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) / ((2 : ℝ) ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) *
        (eulerNumber (2 * k) : ℝ) := by
  have hlim1 := tendsto_sum_auxIntegralI k
  have hlim2 :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralI k m)
        atTop (𝓝 ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k + 2))) := by
    have h0 := (tendsto_sum_auxIntegralIStar_eq_zero k).add_const
      ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k + 2))
    rw [zero_add] at h0
    exact h0.congr fun N ↦ (sum_auxIntegralI_eq_sum_auxIntegralIStar_add k N).symm
  have heq := tendsto_nhds_unique hlim1 hlim2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hm1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc dirichletBetaReal (2 * k + 1)
      = ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1) *
            dirichletBetaReal (2 * k + 1)) := by
          have hassoc :
              ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) *
                ((-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1) *
                  dirichletBetaReal (2 * k + 1)) =
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                ((Real.pi ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) *
                  (((2 * k).factorial : ℝ) / Real.pi ^ (2 * k + 1))) *
                dirichletBetaReal (2 * k + 1) := by ring
          rw [hassoc, hm1]
          field_simp [hpi, hfac]
    _ = ((-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) / ((2 * k).factorial : ℝ)) *
          ((eulerNumber (2 * k) : ℝ) / (2 : ℝ) ^ (2 * k + 2)) := by rw [heq]
    _ = (-1 : ℝ) ^ k * Real.pi ^ (2 * k + 1) / ((2 : ℝ) ^ (2 * k + 2) * ((2 * k).factorial : ℝ)) *
          (eulerNumber (2 * k) : ℝ) := by ring

/-- Theorem 1: for every nonnegative integer $k \in \mathbb{N}$,
$\beta(2k + 1) = (-1)^{k + 1} \left(\frac{\pi}{2}\right)^{2k + 1}
\frac{B_{2k + 1, \chi_4}}{(2k + 1)!}$. -/
theorem dirichletBeta_two_mul_add_one (k : ℕ) :
    dirichletBeta (2 * k + 1) =
      (-1 : ℂ) ^ (k + 1) * ((Real.pi : ℂ) / 2) ^ (2 * k + 1) *
        (DirichletCharacter.generalizedBernoulli dirichletChi4 (2 * k + 1) /
          (((2 * k + 1).factorial : ℕ) : ℂ)) := by
  have hrealC : (dirichletBetaReal (2 * k + 1) : ℂ) = dirichletBeta (2 * k + 1) := by
    rcases k with _ | k
    · simpa using ofReal_dirichletBetaReal_one
    · have hs : (1 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 < 2 * (k + 1) + 1)
      simpa using ofReal_dirichletBetaReal_of_one_lt hs
  have hC := congrArg Complex.ofReal (dirichletBetaReal_two_mul_add_one k)
  push_cast at hC
  rw [← hrealC, hC]
  have hE : (eulerNumber (2 * k) : ℂ) = (2 : ℂ) ^ (2 * k) * (eulerFun (2 * k) (1 / 2) : ℂ) := by
    have h := congrArg Complex.ofReal (eulerNumber_eq (2 * k))
    simpa using h
  rw [hE, eulerFun_two_mul_half k]
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_ne : 2 * (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have hfac_eq : (((2 * k + 1).factorial : ℕ) : ℂ) =
      ((2 * k + 1 : ℕ) : ℂ) * (((2 * k).factorial : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (((2 * k).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hzpow : (2 : ℂ) ^ (2 * (k : ℤ) - 1) = (2 : ℂ) ^ (2 * k) / 2 := by
    rw [zpow_sub₀ h2_ne, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_one]
  rw [hfac_eq, hzpow, div_pow, pow_succ (-1 : ℂ) k]
  push_cast
  field_simp [h2_ne, hpi_ne, hk_ne, hfac_ne]
  ring

/-- Theorem 1 stated for any primitive Dirichlet character $\chi$ of
conductor $4$ and any nonnegative integer $k \in \mathbb{N}$:
$L(2k + 1, \chi) = (-1)^{k + 1} \left(\frac{\pi}{2}\right)^{2k + 1}
\frac{B_{2k + 1, \chi}}{(2k + 1)!}$. -/
theorem dirichletLFunction_two_mul_add_one_of_mod_four {χ : DirichletCharacter ℂ 4}
    (hχ : χ.IsPrimitive) (k : ℕ) :
    χ.LFunction (2 * k + 1) =
      (-1 : ℂ) ^ (k + 1) * ((Real.pi : ℂ) / 2) ^ (2 * k + 1) *
        (DirichletCharacter.generalizedBernoulli χ (2 * k + 1) /
          (((2 * k + 1).factorial : ℕ) : ℂ)) := by
  rw [eq_dirichletChi4_of_isPrimitive hχ, ← dirichletBeta_def]
  exact dirichletBeta_two_mul_add_one k

end Papers.arxiv_2309_13134
