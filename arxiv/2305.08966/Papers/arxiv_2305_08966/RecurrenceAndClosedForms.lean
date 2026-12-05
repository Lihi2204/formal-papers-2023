module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andie Burazin, Veselin Jungić, Miroslav
   Lovrić, "On a Class of Integrals related to Wallis Integrals", arXiv:2305.08966 (v1),
   https://arxiv.org/abs/2305.08966. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_08966.SawtoothAndWallis

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations and Closed-Form Formulas for Weighted Cosine Integrals

This module formalizes the recurrence relation, rational decomposition of average circular sector
areas, unrolled iterative formulas, and closed-form double-factorial, Wallis, central binomial,
and Catalan representations for the weighted cosine integrals
$I_k = \int_0^{\pi/2} x \cos^k x \, dx$ from *On a Class of Integrals related to Wallis Integrals*
(`arXiv:2305.08966v1`) by Andie Burazin, Veselin Jungić, and Miroslav Lovrić, in Lean with
standard axioms.

## Main definitions

- `Papers.«arxiv-2305.08966».evenPiSqCoeff`: the rational coefficient $a_{2n}$ of $\pi^2$ in
  $I_{2n} = a_{2n} \pi^2 + b_{2n}$.
- `Papers.«arxiv-2305.08966».evenConstCoeff`: the rational constant term $b_{2n}$ in
  $I_{2n} = a_{2n} \pi^2 + b_{2n}$.

## Main results

- `Papers.«arxiv-2305.08966».hasDerivAt_sin_mul_cos_pow` and
  `Papers.«arxiv-2305.08966».integral_id_mul_deriv_sin_mul_cos_pow`: derivative and integration by
  parts identities yielding the step-two recurrence `Papers.«arxiv-2305.08966».I_succ_succ` and
  `Papers.«arxiv-2305.08966».I_recurrence`.
- `Papers.«arxiv-2305.08966».I_zero` through `Papers.«arxiv-2305.08966».I_five`,
  `Papers.«arxiv-2305.08966».I_even_exists_rat`, `Papers.«arxiv-2305.08966».I_odd_exists_rat`, and
  `Papers.«arxiv-2305.08966».avgSectorArea_exists_rat`: explicit evaluations and rational
  decompositions of `I k` and `avgSectorArea i`.
- `Papers.«arxiv-2305.08966».I_unrolled` and `Papers.«arxiv-2305.08966».I_two_mul_unrolled`:
  unrolled recurrence formulas for `I k` and `I (2 * n)`.
- `Papers.«arxiv-2305.08966».I_two_mul_eq_doubleFactorial`,
  `Papers.«arxiv-2305.08966».I_two_mul_eq_coeff`,
  `Papers.«arxiv-2305.08966».I_two_mul_eq_W_sub`, and
  `Papers.«arxiv-2305.08966».I_two_mul_eq_W_mul` (along with their even-index forms
  `Papers.«arxiv-2305.08966».I_even_eq_doubleFactorial`,
  `Papers.«arxiv-2305.08966».I_even_eq_coeff`,
  `Papers.«arxiv-2305.08966».I_even_eq_W_sub`, and
  `Papers.«arxiv-2305.08966».I_even_eq_W_mul`): closed-form formulas for $I_{2n}$ and even
  $I_k$ in terms of double factorials, rational coefficients, and Wallis integrals.
- `Papers.«arxiv-2305.08966».doubleFactorial_even_div_odd`,
  `Papers.«arxiv-2305.08966».doubleFactorial_even_div_odd_eq_centralBinom`, and
  `Papers.«arxiv-2305.08966».doubleFactorial_even_div_odd_eq_catalan`: simplification of
  $(2j)!! / (2j - 1)!!$ in terms of factorials, central binomial coefficients, and Catalan
  numbers.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2305_08966

/-! ### Derivative and integration-by-parts identities -/

/-- Derivative of $t \mapsto \sin t \cos^{m+1} t$ expressed as a linear combination of
$\cos^{m+2} x$ and $\cos^m x$. -/
theorem hasDerivAt_sin_mul_cos_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t * (Real.cos t) ^ (m + 1))
      (((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m) x := by
  have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.cos t) ^ (m + 1))
      (((m : ℝ) + 1) * (Real.cos x) ^ m * (-Real.sin x)) x := by
    simpa using (Real.hasDerivAt_cos x).fun_pow (m + 1)
  convert h1.mul h2 using 1
  have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := Real.sin_sq x
  have hpow1 : Real.cos x * (Real.cos x) ^ (m + 1) = (Real.cos x) ^ (m + 2) := by
    rw [← pow_succ']
  have hpow2 : (Real.cos x) ^ m * Real.cos x ^ 2 = (Real.cos x) ^ (m + 2) := by
    rw [← pow_add]
  calc
    ((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m
      = (Real.cos x) ^ (m + 2) -
          ((m : ℝ) + 1) * (Real.cos x) ^ m * (1 - Real.cos x ^ 2) := by
        rw [← hpow2]
        ring
    _ = Real.cos x * (Real.cos x) ^ (m + 1) +
          Real.sin x * (((m : ℝ) + 1) * (Real.cos x) ^ m * (-Real.sin x)) := by
        rw [hpow1, ← hsin]
        ring

/-- Derivative of $t \mapsto \sin t \cos^{k-1} t$ for $k \ge 2$ expressed as
$k \cos^k x - (k - 1) \cos^{k-2} x$. -/
theorem hasDerivAt_sin_mul_cos_pow_sub {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t * (Real.cos t) ^ (k - 1))
      ((k : ℝ) * (Real.cos x) ^ k - ((k : ℝ) - 1) * (Real.cos x) ^ (k - 2)) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (fun t : ℝ ↦ Real.sin t * (Real.cos t) ^ (2 + m - 1)) =
      fun t : ℝ ↦ Real.sin t * (Real.cos t) ^ (m + 1) := by
    ext t
    rw [show 2 + m - 1 = m + 1 by omega]
  have h2 : ((2 + m : ℕ) : ℝ) * (Real.cos x) ^ (2 + m) -
      (((2 + m : ℕ) : ℝ) - 1) * (Real.cos x) ^ (2 + m - 2) =
      ((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m := by
    rw [show 2 + m = m + 2 by omega, Nat.add_sub_cancel]
    push_cast
    ring
  rw [h1, h2]
  exact hasDerivAt_sin_mul_cos_pow m x

private lemma integral_sin_mul_cos_pow (m : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x * (Real.cos x) ^ (m + 1)) =
      1 / ((m : ℝ) + 2) := by
  let F : ℝ → ℝ := fun x ↦ -((Real.cos x) ^ (m + 2) / ((m : ℝ) + 2))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.sin x * (Real.cos x) ^ (m + 1)) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ ↦ (Real.cos t) ^ (m + 2))
        (((m : ℝ) + 2) * (Real.cos x) ^ (m + 1) * (-Real.sin x)) x := by
      simpa using (Real.hasDerivAt_cos x).fun_pow (m + 2)
    have hdiv := (hpow.div_const ((m : ℝ) + 2)).neg
    convert hdiv using 1
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin x * (Real.cos x) ^ (m + 1))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sin x * (Real.cos x) ^ (m + 1)).intervalIntegrable
      0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, zero_pow (Nat.succ_ne_zero (m + 1))]

/-- Integration by parts evaluation of
$\int_0^{\pi/2} x \bigl((m+2)\cos^{m+2} x - (m+1)\cos^m x\bigr) \, dx = -\frac{1}{m+2}$. -/
theorem integral_id_mul_deriv_sin_mul_cos_pow (m : ℕ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
      x * (((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m)) =
      -(1 / ((m : ℝ) + 2)) := by
  let u : ℝ → ℝ := fun x ↦ x
  let u' : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun x ↦ Real.sin x * (Real.cos x) ^ (m + 1)
  let v' : ℝ → ℝ :=
    fun x ↦ ((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' x) x :=
    fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' x) x :=
    fun x _ ↦ hasDerivAt_sin_mul_cos_pow m x
  have hu' : IntervalIntegrable u' MeasureTheory.volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable v' MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous v').intervalIntegrable 0 (Real.pi / 2)
  change (∫ x in (0 : ℝ)..(Real.pi / 2), u x * v' x) = -(1 / ((m : ℝ) + 2))
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
  have hbdy : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
    simp [u, v, zero_pow (Nat.succ_ne_zero m)]
  have hint1 : (∫ x in (0 : ℝ)..(Real.pi / 2), u' x * v x) = 1 / ((m : ℝ) + 2) := by
    simpa [u', v] using integral_sin_mul_cos_pow m
  rw [hbdy, hint1, zero_sub]

/-- Integration by parts evaluation of
$\int_0^{\pi/2} x \bigl(k\cos^k x - (k-1)\cos^{k-2} x\bigr) \, dx = -\frac{1}{k}$ for $k \ge 2$. -/
theorem integral_id_mul_deriv_sin_mul_cos_pow_sub {k : ℕ} (hk : 2 ≤ k) :
    (∫ x in (0 : ℝ)..(Real.pi / 2),
      x * ((k : ℝ) * (Real.cos x) ^ k - ((k : ℝ) - 1) * (Real.cos x) ^ (k - 2))) =
      -(1 / (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m, Nat.add_sub_cancel]
  have hint :
      (∫ x in (0 : ℝ)..(Real.pi / 2),
        x * (((m + 2 : ℕ) : ℝ) * (Real.cos x) ^ (m + 2) -
          (((m + 2 : ℕ) : ℝ) - 1) * (Real.cos x) ^ m)) =
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          x * (((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    ring
  rw [hint, integral_id_mul_deriv_sin_mul_cos_pow m]
  push_cast
  ring

/-! ### Recurrence relation and explicit evaluations for $I_k$ -/

/-- Step-two recurrence $I_{m+2} = \frac{m+1}{m+2} I_m - \frac{1}{(m+2)^2}$ for the weighted
cosine integrals. -/
theorem I_succ_succ (m : ℕ) :
    I (m + 2) = ((m : ℝ) + 1) / ((m : ℝ) + 2) * I m - 1 / ((m : ℝ) + 2) ^ 2 := by
  rw [I_def, I_def]
  let f : ℝ → ℝ :=
    fun x ↦ x * (((m : ℝ) + 2) * (Real.cos x) ^ (m + 2) - ((m : ℝ) + 1) * (Real.cos x) ^ m)
  let g : ℝ → ℝ := fun x ↦ x * (Real.cos x) ^ m
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  have hpoint : (fun x : ℝ ↦ x * (Real.cos x) ^ (m + 2)) =
      fun x : ℝ ↦ (1 / ((m : ℝ) + 2)) * f x + (((m : ℝ) + 1) / ((m : ℝ) + 2)) * g x := by
    ext x
    dsimp only [f, g]
    field_simp
    ring
  have hf : IntervalIntegrable (fun x : ℝ ↦ (1 / ((m : ℝ) + 2)) * f x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / ((m : ℝ) + 2)) * f x).intervalIntegrable
      0 (Real.pi / 2)
  have hg : IntervalIntegrable (fun x : ℝ ↦ (((m : ℝ) + 1) / ((m : ℝ) + 2)) * g x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop :
      Continuous fun x : ℝ ↦ (((m : ℝ) + 1) / ((m : ℝ) + 2)) * g x).intervalIntegrable
      0 (Real.pi / 2)
  rw [hpoint, intervalIntegral.integral_add hf hg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hf_int : (∫ x in (0 : ℝ)..(Real.pi / 2), f x) = -(1 / ((m : ℝ) + 2)) :=
    integral_id_mul_deriv_sin_mul_cos_pow m
  rw [hf_int]
  dsimp only [g]
  field_simp
  ring

/-- Recurrence relation $I_k = \frac{k-1}{k} I_{k-2} - \frac{1}{k^2}$ for $k \ge 2$. -/
theorem I_recurrence {k : ℕ} (hk : 2 ≤ k) :
    I k = ((k : ℝ) - 1) / (k : ℝ) * I (k - 2) - 1 / (k : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 m, I_succ_succ m]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Base case $I_0 = \frac{1}{8} \pi^2$. -/
@[simp]
theorem I_zero : I 0 = (1 / 8 : ℝ) * Real.pi ^ 2 := by
  rw [I_def]
  simp only [pow_zero, mul_one]
  rw [integral_id]
  ring

/-- Base case $I_1 = -1 + \frac{1}{2} \pi$. -/
@[simp]
theorem I_one : I 1 = -1 + (1 / 2 : ℝ) * Real.pi := by
  rw [I_def]
  simp only [pow_one]
  let F : ℝ → ℝ := fun x ↦ x * Real.sin x + Real.cos x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (x * Real.cos x) x := by
    intro x _
    simpa [F] using
      ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_sin x)).fun_add (Real.hasDerivAt_cos x)
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * Real.cos x)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * Real.cos x).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

/-- Explicit evaluation $I_2 = -\frac{1}{4} + \frac{1}{16} \pi^2$. -/
theorem I_two : I 2 = -(1 / 4 : ℝ) + (1 / 16 : ℝ) * Real.pi ^ 2 := by
  change I (0 + 2) = _
  rw [I_succ_succ 0, I_zero]
  ring

/-- Explicit evaluation $I_3 = -\frac{7}{9} + \frac{1}{3} \pi$. -/
theorem I_three : I 3 = -(7 / 9 : ℝ) + (1 / 3 : ℝ) * Real.pi := by
  change I (1 + 2) = _
  rw [I_succ_succ 1, I_one]
  ring

/-- Explicit evaluation $I_4 = -\frac{1}{4} + \frac{3}{64} \pi^2$. -/
theorem I_four : I 4 = -(1 / 4 : ℝ) + (3 / 64 : ℝ) * Real.pi ^ 2 := by
  change I (2 + 2) = _
  rw [I_succ_succ 2, I_two]
  ring

/-- Explicit evaluation $I_5 = -\frac{149}{225} + \frac{4}{15} \pi$. -/
theorem I_five : I 5 = -(149 / 225 : ℝ) + (4 / 15 : ℝ) * Real.pi := by
  change I (3 + 2) = _
  rw [I_succ_succ 3, I_three]
  ring

/-! ### Rational structure for $I_k$ and average sector areas -/

/-- For every even $k \in \mathbb{N}$, $I_k = a \pi^2 + b$ for some $a, b \in \mathbb{Q}$. -/
theorem I_even_exists_rat {k : ℕ} (hk : Even k) :
    ∃ a b : ℚ, I k = (a : ℝ) * Real.pi ^ 2 + (b : ℝ) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk
  clear hk
  induction n with
  | zero =>
    exact ⟨1 / 8, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨((2 * n + 1 : ℚ) / (2 * n + 2 : ℚ)) * a,
      ((2 * n + 1 : ℚ) / (2 * n + 2 : ℚ)) * b - 1 / (2 * n + 2 : ℚ) ^ 2, ?_⟩
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, I_succ_succ (2 * n), hab]
    push_cast
    ring

/-- For every odd $k \in \mathbb{N}$, $I_k = c \pi + d$ for some $c, d \in \mathbb{Q}$. -/
theorem I_odd_exists_rat {k : ℕ} (hk : Odd k) :
    ∃ c d : ℚ, I k = (c : ℝ) * Real.pi + (d : ℝ) := by
  obtain ⟨n, rfl⟩ := hk
  induction n with
  | zero =>
    refine ⟨1 / 2, -1, ?_⟩
    simp only [mul_zero, zero_add, I_one, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg]
    ring
  | succ n ih =>
    obtain ⟨c, d, hcd⟩ := ih
    refine ⟨((2 * n + 2 : ℚ) / (2 * n + 3 : ℚ)) * c,
      ((2 * n + 2 : ℚ) / (2 * n + 3 : ℚ)) * d - 1 / (2 * n + 3 : ℚ) ^ 2, ?_⟩
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, I_succ_succ (2 * n + 1), hcd]
    push_cast
    ring

private lemma avgSectorArea_term_exists_rat (i m : ℕ) :
    ∃ α β γ : ℚ,
      (1 / Real.pi) * ((-1 : ℝ) ^ m * (Nat.choose (2 * i) m : ℝ) * I (m + 2)) =
        (α : ℝ) + (β : ℝ) * Real.pi + (γ : ℝ) / Real.pi := by
  let coeff : ℚ := (-1 : ℚ) ^ m * (Nat.choose (2 * i) m : ℚ)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases Nat.even_or_odd (m + 2) with hm | hm
  · obtain ⟨a, b, hab⟩ := I_even_exists_rat hm
    refine ⟨0, coeff * a, coeff * b, ?_⟩
    rw [hab]
    dsimp only [coeff]
    push_cast
    field_simp
    ring
  · obtain ⟨c, d, hcd⟩ := I_odd_exists_rat hm
    refine ⟨coeff * c, 0, coeff * d, ?_⟩
    rw [hcd]
    dsimp only [coeff]
    push_cast
    field_simp
    ring

private lemma finset_sum_exists_rat (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ m ∈ s, ∃ α β γ : ℚ, f m = (α : ℝ) + (β : ℝ) * Real.pi + (γ : ℝ) / Real.pi) :
    ∃ α β γ : ℚ, ∑ m ∈ s, f m = (α : ℝ) + (β : ℝ) * Real.pi + (γ : ℝ) / Real.pi := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, 0, 0, by simp⟩
  | insert m s hms ih =>
    obtain ⟨α₁, β₁, γ₁, h₁⟩ := hf m (Finset.mem_insert_self m s)
    obtain ⟨α₂, β₂, γ₂, h₂⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    refine ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, ?_⟩
    rw [Finset.sum_insert hms, h₁, h₂]
    push_cast
    ring

/-- Rational decomposition $\tilde{A}_i = \alpha_i + \beta_i \pi + \gamma_i / \pi$ of the
average sector area `avgSectorArea i` with $\alpha_i, \beta_i, \gamma_i \in \mathbb{Q}$. -/
theorem avgSectorArea_exists_rat (i : ℕ) :
    ∃ α β γ : ℚ, avgSectorArea i = (α : ℝ) + (β : ℝ) * Real.pi + (γ : ℝ) / Real.pi := by
  rw [avgSectorArea_eq_sum, Finset.mul_sum]
  exact finset_sum_exists_rat (Finset.range (2 * i + 1)) _ fun m _ ↦
    avgSectorArea_term_exists_rat i m

/-! ### Unrolled recurrence and even-index specialization -/

/-- Unrolled $n$-step recurrence formula expressing $I_k$ in terms of $I_{k - 2n}$ for $n \ge 1$
and $2n \le k$. -/
theorem I_unrolled {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * n ≤ k) :
    I k =
      I (k - 2 * n) *
          (∏ j ∈ Finset.range n, ((k : ℝ) - 2 * (j : ℝ) - 1) / ((k : ℝ) - 2 * (j : ℝ))) -
        (1 / (k : ℝ) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n,
            (1 / ((k : ℝ) - 2 * (i : ℝ)) ^ 2) *
              ∏ j ∈ Finset.range i, ((k : ℝ) - 2 * (j : ℝ) - 1) / ((k : ℝ) - 2 * (j : ℝ))) := by
  induction n with
  | zero =>
    omega
  | succ m ih =>
    rcases m with _ | m
    · rw [Nat.zero_add]
      simp only [mul_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero,
        sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [I_recurrence hk]
      ring
    · have hm : 1 ≤ m + 1 := by omega
      have hkm : 2 * (m + 1) ≤ k := by omega
      have hsub : 2 ≤ k - 2 * (m + 1) := by omega
      rw [ih hm hkm, I_recurrence hsub]
      have hcast : ((k - 2 * (m + 1) : ℕ) : ℝ) = (k : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkm]
        push_cast
        ring
      have hidx : k - 2 * (m + 1) - 2 = k - 2 * (m + 1 + 1) := by omega
      rw [hcast, hidx, Finset.prod_range_succ _ (m + 1), Finset.sum_Ico_succ_top hm]
      ring

/-- Unrolled recurrence specialized to $k = 2n$ for $n \ge 1$. -/
theorem I_two_mul_unrolled {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      I 0 *
          (∏ j ∈ Finset.range n,
            (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ))) -
        (1 / (4 * (n : ℝ) ^ 2) +
          ∑ i ∈ Finset.Ico 1 n,
            (1 / (2 * (n : ℝ) - 2 * (i : ℝ)) ^ 2) *
              ∏ j ∈ Finset.range i,
                (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ))) := by
  have h := I_unrolled hn (le_refl (2 * n))
  simp only [Nat.sub_self, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h]
  ring_nf

/-! ### Double-factorial products and closed-form coefficients -/

/-- Product of odd-over-even ratios $\prod_{j=0}^{n-1} \frac{2n - 2j - 1}{2n - 2j}$ simplified to
$\frac{(2n-1)!!}{(2n)!!}$. -/
theorem prod_odd_div_even (n : ℕ) :
    (∏ j ∈ Finset.range n,
      (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ))) =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have hshift :
        (∏ j ∈ Finset.range n,
          (2 * ((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) - 1) /
            (2 * ((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ))) =
          (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ) := by
      rw [← ih]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    rw [hshift]
    have hnum : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one (2 * n)]
    have hden : (2 * (n + 1))‼ = (2 * n + 2) * (2 * n)‼ := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.doubleFactorial_add_two (2 * n)]
    rw [hnum, hden]
    push_cast
    have hne1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (Nat.doubleFactorial (2 * n) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Prefix product $\prod_{j=0}^{i-1} \frac{2n - 2j - 1}{2n - 2j}$ for $i \le n$ simplified to
$\frac{(2n-1)!! \, (2(n-i))!!}{(2n)!! \, (2(n-i)-1)!!}$. -/
theorem prod_odd_div_even_prefix {n i : ℕ} (hi : i ≤ n) :
    (∏ j ∈ Finset.range i,
      (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ))) =
      ((Nat.doubleFactorial (2 * n - 1) : ℝ) * (Nat.doubleFactorial (2 * (n - i)) : ℝ)) /
        ((Nat.doubleFactorial (2 * n) : ℝ) * (Nat.doubleFactorial (2 * (n - i) - 1) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  let f : ℕ → ℝ :=
    fun j ↦ (2 * ((i + m : ℕ) : ℝ) - 2 * (j : ℝ) - 1) / (2 * ((i + m : ℕ) : ℝ) - 2 * (j : ℝ))
  have hsplit : (∏ j ∈ Finset.range i, f j) * (∏ j ∈ Finset.range m, f (i + j)) =
      ∏ j ∈ Finset.range (i + m), f j :=
    (Finset.prod_range_add f i m).symm
  have htail : (∏ j ∈ Finset.range m, f (i + j)) =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) / (Nat.doubleFactorial (2 * m) : ℝ) := by
    rw [← prod_odd_div_even m]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    push_cast
    ring_nf
  have hfull : (∏ j ∈ Finset.range (i + m), f j) =
      (Nat.doubleFactorial (2 * (i + m) - 1) : ℝ) / (Nat.doubleFactorial (2 * (i + m)) : ℝ) :=
    prod_odd_div_even (i + m)
  rw [htail, hfull] at hsplit
  change (∏ j ∈ Finset.range i, f j) =
    ((Nat.doubleFactorial (2 * (i + m) - 1) : ℝ) * (Nat.doubleFactorial (2 * m) : ℝ)) /
      ((Nat.doubleFactorial (2 * (i + m)) : ℝ) * (Nat.doubleFactorial (2 * m - 1) : ℝ))
  have hne1 : (Nat.doubleFactorial (2 * m - 1) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.doubleFactorial (2 * m) : ℝ) ≠ 0 := by positivity
  have hne3 : (Nat.doubleFactorial (2 * (i + m)) : ℝ) ≠ 0 := by positivity
  have hmul : (∏ j ∈ Finset.range i, f j) *
      ((Nat.doubleFactorial (2 * (i + m)) : ℝ) * (Nat.doubleFactorial (2 * m - 1) : ℝ)) =
      (Nat.doubleFactorial (2 * (i + m) - 1) : ℝ) * (Nat.doubleFactorial (2 * m) : ℝ) := by
    calc
      (∏ j ∈ Finset.range i, f j) *
          ((Nat.doubleFactorial (2 * (i + m)) : ℝ) * (Nat.doubleFactorial (2 * m - 1) : ℝ))
        = ((∏ j ∈ Finset.range i, f j) *
            ((Nat.doubleFactorial (2 * m - 1) : ℝ) / (Nat.doubleFactorial (2 * m) : ℝ))) *
            (Nat.doubleFactorial (2 * (i + m)) : ℝ) * (Nat.doubleFactorial (2 * m) : ℝ) := by
          field_simp
      _ = ((Nat.doubleFactorial (2 * (i + m) - 1) : ℝ) /
            (Nat.doubleFactorial (2 * (i + m)) : ℝ)) *
            (Nat.doubleFactorial (2 * (i + m)) : ℝ) * (Nat.doubleFactorial (2 * m) : ℝ) := by
          rw [hsplit]
      _ = (Nat.doubleFactorial (2 * (i + m) - 1) : ℝ) * (Nat.doubleFactorial (2 * m) : ℝ) := by
          field_simp
  exact (eq_div_iff (mul_ne_zero hne3 hne1)).mpr hmul

/-- Rational coefficient $a_{2n} = \frac{1}{8} \frac{(2n-1)!!}{(2n)!!}$ of $\pi^2$ in the
closed-form expression $I_{2n} = a_{2n} \pi^2 + b_{2n}$. -/
def evenPiSqCoeff (n : ℕ) : ℚ :=
  (1 / 8 : ℚ) * ((Nat.doubleFactorial (2 * n - 1) : ℚ) / (Nat.doubleFactorial (2 * n) : ℚ))

/-- Unfolding lemma for `evenPiSqCoeff`. -/
theorem evenPiSqCoeff_def (n : ℕ) :
    evenPiSqCoeff n =
      (1 / 8 : ℚ) * ((Nat.doubleFactorial (2 * n - 1) : ℚ) / (Nat.doubleFactorial (2 * n) : ℚ)) :=
  rfl

/-- Rational constant term $b_{2n}$ in the closed-form expression
$I_{2n} = a_{2n} \pi^2 + b_{2n}$. -/
def evenConstCoeff (n : ℕ) : ℚ :=
  -((Nat.doubleFactorial (2 * n - 1) : ℚ) / (4 * (Nat.doubleFactorial (2 * n) : ℚ))) *
    ∑ j ∈ Finset.Icc 1 n,
      (1 / (j : ℚ) ^ 2) *
        ((Nat.doubleFactorial (2 * j) : ℚ) / (Nat.doubleFactorial (2 * j - 1) : ℚ))

/-- Unfolding lemma for `evenConstCoeff`. -/
theorem evenConstCoeff_def (n : ℕ) :
    evenConstCoeff n =
      -((Nat.doubleFactorial (2 * n - 1) : ℚ) / (4 * (Nat.doubleFactorial (2 * n) : ℚ))) *
        ∑ j ∈ Finset.Icc 1 n,
          (1 / (j : ℚ) ^ 2) *
            ((Nat.doubleFactorial (2 * j) : ℚ) / (Nat.doubleFactorial (2 * j - 1) : ℚ)) :=
  rfl

/-- Base value $b_0 = 0$ of the rational constant term. -/
theorem evenConstCoeff_zero : evenConstCoeff 0 = 0 := by
  simp [evenConstCoeff_def]

/-- Relation $a_{2n} = \frac{1}{4\pi} W_{2n}$ expressing `evenPiSqCoeff n` in terms of the
even-indexed Wallis integral `W (2 * n)` for $n \ge 1$. -/
theorem evenPiSqCoeff_eq_W {n : ℕ} (hn : 1 ≤ n) :
    (evenPiSqCoeff n : ℝ) = (1 / (4 * Real.pi)) * W (2 * n) := by
  rw [evenPiSqCoeff_def, W_even (even_two_mul n) (by omega)]
  push_cast
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma sum_Ico_unrolled_eq {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (n : ℝ) ^ 2) +
        ∑ i ∈ Finset.Ico 1 n,
          (1 / (2 * (n : ℝ) - 2 * (i : ℝ)) ^ 2) *
            ∏ j ∈ Finset.range i,
              (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ)) =
      ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (4 * (Nat.doubleFactorial (2 * n) : ℝ))) *
        ∑ j ∈ Finset.Icc 1 n,
          (1 / (j : ℝ) ^ 2) *
            ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  let g : ℕ → ℝ :=
    fun j ↦ (1 / (j : ℝ) ^ 2) *
      ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ))
  let c : ℝ := (Nat.doubleFactorial (2 * n - 1) : ℝ) / (4 * (Nat.doubleFactorial (2 * n) : ℝ))
  have hterm :
      ∑ i ∈ Finset.Ico 1 n,
        (1 / (2 * (n : ℝ) - 2 * (i : ℝ)) ^ 2) *
          ∏ j ∈ Finset.range i,
            (2 * (n : ℝ) - 2 * (j : ℝ) - 1) / (2 * (n : ℝ) - 2 * (j : ℝ)) =
        c * ∑ i ∈ Finset.Ico 1 n, g (n - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨_, hin⟩ := Finset.mem_Ico.mp hi
    have hle : i ≤ n := le_of_lt hin
    rw [prod_odd_div_even_prefix hle]
    have hcast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hle
    have hni_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hin)
    have hdf1 : (Nat.doubleFactorial (2 * n) : ℝ) ≠ 0 := by positivity
    have hdf2 : (Nat.doubleFactorial (2 * (n - i) - 1) : ℝ) ≠ 0 := by positivity
    dsimp only [c, g]
    rw [hcast]
    field_simp
    ring
  have hreflect : (∑ i ∈ Finset.Ico 1 n, g (n - i)) = ∑ j ∈ Finset.Ico 1 n, g j := by
    refine Finset.sum_bij' (fun i _ ↦ n - i) (fun j _ ↦ n - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro _ _
      rfl
  have hhead : 1 / (4 * (n : ℝ) ^ 2) = c * g n := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdf1 : (Nat.doubleFactorial (2 * n) : ℝ) ≠ 0 := by positivity
    have hdf2 : (Nat.doubleFactorial (2 * n - 1) : ℝ) ≠ 0 := by positivity
    dsimp only [c, g]
    field_simp
  rw [hterm, hreflect, hhead]
  calc
    c * g n + c * ∑ j ∈ Finset.Ico 1 n, g j
      = c * ((∑ j ∈ Finset.Ico 1 n, g j) + g n) := by ring
    _ = c * ∑ j ∈ Finset.Ico 1 (n + 1), g j := by rw [← Finset.sum_Ico_succ_top hn]
    _ = c * ∑ j ∈ Finset.Icc 1 n, g j := by
      rw [show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from rfl]

/-- Closed-form double-factorial formula for $I_{2n}$ when $n \ge 1$. -/
theorem I_two_mul_eq_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      (1 / 8 : ℝ) * ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) *
          Real.pi ^ 2 -
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (4 * (Nat.doubleFactorial (2 * n) : ℝ))) *
          ∑ j ∈ Finset.Icc 1 n,
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  rw [I_two_mul_unrolled hn, I_zero, prod_odd_div_even n, sum_Ico_unrolled_eq hn]
  ring

/-- Representation of $I_{2n}$ in terms of `evenPiSqCoeff n` and `evenConstCoeff n` for all
$n \in \mathbb{N}$. -/
theorem I_two_mul_eq_coeff (n : ℕ) :
    I (2 * n) = (evenPiSqCoeff n : ℝ) * Real.pi ^ 2 + (evenConstCoeff n : ℝ) := by
  rcases n with _ | m
  · simp [evenPiSqCoeff_def, evenConstCoeff_zero]
  · rw [I_two_mul_eq_doubleFactorial (by omega), evenPiSqCoeff_def, evenConstCoeff_def]
    push_cast
    ring

/-- Closed-form expression for $I_{2n}$ in terms of the Wallis integral $W_{2n}$ as a difference
for $n \ge 1$. -/
theorem I_two_mul_eq_W_sub {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      (Real.pi / 4) * W (2 * n) -
        (1 / (2 * Real.pi)) * W (2 * n) *
          ∑ j ∈ Finset.Icc 1 n,
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  rw [I_two_mul_eq_doubleFactorial hn, W_even (even_two_mul n) (by omega)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Factored closed-form expression for $I_{2n}$ in terms of the Wallis integral $W_{2n}$ for
$n \ge 1$. -/
theorem I_two_mul_eq_W_mul {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      (1 / 4 : ℝ) * W (2 * n) *
        (Real.pi -
          (2 / Real.pi) *
            ∑ j ∈ Finset.Icc 1 n,
              (1 / (j : ℝ) ^ 2) *
                ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ))) := by
  rw [I_two_mul_eq_W_sub hn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Closed-form double-factorial formula for $I_k$ when $k \ge 2$ is even. -/
theorem I_even_eq_doubleFactorial {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    I k =
      (1 / 8 : ℝ) * ((Nat.doubleFactorial (k - 1) : ℝ) / (Nat.doubleFactorial k : ℝ)) *
          Real.pi ^ 2 -
        ((Nat.doubleFactorial (k - 1) : ℝ) / (4 * (Nat.doubleFactorial k : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (k / 2),
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  rw [Nat.mul_div_cancel_left n (by omega)]
  exact I_two_mul_eq_doubleFactorial (by omega)

/-- Representation of $I_k$ in terms of `evenPiSqCoeff (k / 2)` and `evenConstCoeff (k / 2)`
for all even $k \in \mathbb{N}$. -/
theorem I_even_eq_coeff {k : ℕ} (hk_even : Even k) :
    I k = (evenPiSqCoeff (k / 2) : ℝ) * Real.pi ^ 2 + (evenConstCoeff (k / 2) : ℝ) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  rw [Nat.mul_div_cancel_left n (by omega)]
  exact I_two_mul_eq_coeff n

/-- Closed-form expression for $I_k$ in terms of the Wallis integral $W_k$ as a difference when
$k \ge 2$ is even. -/
theorem I_even_eq_W_sub {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    I k =
      (Real.pi / 4) * W k -
        (1 / (2 * Real.pi)) * W k *
          ∑ j ∈ Finset.Icc 1 (k / 2),
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  rw [Nat.mul_div_cancel_left n (by omega)]
  exact I_two_mul_eq_W_sub (by omega)

/-- Factored closed-form expression for $I_k$ in terms of the Wallis integral $W_k$ when
$k \ge 2$ is even. -/
theorem I_even_eq_W_mul {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    I k =
      (1 / 4 : ℝ) * W k *
        (Real.pi -
          (2 / Real.pi) *
            ∑ j ∈ Finset.Icc 1 (k / 2),
              (1 / (j : ℝ) ^ 2) *
                ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ))) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  rw [Nat.mul_div_cancel_left n (by omega)]
  exact I_two_mul_eq_W_mul (by omega)

/-! ### Factorial, central binomial, and Catalan simplifications -/

private lemma doubleFactorial_two_mul_mul_pred (j : ℕ) :
    (2 * j)‼ * (2 * j - 1)‼ = (2 * j)! := by
  rcases j with _ | m
  · rfl
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ← h]

/-- Simplification of the double-factorial ratio $\frac{(2j)!!}{(2j-1)!!}$ to
$\frac{2^{2j} (j!)^2}{(2j)!}$. -/
theorem doubleFactorial_even_div_odd (j : ℕ) :
    (Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ) =
      (2 ^ (2 * j) * (Nat.factorial j : ℝ) * (Nat.factorial j : ℝ)) /
        (Nat.factorial (2 * j) : ℝ) := by
  have h1 : (Nat.doubleFactorial (2 * j) : ℝ) = (2 : ℝ) ^ j * (Nat.factorial j : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_two_mul j
  have h2 : (Nat.doubleFactorial (2 * j) : ℝ) * (Nat.doubleFactorial (2 * j - 1) : ℝ) =
      (Nat.factorial (2 * j) : ℝ) := by
    exact_mod_cast doubleFactorial_two_mul_mul_pred j
  have hne1 : (Nat.doubleFactorial (2 * j - 1) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (2 * j) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hne1 hne2, ← h2, h1, two_mul, pow_add]
  ring

/-- Simplification of the double-factorial ratio $\frac{(2j)!!}{(2j-1)!!}$ in terms of the
central binomial coefficient $\binom{2j}{j}$. -/
theorem doubleFactorial_even_div_odd_eq_centralBinom (j : ℕ) :
    (Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ) =
      (2 ^ (2 * j) : ℝ) / (Nat.choose (2 * j) j : ℝ) := by
  rw [doubleFactorial_even_div_odd j]
  have hchoose : Nat.choose (2 * j) j * Nat.factorial j * Nat.factorial j =
      Nat.factorial (2 * j) := by
    simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial j j
  have hchoose_real :
      (Nat.choose (2 * j) j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial j : ℝ) =
        (Nat.factorial (2 * j) : ℝ) := by
    exact_mod_cast hchoose
  have hne1 : (Nat.factorial (2 * j) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.choose (2 * j) j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [div_eq_div_iff hne1 hne2, ← hchoose_real]
  ring

/-- Simplification of the double-factorial ratio $\frac{(2j)!!}{(2j-1)!!}$ in terms of the
Catalan number $C_j$. -/
theorem doubleFactorial_even_div_odd_eq_catalan (j : ℕ) :
    (Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ) =
      (2 ^ (2 * j) : ℝ) / (((j : ℝ) + 1) * (catalan j : ℝ)) := by
  rw [doubleFactorial_even_div_odd_eq_centralBinom j, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom]
  push_cast
  rfl

end Papers.arxiv_2305_08966
