module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2302_13327.GeneratingSeries
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.RingTheory.PowerSeries.BinomialEuler
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Generating Series Specializations, Radius of Convergence, and Growth Bounds

This module proves the arithmetic specializations, rational generating-function identities, Binet
bounds, radius of convergence, and growth-condition verifications for the geometric generating
functions `geomGenSeries` and `geomCoeff`:

- Rational generating series identity $(1 - 2t) \cdot \mathrm{geomGenSeries}(\psi_0) = 1 - t$ and
  exact evaluation $q^{\psi_0}(n) = 2^{n - 1} \le 2^n = (1/2)^{-n}$ for $n \ge 1$.
- Rational generating series identity $(1 - 3t + t^2) \cdot \mathrm{geomGenSeries}(\psi_1) =
  (1 - t)^2$, exact evaluations $q^{\psi_1}(n) = F_{2n} = U_{n - 1}(3 / 2)$ for $n \ge 1$, and
  strict log-concavity for all $n \ge 2$.
- Binet formula and two-sided exponential bounds
  $((3 + \sqrt{5}) / 2)^{n - 1} \le F_{2n} \le ((3 + \sqrt{5}) / 2)^n$, yielding the exact radius
  of convergence $(3 - \sqrt{5}) / 2$ of $\mathrm{geomGenSeries}(\psi_1)$.
- Small values of $q^{\sigma_0}(n)$ ($0 \le n \le 6$), general radius upper bound
  $q^{\sigma_0}(n) \le r^{-n}$ for $0 < r < (3 - \sqrt{5}) / 2$, the explicit specialization
  $q^{\sigma_0}(n) \le 3^n = (1 / 3)^{-n}$, and verification of the growth condition for $\psi_d$
  and $\sigma_d$.

## Main declarations

- `geomCoeff_psiSeq_zero`, `geomGenSeries_psiSeq_zero_eq_mk`, `geomGenSeries_psiSeq_zero`,
  `geomCoeff_psiSeq_zero_le_two_pow`, `geomCoeff_psiSeq_zero_le`
- `geomGenSeries_psiSeq_one`, `geomCoeff_psiSeq_one_eq_fib`, `geomGenSeries_psiSeq_one_eq_mk`,
  `geomCoeff_psiSeq_one_eq_chebyshevU`, `isStrictLogConcaveAt_geomCoeff_psiSeq_one`
- `fib_two_mul_binet`, `fib_two_mul_le_alpha_pow`, `alpha_pow_pred_le_fib_two_mul`,
  `radius_geomGenSeries_psiSeq_one`
- `geomCoeff_sigmaSeq_zero_small`, `geomCoeff_sigmaSeq_zero_le_of_lt_radius`,
  `geomCoeff_sigmaSeq_zero_le_three_pow`, `geomCoeff_sigmaSeq_zero_le`
- `psiSeq_satisfies_bedingung`, `sigmaSeq_satisfies_bedingung`

## Source correspondence

- `main.tex`:
  - Section 1: Fibonacci and Chebyshev evaluations
    `geomCoeff_psiSeq_one_eq_fib`, `geomCoeff_psiSeq_one_eq_chebyshevU`, and strict log-concavity
    `isStrictLogConcaveAt_geomCoeff_psiSeq_one`.
  - Section 1.3: `psiSeq_satisfies_bedingung`,
    `sigmaSeq_satisfies_bedingung`, `geomGenSeries_psiSeq_zero_eq_mk`,
    `geomGenSeries_psiSeq_zero`, `geomCoeff_psiSeq_zero`, `geomCoeff_psiSeq_zero_le_two_pow`,
    `geomCoeff_psiSeq_zero_le`, `geomGenSeries_psiSeq_one`, `geomGenSeries_psiSeq_one_eq_mk`,
    `fib_two_mul_binet`, `fib_two_mul_le_alpha_pow`, `alpha_pow_pred_le_fib_two_mul`,
    `radius_geomGenSeries_psiSeq_one`, `geomCoeff_sigmaSeq_zero_small`,
    `geomCoeff_sigmaSeq_zero_le_of_lt_radius`, `geomCoeff_sigmaSeq_zero_le_three_pow`,
    `geomCoeff_sigmaSeq_zero_le`.
-/

public section

namespace Papers.arxiv_2302_13327

/-! ### 1. Constant Weight Specialization $\psi_0$ -/

/-- Exact evaluation $q^{\psi_0}(n) = 2^{n - 1}$ for $n \ge 1$. -/
theorem geomCoeff_psiSeq_zero {n : ℕ} (hn : 1 ≤ n) :
    geomCoeff (psiSeq 0) n = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, geomCoeff_eq_sum_posCompositions]
  have hprod : ∀ K ∈ Combinatorics.posCompositions (m + 1), (K.map (psiSeq 0)).prod = 1 :=
    fun K _ ↦ List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      simp [psiSeq_apply]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul, mul_one,
    Combinatorics.card_posCompositions, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]

/-- Power-series coefficient expansion $\mathrm{geomGenSeries}(\psi_0) =
1 + \sum_{n \ge 1} 2^{n - 1} t^n$. -/
theorem geomGenSeries_psiSeq_zero_eq_mk :
    geomGenSeries (psiSeq 0) =
      PowerSeries.mk fun n ↦ if n = 0 then (1 : ℝ) else (2 : ℝ) ^ (n - 1) := by
  ext n
  cases n with
  | zero => simp [← geomCoeff_def]
  | succ k =>
    simp [← geomCoeff_def, geomCoeff_psiSeq_zero (Nat.succ_pos k)]

/-- Rational generating series identity $(1 - 2t) \cdot \mathrm{geomGenSeries}(\psi_0) = 1 - t$. -/
theorem geomGenSeries_psiSeq_zero :
    (1 - (2 : ℝ) • PowerSeries.X) * geomGenSeries (psiSeq 0) = 1 - PowerSeries.X := by
  ext n
  rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_X]
  cases n with
  | zero =>
    simp [← geomCoeff_def]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, ← geomCoeff_def, ← geomCoeff_def,
      geomCoeff_psiSeq_zero (Nat.succ_pos k)]
    cases k with
    | zero => simp; norm_num
    | succ m =>
      rw [geomCoeff_psiSeq_zero (Nat.succ_pos m)]
      simp [pow_succ']

/-- Upper bound $q^{\psi_0}(n) \le 2^n$ for $n \ge 1$. -/
theorem geomCoeff_psiSeq_zero_le_two_pow {n : ℕ} (hn : 1 ≤ n) :
    geomCoeff (psiSeq 0) n ≤ (2 : ℝ) ^ n := by
  rw [geomCoeff_psiSeq_zero hn]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)

/-- Upper bound $q^{\psi_0}(n) \le (1 / 2)^{-n}$ for $n \ge 1$. -/
theorem geomCoeff_psiSeq_zero_le {n : ℕ} (hn : 1 ≤ n) :
    geomCoeff (psiSeq 0) n ≤ (1 / 2 : ℝ) ^ (-(n : ℤ)) := by
  rw [one_div, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
  exact geomCoeff_psiSeq_zero_le_two_pow hn

/-! ### 2. Linear Weight Specialization $\psi_1$, Fibonacci Numbers, and Chebyshev Polynomials -/

/-- Rational generating series identity
$(1 - 3t + t^2) \cdot \mathrm{geomGenSeries}(\psi_1) = (1 - t)^2$. -/
theorem geomGenSeries_psiSeq_one :
    (1 - (3 : ℝ) • PowerSeries.X + PowerSeries.X ^ 2) * geomGenSeries (psiSeq 1) =
      (1 - PowerSeries.X) ^ 2 := by
  have hmk : (PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else psiSeq 1 n) =
      PowerSeries.mk fun n ↦ (n : ℝ) := by
    ext n
    cases n <;> simp [psiSeq_apply]
  have hmul := congrArg ((1 - (PowerSeries.X : PowerSeries ℝ)) ^ 2 * ·)
    (one_sub_mk_mul_geomGenSeries (psiSeq 1))
  rw [mul_one, ← mul_assoc, mul_sub, mul_one, hmk,
    mul_comm _ (PowerSeries.mk fun n ↦ (n : ℝ)),
    PowerSeries.mk_natCast_mul_one_sub_X_sq ℝ] at hmul
  have hlhs : (1 - (PowerSeries.X : PowerSeries ℝ)) ^ 2 - PowerSeries.X =
      1 - (3 : ℝ) • PowerSeries.X + PowerSeries.X ^ 2 := by
    have h3 : (3 : ℝ) • (PowerSeries.X : PowerSeries ℝ) = 3 * PowerSeries.X := by
      rw [Algebra.smul_def, map_ofNat]
    rw [h3]
    ring
  rwa [hlhs] at hmul

private lemma geomCoeff_psiSeq_one_recurrence (k : ℕ) :
    geomCoeff (psiSeq 1) (k + 3) =
      3 * geomCoeff (psiSeq 1) (k + 2) - geomCoeff (psiSeq 1) (k + 1) := by
  have hcoeff := congrArg (PowerSeries.coeff (k + 3)) geomGenSeries_psiSeq_one
  have hrhs : PowerSeries.coeff (k + 3) ((1 - (PowerSeries.X : PowerSeries ℝ)) ^ 2) = 0 := by
    have hsq : (1 - (PowerSeries.X : PowerSeries ℝ)) ^ 2 =
        1 - PowerSeries.C (2 : ℝ) * PowerSeries.X + PowerSeries.X ^ 2 := by
      rw [map_ofNat]
      ring
    rw [hsq, map_add, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero,
      sub_zero, PowerSeries.coeff_X_pow, ite_eq_right (by omega), add_zero]
  rw [hrhs, add_mul, sub_mul, one_mul, smul_mul_assoc, map_add, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul'] at hcoeff
  rw [ite_eq_left (by omega), show k + 3 - 2 = k + 1 by omega] at hcoeff
  simp only [← geomCoeff_def] at hcoeff
  linarith

private lemma fib_two_mul_add_four (k : ℕ) :
    Nat.fib (2 * (k + 2)) + Nat.fib (2 * k) = 3 * Nat.fib (2 * (k + 1)) := by
  have h1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  omega

/-- Fibonacci specialization $q^{\psi_1}(n) = F_{2n}$ for $n \ge 1$. -/
theorem geomCoeff_psiSeq_one_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    geomCoeff (psiSeq 1) n = (Nat.fib (2 * n) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero => simp [geomCoeff_one, psiSeq_apply]
  | one =>
    rw [geomCoeff_two]
    simp only [psiSeq_apply, pow_one, Nat.cast_one, one_pow, Nat.cast_ofNat]
    have hf : Nat.fib (2 * (1 + 1)) = 3 := by decide
    rw [hf]
    norm_num
  | more k ih1 ih2 =>
    have hrec := geomCoeff_psiSeq_one_recurrence k
    have hfib : (Nat.fib (2 * (k + 2 + 1)) : ℝ) =
        3 * (Nat.fib (2 * (k + 1 + 1)) : ℝ) - (Nat.fib (2 * (k + 1)) : ℝ) := by
      have hnat := fib_two_mul_add_four (k + 1)
      have hcast : ((Nat.fib (2 * (k + 1 + 2)) + Nat.fib (2 * (k + 1)) : ℕ) : ℝ) =
          ((3 * Nat.fib (2 * (k + 1 + 1)) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have h1 : k + 1 + 2 = k + 3 := by omega
    have h2 : k + 1 + 1 = k + 2 := by omega
    rw [h2] at ih2
    rw [h1, hrec, ih1, ih2, ← hfib]

/-- Power-series coefficient expansion $\mathrm{geomGenSeries}(\psi_1) =
1 + \sum_{n \ge 1} F_{2n} t^n$. -/
theorem geomGenSeries_psiSeq_one_eq_mk :
    geomGenSeries (psiSeq 1) =
      PowerSeries.mk fun n ↦ if n = 0 then (1 : ℝ) else (Nat.fib (2 * n) : ℝ) := by
  ext n
  cases n with
  | zero => simp [← geomCoeff_def]
  | succ k =>
    simp [← geomCoeff_def, geomCoeff_psiSeq_one_eq_fib (Nat.succ_pos k)]

/-- Chebyshev specialization $q^{\psi_1}(n) = U_{n - 1}(3 / 2)$ for $n \ge 1$. -/
theorem geomCoeff_psiSeq_one_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    geomCoeff (psiSeq 1) n = (Polynomial.Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (3 / 2 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [Nat.add_sub_cancel]
  induction m using Nat.twoStepInduction with
  | zero => simp [geomCoeff_one, psiSeq_apply]
  | one =>
    rw [geomCoeff_two]
    simp only [psiSeq_apply, pow_one, Nat.cast_one, one_pow, Nat.cast_ofNat,
      Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    norm_num
  | more k ih1 ih2 =>
    have hrec := geomCoeff_psiSeq_one_recurrence k
    have hU := congrArg (Polynomial.eval (3 / 2 : ℝ)) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hU
    have hmul : (2 : ℝ) * (3 / 2 : ℝ) = 3 := by norm_num
    rw [hmul] at hU
    push_cast at ih1 ih2 hU ⊢
    have h1 : k + 2 + 1 = k + 3 := by omega
    have h2 : k + 1 + 1 = k + 2 := by omega
    rw [h2] at ih2
    rw [h1, hrec, ih1, ih2]
    linarith

private lemma fib_even_cassini (m : ℕ) :
    (Nat.fib (2 * (m + 1)) : ℤ) ^ 2 -
      (Nat.fib (2 * m) : ℤ) * (Nat.fib (2 * (m + 2)) : ℤ) = 1 := by
  induction m with
  | zero =>
    have hf4 : Nat.fib 4 = 3 := by decide
    simp [hf4]
  | succ m ih =>
    have h0 : (Nat.fib (2 * (m + 2)) : ℤ) =
        3 * (Nat.fib (2 * (m + 1)) : ℤ) - (Nat.fib (2 * m) : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (fib_two_mul_add_four m)
      push_cast at h
      linarith
    have h1 : (Nat.fib (2 * (m + 3)) : ℤ) =
        3 * (Nat.fib (2 * (m + 2)) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (fib_two_mul_add_four (m + 1))
      push_cast at h
      linarith
    have ha : m + 1 + 1 = m + 2 := by omega
    have hb : m + 1 + 2 = m + 3 := by omega
    rw [ha, hb, h1]
    calc
      (Nat.fib (2 * (m + 2)) : ℤ) ^ 2 -
          (Nat.fib (2 * (m + 1)) : ℤ) *
            (3 * (Nat.fib (2 * (m + 2)) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ))
        = (Nat.fib (2 * (m + 2)) : ℤ) *
            ((Nat.fib (2 * (m + 2)) : ℤ) - 3 * (Nat.fib (2 * (m + 1)) : ℤ)) +
            (Nat.fib (2 * (m + 1)) : ℤ) ^ 2 := by ring
      _ = (Nat.fib (2 * (m + 2)) : ℤ) * (-(Nat.fib (2 * m) : ℤ)) +
            (Nat.fib (2 * (m + 1)) : ℤ) ^ 2 := by rw [h0]; ring
      _ = (Nat.fib (2 * (m + 1)) : ℤ) ^ 2 -
            (Nat.fib (2 * m) : ℤ) * (Nat.fib (2 * (m + 2)) : ℤ) := by ring
      _ = 1 := ih

/-- Strict log-concavity of $q^{\psi_1}(n) = F_{2n}$ for all $n \ge 2$. -/
theorem isStrictLogConcaveAt_geomCoeff_psiSeq_one {n : ℕ} (hn : 2 ≤ n) :
    IsStrictLogConcaveAt (geomCoeff (psiSeq 1)) n := by
  rw [isStrictLogConcaveAt_iff]
  refine ⟨by omega, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega,
    geomCoeff_psiSeq_one_eq_fib (by omega), geomCoeff_psiSeq_one_eq_fib (by omega),
    geomCoeff_psiSeq_one_eq_fib (by omega)]
  have hcas := congrArg (Int.cast (R := ℝ)) (fib_even_cassini (m + 1))
  push_cast at hcas
  have h1 : m + 1 + 1 = m + 2 := by omega
  have h2 : m + 1 + 2 = m + 3 := by omega
  rw [h1, h2] at hcas
  linarith

/-! ### 3. Binet Formula and Radius of Convergence of $\mathrm{geomGenSeries}(\psi_1)$ -/

private lemma sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma one_le_sqrt_five : (1 : ℝ) ≤ Real.sqrt 5 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h : (Real.sqrt 5) ^ 2 < 3 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [sqrt_five_pos]

private lemma alpha_mul_beta :
    ((3 + Real.sqrt 5) / 2) * ((3 - Real.sqrt 5) / 2) = 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Binet formula for the even-index Fibonacci numbers
$F_{2n} = (\alpha^n - \beta^n) / \sqrt{5}$ with $\alpha, \beta = (3 \pm \sqrt{5}) / 2$. -/
theorem fib_two_mul_binet (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) =
      (((3 + Real.sqrt 5) / 2) ^ n - ((3 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα : ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1 := by nlinarith
  have hβ : ((3 - Real.sqrt 5) / 2) ^ 2 = 3 * ((3 - Real.sqrt 5) / 2) - 1 := by nlinarith
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hne : Real.sqrt 5 ≠ 0 := sqrt_five_pos.ne'
    simp only [mul_one, Nat.fib_two, Nat.cast_one, pow_one]
    field_simp
    ring
  | more k ih1 ih2 =>
    have hfib : (Nat.fib (2 * (k + 2)) : ℝ) =
        3 * (Nat.fib (2 * (k + 1)) : ℝ) - (Nat.fib (2 * k) : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) (fib_two_mul_add_four k)
      push_cast at hcast
      linarith
    rw [hfib, ih1, ih2]
    have hα_pow : ((3 + Real.sqrt 5) / 2) ^ (k + 2) =
        3 * ((3 + Real.sqrt 5) / 2) ^ (k + 1) - ((3 + Real.sqrt 5) / 2) ^ k := by
      calc ((3 + Real.sqrt 5) / 2) ^ (k + 2)
          = ((3 + Real.sqrt 5) / 2) ^ k * ((3 + Real.sqrt 5) / 2) ^ 2 := by ring
        _ = ((3 + Real.sqrt 5) / 2) ^ k * (3 * ((3 + Real.sqrt 5) / 2) - 1) := by rw [hα]
        _ = 3 * ((3 + Real.sqrt 5) / 2) ^ (k + 1) - ((3 + Real.sqrt 5) / 2) ^ k := by ring
    have hβ_pow : ((3 - Real.sqrt 5) / 2) ^ (k + 2) =
        3 * ((3 - Real.sqrt 5) / 2) ^ (k + 1) - ((3 - Real.sqrt 5) / 2) ^ k := by
      calc ((3 - Real.sqrt 5) / 2) ^ (k + 2)
          = ((3 - Real.sqrt 5) / 2) ^ k * ((3 - Real.sqrt 5) / 2) ^ 2 := by ring
        _ = ((3 - Real.sqrt 5) / 2) ^ k * (3 * ((3 - Real.sqrt 5) / 2) - 1) := by rw [hβ]
        _ = 3 * ((3 - Real.sqrt 5) / 2) ^ (k + 1) - ((3 - Real.sqrt 5) / 2) ^ k := by ring
    rw [hα_pow, hβ_pow]
    ring

/-- Upper exponential bound $F_{2n} \le ((3 + \sqrt{5}) / 2)^n$ for all $n$. -/
theorem fib_two_mul_le_alpha_pow (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) ≤ ((3 + Real.sqrt 5) / 2) ^ n := by
  rw [fib_two_mul_binet n]
  have hβ_nonneg : 0 ≤ (3 - Real.sqrt 5) / 2 := by linarith [sqrt_five_lt_three]
  have hα_nonneg : 0 ≤ (3 + Real.sqrt 5) / 2 := by linarith [sqrt_five_pos]
  have hnum : ((3 + Real.sqrt 5) / 2) ^ n - ((3 - Real.sqrt 5) / 2) ^ n ≤
      ((3 + Real.sqrt 5) / 2) ^ n := sub_le_self _ (pow_nonneg hβ_nonneg n)
  calc (((3 + Real.sqrt 5) / 2) ^ n - ((3 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5
      ≤ ((3 + Real.sqrt 5) / 2) ^ n / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hnum sqrt_five_pos.le
    _ ≤ ((3 + Real.sqrt 5) / 2) ^ n / 1 :=
        div_le_div_of_nonneg_left (pow_nonneg hα_nonneg n) zero_lt_one one_le_sqrt_five
    _ = ((3 + Real.sqrt 5) / 2) ^ n := div_one _

/-- Lower exponential bound $((3 + \sqrt{5}) / 2)^{n - 1} \le F_{2n}$ for $n \ge 1$. -/
theorem alpha_pow_pred_le_fib_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ((3 + Real.sqrt 5) / 2) ^ (n - 1) ≤ (Nat.fib (2 * n) : ℝ) := by
  rw [fib_two_mul_binet n, le_div_iff₀ sqrt_five_pos]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hβ_pos : 0 < (3 - Real.sqrt 5) / 2 := by linarith [sqrt_five_lt_three]
  have hβ_le_α : (3 - Real.sqrt 5) / 2 ≤ (3 + Real.sqrt 5) / 2 := by linarith [sqrt_five_pos]
  have hpow : ((3 - Real.sqrt 5) / 2) ^ m ≤ ((3 + Real.sqrt 5) / 2) ^ m :=
    pow_le_pow_left₀ hβ_pos.le hβ_le_α m
  have hmul : ((3 - Real.sqrt 5) / 2) ^ (m + 1) ≤
      ((3 - Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) ^ m := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hpow hβ_pos.le
  have halg : ((3 + Real.sqrt 5) / 2) ^ m * Real.sqrt 5 +
      ((3 - Real.sqrt 5) / 2) * ((3 + Real.sqrt 5) / 2) ^ m =
      ((3 + Real.sqrt 5) / 2) ^ (m + 1) := by
    rw [pow_succ']
    ring
  linarith

/-- Radius of convergence $(3 - \sqrt{5}) / 2$ for $\mathrm{geomGenSeries}(\psi_1)$. -/
theorem radius_geomGenSeries_psiSeq_one :
    (geomGenSeries (psiSeq 1)).radius = ENNReal.ofReal ((3 - Real.sqrt 5) / 2) := by
  set α : ℝ := (3 + Real.sqrt 5) / 2
  set β : ℝ := (3 - Real.sqrt 5) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith [sqrt_five_pos]
  have hβ_pos : 0 < β := by dsimp [β]; linarith [sqrt_five_lt_three]
  have hαβ : α * β = 1 := alpha_mul_beta
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    have hlt' : ‖β‖ₑ < (geomGenSeries (psiSeq 1)).radius := by
      rwa [Real.eNorm_eq_ofReal hβ_pos.le]
    have hrest : (geomGenSeries (psiSeq 1)).IsRestricted β :=
      PowerSeries.isRestricted_of_lt_radius hlt'
    have htend := (PowerSeries.isRestricted_iff' β (geomGenSeries (psiSeq 1))).mp hrest
    have hge : ∀ n : ℕ, 1 ≤ n →
        β ≤ ‖PowerSeries.coeff n (geomGenSeries (psiSeq 1))‖ * β ^ n := fun n hn ↦ by
      rw [← geomCoeff_def, geomCoeff_psiSeq_one_eq_fib hn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc β = 1 ^ (n - 1) * β := by simp
        _ = (α * β) ^ (n - 1) * β := by rw [hαβ]
        _ = α ^ (n - 1) * (β ^ (n - 1) * β) := by rw [mul_pow, mul_assoc]
        _ = α ^ (n - 1) * β ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        _ ≤ (Nat.fib (2 * n) : ℝ) * β ^ n :=
          mul_le_mul_of_nonneg_right (alpha_pow_pred_le_fib_two_mul hn) (pow_nonneg hβ_pos.le n)
    have hle0 : β ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hge⟩)
    linarith
  · have hnorm : ∀ n : ℕ, ‖PowerSeries.coeff n (geomGenSeries (psiSeq 1))‖ ≤
        ‖PowerSeries.coeff n (PowerSeries.mk fun k ↦ α ^ k)‖ := fun n ↦ by
      rw [PowerSeries.coeff_mk, ← geomCoeff_def, Real.norm_of_nonneg (pow_nonneg hα_pos.le n)]
      cases n with
      | zero => simp
      | succ k =>
        rw [geomCoeff_psiSeq_one_eq_fib (Nat.succ_pos k),
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact fib_two_mul_le_alpha_pow (k + 1)
    have hrad := PowerSeries.radius_le_radius_of_norm_coeff_le hnorm
    rw [PowerSeries.radius_mk_pow α] at hrad
    have hcoe : (‖α‖₊ : ENNReal)⁻¹ = ENNReal.ofReal β := by
      rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal hα_pos.le,
        ← ENNReal.ofReal_inv_of_pos hα_pos, ← hβ_eq]
    rwa [hcoe] at hrad

/-! ### 4. Divisor-Count Specialization $\sigma_0$ and Growth Conditions -/

/-- Small values of $q^{\sigma_0}(n)$ for $0 \le n \le 6$. -/
theorem geomCoeff_sigmaSeq_zero_small :
    geomCoeff (sigmaSeq 0) 0 = 1 ∧ geomCoeff (sigmaSeq 0) 1 = 1 ∧
      geomCoeff (sigmaSeq 0) 2 = 3 ∧ geomCoeff (sigmaSeq 0) 3 = 7 ∧
      geomCoeff (sigmaSeq 0) 4 = 18 ∧ geomCoeff (sigmaSeq 0) 5 = 43 ∧
      geomCoeff (sigmaSeq 0) 6 = 108 := by
  have hs1 : sigmaSeq 0 1 = 1 := sigmaSeq_one 0
  have hs2 : sigmaSeq 0 2 = 2 := by
    rw [sigmaSeq_apply, show (2 : ℕ).divisors = {1, 2} by decide]
    norm_num
  have hs3 : sigmaSeq 0 3 = 2 := by
    rw [sigmaSeq_apply, show (3 : ℕ).divisors = {1, 3} by decide]
    norm_num
  have hs4 : sigmaSeq 0 4 = 3 := by
    rw [sigmaSeq_apply, show (4 : ℕ).divisors = {1, 2, 4} by decide]
    norm_num
  have hs5 : sigmaSeq 0 5 = 2 := by
    rw [sigmaSeq_apply, show (5 : ℕ).divisors = {1, 5} by decide]
    norm_num
  have hs6 : sigmaSeq 0 6 = 4 := by
    rw [sigmaSeq_apply, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    norm_num
  have hq0 : geomCoeff (sigmaSeq 0) 0 = 1 := geomCoeff_zero _
  have hq1 : geomCoeff (sigmaSeq 0) 1 = 1 := by rw [geomCoeff_one, hs1]
  have hq2 : geomCoeff (sigmaSeq 0) 2 = 3 := by rw [geomCoeff_two, hs1, hs2]; norm_num
  have hq3 : geomCoeff (sigmaSeq 0) 3 = 7 := by rw [geomCoeff_three, hs1, hs2, hs3]; norm_num
  have hq4 : geomCoeff (sigmaSeq 0) 4 = 18 := by
    rw [geomCoeff_succ, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hq3, hq2, hq1, hq0]
    norm_num
  have hq5 : geomCoeff (sigmaSeq 0) 5 = 43 := by
    rw [geomCoeff_succ, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hq4, hq3, hq2, hq1, hq0]
    norm_num
  have hq6 : geomCoeff (sigmaSeq 0) 6 = 108 := by
    rw [geomCoeff_succ, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hq5, hq4, hq3, hq2, hq1, hq0]
    norm_num
  exact ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6⟩

/-- Upper bound $q^{\sigma_0}(n) \le r^{-n}$ for every $0 < r < (3 - \sqrt{5}) / 2$ and all $n$. -/
theorem geomCoeff_sigmaSeq_zero_le_of_lt_radius {r : ℝ} (hr_pos : 0 < r)
    (hr_lt : r < (3 - Real.sqrt 5) / 2) (n : ℕ) :
    geomCoeff (sigmaSeq 0) n ≤ r ^ (-(n : ℤ)) := by
  have hα_pos : 0 < (3 + Real.sqrt 5) / 2 := by linarith [sqrt_five_pos]
  have hα_le : (3 + Real.sqrt 5) / 2 ≤ r⁻¹ := by
    rw [le_inv_comm₀ hα_pos hr_pos]
    have hinv : ((3 + Real.sqrt 5) / 2)⁻¹ = (3 - Real.sqrt 5) / 2 :=
      (eq_inv_of_mul_eq_one_right alpha_mul_beta).symm
    linarith
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  cases n with
  | zero => simp
  | succ k =>
    calc geomCoeff (sigmaSeq 0) (k + 1)
        ≤ geomCoeff (psiSeq 1) (k + 1) :=
          geomCoeff_mono (fun m hm ↦ (sigmaSeq_pos 0 hm).le)
            (fun m _ ↦ by rw [psiSeq_apply, pow_one]; exact sigmaSeq_zero_le m) (k + 1)
      _ = (Nat.fib (2 * (k + 1)) : ℝ) := geomCoeff_psiSeq_one_eq_fib (Nat.succ_pos k)
      _ ≤ ((3 + Real.sqrt 5) / 2) ^ (k + 1) := fib_two_mul_le_alpha_pow (k + 1)
      _ ≤ (r⁻¹) ^ (k + 1) := pow_le_pow_left₀ hα_pos.le hα_le (k + 1)

/-- Upper bound $q^{\sigma_0}(n) \le (1 / 3)^{-n}$ for all $n$. -/
theorem geomCoeff_sigmaSeq_zero_le (n : ℕ) :
    geomCoeff (sigmaSeq 0) n ≤ (1 / 3 : ℝ) ^ (-(n : ℤ)) := by
  have hlt : (1 / 3 : ℝ) < (3 - Real.sqrt 5) / 2 := by
    have hsq : (3 * Real.sqrt 5) ^ 2 < 7 ^ 2 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have h3 : 3 * Real.sqrt 5 < 7 := by nlinarith [sqrt_five_pos]
    linarith
  exact geomCoeff_sigmaSeq_zero_le_of_lt_radius (by norm_num) hlt n

/-- Upper bound $q^{\sigma_0}(n) \le 3^n$ for all $n \ge 0$. -/
theorem geomCoeff_sigmaSeq_zero_le_three_pow (n : ℕ) :
    geomCoeff (sigmaSeq 0) n ≤ (3 : ℝ) ^ n := by
  simpa [one_div, inv_zpow, zpow_neg, inv_inv, zpow_natCast] using geomCoeff_sigmaSeq_zero_le n

/-- Growth condition for the power weights $\psi_d(n) = n^d$. -/
theorem psiSeq_satisfies_bedingung (d n : ℕ) :
    0 ≤ psiSeq d n - (n : ℝ) ^ d ∧
      psiSeq d n - (n : ℝ) ^ d ≤ (psiSeq 0 n - 1) * ((n : ℝ) - 1) ^ d := by
  simp [psiSeq_apply]

/-- Growth condition for the divisor-sum weights $\sigma_d(n) = \sum_{\ell \mid n} \ell^d$. -/
theorem sigmaSeq_satisfies_bedingung (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ sigmaSeq d n - (n : ℝ) ^ d ∧
      sigmaSeq d n - (n : ℝ) ^ d ≤ (sigmaSeq 0 n - 1) * ((n : ℝ) - 1) ^ d := by
  refine ⟨sub_nonneg.mpr (pow_le_sigmaSeq d hn), ?_⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hdiff : sigmaSeq d n - (n : ℝ) ^ d = ∑ l ∈ n.divisors.erase n, (l : ℝ) ^ d := by
    rw [sigmaSeq_apply, ← Finset.add_sum_erase n.divisors (fun l ↦ (l : ℝ) ^ d) hn_mem]
    ring
  have hle : ∑ l ∈ n.divisors.erase n, (l : ℝ) ^ d ≤
      ∑ _l ∈ n.divisors.erase n, ((n : ℝ) - 1) ^ d := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hl_ne, hl_mem⟩ := Finset.mem_erase.mp hl
    have hl_dvd : l ∣ n := Nat.dvd_of_mem_divisors hl_mem
    have hl_le : l ≤ n := Nat.le_of_dvd (by omega) hl_dvd
    have hl_lt : l < n := lt_of_le_of_ne hl_le hl_ne
    have hl_cast : (l : ℝ) ≤ (n : ℝ) - 1 := by
      have : l ≤ n - 1 := by omega
      have hcast : (l : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hn, Nat.cast_one] at hcast
    exact pow_le_pow_left₀ (by positivity) hl_cast d
  have hcard_pos : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨n, hn_mem⟩
  have hcard : ((n.divisors.erase n).card : ℝ) = sigmaSeq 0 n - 1 := by
    rw [Finset.card_erase_of_mem hn_mem, Nat.cast_sub hcard_pos, Nat.cast_one, sigmaSeq_apply]
    simp
  rw [hdiff]
  refine hle.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, hcard]

end Papers.arxiv_2302_13327
