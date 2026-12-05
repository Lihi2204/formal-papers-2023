module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, "The $m$th-order Eulerian
   Numbers", arXiv:2312.17153 (v1), https://arxiv.org/abs/2312.17153v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2312_17153.EulerianFractions
public import Papers.arxiv_2312_17153.WorpitzkyStirlingFirst

import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2312_17153.ExplicitValues

/-!
# Alternative Eulerian Series, Stirling Numbers of the Second Kind, and Inversions

This module formalizes the formal and analytic power series expansions of the alternative
$m$th-order Eulerian fraction $\widehat{F}_{m; n}(t)$, their specialization at $m = 2$ to Stirling
numbers of the second kind via Gessel--Stanley's generating series, the inverse expansion of
$m$th-order Eulerian numbers in terms of the series coefficients $f_{m; n}(\ell)$, and the
resulting double-sum reciprocity formulas between unsigned Stirling numbers of the first kind and
Stirling numbers of the second kind from Tian-Xiao He, *The $m$th-order Eulerian Numbers*
(`arXiv:2312.17153v1`), under standard Lean axioms:

1. **Formal power series and analytic expansion of $\widehat{F}_{m; n}(t)$**:
   `altEulerianPowerSeries R m n` defines the formal power series
   $X S_{m; n}(X) (1 - X)^{-(m n + 1)}$ over any commutative ring $R$ using
   `PowerSeries.invOfUnit`, and `altEulerianCoeff m n l` extracts its integer coefficients
   $f_{m; n}(\ell)$ without circularity. We prove uniqueness of solutions to
   $(1 - X)^{m n + 1} F(X) = X S_{m; n}(X)$, field-level inverse representations, and analytic
   convergence $\sum_{\ell = 0}^\infty f_{m; n}(\ell) t^\ell = \widehat{F}_{m; n}(t)$ for all
   $|t| < 1$.
2. **Binomial expansion and Gessel--Stanley's second-order Stirling identity**: For $n \ge 1$,
   `altEulerianCoeff_eq_sum_higherEulerian` establishes
   $f_{m; n}(\ell) = \sum_{k = 0}^{\ell - 1} T^{(m)}_{n, k} \binom{m n + \ell - k - 1}{m n}$.
   At $m = 2$, we prove the triangular recurrence
   $f_{2; n + 1}(\ell + 1) = f_{2; n + 1}(\ell) + (\ell + 1) f_{2; n}(\ell + 1)$ and deduce
   Gessel--Stanley's identity $f_{2; n}(\ell) = S(n + \ell, \ell)$
   (`altEulerianCoeff_two_eq_stirlingSecond`), yielding the analytic generating function of
   $S(n + \ell, \ell)$, the binomial formula for $S(n + \ell, \ell)$ and $S(u, v)$, the second
   column $f_{m; n}(2) = m \cdot 2^n - (m - 1)$, and the $15$-entry third-order triangle
   $[f_{3; n}(\ell)]_{1 \le \ell \le n}$ for $1 \le n \le 5$.
3. **Inverse expansion of $T^{(m)}_{n, k}$ and Stirling reciprocity**: Extracting coefficients of
   $(1 - X)^{m n + 1} \widehat{F}_{m; n}(X) = X S_{m; n}(X)$ yields
   $T^{(m)}_{n, k} = \sum_{\ell = 1}^{k + 1} (-1)^{k + 1 - \ell} \binom{m n + 1}{k + 1 - \ell}
   f_{m; n}(\ell)$ (`higherEulerian_eq_sum_altEulerianCoeff`), its second-order specialization in
   terms of $S(n + \ell, \ell)$, worked evaluations for $T^{(2)}_{2, 0}$, $T^{(2)}_{3, 1}$, and
   $T^{(2)}_{4, 2}$, and the two double-sum identities linking $\genfrac{[}{]}{0pt}{}{n}{n - k}$
   and $S(n + \ell, \ell)$.

## Main declarations

* `Papers.arxiv_2312_17153.altEulerianPowerSeries`,
  `Papers.arxiv_2312_17153.altEulerianCoeff`,
  `Papers.arxiv_2312_17153.one_sub_X_pow_mul_mk_eq_iff`,
  `Papers.arxiv_2312_17153.hasSum_altEulerianCoeff_mul_pow`,
  `Papers.arxiv_2312_17153.tsum_altEulerianCoeff_mul_pow`: formal power series of
  $\widehat{F}_{m; n}$, series coefficients $f_{m; n}(\ell)$, uniqueness characterization, and
  analytic convergence on $(-1, 1)$.
* `Papers.arxiv_2312_17153.altEulerianCoeff_eq_sum_higherEulerian`,
  `Papers.arxiv_2312_17153.altEulerianCoeff_two_eq_stirlingSecond`,
  `Papers.arxiv_2312_17153.hasSum_stirlingSecond_mul_pow`,
  `Papers.arxiv_2312_17153.stirlingSecond_add_eq_sum_higherEulerian_two`,
  `Papers.arxiv_2312_17153.stirlingSecond_eq_sum_higherEulerian_two`: binomial expansion of
  $f_{m; n}(\ell)$, Gessel--Stanley's identity $f_{2; n}(\ell) = S(n + \ell, \ell)$, and second-kind
  Stirling evaluation formulas.
* `Papers.arxiv_2312_17153.altEulerianCoeff_one_right`,
  `Papers.arxiv_2312_17153.altEulerianCoeff_two_right`,
  `Papers.arxiv_2312_17153.altEulerianCoeff_three_two_right`,
  `Papers.arxiv_2312_17153.altEulerianCoeff_three_table`: first- and second-column closed forms
  and the $15$-entry triangle for $f_{3; n}(\ell)$.
* `Papers.arxiv_2312_17153.higherEulerian_eq_sum_altEulerianCoeff`,
  `Papers.arxiv_2312_17153.higherEulerian_two_eq_sum_stirlingSecond`: inverse expansion of
  $T^{(m)}_{n, k}$ via $f_{m; n}(\ell)$ and of $T^{(2)}_{n, k}$ via $S(n + \ell, \ell)$.
* `Papers.arxiv_2312_17153.stirlingSecond_add_eq_doubleSum_stirlingFirstInt`,
  `Papers.arxiv_2312_17153.stirlingSecond_add_eq_doubleSum_stirlingFirst`,
  `Papers.arxiv_2312_17153.stirlingSecond_doubleSum_k_one_counterexample`,
  `Papers.arxiv_2312_17153.stirlingFirstInt_sub_eq_doubleSum_stirlingSecond`,
  `Papers.arxiv_2312_17153.stirlingFirst_sub_eq_doubleSum_stirlingSecond`: double-sum reciprocity
  identities between Stirling numbers of the first and second kinds, together with a concrete
  counterexample to the $k = 1$ lower-limit typo.

## Source correspondence

- `main.tex` (`arXiv:2312.17153v1`, Section 3):
  - `\label{thm:3.4}`, `\label{3.4-3}` (`main.tex:494-534`):
    `altEulerianPowerSeries`, `altEulerianCoeff`, `hasSum_altEulerianCoeff_mul_pow`,
    `tsum_altEulerianCoeff_mul_pow`, `altEulerianCoeff_eq_sum_higherEulerian`,
    `altEulerianCoeff_two_eq_sum_higherEulerian`, `altEulerianCoeff_two_eq_stirlingSecond`,
    `hasSum_stirlingSecond_mul_pow`, `stirlingSecond_add_eq_sum_higherEulerian_two`,
    `stirlingSecond_add_eq_sum_higherEulerian_two_of_pos`,
    `stirlingSecond_eq_sum_higherEulerian_two`.
  - Example 3.5 and `\label{2.8}` (`main.tex:536-573`): `stirlingSecond_three_one`,
    `stirlingSecond_five_two`, `altEulerianCoeff_one_right`, `altEulerianCoeff_two_right`,
    `altEulerianCoeff_three_two_right`, `altEulerianCoeff_three_table`.
  - `\label{thm:3.5}`, `\label{3.5-2}` (`main.tex:577-607`):
    `higherEulerian_eq_sum_altEulerianCoeff`, `higherEulerian_two_eq_sum_altEulerianCoeff`,
    `higherEulerian_two_eq_sum_stirlingSecond`.
  - Example 3.7 (`main.tex:609-625`): `higherEulerian_two_stirlingSecond_examples`.
  - Section 3 Remark (`main.tex:700-707`): `stirlingSecond_add_eq_doubleSum_stirlingFirstInt`,
    `stirlingSecond_add_eq_doubleSum_stirlingFirst`,
    `stirlingSecond_doubleSum_k_one_counterexample`,
    `stirlingFirstInt_sub_eq_doubleSum_stirlingSecond`,
    `stirlingFirst_sub_eq_doubleSum_stirlingSecond`.

## Formalization Notes

- In the first display of the Section 3 Remark (`main.tex:703-704`, `arXiv:2312.17153v1`),
  substituting `\label{3.5-4}` into `\label{3.4-3}` is printed with outer lower limit $k = 1$
  ($\sum_{k = 1}^{\ell - 1}$) rather than $k = 0$ ($\sum_{k = 0}^{\ell - 1}$), omitting the $k = 0$
  summand. At $(n, \ell) = (2, 2)$, $S(4, 2) = 7$, whereas starting the outer sum at $k = 1$ gives
  $2 \ne 7$ (`stirlingSecond_doubleSum_k_one_counterexample`). Restoring the lower limit $k = 0$
  yields exact equality for all $n \ge 1$ and $\ell \in \mathbb{N}$
  (`stirlingSecond_add_eq_doubleSum_stirlingFirstInt`,
  `stirlingSecond_add_eq_doubleSum_stirlingFirst`).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17153

/-! ### Formal power series and analytic expansion of $\widehat{F}_{m; n}(t)$ -/

private lemma invOfUnit_one_sub_X_pow_eq_invOneSubPow (R : Type*) [CommRing R] (d : ℕ) :
    (PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) ^ (d + 1) =
      (PowerSeries.invOneSubPow R (d + 1) : R⟦X⟧) := by
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X : R⟦X⟧) = (1 : Rˣ) := by simp
  have hinv : PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 =
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by
    have hmul : (1 - PowerSeries.X : R⟦X⟧) *
        PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 = 1 :=
      PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 hconst
    have h1 : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X : R⟦X⟧) = 1 := by
      have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R 0
      simpa [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, pow_one] using h
    calc
      PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1
        = 1 * PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 := (one_mul _).symm
      _ = ((PowerSeries.invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X : R⟦X⟧)) *
            PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 := by rw [h1]
      _ = (PowerSeries.invOneSubPow R 1 : R⟦X⟧) *
            ((1 - PowerSeries.X : R⟦X⟧) * PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) :=
          mul_assoc _ _ _
      _ = (PowerSeries.invOneSubPow R 1 : R⟦X⟧) := by rw [hmul, mul_one]
  rw [hinv, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  have h0 : (PowerSeries.mk fun j ↦ ((0 + j).choose 0 : R) : R⟦X⟧) = PowerSeries.mk 1 := by
    ext j; simp
  rw [h0, PowerSeries.mk_one_pow_eq_mk_choose_add]

/-- The formal power series of the alternative $m$th-order Eulerian fraction
$\widehat{F}_{m; n}(X) = X S_{m; n}(X) (1 - X)^{-(m n + 1)}$ over a commutative ring $R$. -/
noncomputable def altEulerianPowerSeries (R : Type*) [CommRing R] (m n : ℕ) : R⟦X⟧ :=
  PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) *
    (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ (m * n + 1)

/-- Definitional expansion of `altEulerianPowerSeries`. -/
theorem altEulerianPowerSeries_def (R : Type*) [CommRing R] (m n : ℕ) :
    altEulerianPowerSeries R m n =
      PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) *
        (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ (m * n + 1) := by rfl

/-- At $n = 0$, `altEulerianPowerSeries R m 0` vanishes identically. -/
@[simp, grind =]
theorem altEulerianPowerSeries_zero_right (R : Type*) [CommRing R] (m : ℕ) :
    altEulerianPowerSeries R m 0 = 0 := by
  simp [altEulerianPowerSeries]

/-- Representation of `altEulerianPowerSeries` via `PowerSeries.invOneSubPow`. -/
theorem altEulerianPowerSeries_eq_mul_invOneSubPow (R : Type*) [CommRing R] (m n : ℕ) :
    altEulerianPowerSeries R m n =
      PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) *
        (PowerSeries.invOneSubPow R (m * n + 1) : R⟦X⟧) := by
  rw [altEulerianPowerSeries_def, invOfUnit_one_sub_X_pow_eq_invOneSubPow]

/-- Clearing the denominator $(1 - X)^{m n + 1}$ in `altEulerianPowerSeries R m n` recovers
$X S_{m; n}(X)$ over any commutative ring $R$. -/
theorem one_sub_X_pow_mul_altEulerianPowerSeries (R : Type*) [CommRing R] (m n : ℕ) :
    (1 - PowerSeries.X) ^ (m * n + 1) * altEulerianPowerSeries R m n =
      PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) := by
  rw [altEulerianPowerSeries_eq_mul_invOneSubPow]
  calc
    (1 - PowerSeries.X) ^ (m * n + 1) *
        (PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) *
          (PowerSeries.invOneSubPow R (m * n + 1) : R⟦X⟧))
      = PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) *
          ((PowerSeries.invOneSubPow R (m * n + 1) : R⟦X⟧) *
            (1 - PowerSeries.X) ^ (m * n + 1)) := by ring
    _ = PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) * 1 := by
          rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
            PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one]
    _ = PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) := mul_one _

/-- Over any field $K$, `altEulerianPowerSeries K m n` equals
$X S_{m; n}(X) ((1 - X)^{m n + 1})^{-1}$. -/
theorem altEulerianPowerSeries_eq_mul_inv (K : Type*) [Field K] (m n : ℕ) :
    altEulerianPowerSeries K m n =
      PowerSeries.X * (higherEulerianPoly K m n : K⟦X⟧) *
        ((1 - PowerSeries.X : K⟦X⟧) ^ (m * n + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : K⟦X⟧) ^ (m * n + 1)) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact one_sub_X_pow_mul_altEulerianPowerSeries K m n

private lemma coeff_altEulerianPowerSeries_raw (R : Type*) [CommRing R] (m n l : ℕ) :
    PowerSeries.coeff l (altEulerianPowerSeries R m n) =
      if n = 0 then 0
      else ((∑ k ∈ Finset.range l,
        higherEulerian m n k * (m * n + l - k - 1).choose (m * n) : ℕ) : R) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [ite_eq_right hn0]
    cases l with
    | zero =>
      rw [altEulerianPowerSeries_def, mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, PowerSeries.constantCoeff_X, zero_mul, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero]
    | succ l' =>
      rw [altEulerianPowerSeries_eq_mul_invOneSubPow, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
          PowerSeries.coeff k (higherEulerianPoly R m n : R⟦X⟧) *
            PowerSeries.coeff j (PowerSeries.mk fun r ↦ ((m * n + r).choose (m * n) : R)))]
      simp_rw [Polynomial.coeff_coe, coeff_higherEulerianPoly_of_pos R m hn, PowerSeries.coeff_mk]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.cast_mul, show m * n + (l' - k) = m * n + (l' + 1) - k - 1 by omega]

/-- The $\ell$-th coefficient $f_{m; n}(\ell)$ of the formal power series expansion
$\widehat{F}_{m; n}(X) = \sum_{\ell \ge 0} f_{m; n}(\ell) X^\ell$. -/
noncomputable def altEulerianCoeff (m n l : ℕ) : ℕ :=
  (PowerSeries.coeff l (altEulerianPowerSeries ℤ m n)).toNat

/-- Definitional expansion of `altEulerianCoeff`. -/
theorem altEulerianCoeff_def (m n l : ℕ) :
    altEulerianCoeff m n l = (PowerSeries.coeff l (altEulerianPowerSeries ℤ m n)).toNat := by
  rfl

/-- Constant-term vanishing: $f_{m; n}(0) = 0$ for all $m, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem altEulerianCoeff_zero_right (m n : ℕ) : altEulerianCoeff m n 0 = 0 := by
  rw [altEulerianCoeff_def, coeff_altEulerianPowerSeries_raw]
  split_ifs <;> simp

/-- Order-zero vanishing: $f_{m; 0}(\ell) = 0$ for all $m, \ell \in \mathbb{N}$. -/
@[simp, grind =]
theorem altEulerianCoeff_zero_mid (m l : ℕ) : altEulerianCoeff m 0 l = 0 := by
  simp [altEulerianCoeff]

/-- Over any commutative ring $R$, the $\ell$-th coefficient of `altEulerianPowerSeries R m n`
equals `(altEulerianCoeff m n l : R)`. -/
@[simp, grind =]
theorem coeff_altEulerianPowerSeries (R : Type*) [CommRing R] (m n l : ℕ) :
    PowerSeries.coeff l (altEulerianPowerSeries R m n) = (altEulerianCoeff m n l : R) := by
  rw [altEulerianCoeff_def, coeff_altEulerianPowerSeries_raw ℤ,
    coeff_altEulerianPowerSeries_raw R]
  split_ifs
  · simp
  · rw [Int.toNat_natCast]

/-- Uniqueness characterization of `altEulerianCoeff`: over any commutative ring $R$, a formal
power series $\sum_{\ell \ge 0} f(\ell) X^\ell$ satisfies
$(1 - X)^{m n + 1} \sum_{\ell \ge 0} f(\ell) X^\ell = X S_{m; n}(X)$ if and only if
$f(\ell) = f_{m; n}(\ell)$ in $R$ for every $\ell \in \mathbb{N}$. -/
theorem one_sub_X_pow_mul_mk_eq_iff (R : Type*) [CommRing R] (m n : ℕ) (f : ℕ → R) :
    (1 - PowerSeries.X) ^ (m * n + 1) * PowerSeries.mk f =
        PowerSeries.X * (higherEulerianPoly R m n : R⟦X⟧) ↔
      ∀ l : ℕ, f l = (altEulerianCoeff m n l : R) := by
  constructor
  · intro h l
    have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X : R⟦X⟧) = (1 : Rˣ) := by simp
    have hunit : (1 - PowerSeries.X : R⟦X⟧) *
        PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 = 1 :=
      PowerSeries.mul_invOfUnit (1 - PowerSeries.X) 1 hconst
    have hunit_pow :
        (1 - PowerSeries.X : R⟦X⟧) ^ (m * n + 1) *
          (PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) ^ (m * n + 1) = 1 := by
      rw [← mul_pow, hunit, one_pow]
    have hmk : PowerSeries.mk f = altEulerianPowerSeries R m n := by
      calc
        PowerSeries.mk f
          = PowerSeries.mk f * 1 := (mul_one _).symm
        _ = PowerSeries.mk f *
              ((1 - PowerSeries.X : R⟦X⟧) ^ (m * n + 1) *
                (PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) ^ (m * n + 1)) := by
              rw [hunit_pow]
        _ = ((1 - PowerSeries.X : R⟦X⟧) ^ (m * n + 1) * PowerSeries.mk f) *
              (PowerSeries.invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) ^ (m * n + 1) := by ring
        _ = altEulerianPowerSeries R m n := by rw [h, altEulerianPowerSeries_def]
    have hl := congr_arg (PowerSeries.coeff l) hmk
    simpa using hl
  · intro hf
    have hmk : PowerSeries.mk f = altEulerianPowerSeries R m n := by
      ext l
      rw [PowerSeries.coeff_mk, coeff_altEulerianPowerSeries, hf l]
    rw [hmk, one_sub_X_pow_mul_altEulerianPowerSeries]

/-! ### Binomial expansion of $f_{m; n}(\ell)$ and analytic convergence on $(-1, 1)$ -/

/-- Binomial expansion of the alternative Eulerian series coefficients: for $n \ge 1$ and all
$m, \ell \in \mathbb{N}$,
$f_{m; n}(\ell) = \sum_{k = 0}^{\ell - 1} T^{(m)}_{n, k} \binom{m n + \ell - k - 1}{m n}$. -/
theorem altEulerianCoeff_eq_sum_higherEulerian (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    altEulerianCoeff m n l =
      ∑ k ∈ Finset.range l, higherEulerian m n k * (m * n + l - k - 1).choose (m * n) := by
  have hn0 : n ≠ 0 := by omega
  rw [altEulerianCoeff_def, coeff_altEulerianPowerSeries_raw ℤ m n l, ite_eq_right hn0,
    Int.toNat_natCast]

/-- Sharpness witness for `altEulerianCoeff_eq_sum_higherEulerian` at $n = 0, \ell = 1$:
`altEulerianCoeff m 0 1 = 0`, whereas the binomial sum evaluates to $T^{(m)}_{0, 0} \binom{0}{0}
= 1$. -/
theorem altEulerianCoeff_zero_mid_one_ne_sum (m : ℕ) :
    altEulerianCoeff m 0 1 ≠
      ∑ k ∈ Finset.range 1, higherEulerian m 0 k * (m * 0 + 1 - k - 1).choose (m * 0) := by
  simp

private lemma hasSum_choose_add_mul_pow (d : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun j : ℕ ↦ ((d + j).choose d : ℝ) * t ^ j) (((1 - t) ^ (d + 1))⁻¹) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs]
  have h := hasSum_choose_mul_geometric_of_norm_lt_one d hnorm
  rw [one_div] at h
  refine h.congr_fun fun j ↦ ?_
  rw [add_comm j d]

private lemma hasSum_shifted_choose_term (d k : ℕ) (c : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun l : ℕ ↦ if k < l then c * ((d + l - k - 1).choose d : ℝ) * t ^ l else 0)
      (c * t ^ (k + 1) * ((1 - t) ^ (d + 1))⁻¹) := by
  let f : ℕ → ℝ := fun l ↦ if k < l then c * ((d + l - k - 1).choose d : ℝ) * t ^ l else 0
  have hshift : HasSum (fun j : ℕ ↦ f (j + (k + 1)))
      ((c * t ^ (k + 1)) * ((1 - t) ^ (d + 1))⁻¹) := by
    refine ((hasSum_choose_add_mul_pow d ht).mul_left (c * t ^ (k + 1))).congr_fun fun j ↦ ?_
    have hlt : k < j + (k + 1) := by omega
    have hsub : d + (j + (k + 1)) - k - 1 = d + j := by omega
    change (if k < j + (k + 1) then c * ((d + (j + (k + 1)) - k - 1).choose d : ℝ) *
      t ^ (j + (k + 1)) else 0) = _
    rw [ite_eq_left hlt, hsub, pow_add]
    ring
  have hfull := hshift.sum_range_add
  have hinit : ∑ i ∈ Finset.range (k + 1), f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬ (k < i) := by have := Finset.mem_range.mp hi; omega
    exact ite_eq_right hnot
  rwa [hinit, zero_add] at hfull

/-- Analytic power series expansion of `altEulerianFraction` on $(-1, 1)$: for all
$m, n \in \mathbb{N}$ and $|t| < 1$,
$\sum_{\ell = 0}^\infty f_{m; n}(\ell) t^\ell = \widehat{F}_{m; n}(t)$. -/
theorem hasSum_altEulerianCoeff_mul_pow (m n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun l : ℕ ↦ (altEulerianCoeff m n l : ℝ) * t ^ l) (altEulerianFraction m n t) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [altEulerianCoeff_zero_mid, Nat.cast_zero, zero_mul, altEulerianFraction_zero_right]
    exact hasSum_zero
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsum := hasSum_sum (s := Finset.range n) fun k _ ↦
      hasSum_shifted_choose_term (m * n) k (higherEulerian m n k : ℝ) ht
    have hlim :
        (∑ k ∈ Finset.range n,
          (higherEulerian m n k : ℝ) * t ^ (k + 1) * ((1 - t) ^ (m * n + 1))⁻¹) =
          altEulerianFraction m n t := by
      rw [altEulerianFraction_def, eval_higherEulerianPoly, div_eq_mul_inv, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hlim] at hsum
    refine hsum.congr_fun fun l ↦ ?_
    rw [altEulerianCoeff_eq_sum_higherEulerian m hn l, Nat.cast_sum, Finset.sum_mul]
    have h1 :
        (∑ k ∈ Finset.range n,
          if k < l then
            (higherEulerian m n k : ℝ) * ((m * n + l - k - 1).choose (m * n) : ℝ) * t ^ l
          else 0) =
        ∑ k ∈ Finset.range (min n l),
          (higherEulerian m n k : ℝ) * ((m * n + l - k - 1).choose (m * n) : ℝ) * t ^ l := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    have h2 :
        (∑ k ∈ Finset.range l,
          ((higherEulerian m n k * (m * n + l - k - 1).choose (m * n) : ℕ) : ℝ) * t ^ l) =
        ∑ k ∈ Finset.range (min n l),
          (higherEulerian m n k : ℝ) * ((m * n + l - k - 1).choose (m * n) : ℝ) * t ^ l := by
      symm
      rw [Finset.sum_subset (Finset.range_mono (min_le_right n l))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.cast_mul, mul_assoc]
      · intro k hk hnot
        have hkl : k < l := Finset.mem_range.mp hk
        have hnk : n ≤ k := by simp only [Finset.mem_range, lt_min_iff, not_and_or] at hnot; omega
        simp [higherEulerian_eq_zero_of_le m hn hnk]
    rw [h2, ← h1]

/-- Summability of $\sum_{\ell = 0}^\infty f_{m; n}(\ell) t^\ell$ on $(-1, 1)$. -/
theorem summable_altEulerianCoeff_mul_pow (m n : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun l : ℕ ↦ (altEulerianCoeff m n l : ℝ) * t ^ l) :=
  (hasSum_altEulerianCoeff_mul_pow m n ht).summable

/-- `tsum` evaluation $\sum_{\ell = 0}^\infty f_{m; n}(\ell) t^\ell = \widehat{F}_{m; n}(t)$ for
all $m, n \in \mathbb{N}$ and $|t| < 1$. -/
theorem tsum_altEulerianCoeff_mul_pow (m n : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' l : ℕ, (altEulerianCoeff m n l : ℝ) * t ^ l) = altEulerianFraction m n t :=
  (hasSum_altEulerianCoeff_mul_pow m n ht).tsum_eq

/-! ### Gessel--Stanley's identity and Stirling numbers of the second kind -/

/-- Second-order ($m = 2$) specialization of the binomial expansion of $f_{2; n}(\ell)$ for
$n \ge 1$:
$f_{2; n}(\ell) = \sum_{k = 0}^{\ell - 1} T^{(2)}_{n, k} \binom{2 n + \ell - k - 1}{2 n}$. -/
theorem altEulerianCoeff_two_eq_sum_higherEulerian {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    altEulerianCoeff 2 n l =
      ∑ k ∈ Finset.range l, higherEulerian 2 n k * (2 * n + l - k - 1).choose (2 * n) :=
  altEulerianCoeff_eq_sum_higherEulerian 2 hn l

private lemma altEulerianCoeff_eq_sum_range_order {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (l : ℕ) :
    altEulerianCoeff m n l =
      ∑ k ∈ Finset.range n, higherEulerian m n k * (m * n + l - k - 1).choose (m * n) := by
  have hpos : 1 ≤ m * n := Nat.mul_pos hm hn
  rw [altEulerianCoeff_eq_sum_higherEulerian m hn l]
  have h1 :
      ∑ k ∈ Finset.range l, higherEulerian m n k * (m * n + l - k - 1).choose (m * n) =
        ∑ k ∈ Finset.range (min n l),
          higherEulerian m n k * (m * n + l - k - 1).choose (m * n) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_right n l)) fun k hk hnot ↦ ?_
    have hkl : k < l := Finset.mem_range.mp hk
    have hnk : n ≤ k := by simp only [Finset.mem_range, lt_min_iff, not_and_or] at hnot; omega
    rw [higherEulerian_eq_zero_of_le m hn hnk, zero_mul]
  have h2 :
      ∑ k ∈ Finset.range n, higherEulerian m n k * (m * n + l - k - 1).choose (m * n) =
        ∑ k ∈ Finset.range (min n l),
          higherEulerian m n k * (m * n + l - k - 1).choose (m * n) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_left n l)) fun k hk hnot ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hlk : l ≤ k := by simp only [Finset.mem_range, lt_min_iff, not_and_or] at hnot; omega
    rw [Nat.choose_eq_zero_of_lt (by omega : m * n + l - k - 1 < m * n), mul_zero]
  rw [h1, ← h2]

private lemma gessel_stanley_choose_step {M k : ℕ} (hk : k ≤ M) (l : ℕ) :
    (k + 1) * (M + l + 1 - k).choose (M + 1) + (M - k) * (M + l - k).choose (M + 1) =
      (l + 1) * (M + l - k).choose M := by
  set A := M + l - k
  have hA1 : M + l + 1 - k = A + 1 := by omega
  rw [hA1]
  have hpascal :
      (k + 1) * (A + 1).choose (M + 1) + (M - k) * A.choose (M + 1) =
        (k + 1) * A.choose M + (M + 1) * A.choose (M + 1) := by
    rw [Nat.choose_succ_succ A M]
    have hsum : (k + 1) + (M - k) = M + 1 := by omega
    calc
      (k + 1) * (A.choose M + A.choose (M + 1)) + (M - k) * A.choose (M + 1)
        = (k + 1) * A.choose M + ((k + 1) + (M - k)) * A.choose (M + 1) := by ring
      _ = (k + 1) * A.choose M + (M + 1) * A.choose (M + 1) := by rw [hsum]
  have habs : (M + 1) * A.choose (M + 1) = (A - M) * A.choose M := by
    rw [mul_comm (M + 1), Nat.choose_succ_right_eq A M, mul_comm]
  rw [hpascal, habs, ← add_mul]
  by_cases hkl : k ≤ l
  · have hcoeff : (k + 1) + (A - M) = l + 1 := by omega
    rw [hcoeff]
  · have hlt : A < M := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero]

/-- Triangular recurrence for the second-order Eulerian series coefficients: for $n \ge 1$ and all
$\ell \in \mathbb{N}$,
$f_{2; n + 1}(\ell + 1) = f_{2; n + 1}(\ell) + (\ell + 1) f_{2; n}(\ell + 1)$. -/
theorem altEulerianCoeff_two_succ_succ {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    altEulerianCoeff 2 (n + 1) (l + 1) =
      altEulerianCoeff 2 (n + 1) l + (l + 1) * altEulerianCoeff 2 n (l + 1) := by
  have hm2 : 1 ≤ 2 := by decide
  cases l with
  | zero =>
    rw [altEulerianCoeff_zero_right, zero_add, one_mul,
      altEulerianCoeff_eq_sum_higherEulerian 2 (Nat.succ_pos n) 1,
      altEulerianCoeff_eq_sum_higherEulerian 2 hn 1, Finset.sum_range_one, Finset.sum_range_one]
    simp
  | succ l' =>
    set l := l' + 1
    rw [altEulerianCoeff_eq_sum_range_order hm2 (Nat.succ_pos n) (l + 1),
      altEulerianCoeff_eq_sum_range_order hm2 (Nat.succ_pos n) l,
      altEulerianCoeff_eq_sum_range_order hm2 hn (l + 1)]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            higherEulerian 2 (n + 1) k * (2 * (n + 1) + (l + 1) - k - 1).choose (2 * (n + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            higherEulerian 2 (n + 1) k * (2 * (n + 1) + l - k - 1).choose (2 * (n + 1))) +
          ∑ k ∈ Finset.range (n + 1),
            higherEulerian 2 (n + 1) k * (2 * n + l + 1 - k).choose (2 * n + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      have htop : 2 * (n + 1) + (l + 1) - k - 1 = (2 * n + l + 1 - k) + 1 := by omega
      have hbot : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have hprev : 2 * (n + 1) + l - k - 1 = 2 * n + l + 1 - k := by omega
      rw [hprev, htop, hbot, Nat.choose_succ_succ]
      change higherEulerian 2 (n + 1) k *
          ((2 * n + l + 1 - k).choose (2 * n + 1) +
            (2 * n + l + 1 - k).choose ((2 * n + 1) + 1)) = _
      ring
    rw [hsplit]
    congr 1
    calc
      ∑ k ∈ Finset.range (n + 1),
          higherEulerian 2 (n + 1) k * (2 * n + l + 1 - k).choose (2 * n + 1)
        = higherEulerian 2 (n + 1) 0 * (2 * n + l + 1 - 0).choose (2 * n + 1) +
            ∑ j ∈ Finset.range n,
              higherEulerian 2 (n + 1) (j + 1) * (2 * n + l + 1 - (j + 1)).choose (2 * n + 1) := by
          rw [Finset.sum_range_succ', add_comm]
      _ = higherEulerian 2 n 0 * (2 * n + l + 1 - 0).choose (2 * n + 1) +
            (∑ j ∈ Finset.range n,
              (j + 2) * higherEulerian 2 n (j + 1) *
                (2 * n + l + 1 - (j + 1)).choose (2 * n + 1) +
              ∑ j ∈ Finset.range n,
                (2 * n - j) * higherEulerian 2 n j * (2 * n + l - j).choose (2 * n + 1)) := by
          rw [higherEulerian_zero_right, higherEulerian_zero_right, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          rw [higherEulerian_succ_succ hm2 hn j, add_mul]
          congr 2
          rw [show 2 * n + l + 1 - (j + 1) = 2 * n + l - j by omega]
      _ = (∑ k ∈ Finset.range (n + 1),
              (k + 1) * higherEulerian 2 n k * (2 * n + l + 1 - k).choose (2 * n + 1)) +
            ∑ k ∈ Finset.range n,
              (2 * n - k) * higherEulerian 2 n k * (2 * n + l - k).choose (2 * n + 1) := by
          rw [← add_assoc]
          congr 1
          rw [Finset.sum_range_succ'
            (fun k ↦ (k + 1) * higherEulerian 2 n k * (2 * n + l + 1 - k).choose (2 * n + 1)) n,
            add_comm]
          simp [Nat.add_assoc]
      _ = (∑ k ∈ Finset.range n,
              (k + 1) * higherEulerian 2 n k * (2 * n + l + 1 - k).choose (2 * n + 1)) +
            ∑ k ∈ Finset.range n,
              (2 * n - k) * higherEulerian 2 n k * (2 * n + l - k).choose (2 * n + 1) := by
          rw [Finset.sum_range_succ, higherEulerian_eq_zero_of_le 2 hn le_rfl]
          simp
      _ = ∑ k ∈ Finset.range n,
            higherEulerian 2 n k *
              ((k + 1) * (2 * n + l + 1 - k).choose (2 * n + 1) +
                (2 * n - k) * (2 * n + l - k).choose (2 * n + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range n,
            higherEulerian 2 n k * ((l + 1) * (2 * n + l - k).choose (2 * n)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ 2 * n := by have := Finset.mem_range.mp hk; omega
          rw [gessel_stanley_choose_step hkn l]
      _ = (l + 1) * ∑ k ∈ Finset.range n,
            higherEulerian 2 n k * (2 * n + (l + 1) - k - 1).choose (2 * n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k < n := Finset.mem_range.mp hk
          rw [show 2 * n + (l + 1) - k - 1 = 2 * n + l - k by omega]
          ring

/-- **Gessel--Stanley's identity** for the second-order Eulerian power series: for every $n \ge 1$
and $\ell \in \mathbb{N}$, $f_{2; n}(\ell) = S(n + \ell, \ell)$. -/
theorem altEulerianCoeff_two_eq_stirlingSecond {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    altEulerianCoeff 2 n l = (n + l).stirlingSecond l := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction d generalizing l with
  | zero =>
    rw [altEulerianCoeff_eq_sum_range_order (by decide : 1 ≤ 2) le_rfl l, Finset.sum_range_one,
      higherEulerian_zero_right, one_mul, show 2 * 1 + l - 0 - 1 = l + 1 by omega,
      show 2 * 1 = 2 by rfl, show 1 + l = l + 1 by omega, Nat.stirlingSecond_succ_self_left]
  | succ d ih =>
    induction l with
    | zero => simp
    | succ l ih_l =>
      rw [altEulerianCoeff_two_succ_succ (Nat.succ_pos d) l, ih_l, ih (l + 1),
        show d + 1 + 1 + (l + 1) = (d + 1 + l + 1) + 1 by omega,
        Nat.stirlingSecond_succ_succ, show d + 1 + (l + 1) = d + 1 + l + 1 by omega,
        show d + 1 + 1 + l = d + 1 + l + 1 by omega, add_comm]

/-- Formal power series form of Gessel--Stanley's identity over any commutative ring $R$: for
$n \ge 1$, `altEulerianPowerSeries R 2 n` has coefficients $S(n + \ell, \ell)$. -/
theorem altEulerianPowerSeries_two_eq_mk_stirlingSecond (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    altEulerianPowerSeries R 2 n =
      PowerSeries.mk (fun l : ℕ ↦ ((n + l).stirlingSecond l : R)) := by
  ext l
  rw [coeff_altEulerianPowerSeries, PowerSeries.coeff_mk,
    altEulerianCoeff_two_eq_stirlingSecond hn l]

/-- Analytic generating series for Stirling numbers of the second kind on $(-1, 1)$: for $n \ge 1$
and $|t| < 1$, $\sum_{\ell = 0}^\infty S(n + \ell, \ell) t^\ell = \widehat{F}_{2; n}(t)$. -/
theorem hasSum_stirlingSecond_mul_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun l : ℕ ↦ ((n + l).stirlingSecond l : ℝ) * t ^ l) (altEulerianFraction 2 n t) := by
  refine (hasSum_altEulerianCoeff_mul_pow 2 n ht).congr_fun fun l ↦ ?_
  rw [altEulerianCoeff_two_eq_stirlingSecond hn l]

/-- `tsum` form of Gessel--Stanley's generating function on $(-1, 1)$: for $n \ge 1$ and $|t| < 1$,
$\sum_{\ell = 0}^\infty S(n + \ell, \ell) t^\ell = \widehat{F}_{2; n}(t)$. -/
theorem tsum_stirlingSecond_mul_pow {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| < 1) :
    (∑' l : ℕ, ((n + l).stirlingSecond l : ℝ) * t ^ l) = altEulerianFraction 2 n t :=
  (hasSum_stirlingSecond_mul_pow hn ht).tsum_eq

/-- Binomial expansion of Stirling numbers of the second kind via second-order Eulerian numbers:
for $n \ge 1$ and all $\ell \in \mathbb{N}$,
$S(n + \ell, \ell) = \sum_{k = 0}^{\ell - 1} T^{(2)}_{n, k} \binom{2 n + \ell - k - 1}{2 n}$. -/
theorem stirlingSecond_add_eq_sum_higherEulerian_two {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (n + l).stirlingSecond l =
      ∑ k ∈ Finset.range l, higherEulerian 2 n k * (2 * n + l - k - 1).choose (2 * n) := by
  rw [← altEulerianCoeff_two_eq_stirlingSecond hn l, altEulerianCoeff_two_eq_sum_higherEulerian hn]

/-- Extended domain form of `stirlingSecond_add_eq_sum_higherEulerian_two`: holds whenever
$1 \le n + \ell$ (including $n = 0, \ell \ge 1$, where both sides equal $1$). -/
theorem stirlingSecond_add_eq_sum_higherEulerian_two_of_pos {n l : ℕ} (hpos : 1 ≤ n + l) :
    (n + l).stirlingSecond l =
      ∑ k ∈ Finset.range l, higherEulerian 2 n k * (2 * n + l - k - 1).choose (2 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [zero_add, mul_zero, Nat.stirlingSecond_self, Nat.choose_zero_right, mul_one]
    rw [Finset.sum_range_succ', higherEulerian_zero_right]
    have hrest : ∑ k ∈ Finset.range l', higherEulerian 2 0 (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [higherEulerian_def, stirlingPermFinset_zero_right, Finset.filter_singleton,
        wordDescentCount_nil]
      simp
    rw [hrest, zero_add]
  · exact stirlingSecond_add_eq_sum_higherEulerian_two (Nat.pos_of_ne_zero hn0) l

/-- Sharpness witness at $(n, \ell) = (0, 0)$: `Nat.stirlingSecond 0 0 = 1`, whereas the empty sum
over `Finset.range 0` is $0$. -/
theorem stirlingSecond_zero_zero_ne_sum_higherEulerian_two :
    (0 + 0 : ℕ).stirlingSecond 0 ≠
      ∑ k ∈ Finset.range 0, higherEulerian 2 0 k * (2 * 0 + 0 - k - 1).choose (2 * 0) := by
  simp

/-- Direct evaluation scheme for $S(u, v)$ substituting $(n, \ell) = (u - v, v)$: for $1 \le u$ and
$v \le u$,
$S(u, v) =
\sum_{k = 0}^{v - 1} T^{(2)}_{u - v, k} \binom{2(u - v) + v - k - 1}{2(u - v)}$. -/
theorem stirlingSecond_eq_sum_higherEulerian_two {u v : ℕ} (hu : 1 ≤ u) (hvu : v ≤ u) :
    u.stirlingSecond v =
      ∑ k ∈ Finset.range v,
        higherEulerian 2 (u - v) k * (2 * (u - v) + v - k - 1).choose (2 * (u - v)) := by
  have h := stirlingSecond_add_eq_sum_higherEulerian_two_of_pos
    (n := u - v) (l := v) (by omega)
  rwa [Nat.sub_add_cancel hvu] at h

/-! ### Worked Stirling evaluations, first and second columns, and the $f_{3; n}(\ell)$ triangle -/

private lemma choose_two_eq (n : ℕ) : n.choose 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

private lemma choose_three_eq (n : ℕ) : n.choose 3 = n * (n - 1) * (n - 2) / 6 := by
  have hf3 : Nat.factorial 3 = 6 := rfl
  rw [Nat.choose_eq_descFactorial_div_factorial, hf3,
    show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  congr 1
  ring

private lemma choose_four_eq (n : ℕ) : n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
  have hf4 : Nat.factorial 4 = 24 := rfl
  rw [Nat.choose_eq_descFactorial_div_factorial, hf4,
    show (4 : ℕ) = 3 + 1 by rfl, Nat.descFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  congr 1
  ring

private lemma eval_sum_two {a : ℕ → ℕ} {v0 v1 : ℕ} (d : ℕ) (h0 : a 0 = v0) (h1 : a 1 = v1) :
    ∑ k ∈ Finset.range 2, a k * (d + 2 - k - 1).choose d =
      v0 * (d + 1) + v1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1,
    show d + (1 + 1) - 0 - 1 = d + 1 by omega, show d + (1 + 1) - 1 - 1 = d by omega,
    Nat.choose_succ_self_right, Nat.choose_self, mul_one]

private lemma eval_sum_three {a : ℕ → ℕ} {v0 v1 v2 : ℕ} (d : ℕ)
    (h0 : a 0 = v0) (h1 : a 1 = v1) (h2 : a 2 = v2) :
    ∑ k ∈ Finset.range 3, a k * (d + 3 - k - 1).choose d =
      v0 * ((d + 2) * (d + 1) / 2) + v1 * (d + 1) + v2 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2,
    show d + (1 + 1 + 1) - 0 - 1 = d + 2 by omega,
    show d + (1 + 1 + 1) - 1 - 1 = d + 1 by omega,
    show d + (1 + 1 + 1) - (1 + 1) - 1 = d by omega,
    ← Nat.choose_symm (Nat.le_add_right d 2), show d + 2 - d = 2 by omega, choose_two_eq,
    show d + 2 - 1 = d + 1 by omega, Nat.choose_succ_self_right, Nat.choose_self, mul_one]

private lemma eval_sum_four {a : ℕ → ℕ} {v0 v1 v2 v3 : ℕ} (d : ℕ)
    (h0 : a 0 = v0) (h1 : a 1 = v1) (h2 : a 2 = v2) (h3 : a 3 = v3) :
    ∑ k ∈ Finset.range 4, a k * (d + 4 - k - 1).choose d =
      v0 * ((d + 3) * (d + 2) * (d + 1) / 6) + v1 * ((d + 2) * (d + 1) / 2) +
        v2 * (d + 1) + v3 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, Finset.sum_range_succ,
    show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3,
    show d + (1 + 1 + 1 + 1) - 0 - 1 = d + 3 by omega,
    show d + (1 + 1 + 1 + 1) - 1 - 1 = d + 2 by omega,
    show d + (1 + 1 + 1 + 1) - (1 + 1) - 1 = d + 1 by omega,
    show d + (1 + 1 + 1 + 1) - (1 + 1 + 1) - 1 = d by omega,
    ← Nat.choose_symm (Nat.le_add_right d 3), show d + 3 - d = 3 by omega, choose_three_eq,
    ← Nat.choose_symm (Nat.le_add_right d 2), show d + 2 - d = 2 by omega, choose_two_eq,
    show d + 3 - 1 = d + 2 by omega, show d + 3 - 2 = d + 1 by omega,
    show d + 2 - 1 = d + 1 by omega, Nat.choose_succ_self_right, Nat.choose_self, mul_one]

private lemma eval_sum_five {a : ℕ → ℕ} {v0 v1 v2 v3 v4 : ℕ} (d : ℕ)
    (h0 : a 0 = v0) (h1 : a 1 = v1) (h2 : a 2 = v2) (h3 : a 3 = v3) (h4 : a 4 = v4) :
    ∑ k ∈ Finset.range 5, a k * (d + 5 - k - 1).choose d =
      v0 * ((d + 4) * (d + 3) * (d + 2) * (d + 1) / 24) +
        v1 * ((d + 3) * (d + 2) * (d + 1) / 6) + v2 * ((d + 2) * (d + 1) / 2) +
        v3 * (d + 1) + v4 := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, Finset.sum_range_succ,
    show (4 : ℕ) = 3 + 1 by rfl, Finset.sum_range_succ,
    show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2, h3, h4,
    show d + (1 + 1 + 1 + 1 + 1) - 0 - 1 = d + 4 by omega,
    show d + (1 + 1 + 1 + 1 + 1) - 1 - 1 = d + 3 by omega,
    show d + (1 + 1 + 1 + 1 + 1) - (1 + 1) - 1 = d + 2 by omega,
    show d + (1 + 1 + 1 + 1 + 1) - (1 + 1 + 1) - 1 = d + 1 by omega,
    show d + (1 + 1 + 1 + 1 + 1) - (1 + 1 + 1 + 1) - 1 = d by omega,
    ← Nat.choose_symm (Nat.le_add_right d 4), show d + 4 - d = 4 by omega, choose_four_eq,
    ← Nat.choose_symm (Nat.le_add_right d 3), show d + 3 - d = 3 by omega, choose_three_eq,
    ← Nat.choose_symm (Nat.le_add_right d 2), show d + 2 - d = 2 by omega, choose_two_eq,
    show d + 4 - 1 = d + 3 by omega, show d + 4 - 2 = d + 2 by omega,
    show d + 4 - 3 = d + 1 by omega, show d + 3 - 1 = d + 2 by omega,
    show d + 3 - 2 = d + 1 by omega, show d + 2 - 1 = d + 1 by omega,
    Nat.choose_succ_self_right, Nat.choose_self, mul_one]

/-- Worked evaluation $S(3, 1) = 1$ via $(n, \ell) = (2, 1)$ in
`stirlingSecond_add_eq_sum_higherEulerian_two`. -/
theorem stirlingSecond_three_one :
    Nat.stirlingSecond 3 1 = 1 ∧
      ∑ k ∈ Finset.range 1, higherEulerian 2 2 k * (2 * 2 + 1 - k - 1).choose (2 * 2) = 1 := by
  have hsum :
      ∑ k ∈ Finset.range 1, higherEulerian 2 2 k * (2 * 2 + 1 - k - 1).choose (2 * 2) = 1 := by
    rw [Finset.sum_range_one]
    simp only [higherEulerian_zero_right]
    norm_num
  refine ⟨?_, hsum⟩
  have heq := stirlingSecond_add_eq_sum_higherEulerian_two (n := 2) (by decide) 1
  exact heq.trans hsum

/-- Worked evaluation $S(5, 2) = 15$ via $(n, \ell) = (3, 2)$ in
`stirlingSecond_add_eq_sum_higherEulerian_two`. -/
theorem stirlingSecond_five_two :
    Nat.stirlingSecond 5 2 = 15 ∧
      ∑ k ∈ Finset.range 2, higherEulerian 2 3 k * (2 * 3 + 2 - k - 1).choose (2 * 3) = 15 := by
  have hsum :
      ∑ k ∈ Finset.range 2, higherEulerian 2 3 k * (2 * 3 + 2 - k - 1).choose (2 * 3) = 15 :=
    (eval_sum_two (2 * 3) (higherEulerian_zero_right 2 3)
      higherEulerian_two_three_one).trans (by norm_num)
  refine ⟨(stirlingSecond_add_eq_sum_higherEulerian_two (n := 3) (by decide) 2).trans hsum, hsum⟩

/-- First column of $f_{m; n}(\ell)$: for all $m \in \mathbb{N}$ and $n \ge 1$,
$f_{m; n}(1) = 1$. -/
@[simp, grind =]
theorem altEulerianCoeff_one_right (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    altEulerianCoeff m n 1 = 1 := by
  rw [altEulerianCoeff_eq_sum_higherEulerian m hn 1, Finset.sum_range_one,
    higherEulerian_zero_right, one_mul, show m * n + 1 - 0 - 1 = m * n by omega, Nat.choose_self]

/-- Second column closed form of $f_{m; n}(\ell)$: for $1 \le m$ and $1 \le n$,
$f_{m; n}(2) = m \cdot 2^n - (m - 1)$. -/
theorem altEulerianCoeff_two_right {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    altEulerianCoeff m n 2 = m * 2 ^ n - (m - 1) := by
  rw [altEulerianCoeff_eq_sum_higherEulerian m hn 2, Finset.sum_range_succ, Finset.sum_range_one,
    higherEulerian_zero_right, one_mul, higherEulerian_one_right_col,
    show m * n + 2 - 0 - 1 = m * n + 1 by omega, show m * n + 2 - 1 - 1 = m * n by omega,
    Nat.choose_succ_self_right, Nat.choose_self, mul_one]
  have hpow : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ k ih => have := Nat.one_le_pow k 2 (by decide); rw [pow_succ']; omega
  have hmul_le : m * (n + 1) ≤ m * 2 ^ n := Nat.mul_le_mul_left m hpow
  have hdist : m * (2 ^ n - n - 1) = m * 2 ^ n - m * (n + 1) := by
    rw [Nat.sub_sub, Nat.mul_sub_left_distrib]
  have hexp : m * (n + 1) = m * n + m := by ring
  rw [hdist]
  omega

/-- Third-order ($m = 3$) second column closed form: for $n \ge 1$,
$f_{3; n}(2) = 3 \cdot 2^n - 2$. -/
theorem altEulerianCoeff_three_two_right {n : ℕ} (hn : 1 ≤ n) :
    altEulerianCoeff 3 n 2 = 3 * 2 ^ n - 2 :=
  altEulerianCoeff_two_right (by decide : 1 ≤ 3) hn

/-- Complete $15$-entry triangle $[f_{3; n}(\ell)]_{1 \le \ell \le n}$ for $n = 1, \ldots, 5$:
row $1$: $[1]$; row $2$: $[1, 10]$; row $3$: $[1, 22, 190]$; row $4$: $[1, 46, 661, 5396]$;
row $5$: $[1, 94, 2170, 25830, 204645]$. -/
theorem altEulerianCoeff_three_table :
    altEulerianCoeff 3 1 1 = 1 ∧
      altEulerianCoeff 3 2 1 = 1 ∧ altEulerianCoeff 3 2 2 = 10 ∧
      altEulerianCoeff 3 3 1 = 1 ∧ altEulerianCoeff 3 3 2 = 22 ∧ altEulerianCoeff 3 3 3 = 190 ∧
      altEulerianCoeff 3 4 1 = 1 ∧ altEulerianCoeff 3 4 2 = 46 ∧ altEulerianCoeff 3 4 3 = 661 ∧
      altEulerianCoeff 3 4 4 = 5396 ∧
      altEulerianCoeff 3 5 1 = 1 ∧ altEulerianCoeff 3 5 2 = 94 ∧ altEulerianCoeff 3 5 3 = 2170 ∧
      altEulerianCoeff 3 5 4 = 25830 ∧ altEulerianCoeff 3 5 5 = 204645 := by
  have hm3 : 1 ≤ 3 := by decide
  have h31 := higherEulerian_three_one hm3
  have h32 := higherEulerian_three_two hm3
  have h41 := higherEulerian_four_one hm3
  have h42 := higherEulerian_four_two hm3
  have h43 := higherEulerian_four_three hm3
  have h51 := higherEulerian_five_one hm3
  have h52 := higherEulerian_five_two hm3
  have h53 := higherEulerian_five_three hm3
  have h54 := higherEulerian_five_four hm3
  refine ⟨altEulerianCoeff_one_right 3 le_rfl,
    altEulerianCoeff_one_right 3 (by decide), ?_,
    altEulerianCoeff_one_right 3 (by decide), ?_, ?_,
    altEulerianCoeff_one_right 3 (by decide), ?_, ?_, ?_,
    altEulerianCoeff_one_right 3 (by decide), ?_, ?_, ?_, ?_⟩
  · simpa using altEulerianCoeff_three_two_right (n := 2) (by decide)
  · simpa using altEulerianCoeff_three_two_right (n := 3) (by decide)
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 3).trans
      ((eval_sum_three (3 * 3) (higherEulerian_zero_right 3 3) h31 h32).trans (by norm_num))
  · simpa using altEulerianCoeff_three_two_right (n := 4) (by decide)
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 3).trans
      ((eval_sum_three (3 * 4) (higherEulerian_zero_right 3 4) h41 h42).trans (by norm_num))
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 4).trans
      ((eval_sum_four (3 * 4) (higherEulerian_zero_right 3 4) h41 h42 h43).trans (by norm_num))
  · simpa using altEulerianCoeff_three_two_right (n := 5) (by decide)
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 3).trans
      ((eval_sum_three (3 * 5) (higherEulerian_zero_right 3 5) h51 h52).trans (by norm_num))
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 4).trans
      ((eval_sum_four (3 * 5) (higherEulerian_zero_right 3 5) h51 h52 h53).trans (by norm_num))
  · exact (altEulerianCoeff_eq_sum_higherEulerian 3 (by decide) 5).trans
      ((eval_sum_five (3 * 5) (higherEulerian_zero_right 3 5) h51 h52 h53 h54).trans (by norm_num))

/-! ### Inverse expansion of $T^{(m)}_{n, k}$ via $f_{m; n}(\ell)$ and $S(n + \ell, \ell)$ -/

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (N j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : R⟦X⟧) ^ N) = (-1 : R) ^ j * (N.choose j : R) := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ N = (((1 - Polynomial.X : R[X]) ^ N).toPowerSeries) := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - Polynomial.X : R[X]) ^ N =
      ∑ i ∈ Finset.range (N + 1), Polynomial.C ((-1 : R) ^ i * (N.choose i : R)) *
        Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  rw [hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦ hlt (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero]

/-- Inverse relation over any commutative ring $R$: for $n \ge 1$ and all $m, k \in \mathbb{N}$,
$T^{(m)}_{n, k} = \sum_{\ell = 1}^{k + 1} (-1)^{k + 1 - \ell} \binom{m n + 1}{k + 1 - \ell}
f_{m; n}(\ell)$. -/
theorem cast_higherEulerian_eq_sum_altEulerianCoeff (R : Type*) [CommRing R] (m : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    (higherEulerian m n k : R) =
      ∑ l ∈ Finset.Icc 1 (k + 1),
        (-1 : R) ^ (k + 1 - l) * (((m * n + 1).choose (k + 1 - l) : ℕ) : R) *
          (altEulerianCoeff m n l : R) := by
  have hid := congr_arg (PowerSeries.coeff (k + 1))
    (one_sub_X_pow_mul_altEulerianPowerSeries R m n)
  rw [mul_comm, PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe,
    coeff_higherEulerianPoly_of_pos R m hn k, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l j ↦
      PowerSeries.coeff l (altEulerianPowerSeries R m n) *
        PowerSeries.coeff j ((1 - PowerSeries.X : R⟦X⟧) ^ (m * n + 1)))] at hid
  rw [← hid]
  have hrange : Finset.range (k + 1 + 1) = insert 0 (Finset.Icc 1 (k + 1)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp_rw [coeff_altEulerianPowerSeries, coeff_one_sub_X_pow]
  rw [altEulerianCoeff_zero_right, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Inverse relation expressing $m$th-order Eulerian numbers in terms of the series coefficients
$f_{m; n}(\ell)$ over $\mathbb{Z}$: for $n \ge 1$ and all $m, k \in \mathbb{N}$,
$T^{(m)}_{n, k} = \sum_{\ell = 1}^{k + 1} (-1)^{k + 1 - \ell} \binom{m n + 1}{k + 1 - \ell}
f_{m; n}(\ell)$. -/
theorem higherEulerian_eq_sum_altEulerianCoeff (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (higherEulerian m n k : ℤ) =
      ∑ l ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + 1 - l) * (((m * n + 1).choose (k + 1 - l) : ℕ) : ℤ) *
          (altEulerianCoeff m n l : ℤ) :=
  cast_higherEulerian_eq_sum_altEulerianCoeff ℤ m hn k

/-- Sharpness witness for `higherEulerian_eq_sum_altEulerianCoeff` at $n = 0, k = 0$:
`higherEulerian m 0 0 = 1`, whereas every `altEulerianCoeff m 0 l = 0`, making the sum $0$. -/
theorem higherEulerian_zero_zero_ne_sum_altEulerianCoeff (m : ℕ) :
    (higherEulerian m 0 0 : ℤ) ≠
      ∑ l ∈ Finset.Icc 1 (0 + 1),
        (-1 : ℤ) ^ (0 + 1 - l) * (((m * 0 + 1).choose (0 + 1 - l) : ℕ) : ℤ) *
          (altEulerianCoeff m 0 l : ℤ) := by
  simp

/-- Second-order ($m = 2$) inverse relation in terms of $f_{2; n}(\ell)$ for $n \ge 1$:
$T^{(2)}_{n, k} = \sum_{\ell = 1}^{k + 1} (-1)^{k + 1 - \ell} \binom{2 n + 1}{k + 1 - \ell}
f_{2; n}(\ell)$. -/
theorem higherEulerian_two_eq_sum_altEulerianCoeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (higherEulerian 2 n k : ℤ) =
      ∑ l ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + 1 - l) * (((2 * n + 1).choose (k + 1 - l) : ℕ) : ℤ) *
          (altEulerianCoeff 2 n l : ℤ) :=
  higherEulerian_eq_sum_altEulerianCoeff 2 hn k

/-- Second-order ($m = 2$) inverse relation expressing $T^{(2)}_{n, k}$ in terms of Stirling
numbers of the second kind: for $n \ge 1$ and all $k \in \mathbb{N}$,
$T^{(2)}_{n, k} = \sum_{\ell = 1}^{k + 1} (-1)^{k + 1 - \ell} \binom{2 n + 1}{k + 1 - \ell}
S(n + \ell, \ell)$. -/
theorem higherEulerian_two_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (higherEulerian 2 n k : ℤ) =
      ∑ l ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + 1 - l) * (((2 * n + 1).choose (k + 1 - l) : ℕ) : ℤ) *
          ((n + l).stirlingSecond l : ℤ) := by
  rw [higherEulerian_two_eq_sum_altEulerianCoeff hn k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [altEulerianCoeff_two_eq_stirlingSecond hn l]

private lemma stirlingSecond_four_two : Nat.stirlingSecond 4 2 = 7 := by
  have h1 := altEulerianCoeff_two_eq_stirlingSecond (n := 2) (by decide) 2
  have h2 := altEulerianCoeff_two_right (m := 2) (n := 2) (by decide) (by decide)
  exact h1.symm.trans h2

private lemma stirlingSecond_six_two : Nat.stirlingSecond 6 2 = 31 := by
  have h1 := altEulerianCoeff_two_eq_stirlingSecond (n := 4) (by decide) 2
  have h2 := altEulerianCoeff_two_right (m := 2) (n := 4) (by decide) (by decide)
  exact h1.symm.trans h2

private lemma stirlingSecond_seven_three : Nat.stirlingSecond 7 3 = 301 := by
  have hm2 : 1 ≤ 2 := by decide
  have h41 := higherEulerian_four_one hm2
  have h42 := higherEulerian_four_two hm2
  exact (stirlingSecond_add_eq_sum_higherEulerian_two (n := 4) (by decide) 3).trans
    ((eval_sum_three (2 * 4) (higherEulerian_zero_right 2 4) h41 h42).trans (by norm_num))

/-- Worked alternating-sum evaluations of second-order Eulerian numbers via Stirling numbers of the
second kind: $T^{(2)}_{2, 0} = 1$, $T^{(2)}_{3, 1} = 8$, and $T^{(2)}_{4, 2} = 58$. -/
theorem higherEulerian_two_stirlingSecond_examples :
    (∑ l ∈ Finset.Icc 1 1,
        (-1 : ℤ) ^ (1 - l) * ((Nat.choose 5 (1 - l) : ℕ) : ℤ) *
          ((2 + l).stirlingSecond l : ℤ)) = 1 ∧
      higherEulerian 2 2 0 = 1 ∧
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℤ) ^ (2 - l) * ((Nat.choose 7 (2 - l) : ℕ) : ℤ) *
          ((3 + l).stirlingSecond l : ℤ)) = 8 ∧
      higherEulerian 2 3 1 = 8 ∧
      (∑ l ∈ Finset.Icc 1 3,
        (-1 : ℤ) ^ (3 - l) * ((Nat.choose 9 (3 - l) : ℕ) : ℤ) *
          ((4 + l).stirlingSecond l : ℤ)) = 58 ∧
      higherEulerian 2 4 2 = 58 := by
  have h1 :
      (∑ l ∈ Finset.Icc 1 1,
        (-1 : ℤ) ^ (1 - l) * ((Nat.choose 5 (1 - l) : ℕ) : ℤ) *
          ((2 + l).stirlingSecond l : ℤ)) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num [stirlingSecond_three_one.1]
  have h2 :
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℤ) ^ (2 - l) * ((Nat.choose 7 (2 - l) : ℕ) : ℤ) *
          ((3 + l).stirlingSecond l : ℤ)) = 8 := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.stirlingSecond_one_right 3, stirlingSecond_five_two.1]
  have h3 :
      (∑ l ∈ Finset.Icc 1 3,
        (-1 : ℤ) ^ (3 - l) * ((Nat.choose 9 (3 - l) : ℕ) : ℤ) *
          ((4 + l).stirlingSecond l : ℤ)) = 58 := by
    rw [show Finset.Icc 1 3 = insert 1 ({2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [Nat.stirlingSecond_one_right 4, stirlingSecond_six_two, stirlingSecond_seven_three,
      choose_two_eq]
  refine ⟨h1, higherEulerian_zero_right 2 2, h2, higherEulerian_two_three_one, h3, ?_⟩
  have heq := higherEulerian_two_eq_sum_stirlingSecond (n := 4) (by decide) 2
  have heq' : (higherEulerian 2 4 2 : ℤ) = 58 := heq.trans h3
  exact_mod_cast heq'

/-! ### Double-sum reciprocity between Stirling numbers of the first and second kinds -/

/-- Double-sum expression for $S(n + \ell, \ell)$ in terms of integer-indexed unsigned Stirling
numbers of the first kind (with outer sum starting at $k = 0$): for $n \ge 1$ and all
$\ell \in \mathbb{N}$,
$S(n + \ell, \ell) = \sum_{k = 0}^{\ell - 1} \sum_{j = 0}^{2 n - k} (-1)^{2 n - k - j}
\binom{2 n + 1}{2 n - k - j} \binom{2 n + \ell - 1 - k}{2 n}
\genfrac{[}{]}{0pt}{}{j}{j - n}$. -/
theorem stirlingSecond_add_eq_doubleSum_stirlingFirstInt {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ((n + l).stirlingSecond l : ℤ) =
      ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range (2 * n + 1 - k),
        (-1 : ℤ) ^ (2 * n - k - j) * (((2 * n + 1).choose (2 * n - k - j) : ℕ) : ℤ) *
          (((2 * n + l - 1 - k).choose (2 * n) : ℕ) : ℤ) *
          stirlingFirstInt (j : ℤ) ((j : ℤ) - (n : ℤ)) := by
  rw [stirlingSecond_add_eq_sum_higherEulerian_two hn l, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k < l := Finset.mem_range.mp hk
  have htop_eq : 2 * n + l - k - 1 = 2 * n + l - 1 - k := by omega
  rw [Nat.cast_mul, htop_eq]
  by_cases hk2n : k ≤ 2 * n
  · have hrange : 2 * n + 1 - k = (2 * n - k) + 1 := by omega
    have hsub : 2 * (n : ℤ) - ((2 * n - k : ℕ) : ℤ) = (k : ℤ) := by omega
    have hinv := higherEulerianInt_two_sub_eq_sum_stirlingFirst hn (2 * n - k)
    rw [hsub, higherEulerianInt_natCast 2 hn k] at hinv
    rw [hrange, hinv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hgt : 2 * n < k := Nat.lt_of_not_ge hk2n
    have hempty : 2 * n + 1 - k = 0 := by omega
    rw [hempty, Finset.range_zero, Finset.sum_empty,
      higherEulerian_eq_zero_of_le 2 hn (by omega : n ≤ k), Nat.cast_zero, zero_mul]

/-- Natural-number index form of the double-sum expression for $S(n + \ell, \ell)$ in terms of
`Nat.stirlingFirst` (clamping the inner sum to $n + 1 \le j \le 2 n - k$, where nonvanishing
summands live without subtraction truncation): for $n \ge 1$ and all $\ell \in \mathbb{N}$,
$S(n + \ell, \ell) = \sum_{k = 0}^{\ell - 1} \sum_{j = n + 1}^{2 n - k} (-1)^{2 n - k - j}
\binom{2 n + 1}{2 n - k - j} \binom{2 n + \ell - 1 - k}{2 n}
\genfrac{[}{]}{0pt}{}{j}{j - n}$. -/
theorem stirlingSecond_add_eq_doubleSum_stirlingFirst {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ((n + l).stirlingSecond l : ℤ) =
      ∑ k ∈ Finset.range l, ∑ j ∈ Finset.Icc (n + 1) (2 * n - k),
        (-1 : ℤ) ^ (2 * n - k - j) * (((2 * n + 1).choose (2 * n - k - j) : ℕ) : ℤ) *
          (((2 * n + l - 1 - k).choose (2 * n) : ℕ) : ℤ) *
          (j.stirlingFirst (j - n) : ℤ) := by
  rw [stirlingSecond_add_eq_sum_higherEulerian_two hn l, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k < l := Finset.mem_range.mp hk
  have htop_eq : 2 * n + l - k - 1 = 2 * n + l - 1 - k := by omega
  rw [Nat.cast_mul, htop_eq]
  by_cases hkn : k < n
  · rw [higherEulerian_two_eq_sum_stirlingFirst hn hkn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hnk : n ≤ k := Nat.le_of_not_lt hkn
    have hIcc : Finset.Icc (n + 1) (2 * n - k) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, higherEulerian_eq_zero_of_le 2 hn hnk, Nat.cast_zero, zero_mul]

/-- Counterexample at $(n, \ell) = (2, 2)$ showing that starting the outer summation in
`stirlingSecond_add_eq_doubleSum_stirlingFirstInt` at $k = 1$ instead of $k = 0$ omits the $k = 0$
term ($5$): $S(4, 2) = 7$, whereas the $k = 1 \ldots \ell - 1$ sum evaluates to $2 \ne 7$. -/
theorem stirlingSecond_doubleSum_k_one_counterexample :
    Nat.stirlingSecond (2 + 2) 2 = 7 ∧
      (∑ k ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.range (2 * 2 + 1 - k),
        (-1 : ℤ) ^ (2 * 2 - k - j) * (((2 * 2 + 1).choose (2 * 2 - k - j) : ℕ) : ℤ) *
          (((2 * 2 + 2 - 1 - k).choose (2 * 2) : ℕ) : ℤ) *
          stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ))) = 2 ∧
      (Nat.stirlingSecond (2 + 2) 2 : ℤ) ≠
        ∑ k ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.range (2 * 2 + 1 - k),
          (-1 : ℤ) ^ (2 * 2 - k - j) * (((2 * 2 + 1).choose (2 * 2 - k - j) : ℕ) : ℤ) *
            (((2 * 2 + 2 - 1 - k).choose (2 * 2) : ℕ) : ℤ) *
            stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ)) := by
  have hs : Nat.stirlingSecond (2 + 2) 2 = 7 := stirlingSecond_four_two
  have hrhs :
      (∑ k ∈ Finset.Icc 1 (2 - 1), ∑ j ∈ Finset.range (2 * 2 + 1 - k),
        (-1 : ℤ) ^ (2 * 2 - k - j) * (((2 * 2 + 1).choose (2 * 2 - k - j) : ℕ) : ℤ) *
          (((2 * 2 + 2 - 1 - k).choose (2 * 2) : ℕ) : ℤ) *
          stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ))) = 2 := by
    change (∑ k ∈ Finset.Icc 1 1, ∑ j ∈ Finset.range (5 - k),
        (-1 : ℤ) ^ (4 - k - j) * ((Nat.choose 5 (4 - k - j) : ℕ) : ℤ) *
          (((5 - k).choose 4 : ℕ) : ℤ) *
          stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ))) = 2
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hinv := higherEulerianInt_two_sub_eq_sum_stirlingFirst (k := 2) (by decide) 3
    have h21 : (higherEulerian 2 2 1 : ℤ) = 2 := by
      exact_mod_cast higherEulerian_two_one (m := 2) (by decide)
    have hcast : higherEulerianInt 2 (2 : ℤ) (2 * (2 : ℤ) - (3 : ℤ)) = (higherEulerian 2 2 1 : ℤ) :=
      higherEulerianInt_natCast 2 (by decide) 1
    have hsum3 :
        (∑ j ∈ Finset.range (3 + 1),
          (-1 : ℤ) ^ (3 - j) * stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ)) *
            (((2 * 2 + 1).choose (3 - j) : ℕ) : ℤ)) = 2 :=
      hinv.symm.trans (hcast.trans h21)
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum3
    change (-1 : ℤ) ^ (3 - j) * ((Nat.choose 5 (3 - j) : ℕ) : ℤ) *
        ((Nat.choose 4 4 : ℕ) : ℤ) * stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ)) =
      (-1 : ℤ) ^ (3 - j) * stirlingFirstInt (j : ℤ) ((j : ℤ) - (2 : ℤ)) *
        ((Nat.choose 5 (3 - j) : ℕ) : ℤ)
    rw [Nat.choose_self, Nat.cast_one]
    ring
  refine ⟨hs, hrhs, ?_⟩
  rw [hs, hrhs]
  decide

/-- Double-sum expression for integer-indexed unsigned Stirling numbers of the first kind in terms
of Stirling numbers of the second kind: for $k \ge 1$ and all $n \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{n}{n - k} = \sum_{i = k + 1}^n \sum_{\ell = 1}^{2 k + 1 - i}
(-1)^{2 k + 1 - i - \ell} \binom{2 k + 1}{2 k + 1 - i - \ell} \binom{2 k + n - i}{2 k}
S(k + \ell, \ell)$. -/
theorem stirlingFirstInt_sub_eq_doubleSum_stirlingSecond {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    stirlingFirstInt (n : ℤ) ((n : ℤ) - (k : ℤ)) =
      ∑ i ∈ Finset.Icc (k + 1) n, ∑ l ∈ Finset.Icc 1 (2 * k + 1 - i),
        (-1 : ℤ) ^ (2 * k + 1 - i - l) *
          (((2 * k + 1).choose (2 * k + 1 - i - l) : ℕ) : ℤ) *
          (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) *
          ((k + l).stirlingSecond l : ℤ) := by
  rw [stirlingFirstInt_sub_eq_sum_higherEulerian_two hk n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi2k : i ≤ 2 * k
  · have hsub : 2 * (k : ℤ) - (i : ℤ) = ((2 * k - i : ℕ) : ℤ) := by omega
    have hupper : 2 * k + 1 - i = (2 * k - i) + 1 := by omega
    rw [hsub, higherEulerianInt_natCast 2 hk (2 * k - i),
      higherEulerian_two_eq_sum_stirlingSecond hk (2 * k - i), hupper, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · have hgt : 2 * k < i := Nat.lt_of_not_ge hi2k
    have hIcc : Finset.Icc 1 (2 * k + 1 - i) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, higherEulerianInt_of_neg_right 2 _ (by omega), zero_mul]

/-- Natural-number form of the double-sum expression for $\genfrac{[}{]}{0pt}{}{n}{n - k}$ in terms
of Stirling numbers of the second kind: for $1 \le k \le n$,
$\genfrac{[}{]}{0pt}{}{n}{n - k} = \sum_{i = k + 1}^n \sum_{\ell = 1}^{2 k + 1 - i}
(-1)^{2 k + 1 - i - \ell} \binom{2 k + 1}{2 k + 1 - i - \ell} \binom{2 k + n - i}{2 k}
S(k + \ell, \ell)$. -/
theorem stirlingFirst_sub_eq_doubleSum_stirlingSecond {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.stirlingFirst (n - k) : ℤ) =
      ∑ i ∈ Finset.Icc (k + 1) n, ∑ l ∈ Finset.Icc 1 (2 * k + 1 - i),
        (-1 : ℤ) ^ (2 * k + 1 - i - l) *
          (((2 * k + 1).choose (2 * k + 1 - i - l) : ℕ) : ℤ) *
          (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) *
          ((k + l).stirlingSecond l : ℤ) := by
  rw [← stirlingFirstInt_natCast, show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega]
  exact stirlingFirstInt_sub_eq_doubleSum_stirlingSecond hk n

end Papers.arxiv_2312_17153
