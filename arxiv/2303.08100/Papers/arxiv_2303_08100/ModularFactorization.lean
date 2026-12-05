module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar and Srinivas Kotyada,
   "A short note on number fields defined by exponential Taylor polynomials",
   arXiv:2303.08100 (v1), https://arxiv.org/abs/2303.08100. Original paper copyright (c) 2023
   Anuj Jakhar and Srinivas Kotyada, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumberTheory.NewtonPolygon.ExponentialTaylor

import Mathlib.Data.Nat.Prime.Factorial
import Papers.arxiv_2303_08100.DedekindIndex

/-!
# Modular Factorization and Dedekind Remainder of Scaled Exponential Taylor Polynomials

For the monic integral scaling $F_n(X) = \sum_{k=0}^n \frac{n!}{k!} X^k \in \mathbb{Z}[X]$ of the
$n$-th exponential Taylor polynomial and a prime $p$ dividing $n!$, this module formalizes the
modular polynomial factorization and Dedekind remainder analysis over $\mathbb{Z}$ and
$\mathbb{Z}/p\mathbb{Z}$:

1. **Least-index arithmetic**: for a prime $p \mid n!$, the remainder $i = n \bmod p$ satisfies
   $0 \le i \le n - 2$ and $2 \le n - i$, is the unique smallest nonnegative index with
   $p \mid (n - i)$, and characterizes prime divisibility of the factorial quotients $n! / k!$ for
   $k \le n$: $p \mid (n! / k!)$ for $k < n - n \bmod p$, whereas $p \nmid (n! / k!)$ for
   $n - n \bmod p \le k \le n$.
2. **Upper quotient and Dedekind remainder**: decomposing $F_n(X)$ at degree $n - n \bmod p$
   yields the exact integral identity
   $F_n(X) = X^{n - n \bmod p} A_{n, n \bmod p}(X) + p\,M_{n, p, n \bmod p}(X)$, reducing modulo
   $p$ to $\overline{F_n}(X) = X^{n - n \bmod p} \overline{A_{n, n \bmod p}}(X)$.
3. **Separability of the upper factor and constant-term criterion**: over $\mathbb{Z}/p\mathbb{Z}$,
   the reduced upper factor $Q = \overline{A_{n, n \bmod p}}$ satisfies $Q(0) \ne 0$ and the
   differential identity $Q - Q' = X^{n \bmod p}$, whence $Q$ is separable over
   $\mathbb{Z}/p\mathbb{Z}$. Moreover, $p$ divides $M_{n, p, n \bmod p}(0)$ (equivalently,
   $X \mid \overline{M_{n, p, n \bmod p}}(X)$ in $(\mathbb{Z}/p\mathbb{Z})[X]$) if and only if
   $p^2 \mid n!$.

## Main declarations

* `Papers.«arxiv-2303.08100».two_le_sub_mod_of_prime_dvd_factorial`,
  `Papers.«arxiv-2303.08100».mod_le_sub_two_of_prime_dvd_factorial`:
  if a prime $p$ divides $n!$, then $2 \le n - n \bmod p$ and $n \bmod p \le n - 2$.
* `Papers.«arxiv-2303.08100».not_dvd_sub_of_lt_mod`,
  `Papers.«arxiv-2303.08100».dvd_sub_mod_and_not_dvd_sub_of_lt`,
  `Papers.«arxiv-2303.08100».isLeast_dvd_sub_eq_mod`,
  `Papers.«arxiv-2303.08100».eq_mod_of_dvd_sub_of_forall_lt_not_dvd`,
  `Papers.«arxiv-2303.08100».not_dvd_of_isLeast_dvd_sub_iff`,
  `Papers.«arxiv-2303.08100».isLeast_dvd_sub_zero_of_dvd`,
  `Papers.«arxiv-2303.08100».exists_isLeast_dvd_sub_and_dvd_of_dvd`,
  `Papers.«arxiv-2303.08100».not_forall_isLeast_dvd_sub_not_dvd_four_two`: $i = n \bmod p$ is the
  unique smallest nonnegative index in $[0, n - 2]$ with $p \mid (n - i)$; $p \nmid i$ holds if and
  only if $p \nmid n$, whereas when $p \mid n$ ($n \ge 1$) the least index is $i = 0$ with $p \mid
  i$.
* `Papers.«arxiv-2303.08100».not_prime_dvd_factorial_div_of_le_mod`,
  `Papers.«arxiv-2303.08100».not_prime_dvd_factorial_div_sub_mod`,
  `Papers.«arxiv-2303.08100».dvd_factorial_div_of_lt_sub_mod`,
  `Papers.«arxiv-2303.08100».prime_dvd_factorial_div_iff`: divisibility of
  $n! / k!$ by $p$ above and below $n - n \bmod p$.
* `Papers.«arxiv-2303.08100».scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».monic_scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».natDegree_scaledExpTaylorUpper`: the monic upper quotient polynomial
  $A_{n, i}(X) = \sum_{j=0}^i \frac{n!}{(n - i + j)!} X^j \in \mathbb{Z}[X]$ of degree $i$.
* `Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM`,
  `Papers.«arxiv-2303.08100».coeff_zero_scaledExpTaylorDedekindM`:
  the Dedekind remainder polynomial
  $M_{n, p, i}(X) = \sum_{k=0}^{n - i - 1} \frac{n! / k!}{p} X^k \in \mathbb{Z}[X]$ and its
  constant term $n! / p$.
* `Papers.«arxiv-2303.08100».scaledExpTaylor_eq_X_pow_mul_add_C_mul`,
  `Papers.«arxiv-2303.08100».map_zmod_scaledExpTaylor_eq_X_pow_mul`: exact decomposition of
  `Polynomial.scaledExpTaylor ℤ n` and its reduction modulo $p$.
* `Papers.«arxiv-2303.08100».coeff_zero_map_zmod_scaledExpTaylorUpper_ne_zero`,
  `Papers.«arxiv-2303.08100».sub_derivative_map_zmod_scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».separable_map_zmod_scaledExpTaylorUpper`: nonvanishing at $0$,
  differential identity $Q - Q' = X^{n \bmod p}$, and separability of $\overline{A_{n, n \bmod p}}$
  over $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.«arxiv-2303.08100».dvd_coeff_zero_scaledExpTaylorDedekindM_iff`,
  `Papers.«arxiv-2303.08100».X_dvd_map_zmod_scaledExpTaylorDedekindM_iff`: $p \mid M(0)$ and
  $X \mid \overline{M}(X)$ hold if and only if $p^2 \mid n!$.

## Source correspondence

* `arXiv:2303.08100v1`, Section 2 (least-index selection in the proof of `\label{main}`):
  `Papers.«arxiv-2303.08100».two_le_sub_mod_of_prime_dvd_factorial`,
  `Papers.«arxiv-2303.08100».mod_le_sub_two_of_prime_dvd_factorial`,
  `Papers.«arxiv-2303.08100».not_dvd_sub_of_lt_mod`,
  `Papers.«arxiv-2303.08100».dvd_sub_mod_and_not_dvd_sub_of_lt`,
  `Papers.«arxiv-2303.08100».isLeast_dvd_sub_eq_mod`,
  `Papers.«arxiv-2303.08100».eq_mod_of_dvd_sub_of_forall_lt_not_dvd`,
  `Papers.«arxiv-2303.08100».not_dvd_of_isLeast_dvd_sub_iff`,
  `Papers.«arxiv-2303.08100».isLeast_dvd_sub_zero_of_dvd`,
  `Papers.«arxiv-2303.08100».exists_isLeast_dvd_sub_and_dvd_of_dvd`,
  `Papers.«arxiv-2303.08100».not_forall_isLeast_dvd_sub_not_dvd_four_two`,
  `Papers.«arxiv-2303.08100».not_prime_dvd_factorial_div_of_le_mod`,
  `Papers.«arxiv-2303.08100».not_prime_dvd_factorial_div_sub_mod`,
  `Papers.«arxiv-2303.08100».dvd_factorial_div_of_lt_sub_mod`, and
  `Papers.«arxiv-2303.08100».prime_dvd_factorial_div_iff`.
* `arXiv:2303.08100v1`, Section 2 (modular factorization, separability of the upper factor, and
  Dedekind remainder in the proof of `\label{main}`):
  `Papers.«arxiv-2303.08100».scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM`,
  `Papers.«arxiv-2303.08100».scaledExpTaylor_eq_X_pow_mul_add_C_mul`,
  `Papers.«arxiv-2303.08100».map_zmod_scaledExpTaylor_eq_X_pow_mul`,
  `Papers.«arxiv-2303.08100».coeff_zero_map_zmod_scaledExpTaylorUpper_ne_zero`,
  `Papers.«arxiv-2303.08100».sub_derivative_map_zmod_scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».separable_map_zmod_scaledExpTaylorUpper`,
  `Papers.«arxiv-2303.08100».dvd_coeff_zero_scaledExpTaylorDedekindM_iff`, and
  `Papers.«arxiv-2303.08100».X_dvd_map_zmod_scaledExpTaylorDedekindM_iff`.
-/

public section

namespace Papers.arxiv_2303_08100

open Polynomial
open scoped Polynomial

/-! ### 1. Least-index arithmetic for prime divisors of $n!$ -/

/-- If a prime $p$ divides $n!$, then $2 \le n - n \bmod p$. -/
theorem two_le_sub_mod_of_prime_dvd_factorial {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n.factorial) : 2 ≤ n - n % p := by
  have hple : p ≤ n := (Nat.Prime.dvd_factorial hp).mp hpn
  have hdiv : 1 ≤ n / p := Nat.div_pos hple hp.pos
  have hmul : p ≤ p * (n / p) := Nat.le_mul_of_pos_right p hdiv
  have h2 : 2 ≤ p := hp.two_le
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  omega

/-- If a prime $p$ divides $n!$, then $n \bmod p \le n - 2$. -/
theorem mod_le_sub_two_of_prime_dvd_factorial {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n.factorial) : n % p ≤ n - 2 := by
  have h2 : 2 ≤ n - n % p := two_le_sub_mod_of_prime_dvd_factorial hp hpn
  have hle : n % p ≤ n := Nat.mod_le n p
  omega

/-- For any natural numbers $n, p, j$ with $j < n \bmod p$, $p$ does not divide $n - j$. -/
theorem not_dvd_sub_of_lt_mod {n p j : ℕ} (hj : j < n % p) : ¬ p ∣ (n - j) := by
  intro hdvd
  have hmod_le : n % p ≤ n := Nat.mod_le n p
  have hsplit : n - j = (n - n % p) + (n % p - j) := by omega
  have hdvd_sub : p ∣ (n - n % p) := ⟨n / p, by have := Nat.div_add_mod n p; omega⟩
  rw [hsplit] at hdvd
  have hdvd_diff : p ∣ (n % p - j) := (Nat.dvd_add_right hdvd_sub).mp hdvd
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · rw [zero_dvd_iff] at hdvd_diff
    rw [Nat.mod_zero] at hj hdvd_diff
    omega
  · have hlt : n % p - j < p := (Nat.sub_le (n % p) j).trans_lt (Nat.mod_lt n hp_pos)
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hj) hlt hdvd_diff

/-- For any $n, p \in \mathbb{N}$, $p$ divides $n - n \bmod p$ and does not divide $n - j$ for any
$j < n \bmod p$. -/
theorem dvd_sub_mod_and_not_dvd_sub_of_lt (n p : ℕ) :
    p ∣ (n - n % p) ∧ ∀ j < n % p, ¬ p ∣ (n - j) :=
  ⟨⟨n / p, by have := Nat.div_add_mod n p; omega⟩, fun _ hj ↦ not_dvd_sub_of_lt_mod hj⟩

/-- If a prime $p$ divides $n!$, then $n \bmod p$ is the least index $i$ satisfying
$i \le n - 2$ and $p \mid (n - i)$. -/
theorem isLeast_dvd_sub_eq_mod {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n.factorial) :
    IsLeast {i : ℕ | i ≤ n - 2 ∧ p ∣ (n - i)} (n % p) := by
  refine ⟨⟨mod_le_sub_two_of_prime_dvd_factorial hp hpn,
    (dvd_sub_mod_and_not_dvd_sub_of_lt n p).1⟩, fun j hj ↦ ?_⟩
  by_contra! hlt
  exact not_dvd_sub_of_lt_mod hlt hj.2

/-- Any index $i \le n$ such that $p \mid (n - i)$ and $\neg (p \mid (n - j))$ for all $j < i$
equals $n \bmod p$. -/
theorem eq_mod_of_dvd_sub_of_forall_lt_not_dvd {n p i : ℕ} (hi : i ≤ n)
    (hdvd : p ∣ (n - i)) (hmin : ∀ j < i, ¬ p ∣ (n - j)) : i = n % p := by
  rcases lt_trichotomy i (n % p) with hlt | rfl | hgt
  · exact absurd hdvd (not_dvd_sub_of_lt_mod hlt)
  · rfl
  · exact absurd (dvd_sub_mod_and_not_dvd_sub_of_lt n p).1 (hmin (n % p) hgt)

/-- If a prime $p$ divides $n!$ and $i$ is the least index in $[0, n - 2]$ satisfying
$p \mid (n - i)$, then $p \nmid i$ holds if and only if $p \nmid n$. -/
theorem not_dvd_of_isLeast_dvd_sub_iff {n p i : ℕ} (hp : p.Prime) (hpn : p ∣ n.factorial)
    (hi : IsLeast {j : ℕ | j ≤ n - 2 ∧ p ∣ (n - j)} i) :
    ¬ p ∣ i ↔ ¬ p ∣ n := by
  have hi_eq : i = n % p :=
    le_antisymm (hi.2 (isLeast_dvd_sub_eq_mod hp hpn).1) ((isLeast_dvd_sub_eq_mod hp hpn).2 hi.1)
  rw [hi_eq]
  refine not_congr ⟨fun hmod ↦ ?_, fun hn_dvd ↦ ?_⟩
  · rw [← Nat.div_add_mod n p]
    exact dvd_add (dvd_mul_right p (n / p)) hmod
  · rw [Nat.mod_eq_zero_of_dvd hn_dvd]
    exact dvd_zero p

/-- When a prime $p$ divides a positive integer $n$, $p$ divides $n!$ and $0$ is the least index
$i \le n - 2$ satisfying $p \mid (n - i)$ (with $p \mid 0$). -/
theorem isLeast_dvd_sub_zero_of_dvd {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    p ∣ n.factorial ∧ IsLeast {i : ℕ | i ≤ n - 2 ∧ p ∣ (n - i)} 0 := by
  have hfact : p ∣ n.factorial := Nat.dvd_factorial hp.pos (Nat.le_of_dvd hn hpn)
  refine ⟨hfact, ?_⟩
  simpa [Nat.mod_eq_zero_of_dvd hpn] using isLeast_dvd_sub_eq_mod hp hfact

/-- Whenever a prime $p$ divides a positive integer $n$, $p$ divides $n!$ and there exists a least
index $i \in [0, n - 2]$ satisfying $p \mid (n - i)$ such that $p \mid i$ (namely $i = 0$). -/
theorem exists_isLeast_dvd_sub_and_dvd_of_dvd {n p : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : p ∣ n) :
    p ∣ n.factorial ∧ ∃ i : ℕ, IsLeast {j : ℕ | j ≤ n - 2 ∧ p ∣ (n - j)} i ∧ p ∣ i :=
  ⟨(isLeast_dvd_sub_zero_of_dvd hp hn hpn).1,
    0, (isLeast_dvd_sub_zero_of_dvd hp hn hpn).2, dvd_zero p⟩

/-- Concrete boundary witness at $n = 4$ and $p = 2$: $4 > 0$, $2$ is prime, and $2 \mid 4!$, yet
the least index $i \in [0, 4 - 2]$ satisfying $2 \mid (4 - i)$ is $i = 0$, which is divisible by
$2$. -/
theorem not_forall_isLeast_dvd_sub_not_dvd_four_two :
    (0 < 4 ∧ Nat.Prime 2 ∧ 2 ∣ (4 : ℕ).factorial) ∧
      ¬ ∀ i : ℕ, IsLeast {j : ℕ | j ≤ 4 - 2 ∧ 2 ∣ (4 - j)} i → ¬ 2 ∣ i := by
  refine ⟨⟨by decide, Nat.prime_two, by decide⟩, fun h ↦ ?_⟩
  exact h 0 (isLeast_dvd_sub_zero_of_dvd Nat.prime_two (by decide) (by decide)).2 (dvd_zero 2)

/-- For every prime $p$ and every $i \le n \bmod p$, $p$ does not divide $n! / (n - i)!$. -/
theorem not_prime_dvd_factorial_div_of_le_mod {n p i : ℕ} (hp : p.Prime) (hi : i ≤ n % p) :
    ¬ p ∣ (n.factorial / (n - i).factorial) := by
  have hi_le_n : i ≤ n := hi.trans (Nat.mod_le n p)
  rw [← Nat.descFactorial_eq_div hi_le_n, Nat.descFactorial_eq_prod_range,
    hp.prime.dvd_finsetProd_iff]
  rintro ⟨j, hj_mem, hj_dvd⟩
  exact not_dvd_sub_of_lt_mod ((Finset.mem_range.mp hj_mem).trans_le hi) hj_dvd

/-- For every prime $p$ and every $n \in \mathbb{N}$, $p$ does not divide
$n! / (n - n \bmod p)!$. -/
theorem not_prime_dvd_factorial_div_sub_mod {n p : ℕ} (hp : p.Prime) :
    ¬ p ∣ (n.factorial / (n - n % p).factorial) :=
  not_prime_dvd_factorial_div_of_le_mod hp le_rfl

/-- For every $k < n - n \bmod p$, $p$ divides $n! / k!$. -/
theorem dvd_factorial_div_of_lt_sub_mod {n p k : ℕ} (hk : k < n - n % p) :
    p ∣ (n.factorial / k.factorial) := by
  set m := n - n % p
  have hm_pos : 1 ≤ m := by omega
  have hkm : k ≤ m - 1 := by omega
  have hmn : m ≤ n := Nat.sub_le n (n % p)
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial hkm
  obtain ⟨b, hb⟩ := Nat.factorial_dvd_factorial hmn
  have hfac : n.factorial = k.factorial * (m * (a * b)) := by
    rw [hb, ← Nat.mul_factorial_pred (by omega), ha]
    ring
  rw [hfac, Nat.mul_div_right _ k.factorial_pos]
  exact dvd_trans (dvd_sub_mod_and_not_dvd_sub_of_lt n p).1 (dvd_mul_right m (a * b))

/-- For a prime $p$ and any $k \le n$, $p$ divides $n! / k!$ if and only if $k < n - n \bmod p$. -/
theorem prime_dvd_factorial_div_iff {n p k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    p ∣ (n.factorial / k.factorial) ↔ k < n - n % p := by
  refine ⟨fun hdvd ↦ ?_, dvd_factorial_div_of_lt_sub_mod⟩
  by_contra! hge
  have hmod_le : n % p ≤ n := Nat.mod_le n p
  have hi : n - k ≤ n % p := by omega
  have hsub : n - (n - k) = k := Nat.sub_sub_self hk
  exact not_prime_dvd_factorial_div_of_le_mod hp hi (hsub.symm ▸ hdvd)

/-! ### 2. Upper quotient $A(X)$, Dedekind remainder $M(X)$, and modular separability -/

/-- The upper quotient polynomial
$A_{n, i}(X) = \sum_{j=0}^i \lfloor n! / (n - i + j)! \rfloor X^j \in \mathbb{Z}[X]$ obtained from
the terms of degree $\ge n - i$ of `Polynomial.scaledExpTaylor ℤ n`. -/
noncomputable def scaledExpTaylorUpper (n i : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (i + 1), C ((n.factorial / (n - i + j).factorial : ℕ) : ℤ) * X ^ j

/-- Definitional unfolding equation for `Papers.«arxiv-2303.08100».scaledExpTaylorUpper`. -/
theorem scaledExpTaylorUpper_def (n i : ℕ) :
    scaledExpTaylorUpper n i =
      ∑ j ∈ Finset.range (i + 1), C ((n.factorial / (n - i + j).factorial : ℕ) : ℤ) * X ^ j :=
  (rfl)

/-- The $j$-th coefficient of `Papers.«arxiv-2303.08100».scaledExpTaylorUpper n i` is
$\lfloor n! / (n - i + j)! \rfloor$ for $j \le i$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_scaledExpTaylorUpper (n i j : ℕ) :
    (scaledExpTaylorUpper n i).coeff j =
      if j ≤ i then ((n.factorial / (n - i + j).factorial : ℕ) : ℤ) else 0 := by
  rw [scaledExpTaylorUpper_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- At $i = 0$, `Papers.«arxiv-2303.08100».scaledExpTaylorUpper n 0` is the constant polynomial
$1$. -/
@[simp]
theorem scaledExpTaylorUpper_zero (n : ℕ) : scaledExpTaylorUpper n 0 = 1 := by
  ext j
  rw [coeff_scaledExpTaylorUpper, coeff_one]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [Nat.div_self n.factorial_pos]
  · simp [hj.ne', Nat.not_le.mpr hj]

/-- For $i \le n$, `Papers.«arxiv-2303.08100».scaledExpTaylorUpper n i` has natural degree $i$. -/
@[simp]
theorem natDegree_scaledExpTaylorUpper {n i : ℕ} (hi : i ≤ n) :
    (scaledExpTaylorUpper n i).natDegree = i := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_) ?_
  · rw [coeff_scaledExpTaylorUpper, ite_eq_right (Nat.not_le.mpr hj)]
  · rw [coeff_scaledExpTaylorUpper, ite_eq_left le_rfl, Nat.sub_add_cancel hi,
      Nat.div_self n.factorial_pos, Nat.cast_one]
    exact one_ne_zero

/-- For $i \le n$, `Papers.«arxiv-2303.08100».scaledExpTaylorUpper n i` is monic. -/
theorem monic_scaledExpTaylorUpper {n i : ℕ} (hi : i ≤ n) :
    (scaledExpTaylorUpper n i).Monic := by
  rw [Monic, leadingCoeff, natDegree_scaledExpTaylorUpper hi, coeff_scaledExpTaylorUpper,
    ite_eq_left le_rfl, Nat.sub_add_cancel hi, Nat.div_self n.factorial_pos, Nat.cast_one]

/-- The Dedekind remainder polynomial
$M_{n, p, i}(X) = \sum_{k=0}^{n - i - 1} \lfloor (n! / k!) / p \rfloor X^k \in \mathbb{Z}[X]$
associated with the terms of degree $< n - i$ of `Polynomial.scaledExpTaylor ℤ n` at $p$. -/
noncomputable def scaledExpTaylorDedekindM (n p i : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n - i), C (((n.factorial / k.factorial) / p : ℕ) : ℤ) * X ^ k

/-- Definitional unfolding equation for `Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM`. -/
theorem scaledExpTaylorDedekindM_def (n p i : ℕ) :
    scaledExpTaylorDedekindM n p i =
      ∑ k ∈ Finset.range (n - i), C (((n.factorial / k.factorial) / p : ℕ) : ℤ) * X ^ k :=
  (rfl)

/-- The $k$-th coefficient of `Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM n p i` is
$\lfloor (n! / k!) / p \rfloor$ for $k < n - i$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_scaledExpTaylorDedekindM (n p i k : ℕ) :
    (scaledExpTaylorDedekindM n p i).coeff k =
      if k < n - i then (((n.factorial / k.factorial) / p : ℕ) : ℤ) else 0 := by
  rw [scaledExpTaylorDedekindM_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]

/-- For $i < n$, the constant coefficient of
`Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM n p i` equals $\lfloor n! / p \rfloor$. -/
theorem coeff_zero_scaledExpTaylorDedekindM {n p i : ℕ} (hi : i < n) :
    (scaledExpTaylorDedekindM n p i).coeff 0 = ((n.factorial / p : ℕ) : ℤ) := by
  rw [coeff_scaledExpTaylorDedekindM, ite_eq_left (Nat.sub_pos_of_lt hi), Nat.factorial_zero,
    Nat.div_one]

/-- Exact integral decomposition of `Polynomial.scaledExpTaylor ℤ n` at degree $n - n \bmod p$ into
$X^{n - n \bmod p} A_{n, n \bmod p}(X) + p\,M_{n, p, n \bmod p}(X)$. -/
theorem scaledExpTaylor_eq_X_pow_mul_add_C_mul (n p : ℕ) :
    scaledExpTaylor ℤ n =
      X ^ (n - n % p) * scaledExpTaylorUpper n (n % p) +
        C (p : ℤ) * scaledExpTaylorDedekindM n p (n % p) := by
  have hmod_le : n % p ≤ n := Nat.mod_le n p
  ext k
  rw [coeff_scaledExpTaylor, coeff_add, coeff_X_pow_mul', coeff_C_mul,
    coeff_scaledExpTaylorDedekindM]
  by_cases hk_lt : k < n - n % p
  · have hkn : k ≤ n := hk_lt.le.trans (Nat.sub_le n (n % p))
    rw [ite_eq_left hkn, ite_eq_right (Nat.not_le.mpr hk_lt), zero_add, ite_eq_left hk_lt,
      ← Nat.cast_mul, Nat.mul_div_cancel' (dvd_factorial_div_of_lt_sub_mod hk_lt)]
  · have hk_ge : n - n % p ≤ k := Nat.le_of_not_lt hk_lt
    rw [ite_eq_left hk_ge, coeff_scaledExpTaylorUpper, ite_eq_right hk_lt, mul_zero, add_zero]
    by_cases hkn : k ≤ n
    · have hj_le : k - (n - n % p) ≤ n % p := by omega
      have hidx : n - n % p + (k - (n - n % p)) = k := Nat.add_sub_of_le hk_ge
      rw [ite_eq_left hkn, ite_eq_left hj_le, hidx]
    · have hj_not_le : ¬ k - (n - n % p) ≤ n % p := by omega
      rw [ite_eq_right hkn, ite_eq_right hj_not_le]

/-- Modulo $p$, `Polynomial.scaledExpTaylor ℤ n` factors as $X^{n - n \bmod p}$ times the modulo-$p$
reduction of `Papers.«arxiv-2303.08100».scaledExpTaylorUpper n (n % p)`. -/
theorem map_zmod_scaledExpTaylor_eq_X_pow_mul (n p : ℕ) :
    (scaledExpTaylor ℤ n).map (Int.castRingHom (ZMod p)) =
      X ^ (n - n % p) * (scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p)) := by
  rw [scaledExpTaylor_eq_X_pow_mul_add_C_mul n p, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
  simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self, C_0, zero_mul, add_zero]

/-- For every prime $p$ and every $n \in \mathbb{N}$, the modulo-$p$ reduction of
`Papers.«arxiv-2303.08100».scaledExpTaylorUpper n (n % p)` has nonzero constant coefficient. -/
theorem coeff_zero_map_zmod_scaledExpTaylorUpper_ne_zero {n p : ℕ} (hp : p.Prime) :
    ((scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p))).coeff 0 ≠ 0 := by
  rw [coeff_map, coeff_scaledExpTaylorUpper, ite_eq_left (Nat.zero_le _), add_zero]
  simp only [Int.coe_castRingHom, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  exact not_prime_dvd_factorial_div_sub_mod hp

/-- In $(\mathbb{Z}/p\mathbb{Z})[X]$, the reduced upper quotient
$Q = \overline{A_{n, n \bmod p}}(X)$ satisfies $Q - Q' = X^{n \bmod p}$. -/
theorem sub_derivative_map_zmod_scaledExpTaylorUpper (n p : ℕ) :
    (scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p)) -
      ((scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p))).derivative =
      X ^ (n % p) := by
  set Q : (ZMod p)[X] := (scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p))
  have hQ (j : ℕ) : Q.coeff j =
      if j ≤ n % p then ((n.factorial / (n - n % p + j).factorial : ℕ) : ZMod p) else 0 := by
    simp only [Q, coeff_map, coeff_scaledExpTaylorUpper, apply_ite (Int.castRingHom (ZMod p)),
      Int.coe_castRingHom, Int.cast_natCast, map_zero]
  have hmod_le : n % p ≤ n := Nat.mod_le n p
  ext m
  rw [coeff_sub, coeff_derivative, coeff_X_pow, hQ m, hQ (m + 1)]
  rcases lt_trichotomy m (n % p) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt), ite_eq_right hlt.ne]
    set r := n - n % p + m
    have hr1_le : r + 1 ≤ n := by omega
    have hidx : n - n % p + (m + 1) = r + 1 := by omega
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hr1_le
    have hdiv1 : n.factorial / (r + 1).factorial = q := by
      rw [hq, Nat.mul_div_right _ (r + 1).factorial_pos]
    have hdiv0 : n.factorial / r.factorial = q * (r + 1) := by
      rw [Nat.factorial_succ] at hq
      rw [show (r + 1) * r.factorial * q = r.factorial * (q * (r + 1)) by ring] at hq
      rw [hq, Nat.mul_div_right _ r.factorial_pos]
    have hr_eq : r + 1 = p * (n / p) + (m + 1) := by
      have := Nat.div_add_mod n p
      omega
    have hcast_r : ((r + 1 : ℕ) : ZMod p) = (m : ZMod p) + 1 := by
      rw [hr_eq]
      push_cast
      rw [ZMod.natCast_self, zero_mul, zero_add]
    rw [hidx, hdiv1, hdiv0, Nat.cast_mul, hcast_r, sub_self]
  · rw [ite_eq_left le_rfl, ite_eq_right (Nat.lt_succ_self _).not_ge, zero_mul, sub_zero,
      ite_eq_left rfl, Nat.sub_add_cancel hmod_le, Nat.div_self n.factorial_pos, Nat.cast_one]
  · rw [ite_eq_right hgt.not_ge, ite_eq_right (Nat.lt_succ_of_lt hgt).not_ge, zero_mul, sub_self,
      ite_eq_right hgt.ne']

/-- For every prime $p$ and every $n \in \mathbb{N}$, the modulo-$p$ reduction of
`Papers.«arxiv-2303.08100».scaledExpTaylorUpper n (n % p)` is separable over
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem separable_map_zmod_scaledExpTaylorUpper {n p : ℕ} (hp : p.Prime) :
    ((scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p))).Separable := by
  have : Fact p.Prime := ⟨hp⟩
  set Q : (ZMod p)[X] := (scaledExpTaylorUpper n (n % p)).map (Int.castRingHom (ZMod p))
  have hX_ndvd : ¬ (X : (ZMod p)[X]) ∣ Q := by
    rw [X_dvd_iff]
    exact coeff_zero_map_zmod_scaledExpTaylorUpper_ne_zero hp
  have hcop : IsCoprime Q ((X : (ZMod p)[X]) ^ (n % p)) :=
    (irreducible_X.coprime_iff_not_dvd.mpr hX_ndvd).pow_left.symm
  rw [← sub_derivative_map_zmod_scaledExpTaylorUpper n p] at hcop
  obtain ⟨a, b, hab⟩ := hcop
  rw [separable_def']
  exact ⟨a + b, -b, by rw [← hab]; ring⟩

/-- When a prime $p$ divides $n!$, `(p : ℤ)` divides the constant coefficient of
`Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM n p (n % p)` if and only if $p^2 \mid n!$. -/
theorem dvd_coeff_zero_scaledExpTaylorDedekindM_iff {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n.factorial) :
    (p : ℤ) ∣ (scaledExpTaylorDedekindM n p (n % p)).coeff 0 ↔ p ^ 2 ∣ n.factorial := by
  have hi : n % p < n := (Nat.mod_lt n hp.pos).trans_le ((Nat.Prime.dvd_factorial hp).mp hpn)
  rw [coeff_zero_scaledExpTaylorDedekindM hi, Int.natCast_dvd_natCast,
    Nat.dvd_div_iff_mul_dvd hpn, sq]

/-- When a prime $p$ divides $n!$, $X$ divides the modulo-$p$ reduction of
`Papers.«arxiv-2303.08100».scaledExpTaylorDedekindM n p (n % p)` if and only if $p^2 \mid n!$. -/
theorem X_dvd_map_zmod_scaledExpTaylorDedekindM_iff {n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n.factorial) :
    X ∣ (scaledExpTaylorDedekindM n p (n % p)).map (Int.castRingHom (ZMod p)) ↔
      p ^ 2 ∣ n.factorial := by
  rw [X_dvd_map_intCastRingHom_zmod_iff, dvd_coeff_zero_scaledExpTaylorDedekindM_iff hp hpn]

end Papers.arxiv_2303_08100
