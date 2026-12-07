module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Pochhammer Identities and the $\widetilde{W}_{1+\infty}$ Structure Function

This module develops the polymorphic ascending and descending Pochhammer evaluations, reflection
and Chu--Vandermonde identities, the deformed $\widetilde{W}_{1+\infty}$ structure function
$N(q_1, q_2, m, n, p)$ together with its Pope--Romans--Shen hypergeometric-like rewriting and
homogeneous symbol polynomial $M(q_1, q_2, m, n, p)$, and the bivariate generating-function and
factorial-rescaling bridges connecting celestial soft-current OPEs to $\widetilde{W}_{1+\infty}$
commutators (`arXiv:2306.11693v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_11693.ascPoch`, `Papers.arxiv_2306_11693.descPoch`: polymorphic ascending
  and descending Pochhammer evaluations over an arbitrary commutative ring `R`, together with
  product, shift, splitting, factorial-ratio, `Ring.choose`, reflection, and Chu--Vandermonde
  (`descPoch_add`) identities.
* `Papers.arxiv_2306_11693.descPoch_sub_self_left`,
  `Papers.arxiv_2306_11693.factorial_div_mul_descPoch_neg`,
  `Papers.arxiv_2306_11693.ascPoch_two_sub_self`: specialized Pochhammer reflection and truncation
  identities governing contour-integral mode extraction and BRST anticommutator truncation.
* `Papers.arxiv_2306_11693.structureN`, `Papers.arxiv_2306_11693.structureNAlt`: the deformed
  $\widetilde{W}_{1+\infty}$ structure polynomial $N(q_1, q_2, m, n, p)$ and its rewritten form,
  proved equal over every commutative ring in `structureN_eq_structureNAlt`, together with parity
  symmetries (`structureN_swap`, `structureN_neg_modes`), explicit expanded polynomial formulas for
  $p \in \{0, 1, 2, 3\}$, and natural wedge truncation (`structureN_eq_zero_of_wedge`).
* `Papers.arxiv_2306_11693.symbolM`: the differential-operator symbol polynomial
  $M(q_1, q_2, m, n, p)$, its degree-$p$ homogeneity (`symbolM_mul_scale`), its exact
  identification with $(-1)^p$ times the homogeneous total-degree-$p$ component of `structureNAlt`
  and `structureN` in $(m, n)$ (`coeff_structureNAlt_scale_top`,
  `symbolM_eq_neg_one_pow_mul_coeff_structureNAlt`,
  `symbolM_eq_neg_one_pow_mul_coeff_structureN`), and the concrete counterexample
  `symbolM_ne_coeff_structureN_counterexample` refuting the $+M$ sign in Equation `(3.9)`.
* `Papers.arxiv_2306_11693.softCurrentModeCoeff`, `Papers.arxiv_2306_11693.softCurrentOPESum`:
  the signed binomial mode-commutator sum and contour-extracted OPE sum for celestial soft
  currents, proved equal via bivariate polynomial coefficient extraction in `ℤ[X][Y]`
  (`softCurrentOPESum_eq_softCurrentModeCoeff`, `softCurrentModeCoeff_eq_zero_of_lt`,
  `softCurrentOPESum_eq_softCurrentModeCoeff_all`) and bridged to `structureN` under factorial
  mode rescaling (`factorial_mul_softCurrentModeCoeff_eq_structureN`).

## Source correspondence

* Equations `\eqref{pochhammer1}`--`\eqref{pochhammer2}` (`arXiv:2306.11693v2`, lines 268--271):
  `ascPoch`, `descPoch`, `ascPoch_eq_prod_range`, `descPoch_eq_prod_range`,
  `ascPoch_natCast_eq_ascFactorial`, `descPoch_natCast_eq_descFactorial`,
  `ascPoch_natCast_eq_factorial_div`, `descPoch_natCast_eq_factorial_div`.
* Equations `\eqref{pochhammer3}`, `\eqref{th-symbol1}`, `\eqref{th-symbol2}`
  (`arXiv:2306.11693v2`, lines 448--465): `descPoch_eq_neg_one_pow_mul_ascPoch`,
  `descPoch_eq_ascPoch_sub`, `descPoch_sub_self_eq_neg_one_pow_mul_ascPoch`,
  `descPoch_sub_self_eq_ascPoch`, `ascPoch_one_sub_eq_neg_one_pow_mul_descPoch`,
  `descPoch_sub_self_left`, `descPoch_neg_sub_one_eq_neg_one_pow_mul_ascPoch`,
  `factorial_div_mul_descPoch_neg`, `factorial_div_mul_descPoch_neg_of_eq`.
* Theorem 4.3 (`\ref{th-new-generators}`, `arXiv:2306.11693v2`, lines 717--748) $x = p$ Pochhammer
  factor $(2 - p)_p$: `ascPoch_two_sub_self`, `ascPoch_two_sub_self_of_two_le`.
* Proposition 3.2 (`\eqref{Wgeneral}`, `\eqref{N-def}`, `arXiv:2306.11693v2`, lines 251--281):
  `structureN`, `structureN_swap`, `structureN_zero`, `structureN_one`, `structureN_two`,
  `structureN_three`, `structureN_eq_zero_of_wedge`,
  `factorial_mul_softCurrentModeCoeff_eq_structureN`.
* Lemma 3.3 (`\eqref{N-lemma-eq}`, `(3.8)`, `arXiv:2306.11693v2`, lines 284--295): `structureNAlt`,
  `structureN_eq_structureNAlt`.
* Section 3.2 Equation `(3.9)` (`arXiv:2306.11693v2`, lines 305--316): `symbolM`,
  `symbolM_mul_scale`, `coeff_structureNAlt_scale_top`,
  `symbolM_eq_neg_one_pow_mul_coeff_structureNAlt`,
  `symbolM_eq_neg_one_pow_mul_coeff_structureN`, and
  `symbolM_ne_coeff_structureN_counterexample` (capturing the exact $(-1)^p$ sign relating the
  $(-1)^{-x}$ convention in `symbolM` to the $(-1)^{p - x}$ convention in `structureNAlt`).
* Proposition 2.3 (`\eqref{soft-current-OPEallspins}`, `\eqref{soft-current-commutator}`,
  `arXiv:2306.11693v2`, lines 158--210): `softCurrentModeCoeff`, `softCurrentOPESum`,
  `softCurrentOPESum_eq_softCurrentModeCoeff`, `softCurrentModeCoeff_eq_zero_of_lt`,
  `softCurrentOPESum_eq_softCurrentModeCoeff_all`.

## Formalization Notes

* Section 3.1 Lemma 3.3 (`\eqref{N-lemma-eq}`, `(3.8)`, lines 284--295) and Section 3.2 Equation
  `(3.9)` (`arXiv:2306.11693v2`, lines 305--316): Lemma 3.3 expands $N(q_1, q_2, m, n, p)$ with sign
  $(-1)^{p - x}$, whereas Equation `(3.9)` defines $M(q_1, q_2, m, n, p)$ with sign
  $(-1)^{-x} = (-1)^x$. Consequently, the homogeneous total-degree-$p$ component of
  $N(q_1, q_2, m, n, p)$ in $(m, n)$ is $(-1)^p M(q_1, q_2, m, n, p)$ rather than
  $+M(q_1, q_2, m, n, p)$ (`symbolM_eq_neg_one_pow_mul_coeff_structureN`,
  `symbolM_ne_coeff_structureN_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2306_11693

open Polynomial

/-! ### Polymorphic ascending and descending Pochhammer evaluations -/

section PochhammerBasic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The ascending Pochhammer symbol $(a)_n = a (a + 1) \cdots (a + n - 1)$ evaluated at `a : R`
in a commutative ring. -/
noncomputable def ascPoch (a : R) (n : ℕ) : R :=
  (ascPochhammer R n).eval a

/-- The descending Pochhammer symbol $[a]_n = a (a - 1) \cdots (a - n + 1)$ evaluated at `a : R`
in a commutative ring. -/
noncomputable def descPoch (a : R) (n : ℕ) : R :=
  (descPochhammer R n).eval a

/-- Definitional unfolding of `ascPoch` as polynomial evaluation of `ascPochhammer`. -/
theorem ascPoch_def (a : R) (n : ℕ) : ascPoch a n = (ascPochhammer R n).eval a :=
  rfl

/-- Definitional unfolding of `descPoch` as polynomial evaluation of `descPochhammer`. -/
theorem descPoch_def (a : R) (n : ℕ) : descPoch a n = (descPochhammer R n).eval a :=
  rfl

@[simp, grind =]
theorem ascPoch_zero (a : R) : ascPoch a 0 = 1 := by
  simp [ascPoch_def]

@[simp, grind =]
theorem ascPoch_one (a : R) : ascPoch a 1 = a := by
  simp [ascPoch_def]

/-- Right step recurrence $(a)_{n + 1} = (a)_n (a + n)$ for the ascending Pochhammer symbol. -/
theorem ascPoch_succ_right (a : R) (n : ℕ) :
    ascPoch a (n + 1) = ascPoch a n * (a + n) :=
  ascPochhammer_succ_eval n a

/-- Left step recurrence $(a)_{n + 1} = a (a + 1)_n$ for the ascending Pochhammer symbol. -/
theorem ascPoch_succ_left (a : R) (n : ℕ) :
    ascPoch a (n + 1) = a * ascPoch (a + 1) n := by
  rw [ascPoch_def, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X,
    eval_one, ← ascPoch_def]

@[simp, grind =]
theorem descPoch_zero (a : R) : descPoch a 0 = 1 := by
  simp [descPoch_def]

@[simp, grind =]
theorem descPoch_one (a : R) : descPoch a 1 = a := by
  simp [descPoch_def]

/-- Right step recurrence $[a]_{n + 1} = [a]_n (a - n)$ for the descending Pochhammer symbol. -/
theorem descPoch_succ_right (a : R) (n : ℕ) :
    descPoch a (n + 1) = descPoch a n * (a - n) :=
  descPochhammer_succ_eval n a

/-- Left step recurrence $[a]_{n + 1} = a [a - 1]_n$ for the descending Pochhammer symbol. -/
theorem descPoch_succ_left (a : R) (n : ℕ) :
    descPoch a (n + 1) = a * descPoch (a - 1) n := by
  rw [descPoch_def, descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X,
    eval_one, ← descPoch_def]

/-- Ring homomorphisms preserve ascending Pochhammer evaluations. -/
@[simp]
theorem map_ascPoch (f : R →+* S) (a : R) (n : ℕ) :
    f (ascPoch a n) = ascPoch (f a) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPoch_succ_right, ih]

/-- Ring homomorphisms preserve descending Pochhammer evaluations. -/
@[simp]
theorem map_descPoch (f : R →+* S) (a : R) (n : ℕ) :
    f (descPoch a n) = descPoch (f a) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [descPoch_succ_right, ih]

/-- Product expansion $(a)_n = \prod_{k = 0}^{n - 1} (a + k)$ over `Finset.range n`. -/
theorem ascPoch_eq_prod_range (a : R) (n : ℕ) :
    ascPoch a n = ∏ k ∈ Finset.range n, (a + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPoch_succ_right, ih, Finset.prod_range_succ]

/-- Product expansion $[a]_n = \prod_{k = 0}^{n - 1} (a - k)$ over `Finset.range n`. -/
theorem descPoch_eq_prod_range (a : R) (n : ℕ) :
    descPoch a n = ∏ k ∈ Finset.range n, (a - k) :=
  descPochhammer_eval_eq_prod_range n a

/-- Addition law $(a)_{m + n} = (a)_m (a + m)_n$ for ascending Pochhammer evaluations. -/
theorem ascPoch_add_right (a : R) (m n : ℕ) :
    ascPoch a (m + n) = ascPoch a m * ascPoch (a + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ascPoch_succ_right, ih, ascPoch_succ_right]
    push_cast
    ring

/-- Addition law $[a]_{m + n} = [a]_m [a - m]_n$ for descending Pochhammer evaluations. -/
theorem descPoch_add_right (a : R) (m n : ℕ) :
    descPoch a (m + n) = descPoch a m * descPoch (a - m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, descPoch_succ_right, ih, descPoch_succ_right]
    push_cast
    ring

/-- At a natural number argument, `ascPoch` agrees with `Nat.ascFactorial`. -/
theorem ascPoch_natCast_eq_ascFactorial (a n : ℕ) :
    ascPoch (a : R) n = (a.ascFactorial n : R) :=
  ascPochhammer_nat_eq_natCast_ascFactorial R a n

/-- At a natural number argument, `descPoch` agrees with `Nat.descFactorial`. -/
theorem descPoch_natCast_eq_descFactorial (a n : ℕ) :
    descPoch (a : R) n = (a.descFactorial n : R) :=
  descPochhammer_eval_eq_descFactorial R a n

/-- The descending Pochhammer symbol $[a]_n$ vanishes at any natural number $a < n$. -/
theorem descPoch_natCast_eq_zero_of_lt {a n : ℕ} (h : a < n) :
    descPoch (a : R) n = 0 :=
  descPochhammer_eval_natCast_of_lt h

/-- The ascending Pochhammer symbol $(-a)_n$ vanishes at any nonpositive integer $-a$ with
$a < n$. -/
theorem ascPoch_neg_natCast_eq_zero_of_lt {a n : ℕ} (h : a < n) :
    ascPoch (-(a : R)) n = 0 :=
  ascPochhammer_eval_neg_natCast_of_lt h

end PochhammerBasic

section PochhammerField

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, $(a)_n = (a + n - 1)! / (a - 1)!$ for any positive integer
$a \ge 1$. -/
theorem ascPoch_natCast_eq_factorial_div {a n : ℕ} (ha : 1 ≤ a) :
    ascPoch (a : K) n = ((a + n - 1).factorial : K) / ((a - 1).factorial : K) := by
  have hfac : (((a - 1).factorial : K) * ascPoch (a : K) n) = ((a + n - 1).factorial : K) := by
    have h := factorial_mul_ascPochhammer K (a - 1) n
    have ha1 : ((a - 1 : ℕ) : K) + 1 = (a : K) := by
      exact_mod_cast Nat.sub_add_cancel ha
    have han : a - 1 + n = a + n - 1 := by omega
    rwa [ha1, han, ← ascPoch_def] at h
  have hne : ((a - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hfac)

/-- Over a characteristic-zero field, $[a]_n = a! / (a - n)!$ for natural numbers $n \le a$. -/
theorem descPoch_natCast_eq_factorial_div {a n : ℕ} (h : n ≤ a) :
    descPoch (a : K) n = (a.factorial : K) / ((a - n).factorial : K) := by
  have hfac : ((a - n).factorial : K) * descPoch (a : K) n = (a.factorial : K) := by
    rw [descPoch_natCast_eq_descFactorial]
    exact_mod_cast Nat.factorial_mul_descFactorial h
  have hne : ((a - n).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hfac)

/-- Over a characteristic-zero field, $n! \binom{a}{n} = [a]_n$ for any element `a : K`. -/
theorem factorial_mul_ringChoose_eq_descPoch (a : K) (n : ℕ) :
    (n.factorial : K) * Ring.choose a n = descPoch a n := by
  have h := (Ring.descPochhammer_eq_factorial_smul_choose a n).symm
  rw [nsmul_eq_mul] at h
  rw [h, ← aeval_eq_smeval, aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, descPochhammer_map,
    ← descPoch_def]

/-- Over a characteristic-zero field, $\binom{a}{n} = [a]_n / n!$ for any element `a : K`. -/
theorem ringChoose_eq_descPoch_div_factorial (a : K) (n : ℕ) :
    Ring.choose a n = descPoch a n / (n.factorial : K) := by
  have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact eq_div_of_mul_eq hne (by rw [mul_comm, factorial_mul_ringChoose_eq_descPoch])

end PochhammerField

/-! ### Reflection, shift, truncation, and Chu--Vandermonde identities -/

section ReflectionAndVandermonde

variable {R : Type*} [CommRing R]

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Negation reflection $[a]_n = (-1)^n (-a)_n$ expressing a descending Pochhammer symbol in terms
of an ascending Pochhammer symbol. -/
theorem descPoch_eq_neg_one_pow_mul_ascPoch (a : R) (n : ℕ) :
    descPoch a n = (-1 : R) ^ n * ascPoch (-a) n := by
  rw [ascPoch_def, ascPochhammer_eval_neg_eq_descPochhammer, ← descPoch_def, ← mul_assoc,
    neg_one_pow_mul_self, one_mul]

/-- Negation reflection $(a)_n = (-1)^n [-a]_n$ expressing an ascending Pochhammer symbol in terms
of a descending Pochhammer symbol. -/
theorem ascPoch_eq_neg_one_pow_mul_descPoch (a : R) (n : ℕ) :
    ascPoch a n = (-1 : R) ^ n * descPoch (-a) n := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer R (-a) n
  simpa [ascPoch_def, descPoch_def] using h

/-- Shift reversal $[a]_n = (a - n + 1)_n$ rewriting a descending Pochhammer product in ascending
order. -/
theorem descPoch_eq_ascPoch_sub (a : R) (n : ℕ) :
    descPoch a n = ascPoch (a - n + 1) n :=
  descPochhammer_eval_eq_ascPochhammer R a n

/-- Shift reversal $(a)_n = [a + n - 1]_n$ rewriting an ascending Pochhammer product in descending
order. -/
theorem ascPoch_eq_descPoch_add (a : R) (n : ℕ) :
    ascPoch a n = descPoch (a + n - 1) n := by
  rw [descPoch_eq_ascPoch_sub]
  congr 1
  ring

/-- First step $[x - n - q_2]_x = (-1)^x (-x + n + q_2)_x$ of the mode-reflection chain. -/
theorem descPoch_sub_self_eq_neg_one_pow_mul_ascPoch (n q₂ : R) (x : ℕ) :
    descPoch ((x : R) - n - q₂) x = (-1 : R) ^ x * ascPoch (-(x : R) + n + q₂) x := by
  rw [descPoch_eq_neg_one_pow_mul_ascPoch]
  congr 2
  ring

/-- Second step $[x - n - q_2]_x = (1 - n - q_2)_x$ of the mode-reflection chain. -/
theorem descPoch_sub_self_eq_ascPoch (n q₂ : R) (x : ℕ) :
    descPoch ((x : R) - n - q₂) x = ascPoch (1 - n - q₂) x := by
  rw [descPoch_eq_ascPoch_sub]
  congr 1
  ring

/-- Third step $(1 - n - q_2)_x = (-1)^x [n + q_2 - 1]_x$ of the mode-reflection chain. -/
theorem ascPoch_one_sub_eq_neg_one_pow_mul_descPoch (n q₂ : R) (x : ℕ) :
    ascPoch (1 - n - q₂) x = (-1 : R) ^ x * descPoch (n + q₂ - 1) x := by
  rw [ascPoch_eq_neg_one_pow_mul_descPoch]
  congr 2
  ring

/-- Combined reflection identity $[x - n - q_2]_x = (-1)^x [n + q_2 - 1]_x$. -/
theorem descPoch_sub_self_left (n q₂ : R) (x : ℕ) :
    descPoch ((x : R) - n - q₂) x = (-1 : R) ^ x * descPoch (n + q₂ - 1) x := by
  rw [descPoch_sub_self_eq_ascPoch, ascPoch_one_sub_eq_neg_one_pow_mul_descPoch]

/-- Reflection identity $[-p + x - 1]_k = (-1)^k (p - x + 1)_k$ for $x \le p$. -/
theorem descPoch_neg_sub_one_eq_neg_one_pow_mul_ascPoch {p x k : ℕ} (hx : x ≤ p) :
    descPoch (-(p : R) + x - 1) k = (-1 : R) ^ k * ascPoch (((p - x : ℕ) : R) + 1) k := by
  rw [descPoch_eq_neg_one_pow_mul_ascPoch, Nat.cast_sub hx]
  congr 2
  ring

/-- Over a characteristic-zero field, for $x \le p$ and any natural number $k$,
$\frac{(p - x)!}{k!} [-p + x - 1]_k = (-1)^{k + (p - x)} [-k - 1]_{p - x}$. -/
theorem factorial_div_mul_descPoch_neg {K : Type*} [Field K] [CharZero K]
    {p x k : ℕ} (hx : x ≤ p) :
    ((p - x).factorial : K) / (k.factorial : K) * descPoch (-(p : K) + x - 1) k =
      (-1 : K) ^ (k + (p - x)) * descPoch (-(k : K) - 1) (p - x) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [descPoch_neg_sub_one_eq_neg_one_pow_mul_ascPoch hx]
  have h1 : ((p - x).factorial : K) * ascPoch (((p - x : ℕ) : K) + 1) k =
      (((p - x + k).factorial : ℕ) : K) := by
    simpa [ascPoch_def] using factorial_mul_ascPochhammer K (p - x) k
  have h2 : (k.factorial : K) * ascPoch ((k : K) + 1) (p - x) =
      (((p - x + k).factorial : ℕ) : K) := by
    rw [add_comm (p - x) k]
    simpa [ascPoch_def] using factorial_mul_ascPochhammer K k (p - x)
  have hdesc : descPoch (-(k : K) - 1) (p - x) =
      (-1 : K) ^ (p - x) * ascPoch ((k : K) + 1) (p - x) := by
    rw [descPoch_eq_neg_one_pow_mul_ascPoch]
    congr 2
    ring
  rw [hdesc, pow_add, mul_assoc ((-1 : K) ^ k), ← mul_assoc ((-1 : K) ^ (p - x)),
    neg_one_pow_mul_self, one_mul, div_mul_eq_mul_div, div_eq_iff hk_ne]
  grind

/-- Over a characteristic-zero field, when $x \le p$ and $m + q_1 = -k$ for a natural number $k$,
$\frac{(p - x)!}{k!} [-p + x - 1]_k = (-1)^{k + (p - x)} [m + q_1 - 1]_{p - x}$. -/
theorem factorial_div_mul_descPoch_neg_of_eq {K : Type*} [Field K] [CharZero K]
    {m q₁ : K} {p x k : ℕ} (hx : x ≤ p) (hm : m + q₁ = -(k : K)) :
    ((p - x).factorial : K) / (k.factorial : K) * descPoch (-(p : K) + x - 1) k =
      (-1 : K) ^ (k + (p - x)) * descPoch (m + q₁ - 1) (p - x) := by
  rw [factorial_div_mul_descPoch_neg hx, hm]

/-- Truncation identity $(2 - p)_p = 1$ for $p \le 1$ and $(2 - p)_p = 0$ for $p \ge 2$. -/
theorem ascPoch_two_sub_self (p : ℕ) :
    ascPoch (2 - (p : R)) p = if p ≤ 1 then 1 else 0 := by
  rcases p with _ | _ | q
  · simp
  · have h21 : (2 : R) - ((1 : ℕ) : R) = 1 := by norm_num
    rw [h21]
    simp
  · rw [ite_eq_right (by omega)]
    have harg : (2 : R) - ((q + 2 : ℕ) : R) = -((q : ℕ) : R) := by
      push_cast
      ring
    rw [harg]
    exact ascPoch_neg_natCast_eq_zero_of_lt (by omega)

/-- Explicit vanishing $(2 - p)_p = 0$ for all $p \ge 2$. -/
theorem ascPoch_two_sub_self_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    ascPoch (2 - (p : R)) p = 0 := by
  rw [ascPoch_two_sub_self, ite_eq_right (by omega)]

/-- Chu--Vandermonde identity $[a + b]_n = \sum_{k = 0}^n \binom{n}{k} [a]_k [b]_{n - k}$ for
descending Pochhammer evaluations over any commutative ring. -/
theorem descPoch_add (a b : R) (n : ℕ) :
    descPoch (a + b) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * descPoch a k * descPoch b (n - k) := by
  have hsmeval (r : R) (m : ℕ) : (descPochhammer ℤ m).smeval r = descPoch r m := by
    rw [← aeval_eq_smeval, aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, descPochhammer_map,
      ← descPoch_def]
  have h := Ring.descPochhammer_smeval_add n (Commute.all a b)
  rw [hsmeval, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (n.choose i : R) * ((descPochhammer ℤ i).smeval a *
      (descPochhammer ℤ j).smeval b))] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsmeval, hsmeval, mul_assoc]

end ReflectionAndVandermonde

/-! ### The $\widetilde{W}_{1+\infty}$ structure function $N$, alternative form, and symbol $M$ -/

section StructureFunction

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The deformed $\widetilde{W}_{1+\infty}$ commutator structure polynomial
$N(q_1, q_2, m, n, p) = \sum_{x = 0}^p (-1)^{p - x} \binom{p}{x} [m + q_1 - 1]_{p - x}
[-m + q_1 - 1]_x [n + q_2 - 1]_x [-n + q_2 - 1]_{p - x}$. -/
noncomputable def structureN (q₁ q₂ m n : R) (p : ℕ) : R :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : R) ^ (p - x) * (p.choose x : R) *
      descPoch (m + q₁ - 1) (p - x) * descPoch (-m + q₁ - 1) x *
      descPoch (n + q₂ - 1) x * descPoch (-n + q₂ - 1) (p - x)

/-- Definitional unfolding of `structureN`. -/
theorem structureN_def (q₁ q₂ m n : R) (p : ℕ) :
    structureN q₁ q₂ m n p =
      ∑ x ∈ Finset.range (p + 1),
        (-1 : R) ^ (p - x) * (p.choose x : R) *
          descPoch (m + q₁ - 1) (p - x) * descPoch (-m + q₁ - 1) x *
          descPoch (n + q₂ - 1) x * descPoch (-n + q₂ - 1) (p - x) :=
  rfl

/-- Alternative Pope--Romans--Shen representation of the $\widetilde{W}_{1+\infty}$ structure
polynomial:
$\sum_{x = 0}^p (-1)^{p - x} \binom{p}{x} [2 q_2 - 2 - x]_{p - x} (2 q_1 - 1 - p)_x
[m + q_1 - 1]_{p - x} [n + q_2 - 1]_x$. -/
noncomputable def structureNAlt (q₁ q₂ m n : R) (p : ℕ) : R :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : R) ^ (p - x) * (p.choose x : R) *
      descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x *
      descPoch (m + q₁ - 1) (p - x) * descPoch (n + q₂ - 1) x

/-- Definitional unfolding of `structureNAlt`. -/
theorem structureNAlt_def (q₁ q₂ m n : R) (p : ℕ) :
    structureNAlt q₁ q₂ m n p =
      ∑ x ∈ Finset.range (p + 1),
        (-1 : R) ^ (p - x) * (p.choose x : R) *
          descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (m + q₁ - 1) (p - x) * descPoch (n + q₂ - 1) x :=
  rfl

/-- Ring homomorphisms preserve `structureN`. -/
@[simp]
theorem map_structureN (f : R →+* S) (q₁ q₂ m n : R) (p : ℕ) :
    f (structureN q₁ q₂ m n p) = structureN (f q₁) (f q₂) (f m) (f n) p := by
  simp [structureN_def]

/-- Ring homomorphisms preserve `structureNAlt`. -/
@[simp]
theorem map_structureNAlt (f : R →+* S) (q₁ q₂ m n : R) (p : ℕ) :
    f (structureNAlt q₁ q₂ m n p) = structureNAlt (f q₁) (f q₂) (f m) (f n) p := by
  simp [structureNAlt_def, map_ofNat]

private theorem sum_triangle_reindex {M : Type*} [AddCommMonoid M] (p : ℕ) (g : ℕ → ℕ → M) :
    (∑ x ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p - x + 1), g x j) =
      ∑ r ∈ Finset.range (p + 1), ∑ x ∈ Finset.range (r + 1), g x (r - x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ _ (p + 1)]
    have hleft :
        (∑ x ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p + 1 - x + 1), g x j) =
          (∑ x ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p - x + 1), g x j) +
            ∑ x ∈ Finset.range (p + 1), g x (p + 1 - x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hsub : p + 1 - x = p - x + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
    rw [hleft, ih, Nat.sub_self, Finset.sum_range_one, add_assoc]
    rw [Finset.sum_range_succ _ (p + 1), Finset.sum_range_succ (fun x ↦ g x (p + 1 - x)) (p + 1)]
    rw [Nat.sub_self]

/-- Algebraic equivalence of `structureN` and `structureNAlt` over an arbitrary commutative ring,
proved via Chu--Vandermonde expansion, triangular summation reindexing, and Pochhammer reflection.
-/
theorem structureN_eq_structureNAlt (q₁ q₂ m n : R) (p : ℕ) :
    structureN q₁ q₂ m n p = structureNAlt q₁ q₂ m n p := by
  let U₁ : R := 2 * q₁ - 2
  let U₂ : R := 2 * q₂ - 2
  let A : R := m + q₁ - 1
  let C : R := n + q₂ - 1
  have hExpand :
      structureNAlt q₁ q₂ m n p =
        ∑ x ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (p - x + 1),
          (-1 : R) ^ (p - x) * (p.choose x : R) * (((p - x).choose j : ℕ) : R) *
            ascPoch (U₁ + 1 - p) x * descPoch A (p - x) *
            descPoch C (x + j) * descPoch (U₂ - C) (p - x - j) := by
    rw [structureNAlt_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hU₂ : 2 * q₂ - 2 - (x : R) = (C - (x : R)) + (U₂ - C) := by
      dsimp [U₂, C]
      ring
    have hU₁ : 2 * q₁ - 1 - (p : R) = U₁ + 1 - (p : R) := by
      dsimp [U₁]
      ring
    rw [hU₂, hU₁, descPoch_add (C - (x : R)) (U₂ - C) (p - x)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [descPoch_add_right C x j]
    ring
  rw [hExpand, sum_triangle_reindex, structureN_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hInner :
      (∑ x ∈ Finset.range (r + 1),
          (-1 : R) ^ (p - x) * (p.choose x : R) * (((p - x).choose (r - x) : ℕ) : R) *
            ascPoch (U₁ + 1 - p) x * descPoch A (p - x) *
            descPoch C (x + (r - x)) * descPoch (U₂ - C) (p - x - (r - x))) =
        (-1 : R) ^ p * (p.choose r : R) * descPoch A (p - r) *
          descPoch C r * descPoch (U₂ - C) (p - r) *
          ∑ x ∈ Finset.range (r + 1),
            (r.choose x : R) * descPoch ((p : R) - 1 - U₁) x *
              descPoch (A - ((p - r : ℕ) : R)) (r - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxr : x ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hxp : x ≤ p := hxr.trans hrp
    have hchooseR : (p.choose x : R) * (((p - x).choose (r - x) : ℕ) : R) =
        (p.choose r : R) * (r.choose x : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := p) hxr).symm
    have hAsplit : descPoch A (p - x) =
        descPoch A (p - r) * descPoch (A - ((p - r : ℕ) : R)) (r - x) := by
      rw [show p - x = (p - r) + (r - x) by omega, descPoch_add_right]
    have hasc : ascPoch (U₁ + 1 - (p : R)) x =
        (-1 : R) ^ x * descPoch ((p : R) - 1 - U₁) x := by
      rw [ascPoch_eq_neg_one_pow_mul_descPoch]
      congr 2
      ring
    have hsign : (-1 : R) ^ (p - x) * (-1 : R) ^ x = (-1 : R) ^ p := by
      rw [← pow_add, Nat.sub_add_cancel hxp]
    rw [Nat.add_sub_of_le hxr, show p - x - (r - x) = p - r by omega, hAsplit, hasc, ← hsign]
    grind
  rw [hInner, ← descPoch_add ((p : R) - 1 - U₁) (A - ((p - r : ℕ) : R)) r]
  have hsumArg : ((p : R) - 1 - U₁) + (A - ((p - r : ℕ) : R)) = (A - U₁) + (r : R) - 1 := by
    rw [Nat.cast_sub hrp]
    ring
  rw [hsumArg, ← ascPoch_eq_descPoch_add]
  have hrefl : descPoch (U₁ - A) r = (-1 : R) ^ r * ascPoch (A - U₁) r := by
    rw [descPoch_eq_neg_one_pow_mul_ascPoch]
    congr 2
    ring
  have hasc2 : ascPoch (A - U₁) r = (-1 : R) ^ r * descPoch (U₁ - A) r := by
    rw [hrefl, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hsign2 : (-1 : R) ^ p * (-1 : R) ^ r = (-1 : R) ^ (p - r) := by
    have hp : p = (p - r) + r := (Nat.sub_add_cancel hrp).symm
    conv_lhs => rw [hp, pow_add]
    rw [mul_assoc, neg_one_pow_mul_self, mul_one]
  have hU₁A : U₁ - A = -m + q₁ - 1 := by dsimp [U₁, A]; ring
  have hU₂C : U₂ - C = -n + q₂ - 1 := by dsimp [U₂, C]; ring
  rw [hasc2, hU₁A, hU₂C, ← hsign2]
  ring

private theorem neg_one_pow_eq_pow_mul_pow_sub {x p : ℕ} (hxp : x ≤ p) :
    (-1 : R) ^ x = (-1 : R) ^ p * (-1 : R) ^ (p - x) := by
  have hp : (-1 : R) ^ p = (-1 : R) ^ x * (-1 : R) ^ (p - x) := by
    rw [← pow_add, Nat.add_sub_of_le hxp]
  rw [hp, mul_assoc, neg_one_pow_mul_self, mul_one]

/-- Parity symmetry $N(q_2, q_1, n, m, p) = (-1)^p N(q_1, q_2, m, n, p)$ under exchanging the two
current labels $(q_1, m) \leftrightarrow (q_2, n)$. -/
theorem structureN_swap (q₁ q₂ m n : R) (p : ℕ) :
    structureN q₂ q₁ n m p = (-1 : R) ^ p * structureN q₁ q₂ m n p := by
  rw [structureN_def, ← Finset.sum_range_reflect, structureN_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [show p + 1 - 1 - x = p - x by omega, Nat.sub_sub_self hxp, Nat.choose_symm hxp,
    neg_one_pow_eq_pow_mul_pow_sub hxp]
  ring

/-- Mode-negation parity $N(q_1, q_2, -m, -n, p) = (-1)^p N(q_1, q_2, m, n, p)$. -/
theorem structureN_neg_modes (q₁ q₂ m n : R) (p : ℕ) :
    structureN q₁ q₂ (-m) (-n) p = (-1 : R) ^ p * structureN q₁ q₂ m n p := by
  rw [structureN_def, ← Finset.sum_range_reflect, structureN_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [show p + 1 - 1 - x = p - x by omega, Nat.sub_sub_self hxp, Nat.choose_symm hxp,
    neg_neg, neg_neg, neg_one_pow_eq_pow_mul_pow_sub hxp]
  ring

@[simp, grind =]
theorem structureN_zero (q₁ q₂ m n : R) : structureN q₁ q₂ m n 0 = 1 := by
  simp [structureN_def]

/-- Explicit linear evaluation $N(q_1, q_2, m, n, 1) = -2 (m (q_2 - 1) - n (q_1 - 1))$ (the
undeformed $w_{1+\infty}$ wedge bracket coefficient up to overall normalization). -/
theorem structureN_one (q₁ q₂ m n : R) :
    structureN q₁ q₂ m n 1 = -2 * (m * (q₂ - 1) - n * (q₁ - 1)) := by
  rw [structureN_eq_structureNAlt, structureNAlt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero,
    sub_zero, descPoch_zero, descPoch_one, ascPoch_zero, ascPoch_one]
  ring

private theorem descPoch_two (a : R) : descPoch a 2 = a * (a - 1) := by
  rw [descPoch_succ_right, descPoch_one]; push_cast; ring

private theorem ascPoch_two (a : R) : ascPoch a 2 = a * (a + 1) := by
  rw [ascPoch_succ_right, ascPoch_one]; push_cast; ring

/-- Explicit polynomial evaluation of $N(q_1, q_2, m, n, 2)$. -/
theorem structureN_two (q₁ q₂ m n : R) :
    structureN q₁ q₂ m n 2 =
      2 * (q₂ - 1) * (2 * q₂ - 3) * m ^ 2 -
      2 * (2 * q₁ - 3) * (2 * q₂ - 3) * m * n +
      2 * (q₁ - 1) * (2 * q₁ - 3) * n ^ 2 -
      2 * (q₁ - 1) * (q₂ - 1) * (q₁ + q₂ - 3) := by
  rw [structureN_eq_structureNAlt, structureNAlt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    descPoch_zero, descPoch_one, ascPoch_zero, ascPoch_one, descPoch_two, ascPoch_two]
  push_cast
  ring

/-- Explicit polynomial evaluation of $N(q_1, q_2, m, n, 3)$. -/
theorem structureN_three (q₁ q₂ m n : R) :
    structureN q₁ q₂ m n 3 =
      -4 * (q₂ - 1) * (q₂ - 2) * (2 * q₂ - 3) * m ^ 3 +
      12 * (q₁ - 2) * (q₂ - 2) * (2 * q₂ - 3) * m ^ 2 * n -
      12 * (q₁ - 2) * (q₂ - 2) * (2 * q₁ - 3) * m * n ^ 2 +
      4 * (q₁ - 1) * (q₁ - 2) * (2 * q₁ - 3) * n ^ 3 +
      4 * (q₂ - 1) * (q₂ - 2) * (3 * q₁ ^ 2 + 3 * q₁ * q₂ - 15 * q₁ - 4 * q₂ + 15) * m -
      4 * (q₁ - 1) * (q₁ - 2) * (3 * q₂ ^ 2 + 3 * q₁ * q₂ - 15 * q₂ - 4 * q₁ + 15) * n := by
  have hd3 (a : R) : descPoch a 3 = a * (a - 1) * (a - 2) := by
    rw [descPoch_succ_right, descPoch_two]; push_cast; ring
  have ha3 (a : R) : ascPoch a 3 = a * (a + 1) * (a + 2) := by
    rw [ascPoch_succ_right, ascPoch_two]; push_cast; ring
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [structureN_eq_structureNAlt, structureNAlt_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, hc32, Nat.choose_self,
    descPoch_zero, descPoch_one, ascPoch_zero, ascPoch_one, descPoch_two, hd3, ascPoch_two, ha3]
  push_cast
  ring

/-- Natural wedge vanishing and closure of `structureN`: when the four mode-to-boundary distances
$a_1 = m + q_1 - 1$, $b_1 = -m + q_1 - 1$, $a_2 = n + q_2 - 1$, $b_2 = -n + q_2 - 1$ are natural
numbers and any of $a_1 + b_1 < p$ ($2 q_1 - 2 < p$), $a_2 + b_2 < p$ ($2 q_2 - 2 < p$),
$a_1 + a_2 < p$ (output mode below the wedge), or $b_1 + b_2 < p$ (output mode above the wedge)
holds, $N(q_1, q_2, m, n, p) = 0$. -/
theorem structureN_eq_zero_of_wedge {q₁ q₂ m n : R} {a₁ b₁ a₂ b₂ p : ℕ}
    (ha₁ : m + q₁ - 1 = (a₁ : R)) (hb₁ : -m + q₁ - 1 = (b₁ : R))
    (ha₂ : n + q₂ - 1 = (a₂ : R)) (hb₂ : -n + q₂ - 1 = (b₂ : R))
    (hp : a₁ + b₁ < p ∨ a₂ + b₂ < p ∨ a₁ + a₂ < p ∨ b₁ + b₂ < p) :
    structureN q₁ q₂ m n p = 0 := by
  rw [structureN_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [ha₁, hb₁, ha₂, hb₂]
  have hlt : a₁ < p - x ∨ b₁ < x ∨ a₂ < x ∨ b₂ < p - x := by omega
  rcases hlt with h | h | h | h <;> simp [descPoch_natCast_eq_zero_of_lt h]

/-! ### Homogeneous symbol polynomial $M$ and leading-degree extraction -/

/-- The differential-operator symbol polynomial
$M(q_1, q_2, m, n, p) = \sum_{x = 0}^p (-1)^x \binom{p}{x} [2 q_2 - 2 - x]_{p - x}
(2 q_1 - 1 - p)_x m^{p - x} n^x$ governing the $\widetilde{W}_{1+\infty}$ operator product
expansion. -/
noncomputable def symbolM (q₁ q₂ m n : R) (p : ℕ) : R :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : R) ^ x * (p.choose x : R) *
      descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x *
      m ^ (p - x) * n ^ x

/-- Definitional unfolding of `symbolM`. -/
theorem symbolM_def (q₁ q₂ m n : R) (p : ℕ) :
    symbolM q₁ q₂ m n p =
      ∑ x ∈ Finset.range (p + 1),
        (-1 : R) ^ x * (p.choose x : R) *
          descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x *
          m ^ (p - x) * n ^ x :=
  rfl

@[simp, grind =]
theorem symbolM_zero (q₁ q₂ m n : R) :
    symbolM q₁ q₂ m n 0 = 1 := by
  simp [symbolM_def]

/-- Ring homomorphisms preserve `symbolM`. -/
@[simp]
theorem map_symbolM (f : R →+* S) (q₁ q₂ m n : R) (p : ℕ) :
    f (symbolM q₁ q₂ m n p) = symbolM (f q₁) (f q₂) (f m) (f n) p := by
  simp [symbolM_def, map_ofNat]

/-- Homogeneity of total degree $p$ in $(m, n)$:
$M(q_1, q_2, t m, t n, p) = t^p M(q_1, q_2, m, n, p)$. -/
theorem symbolM_mul_scale (q₁ q₂ t m n : R) (p : ℕ) :
    symbolM q₁ q₂ (t * m) (t * n) p = t ^ p * symbolM q₁ q₂ m n p := by
  rw [symbolM_def, symbolM_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have ht : t ^ (p - x) * t ^ x = t ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hxp]
  rw [mul_pow, mul_pow, ← ht]
  ring

private theorem coeff_mul_add_of_natDegree_le {A B : R[X]} {d₁ d₂ : ℕ}
    (hA : A.natDegree ≤ d₁) (hB : B.natDegree ≤ d₂) :
    (A * B).coeff (d₁ + d₂) = A.coeff d₁ * B.coeff d₂ := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (d₁, d₂)]
  · intro ij hij hne
    have hsum : ij.1 + ij.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hij
    have hne' : ij.1 ≠ d₁ ∨ ij.2 ≠ d₂ := by
      by_contra! hc
      exact hne (Prod.ext hc.1 hc.2)
    rcases (show d₁ < ij.1 ∨ d₂ < ij.2 by omega) with hlt | hlt
    · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt hlt), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt hlt), mul_zero]
  · intro hnot
    exact absurd ((Finset.mem_antidiagonal (a := (d₁, d₂))).mpr rfl) hnot

private theorem natDegree_linear_le (a b : R) :
    (C a * X + C b : R[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le a X).trans natDegree_X_le
  · exact natDegree_C b ▸ Nat.zero_le 1

private theorem natDegree_descPoch_linear_le (a c : R) (k : ℕ) :
    (descPoch (C a * X + C c) k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin : C a * X + C c - (k : R[X]) = C a * X + C (c - k) := by
      simp only [map_sub, map_natCast]
      ring
    rw [descPoch_succ_right, hlin]
    exact (natDegree_mul_le).trans (Nat.add_le_add ih (natDegree_linear_le a (c - k)))

private theorem coeff_descPoch_linear_self (a c : R) (k : ℕ) :
    (descPoch (C a * X + C c) k).coeff k = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin : C a * X + C c - (k : R[X]) = C a * X + C (c - k) := by
      simp only [map_sub, map_natCast]
      ring
    rw [descPoch_succ_right, hlin,
      coeff_mul_add_of_natDegree_le (natDegree_descPoch_linear_le a c k)
        (natDegree_linear_le a (c - k)),
      ih, pow_succ]
    simp

private theorem structureNAlt_scale_term (q₁ q₂ m n : R) (p x : ℕ) :
    (-1 : R[X]) ^ (p - x) * (p.choose x : R[X]) *
        descPoch (2 * C q₂ - 2 - (x : R[X])) (p - x) *
        ascPoch (2 * C q₁ - 1 - (p : R[X])) x *
        descPoch (C m * X + C q₁ - 1) (p - x) *
        descPoch (C n * X + C q₂ - 1) x =
      C ((-1 : R) ^ (p - x) * (p.choose x : R) *
        descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x) *
        (descPoch (C m * X + C (q₁ - 1)) (p - x) *
          descPoch (C n * X + C (q₂ - 1)) x) := by
  have hscalar :
      (-1 : R[X]) ^ (p - x) * (p.choose x : R[X]) *
          descPoch (2 * C q₂ - 2 - (x : R[X])) (p - x) *
          ascPoch (2 * C q₁ - 1 - (p : R[X])) x =
        C ((-1 : R) ^ (p - x) * (p.choose x : R) *
          descPoch (2 * q₂ - 2 - x) (p - x) * ascPoch (2 * q₁ - 1 - p) x) := by
    simp [map_ofNat]
  have hm : C m * X + C q₁ - 1 = C m * X + C (q₁ - 1) := by rw [map_sub, map_one]; ring
  have hn : C n * X + C q₂ - 1 = C n * X + C (q₂ - 1) := by rw [map_sub, map_one]; ring
  rw [hscalar, mul_assoc (C _), hm, hn]

/-- Scaling $(m, n) \mapsto (m X, n X)$ in `structureNAlt` produces a polynomial in $X$ of degree
at most $p$. -/
theorem natDegree_structureNAlt_scale_le (q₁ q₂ m n : R) (p : ℕ) :
    (structureNAlt (C q₁) (C q₂) (C m * X) (C n * X) p).natDegree ≤ p := by
  rw [structureNAlt_def]
  refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [structureNAlt_scale_term]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (Nat.add_le_add (natDegree_descPoch_linear_le m (q₁ - 1) (p - x))
    (natDegree_descPoch_linear_le n (q₂ - 1) x)).trans_eq (Nat.sub_add_cancel hxp)

/-- Scaling $(m, n) \mapsto (m X, n X)$ in `structureN` produces a polynomial in $X$ of degree at
most $p$. -/
theorem natDegree_structureN_scale_le (q₁ q₂ m n : R) (p : ℕ) :
    (structureN (C q₁) (C q₂) (C m * X) (C n * X) p).natDegree ≤ p := by
  rw [structureN_eq_structureNAlt]
  exact natDegree_structureNAlt_scale_le q₁ q₂ m n p

/-- The homogeneous total-degree-$p$ component of `structureNAlt` in $(m, n)$ equals
$(-1)^p M(q_1, q_2, m, n, p)$. -/
theorem coeff_structureNAlt_scale_top (q₁ q₂ m n : R) (p : ℕ) :
    (structureNAlt (C q₁) (C q₂) (C m * X) (C n * X) p).coeff p =
      (-1 : R) ^ p * symbolM q₁ q₂ m n p := by
  rw [structureNAlt_def, symbolM_def, finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have hp : p = (p - x) + x := (Nat.sub_add_cancel hxp).symm
  rw [structureNAlt_scale_term, coeff_C_mul]
  have htop :
      (descPoch (C m * X + C (q₁ - 1)) (p - x) * descPoch (C n * X + C (q₂ - 1)) x).coeff p =
        m ^ (p - x) * n ^ x := by
    conv_lhs => arg 2; rw [hp]
    rw [coeff_mul_add_of_natDegree_le (natDegree_descPoch_linear_le m (q₁ - 1) (p - x))
        (natDegree_descPoch_linear_le n (q₂ - 1) x),
      coeff_descPoch_linear_self, coeff_descPoch_linear_self]
  have hsign : (-1 : R) ^ p * (-1 : R) ^ x = (-1 : R) ^ (p - x) := by
    conv_lhs => rw [hp, pow_add]
    rw [mul_assoc, neg_one_pow_mul_self, mul_one]
  rw [htop, ← hsign]
  ring

/-- Exact extraction of `symbolM` from the homogeneous total-degree-$p$ component of
`structureNAlt` in $(m, n)$. -/
theorem symbolM_eq_neg_one_pow_mul_coeff_structureNAlt (q₁ q₂ m n : R) (p : ℕ) :
    symbolM q₁ q₂ m n p =
      (-1 : R) ^ p * (structureNAlt (C q₁) (C q₂) (C m * X) (C n * X) p).coeff p := by
  rw [coeff_structureNAlt_scale_top, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- Exact extraction of `symbolM` from the homogeneous total-degree-$p$ component of `structureN`
in $(m, n)$. -/
theorem symbolM_eq_neg_one_pow_mul_coeff_structureN (q₁ q₂ m n : R) (p : ℕ) :
    symbolM q₁ q₂ m n p =
      (-1 : R) ^ p * (structureN (C q₁) (C q₂) (C m * X) (C n * X) p).coeff p := by
  rw [structureN_eq_structureNAlt, symbolM_eq_neg_one_pow_mul_coeff_structureNAlt]

/-- Concrete counterexample at $p = 1$, $q_1 = q_2 = 2$, $m = 1$, $n = 0$ over $\mathbb{C}$
showing that `symbolM` ($= 2$) disagrees in sign with the degree-$1$ homogeneous component of
`structureN` ($= -2$) in Section 3.2 Equation `(3.8)` (`arXiv:2306.11693v2`, lines 305--316). -/
theorem symbolM_ne_coeff_structureN_counterexample :
    symbolM (2 : ℂ) 2 1 0 1 = 2 ∧
      (structureN (C (2 : ℂ)) (C 2) (C 1 * X) (C 0 * X) 1).coeff 1 = -2 ∧
      symbolM (2 : ℂ) 2 1 0 1 ≠
        (structureN (C (2 : ℂ)) (C 2) (C 1 * X) (C 0 * X) 1).coeff 1 := by
  have hpoly : structureN (C (2 : ℂ)) (C 2) (C 1 * X) (C 0 * X) 1 = C (-2 : ℂ) * X := by
    rw [structureN_one]
    simp only [map_neg, map_ofNat, map_one, map_zero]
    ring
  have hN : (structureN (C (2 : ℂ)) (C 2) (C 1 * X) (C 0 * X) 1).coeff 1 = -2 := by
    rw [hpoly]
    simp
  have hM : symbolM (2 : ℂ) 2 1 0 1 = 2 := by
    rw [symbolM_eq_neg_one_pow_mul_coeff_structureN, hN]
    norm_num
  refine ⟨hM, hN, ?_⟩
  rw [hM, hN]
  norm_num

end StructureFunction

/-! ### Soft-current binomial sum and factorial rescaling bridge -/

section SoftCurrentBridge

/-- The integer binomial sum governing the celestial soft-current mode commutator at interaction
order `p` in terms of the four mode-to-boundary indices $A, B, C, D \in \mathbb{N}$ (where
$S_1 = A + C - p$ and $S_2 = B + D - p$). -/
def softCurrentModeCoeff (A B C D p : ℕ) : ℤ :=
  let S₁ := A + C - p
  let S₂ := B + D - p
  ∑ x ∈ Finset.range (p + 1),
    if x ≤ A ∧ p ≤ B + x then
      (-1 : ℤ) ^ (p - x) * (p.choose x : ℤ) *
        (S₂.choose (B + x - p) : ℤ) * (S₁.choose (A - x) : ℤ)
    else 0

/-- Definitional unfolding of `softCurrentModeCoeff`. -/
theorem softCurrentModeCoeff_def (A B C D p : ℕ) :
    softCurrentModeCoeff A B C D p =
      ∑ x ∈ Finset.range (p + 1),
        if x ≤ A ∧ p ≤ B + x then
          (-1 : ℤ) ^ (p - x) * (p.choose x : ℤ) *
            ((B + D - p).choose (B + x - p) : ℤ) * ((A + C - p).choose (A - x) : ℤ)
        else 0 :=
  rfl

@[simp, grind =]
theorem softCurrentModeCoeff_zero (A B C D : ℕ) :
    softCurrentModeCoeff A B C D 0 =
      ((B + D).choose B : ℤ) * ((A + C).choose A : ℤ) := by
  simp [softCurrentModeCoeff_def]

/-- The contour-extracted OPE sum over Taylor derivative order $\alpha$ for celestial soft
currents (vanishing when $C + D < p$, corresponding to $-2 \bar{h}_2 - p < 0$). -/
def softCurrentOPESum (A B C D p : ℕ) : ℤ :=
  if p ≤ C + D then
    let S₁ := A + C - p
    let S₂ := B + D - p
    ∑ α ∈ Finset.range (S₁ + 1),
      if A ≤ α + p then
        (-1 : ℤ) ^ (α + p - A) * (S₁.choose α : ℤ) * ((α + p).choose A : ℤ) *
          ((S₁ + S₂ - α).choose (C + D - p) : ℤ)
      else 0
  else 0

/-- Definitional unfolding of `softCurrentOPESum`. -/
theorem softCurrentOPESum_def (A B C D p : ℕ) :
    softCurrentOPESum A B C D p =
      if p ≤ C + D then
        ∑ α ∈ Finset.range (A + C - p + 1),
          if A ≤ α + p then
            (-1 : ℤ) ^ (α + p - A) * ((A + C - p).choose α : ℤ) *
              ((α + p).choose A : ℤ) *
              (((A + C - p) + (B + D - p) - α).choose (C + D - p) : ℤ)
          else 0
      else 0 :=
  rfl

private theorem coeff_one_add_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((1 + X : R[X]) ^ n).coeff k = (n.choose k : R) := by
  rw [add_comm (1 : R[X]) X, add_pow, finsetSum_coeff]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ k), coeff_C_mul, coeff_X_pow,
        ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ i), coeff_C_mul, coeff_X_pow,
        ite_eq_right hne.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ≠ i := by
      have hin : i < n + 1 := Finset.mem_range.mp hi
      omega
    rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ i), coeff_C_mul, coeff_X_pow,
      ite_eq_right hik, mul_zero]

private theorem coeff_C_sub_X_pow {R : Type*} [CommRing R] (a : R) (n k : ℕ) :
    ((C a - X : R[X]) ^ n).coeff k =
      if k ≤ n then (-1 : R) ^ k * (n.choose k : R) * a ^ (n - k) else 0 := by
  have hsub : (C a - X : R[X]) = (-X) + C a := by ring
  have hterm (i : ℕ) : (-X : R[X]) ^ i * C a ^ (n - i) * (n.choose i : R[X]) =
      C ((-1 : R) ^ i * (n.choose i : R) * a ^ (n - i)) * X ^ i := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hsub, add_pow, finsetSum_coeff]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · rw [hterm, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro i _ hne
      rw [hterm, coeff_C_mul, coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : k ≠ i := by
      have hin : i < n + 1 := Finset.mem_range.mp hi
      omega
    rw [hterm, coeff_C_mul, coeff_X_pow, ite_eq_right hik, mul_zero]

private noncomputable def softCurrentBivarPoly (S₁ S₂ p : ℕ) : (ℤ[X])[X] :=
  let X₀ : ℤ[X] := X
  let Y : (ℤ[X])[X] := X
  (1 + Y) ^ p * Polynomial.C ((1 + X₀) ^ S₂) * (Polynomial.C X₀ - Y) ^ S₁

private theorem softCurrentBivarPoly_coeff_eq_opeSum (A S₁ S₂ K p : ℕ) :
    (-1 : ℤ) ^ (p + A) * (((softCurrentBivarPoly S₁ S₂ p).coeff A).coeff K) =
      ∑ α ∈ Finset.range (S₁ + 1),
        if A ≤ α + p then
          (-1 : ℤ) ^ (α + p - A) * (S₁.choose α : ℤ) *
            ((α + p).choose A : ℤ) * ((S₁ + S₂ - α).choose K : ℤ)
        else 0 := by
  let X₀ : ℤ[X] := X
  let Y : (ℤ[X])[X] := X
  have hdiff : (Polynomial.C X₀ - Y : (ℤ[X])[X]) = (-(1 + Y)) + Polynomial.C (1 + X₀) := by
    simp only [map_add, map_one]
    ring
  have hP1 :
      softCurrentBivarPoly S₁ S₂ p = ∑ α ∈ Finset.range (S₁ + 1),
        Polynomial.C ((-1 : ℤ[X]) ^ α * (S₁.choose α : ℤ[X]) * (1 + X₀) ^ (S₁ + S₂ - α)) *
          (1 + Y) ^ (α + p) := by
    dsimp only [softCurrentBivarPoly]
    change (1 + Y) ^ p * Polynomial.C ((1 + X₀) ^ S₂) * (Polynomial.C X₀ - Y) ^ S₁ = _
    rw [hdiff, add_pow (-(1 + Y)) (Polynomial.C (1 + X₀)) S₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαS : α ≤ S₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
    have hexp : S₂ + (S₁ - α) = S₁ + S₂ - α := by omega
    have hpowX : Polynomial.C ((1 + X₀) ^ (S₁ + S₂ - α)) =
        Polynomial.C ((1 + X₀) ^ S₂) * Polynomial.C (1 + X₀) ^ (S₁ - α) := by
      rw [← hexp, pow_add, map_mul, ← map_pow (Polynomial.C (R := ℤ[X])) (1 + X₀) (S₁ - α)]
    have hpowY : (1 + Y) ^ (α + p) = (1 + Y) ^ p * (1 + Y) ^ α := by
      rw [add_comm α p, pow_add]
    rw [neg_eq_neg_one_mul (1 + Y), mul_pow, map_mul, map_mul, hpowX, hpowY]
    simp only [map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hP1, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_one_add_X_pow (R := ℤ[X]), Y]
  rw [finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcoeffX :
      ((-1 : ℤ[X]) ^ α * (S₁.choose α : ℤ[X]) * (1 + X₀) ^ (S₁ + S₂ - α) *
          ((α + p).choose A : ℤ[X])).coeff K =
        (-1 : ℤ) ^ α * (S₁.choose α : ℤ) * ((α + p).choose A : ℤ) *
          ((S₁ + S₂ - α).choose K : ℤ) := by
    have hc : (-1 : ℤ[X]) ^ α * (S₁.choose α : ℤ[X]) * (1 + X₀) ^ (S₁ + S₂ - α) *
        ((α + p).choose A : ℤ[X]) =
      Polynomial.C ((-1 : ℤ) ^ α * (S₁.choose α : ℤ) * ((α + p).choose A : ℤ)) *
        (1 + X₀) ^ (S₁ + S₂ - α) := by
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hc, coeff_C_mul, coeff_one_add_X_pow]
  rw [hcoeffX]
  split_ifs with hAα
  · have hsign : (-1 : ℤ) ^ (p + A) * (-1 : ℤ) ^ α = (-1 : ℤ) ^ (α + p - A) := by
      have hexp : p + A + α = (α + p - A) + 2 * A := by omega
      rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [← hsign]
    ring
  · rw [Nat.choose_eq_zero_of_lt (n := α + p) (k := A) (by omega), Nat.cast_zero]
    ring

/-- When $p \le A + C$, $p \le B + D$, and $p \le C + D$, the contour-extracted soft-current OPE
sum equals `softCurrentModeCoeff A B C D p`, proved by comparing coefficients of $X^{C + D - p} Y^A$
in $(-1)^{p + A} (1 + Y)^p (1 + X)^{B + D - p} (X - Y)^{A + C - p} \in \mathbb{Z}[X][Y]$ under two
binomial expansions. -/
theorem softCurrentOPESum_eq_softCurrentModeCoeff {A B C D p : ℕ}
    (hpAC : p ≤ A + C) (hpBD : p ≤ B + D) (hpCD : p ≤ C + D) :
    (∑ α ∈ Finset.range (A + C - p + 1),
      if A ≤ α + p then
        (-1 : ℤ) ^ (α + p - A) * ((A + C - p).choose α : ℤ) *
          ((α + p).choose A : ℤ) *
          (((A + C - p) + (B + D - p) - α).choose (C + D - p) : ℤ)
      else 0) =
      softCurrentModeCoeff A B C D p := by
  let S₁ := A + C - p
  let S₂ := B + D - p
  let K := C + D - p
  let X₀ : ℤ[X] := X
  let Y : (ℤ[X])[X] := X
  rw [← softCurrentBivarPoly_coeff_eq_opeSum A S₁ S₂ K p]
  have hP2 :
      softCurrentBivarPoly S₁ S₂ p = ∑ x ∈ Finset.range (p + 1),
        Polynomial.C ((p.choose x : ℤ[X]) * (1 + X₀) ^ S₂) *
          (Y ^ x * (Polynomial.C X₀ - Y) ^ S₁) := by
    dsimp [softCurrentBivarPoly, X₀, Y]
    have h1Y : (1 + Y) ^ p = ∑ x ∈ Finset.range (p + 1), Y ^ x * (p.choose x : (ℤ[X])[X]) := by
      rw [add_comm (1 : (ℤ[X])[X]) Y, add_pow]
      refine Finset.sum_congr rfl fun x _ ↦ by simp
    rw [h1Y, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← C_eq_natCast, map_mul]
    ring
  rw [hP2, finsetSum_coeff]
  simp only [coeff_C_mul, Y, coeff_X_pow_mul']
  rw [finsetSum_coeff, Finset.mul_sum, softCurrentModeCoeff_def]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  by_cases hxA : x ≤ A
  · rw [ite_eq_left hxA, coeff_C_sub_X_pow]
    by_cases hAS : A - x ≤ S₁
    · rw [ite_eq_left hAS]
      have hpoly :
          (p.choose x : ℤ[X]) * (1 + X₀) ^ S₂ *
              ((-1 : ℤ[X]) ^ (A - x) * (S₁.choose (A - x) : ℤ[X]) * X₀ ^ (S₁ - (A - x))) =
            Polynomial.C ((-1 : ℤ) ^ (A - x) * (p.choose x : ℤ) * (S₁.choose (A - x) : ℤ)) *
              (X₀ ^ (S₁ - (A - x)) * (1 + X₀) ^ S₂) := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      rw [hpoly, coeff_C_mul]
      dsimp [X₀]
      rw [coeff_X_pow_mul']
      have hsign : (-1 : ℤ) ^ (p + A) * (-1 : ℤ) ^ (A - x) = (-1 : ℤ) ^ (p - x) := by
        have hexp : p + A + (A - x) = (p - x) + 2 * A := by omega
        rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      by_cases hSK : S₁ - (A - x) ≤ K
      · have hxD : x ≤ D := by omega
        have hKsub : K - (S₁ - (A - x)) = D - x := by omega
        rw [ite_eq_left hSK, hKsub, coeff_one_add_X_pow]
        by_cases hpBx : p ≤ B + x
        · rw [ite_eq_left ⟨hxA, hpBx⟩]
          have hsymm : S₂.choose (D - x) = S₂.choose (B + x - p) := by
            have hle : B + x - p ≤ S₂ := by omega
            have hdiff2 : S₂ - (B + x - p) = D - x := by omega
            rw [← hdiff2, Nat.choose_symm hle]
          rw [hsymm, ← hsign]
          ring
        · rw [ite_eq_right (fun h ↦ hpBx h.2),
            Nat.choose_eq_zero_of_lt (n := S₂) (k := D - x) (by omega), Nat.cast_zero]
          ring
      · rw [ite_eq_right hSK, mul_zero, mul_zero]
        by_cases hpBx : p ≤ B + x
        · rw [ite_eq_left ⟨hxA, hpBx⟩,
            Nat.choose_eq_zero_of_lt (n := S₂) (k := B + x - p) (by omega)]
          simp
        · rw [ite_eq_right (fun h ↦ hpBx h.2)]
    · rw [ite_eq_right hAS, mul_zero, coeff_zero, mul_zero]
      by_cases hpBx : p ≤ B + x
      · rw [ite_eq_left ⟨hxA, hpBx⟩,
          Nat.choose_eq_zero_of_lt (n := S₁) (k := A - x) (by omega)]
        simp
      · rw [ite_eq_right (fun h ↦ hpBx h.2)]
  · rw [ite_eq_right hxA, mul_zero, coeff_zero, mul_zero, ite_eq_right (fun h ↦ hxA h.1)]

/-- When $p \le A + C$, $p \le B + D$, and $C + D < p$ (corresponding to $-2 \bar{h}_2 - p < 0$),
`softCurrentModeCoeff A B C D p = 0`. -/
theorem softCurrentModeCoeff_eq_zero_of_lt {A B C D p : ℕ}
    (hpAC : p ≤ A + C) (hpBD : p ≤ B + D) (hCD : C + D < p) :
    softCurrentModeCoeff A B C D p = 0 := by
  rw [softCurrentModeCoeff_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with h
  · obtain ⟨hxA, hpBx⟩ := h
    rcases (show A + C - p < A - x ∨ B + D - p < B + x - p by omega) with hlt | hlt
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  · rfl

/-- Unified identity `softCurrentOPESum A B C D p = softCurrentModeCoeff A B C D p` across both
$p \le C + D$ and $C + D < p$ regimes whenever $p \le A + C$ and $p \le B + D$. -/
theorem softCurrentOPESum_eq_softCurrentModeCoeff_all {A B C D p : ℕ}
    (hpAC : p ≤ A + C) (hpBD : p ≤ B + D) :
    softCurrentOPESum A B C D p = softCurrentModeCoeff A B C D p := by
  rw [softCurrentOPESum_def]
  split_ifs with hpCD
  · exact softCurrentOPESum_eq_softCurrentModeCoeff hpAC hpBD hpCD
  · exact (softCurrentModeCoeff_eq_zero_of_lt hpAC hpBD (by omega)).symm

private theorem factorial_mul_choose_term_eq_descFactorial {A B C D p x : ℕ}
    (hpAC : p ≤ A + C) (hpBD : p ≤ B + D) (hxp : x ≤ p) :
    A.factorial * B.factorial * C.factorial * D.factorial *
        (if x ≤ A ∧ p ≤ B + x then
          (B + D - p).choose (B + x - p) * (A + C - p).choose (A - x)
        else 0) =
      (A + C - p).factorial * (B + D - p).factorial *
        (B.descFactorial (p - x) * A.descFactorial x *
          D.descFactorial x * C.descFactorial (p - x)) := by
  by_cases hAB : x ≤ A ∧ p ≤ B + x
  · rw [ite_eq_left hAB]
    obtain ⟨hxA, hpBx⟩ := hAB
    by_cases hDC : x ≤ D ∧ p - x ≤ C
    · obtain ⟨hxD, hpC⟩ := hDC
      have hfA := (Nat.factorial_mul_descFactorial hxA).symm
      have hfB : B.factorial = (B + x - p).factorial * B.descFactorial (p - x) := by
        simpa [show B - (p - x) = B + x - p by omega] using
          (Nat.factorial_mul_descFactorial (show p - x ≤ B by omega)).symm
      have hfC : C.factorial = (C + x - p).factorial * C.descFactorial (p - x) := by
        simpa [show C - (p - x) = C + x - p by omega] using
          (Nat.factorial_mul_descFactorial hpC).symm
      have hfD := (Nat.factorial_mul_descFactorial hxD).symm
      have hc1 : (A + C - p).choose (A - x) * (A - x).factorial * (C + x - p).factorial =
          (A + C - p).factorial := by
        simpa [show A + C - p - (A - x) = C + x - p by omega] using
          Nat.choose_mul_factorial_mul_factorial (show A - x ≤ A + C - p by omega)
      have hc2 : (B + D - p).choose (B + x - p) * (B + x - p).factorial * (D - x).factorial =
          (B + D - p).factorial := by
        simpa [show B + D - p - (B + x - p) = D - x by omega] using
          Nat.choose_mul_factorial_mul_factorial (show B + x - p ≤ B + D - p by omega)
      rw [hfA, hfB, hfC, hfD, ← hc1, ← hc2]
      ring
    · rcases (show D < x ∨ C < p - x by omega) with hlt | hlt
      · simp [Nat.descFactorial_of_lt hlt,
          Nat.choose_eq_zero_of_lt (show B + D - p < B + x - p by omega)]
      · simp [Nat.descFactorial_of_lt hlt,
          Nat.choose_eq_zero_of_lt (show A + C - p < A - x by omega)]
  · rw [ite_eq_right hAB, mul_zero]
    rcases (show A < x ∨ B < p - x by omega) with hlt | hlt <;>
      simp [Nat.descFactorial_of_lt hlt]

/-- Factorial rescaling bridge from `softCurrentModeCoeff` to `structureN` over any commutative
ring `R`: when $m + q_1 - 1 = B$, $-m + q_1 - 1 = A$, $n + q_2 - 1 = D$, $-n + q_2 - 1 = C$,
$p \le A + C$, and $p \le B + D$,
$A! B! C! D! \, \mathrm{softCurrentModeCoeff}(A, B, C, D, p) =
(A + C - p)! (B + D - p)! \, N(q_1, q_2, m, n, p)$. -/
theorem factorial_mul_softCurrentModeCoeff_eq_structureN {R : Type*} [CommRing R]
    {q₁ q₂ m n : R} {A B C D p : ℕ}
    (hB : m + q₁ - 1 = (B : R)) (hA : -m + q₁ - 1 = (A : R))
    (hD : n + q₂ - 1 = (D : R)) (hC : -n + q₂ - 1 = (C : R))
    (hpAC : p ≤ A + C) (hpBD : p ≤ B + D) :
    ((A.factorial * B.factorial * C.factorial * D.factorial : ℕ) : R) *
        (softCurrentModeCoeff A B C D p : R) =
      (((A + C - p).factorial * (B + D - p).factorial : ℕ) : R) *
        structureN q₁ q₂ m n p := by
  rw [softCurrentModeCoeff_def, structureN_def]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [hB, hA, hD, hC, descPoch_natCast_eq_descFactorial, descPoch_natCast_eq_descFactorial,
    descPoch_natCast_eq_descFactorial, descPoch_natCast_eq_descFactorial]
  have hnat := congrArg (Nat.cast (R := R))
    (factorial_mul_choose_term_eq_descFactorial (A := A) (B := B) (C := C) (D := D)
      hpAC hpBD hxp)
  split_ifs at hnat ⊢ with hcond <;>
    · push_cast at hnat ⊢
      grind

end SoftCurrentBridge

end Papers.arxiv_2306_11693
