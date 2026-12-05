module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank, "Moment Generating Stirling
   Numbers of the first kind and Applications", arXiv:2310.12607,
   https://arxiv.org/abs/2310.12607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RStirlingFirst
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2310_12607.GeneratingFunctions

import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Moment Generating Stirling Numbers of the First Kind: Identities and Recurrences

This module formalizes derivative extraction, closed column evaluations, weighted row sums,
root characterizations, convolution and triangular recurrences, and the correspondence with
Broder's $r$-Stirling numbers of the first kind for moment generating Stirling numbers
(`msn1Nat`, `msn1`).

## Main declarations

- `Papers.arxiv_2310_12607.iteratedDeriv_msn1GenPoly_zero_div_factorial`: derivative extraction
  formula $c_{i, j, k} = G_{i, k}^{(j)}(0) / j!$ on $\mathbb{R}$.
- `Papers.arxiv_2310_12607.msn1Nat_zero_right`,
  `Papers.arxiv_2310_12607.msn1Nat_zero_right_one`,
  `Papers.arxiv_2310_12607.msn1Nat_one_right_natCast_pos`,
  `Papers.arxiv_2310_12607.msn1Nat_one_right_zero`,
  `Papers.arxiv_2310_12607.not_theorem2_5_c_at_zero`,
  `Papers.arxiv_2310_12607.msn1Nat_one_right_one`,
  `Papers.arxiv_2310_12607.msn1Nat_eq_signedStirlingFirst_succ`,
  `Papers.arxiv_2310_12607.msn1_sub_one_one`,
  `Papers.arxiv_2310_12607.msn1Nat_succ_succ_neg_one`,
  `Papers.arxiv_2310_12607.msn1Nat_succ_zero_neg_one`,
  `Papers.arxiv_2310_12607.msn1_succ_neg_one`: closed evaluations of columns $j = 0$ and $j = 1$
  via falling Pochhammer polynomials and harmonic numbers, together with shifted identities at
  $k = 1$ and $k = -1$.
- `Papers.arxiv_2310_12607.sum_msn1Nat_mul_pow`,
  `Papers.arxiv_2310_12607.not_theorem2_6_signed_swap`,
  `Papers.arxiv_2310_12607.sum_msn1Nat`, `Papers.arxiv_2310_12607.sum_msn1Nat_two`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_add_pow`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_natCast_add_pow`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_mul_pow_eq_zero_iff`,
  `Papers.arxiv_2310_12607.sum_msn1Nat_eq_zero_iff`,
  `Papers.arxiv_2310_12607.msn1Nat_zero_right_two`: weighted row sums, specializations, root
  characterizations over characteristic-zero integral domains, and the $k = 2$ column-zero
  evaluation.
- `Papers.arxiv_2310_12607.msn1Nat_add_left`,
  `Papers.arxiv_2310_12607.msn1Nat_succ_succ`, `Papers.arxiv_2310_12607.msn1Nat_succ_zero`,
  `Papers.arxiv_2310_12607.msn1_succ_left`, `Papers.arxiv_2310_12607.msn1Nat_succ_succ_shift`,
  `Papers.arxiv_2310_12607.msn1Nat_succ_zero_shift`,
  `Papers.arxiv_2310_12607.msn1_succ_left_shift`: additive convolution and triangular
  recurrences.
- `Papers.arxiv_2310_12607.msn1_rStirling_lt_left`,
  `Papers.arxiv_2310_12607.msn1_rStirling_self_left`,
  `Papers.arxiv_2310_12607.msn1_rStirling_succ_succ`,
  `Papers.arxiv_2310_12607.rStirlingFirst_eq_neg_one_pow_mul_msn1Nat_int`,
  `Papers.arxiv_2310_12607.rStirlingFirst_eq_neg_one_pow_mul_msn1`,
  `Papers.arxiv_2310_12607.card_filter_orbitCount_not_sameCycle_eq_msn1Nat`: direct verification
  of the $r$-Stirling initial conditions and recurrence from `msn1`, equivalence with Broder's
  $r$-Stirling numbers of the first kind at parameter $k = r$, and transferred cycle-partition
  enumeration on `Equiv.Perm (Fin i)`.
- `Papers.arxiv_2310_12607.exists_msn1_identities_witness`: concrete non-vacuity witness on
  $\mathbb{R}$ and `Fin 4`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.12607`, Section 2.2,
lines 174–335):

- `\label{c_ijk_gen_f_1}` (line 177): `iteratedDeriv_msn1GenPoly_zero_div_factorial`.
- Theorem 2.5 (`\label{c_ijk_1}`–`\label{c_ijk_6}`, lines 184–239):
  `msn1Nat_zero_right`, `msn1Nat_zero_right_one`, `msn1Nat_one_right_natCast_pos`,
  `msn1Nat_one_right_zero`, `not_theorem2_5_c_at_zero`, `msn1Nat_one_right_one`,
  `msn1Nat_eq_signedStirlingFirst_succ`, `msn1_sub_one_one`, `msn1Nat_succ_succ_neg_one`,
  `msn1Nat_succ_zero_neg_one`, `msn1_succ_neg_one`.
- Theorem 2.6 (`\label{sum_k1_k2}`, lines 242–250):
  `sum_msn1Nat_mul_pow`, `not_theorem2_6_signed_swap`.
- Corollary 2.7 (items a)–g), lines 252–267):
  `sum_msn1Nat`, `sum_msn1Nat_two`, `sum_msn1Nat_mul_add_pow`, `sum_msn1Nat_mul_natCast_add_pow`,
  `sum_msn1Nat_mul_pow_eq_zero_iff`, `sum_msn1Nat_eq_zero_iff`, `msn1Nat_zero_right_two`.
- Theorem 2.8 (items a)–c) and `\label{rel_to_r}`, lines 272–301):
  `msn1Nat_add_left`, `msn1Nat_succ_succ`, `msn1Nat_succ_zero`, `msn1_succ_left`,
  `msn1Nat_succ_succ_shift`, `msn1Nat_succ_zero_shift`, `msn1_succ_left_shift`.
- Theorem 2.9 (`\label{r-stir-1}`–`\label{r-stir-3}` and cycle-partition transfer remark,
  lines 305–333):
  `msn1_rStirling_lt_left`, `msn1_rStirling_self_left`, `msn1_rStirling_succ_succ`,
  `rStirlingFirst_eq_neg_one_pow_mul_msn1Nat_int`, `rStirlingFirst_eq_neg_one_pow_mul_msn1`,
  `card_filter_orbitCount_not_sameCycle_eq_msn1Nat`, `exists_msn1_identities_witness`.

## Formalization Notes

- **Theorem 2.5(c), Equation `\label{c_ijk_3}` (`main.tex`, lines 188–189, `arXiv:2310.12607`)**:
  The statement displays
  $c_{i, 1, k} = (-1)^{i + 1} \binom{k + i - 1}{i} i! (H_{k + i - 1} - H_{k - 1})$
  for "nonnegative integer $k$". At $k = 0$, $H_{-1}$ lies outside the domain $n \ge 0$ of
  $H_n = \sum_{r=1}^{n} \frac{1}{r}$ (and the proof on lines 202–203 divides by $k$ and
  $(k - 1)!$); moreover, at $i = 1, k = 0$ the binomial factor $\binom{0 + 1 - 1}{1} = 0$ forces
  the right-hand side to vanish for any real value $h$ substituted for $H_{-1}$, whereas
  $c_{1, 1, 0} = s_{1, 1} = 1$ (`not_theorem2_5_c_at_zero`). Restricting to positive integers
  $k \ge 1$ (`0 < k`) gives the exact harmonic identity (`msn1Nat_one_right_natCast_pos`), while
  $k = 0$ is covered separately by $c_{i, 1, 0} = s_{i, 1}$ (`msn1Nat_one_right_zero`).
- **Theorem 2.6, Equation `\label{sum_k1_k2}` (`main.tex`, lines 242–250, `arXiv:2310.12607`)**:
  Equation `(2.16)` writes $\sum_{r=0}^{i} c_{i, r, k_1} k_2^r = (k_1 - k_2)_i$, whereas the proof
  on line 249 computes $G_{i, k_1}(k_2) = F_i(k_2 - k_1) = (k_2 - k_1)_i$. At $i = 1, k_1 = 1,
  k_2 = 0$, the sum equals $-1$ while $(k_1 - k_2)_1 = 1$ (`not_theorem2_6_signed_swap`).
  Formalized with $(k_2 - k_1)_i$ in `sum_msn1Nat_mul_pow`, matching the proof and Corollary 2.7.
-/

public section

namespace Papers.arxiv_2310_12607

open scoped Finset PaperLib.Fintype
open Polynomial

/-! ### Derivative extraction -/

section DerivExtraction

/-- Derivative extraction formula $G_{i, k}^{(j)}(0) / j! = c_{i, j, k}$ for the ordinary
generating polynomial `msn1GenPoly` over $\mathbb{R}$. -/
theorem iteratedDeriv_msn1GenPoly_zero_div_factorial (i j : ℕ) (k : ℝ) :
    iteratedDeriv j (fun x : ℝ ↦ (msn1GenPoly ℝ i k).eval x) 0 / (j.factorial : ℝ) =
      msn1Nat i j k := by
  rw [Polynomial.iteratedDeriv_eval_zero, coeff_msn1GenPoly,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

end DerivExtraction

/-! ### Auxiliary polynomial and Pochhammer lemmas -/

section Aux

private lemma descPochhammer_eval_neg {R : Type*} [CommRing R] (i : ℕ) (x : R) :
    (descPochhammer R i).eval (-x) = (-1 : R) ^ i * (ascPochhammer R i).eval x := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer R (-x) i
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma msn1GenPoly_succ_right {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1GenPoly R (i + 1) k =
      msn1GenPoly R i k * (Polynomial.X - Polynomial.C (k + (i : R))) := by
  have h := msn1GenPoly_add 1 i k
  rw [Nat.add_comm 1 i, msn1GenPoly_one] at h
  exact h

private lemma coeff_mul_X_sub_C_zero {R : Type*} [CommRing R] (p : R[X]) (a : R) :
    (p * (Polynomial.X - Polynomial.C a)).coeff 0 = -a * p.coeff 0 := by
  rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
    zero_sub, mul_comm, neg_mul]

private lemma coeff_mul_X_sub_C_succ {R : Type*} [CommRing R] (p : R[X]) (a : R) (j : ℕ) :
    (p * (Polynomial.X - Polynomial.C a)).coeff (j + 1) = p.coeff j - a * p.coeff (j + 1) := by
  rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm]

private lemma ascPochhammer_eval_natCast_eq_choose_mul_factorial {R : Type*} [CommRing R]
    (i k : ℕ) :
    (ascPochhammer R i).eval (k : R) = ((k + i - 1).choose i : R) * (i.factorial : R) := by
  rw [ascPochhammer_nat_eq_natCast_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_comm]

end Aux

/-! ### Special values and Stirling shifts -/

section SpecialValues

/-- Column-zero evaluation $c_{i, 0, k} = (-k)^{\underline{i}}$ over any commutative ring $R$. -/
theorem msn1Nat_zero_right {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat i 0 k = (descPochhammer R i).eval (-k) := by
  rw [← coeff_msn1GenPoly, Polynomial.coeff_zero_eq_eval_zero, msn1GenPoly_eval, zero_sub]

/-- Column-zero evaluation at $k = 1$: $c_{i, 0, 1} = (-1)^i\, i!$ over any commutative ring
$R$. -/
theorem msn1Nat_zero_right_one {R : Type*} [CommRing R] (i : ℕ) :
    msn1Nat i 0 (1 : R) = (-1 : R) ^ i * (i.factorial : R) := by
  rw [msn1Nat_zero_right, descPochhammer_eval_neg, ascPochhammer_eval_one]

/-- Column-one evaluation for positive integer shift parameters $k \ge 1$:
$c_{i, 1, k} = (-1)^{i + 1} \binom{k + i - 1}{i}\, i!\, (H_{k + i - 1} - H_{k - 1})$ over any
characteristic-zero field $R$. -/
theorem msn1Nat_one_right_natCast_pos {R : Type*} [Field R] [CharZero R] (i : ℕ) {k : ℕ}
    (hk : 0 < k) :
    msn1Nat i 1 (k : R) =
      (-1 : R) ^ (i + 1) *
        (((k + i - 1).choose i : R) * (i.factorial : R) *
          ((harmonic (k + i - 1) : R) - (harmonic (k - 1) : R))) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    have hrec : msn1Nat (i + 1) 1 (k : R) =
        msn1Nat i 0 (k : R) - ((k : R) + i) * msn1Nat i 1 (k : R) := by
      have hc := congrArg (fun p : R[X] ↦ p.coeff 1) (msn1GenPoly_succ_right i (k : R))
      simpa only [coeff_msn1GenPoly, coeff_mul_X_sub_C_succ] using hc
    have hzero : msn1Nat i 0 (k : R) =
        (-1 : R) ^ i * (((k + i - 1).choose i : R) * (i.factorial : R)) := by
      rw [msn1Nat_zero_right, descPochhammer_eval_neg,
        ascPochhammer_eval_natCast_eq_choose_mul_factorial]
    have hasc : (((k + (i + 1) - 1).choose (i + 1) : R) * ((i + 1).factorial : R)) =
        (((k + i - 1).choose i : R) * (i.factorial : R)) * ((k : R) + i) := by
      rw [← ascPochhammer_eval_natCast_eq_choose_mul_factorial,
        ← ascPochhammer_eval_natCast_eq_choose_mul_factorial, ascPochhammer_succ_eval]
    have hidx : k + (i + 1) - 1 = (k + i - 1) + 1 := by omega
    have hki : (k + i - 1) + 1 = k + i := by omega
    have hharm : (harmonic (k + (i + 1) - 1) : R) =
        (harmonic (k + i - 1) : R) + ((k : R) + i)⁻¹ := by
      rw [hidx, harmonic_succ, hki]
      push_cast
      rfl
    have hne : (k : R) + (i : R) ≠ 0 := by
      exact_mod_cast (by omega : k + i ≠ 0)
    rw [hrec, hzero, ih, hasc, hharm]
    have hinv : ((k : R) + i) * ((k : R) + i)⁻¹ = 1 := mul_inv_cancel₀ hne
    have hpow : (-1 : R) ^ (i + 1 + 1) = -(-1 : R) ^ (i + 1) := by ring
    have hpow0 : (-1 : R) ^ i = -(-1 : R) ^ (i + 1) := by ring
    rw [hpow, hpow0]
    linear_combination
      (-(-1 : R) ^ (i + 1)) * (((k + i - 1).choose i : R) * (i.factorial : R)) * hinv.symm

/-- Boundary case $k = 0$ of column one: $c_{i, 1, 0} = s_{i, 1}$ over any commutative ring $R$,
complementing `msn1Nat_one_right_natCast_pos`. -/
theorem msn1Nat_one_right_zero {R : Type*} [CommRing R] (i : ℕ) :
    msn1Nat i 1 (0 : R) = (Nat.signedStirlingFirst i 1 : R) :=
  msn1Nat_zero_param i 1

/-- Counterexample at $i = 1, k = 0$ showing that the harmonic formula for $c_{i, 1, k}$ does not
hold for any real value $h$ substituted in place of $H_{-1}$, since $c_{1, 1, 0} = 1$ whereas
$\binom{0 + 1 - 1}{1} = 0$ forces the right-hand side to vanish. -/
theorem not_theorem2_5_c_at_zero :
    ∀ h : ℝ, msn1Nat 1 1 (0 : ℝ) ≠
      (-1 : ℝ) ^ (1 + 1) *
        (((0 + 1 - 1).choose 1 : ℝ) * ((1 : ℕ).factorial : ℝ) *
          ((harmonic (0 + 1 - 1) : ℝ) - h)) := by
  intro h
  simp [msn1Nat_self]

/-- Column-one evaluation at $k = 1$: $c_{i, 1, 1} = (-1)^{i + 1}\, i!\, H_i$ for all
$i \in \mathbb{N}$ over any characteristic-zero field $R$. -/
theorem msn1Nat_one_right_one {R : Type*} [Field R] [CharZero R] (i : ℕ) :
    msn1Nat i 1 (1 : R) = (-1 : R) ^ (i + 1) * (i.factorial : R) * (harmonic i : R) := by
  have h := msn1Nat_one_right_natCast_pos (R := R) i Nat.one_pos
  simp only [Nat.cast_one, Nat.add_sub_cancel_left, Nat.choose_self, tsub_self, harmonic_zero,
    Rat.cast_zero, sub_zero, one_mul] at h
  rw [h, mul_assoc]

/-- Shift identity at $k = 1$ on `ℕ`-indices: $c_{i, j, 1} = s_{i + 1, j + 1}$ over any
commutative ring $R$. -/
theorem msn1Nat_eq_signedStirlingFirst_succ {R : Type*} [CommRing R] (i j : ℕ) :
    msn1Nat i j (1 : R) = (Nat.signedStirlingFirst (i + 1) (j + 1) : R) := by
  have hp := sn1GenPoly_add_eq_mul_msn1GenPoly R i 1
  rw [sn1GenPoly_eq_descPochhammer R 1, descPochhammer_one] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) hp
  simpa only [coeff_sn1GenPoly, Polynomial.coeff_X_mul, coeff_msn1GenPoly, Nat.cast_one]
    using hc.symm

/-- Integer-indexed shift identity at $k = 1$: $c_{i, j - 1, 1} = s_{i + 1, j}$ for all
$i, j \in \mathbb{N}$ over any commutative ring $R$. -/
theorem msn1_sub_one_one {R : Type*} [CommRing R] (i j : ℕ) :
    msn1 (i : ℤ) ((j : ℤ) - 1) (1 : R) = (signedStirlingFirstZ ((i : ℤ) + 1) (j : ℤ) : R) := by
  cases j with
  | zero =>
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
      signedStirlingFirstZ_natCast, Nat.signedStirlingFirst_succ_zero, Int.cast_zero,
      Nat.cast_zero, zero_sub, msn1_of_lt_zero_right _ (by omega : (-1 : ℤ) < 0)]
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right, msn1_natCast,
      show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl,
      ← Nat.cast_succ, signedStirlingFirstZ_natCast]
    exact msn1Nat_eq_signedStirlingFirst_succ i j

/-- Shift identity at $k = -1$ for positive column index:
$c_{i + 1, j + 1, -1} = s_{i, j} + s_{i, j + 1}$ over any commutative ring $R$. -/
theorem msn1Nat_succ_succ_neg_one {R : Type*} [CommRing R] (i j : ℕ) :
    msn1Nat (i + 1) (j + 1) (-1 : R) =
      (Nat.signedStirlingFirst i j : R) + (Nat.signedStirlingFirst i (j + 1) : R) := by
  have hp := msn1GenPoly_succ i (-1 : R)
  rw [msn1GenPoly_one, neg_add_cancel, msn1GenPoly_zero_param, mul_comm] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) hp
  rw [coeff_msn1GenPoly, coeff_mul_X_sub_C_succ, coeff_sn1GenPoly, coeff_sn1GenPoly, neg_mul,
    sub_neg_eq_add, one_mul] at hc
  exact hc

/-- Shift identity at $k = -1$ and column zero:
$c_{i + 1, 0, -1} = s_{i, 0}$ over any commutative ring $R$. -/
theorem msn1Nat_succ_zero_neg_one {R : Type*} [CommRing R] (i : ℕ) :
    msn1Nat (i + 1) 0 (-1 : R) = (Nat.signedStirlingFirst i 0 : R) := by
  have hp := msn1GenPoly_succ i (-1 : R)
  rw [msn1GenPoly_one, neg_add_cancel, msn1GenPoly_zero_param, mul_comm] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff 0) hp
  rw [coeff_msn1GenPoly, coeff_mul_X_sub_C_zero, coeff_sn1GenPoly, neg_neg, one_mul] at hc
  exact hc

/-- Integer-indexed shift identity at $k = -1$:
$c_{i + 1, j, -1} = s_{i, j - 1} + s_{i, j}$ for all $i, j \in \mathbb{N}$ over any commutative
ring $R$. -/
theorem msn1_succ_neg_one {R : Type*} [CommRing R] (i j : ℕ) :
    msn1 ((i : ℤ) + 1) (j : ℤ) (-1 : R) =
      (signedStirlingFirstZ (i : ℤ) ((j : ℤ) - 1) : R) +
        (signedStirlingFirstZ (i : ℤ) (j : ℤ) : R) := by
  have hi : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hi, msn1_natCast]
  cases j with
  | zero =>
    rw [signedStirlingFirstZ_natCast, Nat.cast_zero, zero_sub,
      signedStirlingFirstZ_of_lt_zero_right _ (by omega : (-1 : ℤ) < 0), Int.cast_zero, zero_add]
    exact msn1Nat_succ_zero_neg_one i
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right, signedStirlingFirstZ_natCast, ← Nat.cast_succ,
      signedStirlingFirstZ_natCast]
    exact msn1Nat_succ_succ_neg_one i j

end SpecialValues

/-! ### Weighted row sums and root characterizations -/

section RowSums

/-- Weighted row-sum identity $\sum_{r=0}^{i} c_{i, r, k_1} k_2^r = (k_2 - k_1)^{\underline{i}}$
over any commutative ring $R$. -/
theorem sum_msn1Nat_mul_pow {R : Type*} [CommRing R] (i : ℕ) (k₁ k₂ : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k₁ * k₂ ^ r =
      (descPochhammer R i).eval (k₂ - k₁) := by
  have heval := msn1GenPoly_eval i k₁ k₂
  rw [msn1GenPoly_def, Polynomial.eval_finsetSum] at heval
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    using heval

/-- Counterexample at $i = 1, k_1 = 1, k_2 = 0$ showing that
$\sum_{r=0}^{i} c_{i, r, k_1} k_2^r \ne (k_1 - k_2)^{\underline{i}}$: the sum equals $-1$ while
$(1 - 0)^{\underline{1}} = 1$. -/
theorem not_theorem2_6_signed_swap :
    ∑ r ∈ Finset.range 2, msn1Nat 1 r (1 : ℝ) * (0 : ℝ) ^ r ≠
      (descPochhammer ℝ 1).eval (1 - 0) := by
  rw [sum_msn1Nat_mul_pow, descPochhammer_one]
  norm_num

/-- Unweighted row sum $\sum_{r=0}^{i} c_{i, r, k} = c_{i, 0, k - 1}$ over any commutative ring
$R$. -/
theorem sum_msn1Nat {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k = msn1Nat i 0 (k - 1) := by
  have h := sum_msn1Nat_mul_pow i k (1 : R)
  simp only [one_pow, mul_one] at h
  rw [h, msn1Nat_zero_right, neg_sub]

/-- Row sum at $k = 2$: $\sum_{r=0}^{i} c_{i, r, 2} = (-1)^i\, i!$ over any commutative ring
$R$. -/
theorem sum_msn1Nat_two {R : Type*} [CommRing R] (i : ℕ) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r (2 : R) = (-1 : R) ^ i * (i.factorial : R) := by
  rw [sum_msn1Nat, show (2 : R) - 1 = 1 by ring, msn1Nat_zero_right_one]

/-- Shifted weighted row sum $\sum_{r=0}^{i} c_{i, r, k} (j + k)^r = j^{\underline{i}}$ over any
commutative ring $R$. -/
theorem sum_msn1Nat_mul_add_pow {R : Type*} [CommRing R] (i : ℕ) (j k : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k * (j + k) ^ r = (descPochhammer R i).eval j := by
  rw [sum_msn1Nat_mul_pow, add_sub_cancel_right]

/-- Factorial weighted row sum $\sum_{r=0}^{i} c_{i, r, k} (i + k)^r = i!$ over any commutative
ring $R$. -/
theorem sum_msn1Nat_mul_natCast_add_pow {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k * ((i : R) + k) ^ r = (i.factorial : R) := by
  rw [sum_msn1Nat_mul_add_pow, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

/-- Root characterization for weighted row sums: for $i > 0$ over a characteristic-zero integral
domain $R$, $\sum_{r=0}^{i} c_{i, r, k} m^r = 0$ if and only if $m = k + t$ for some $t < i$. -/
theorem sum_msn1Nat_mul_pow_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {i : ℕ} (hi : 0 < i) (k m : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k * m ^ r = 0 ↔ ∃ t < i, m = k + (t : R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [sum_msn1Nat_mul_pow, descPochhammer_eval_eq_prod_range, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨t, ht, h0⟩ ↦ ⟨t, Finset.mem_range.mp ht, ?_⟩,
    fun ⟨t, ht, hm⟩ ↦ ⟨t, Finset.mem_range.mpr ht, ?_⟩⟩
  · linear_combination h0
  · linear_combination hm

/-- Root characterization for unweighted row sums: for $i > 0$ over a characteristic-zero integral
domain $R$, $\sum_{r=0}^{i} c_{i, r, k} = 0$ if and only if $k = 1 - t$ for some $t < i$. -/
theorem sum_msn1Nat_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {i : ℕ} (hi : 0 < i) (k : R) :
    ∑ r ∈ Finset.range (i + 1), msn1Nat i r k = 0 ↔ ∃ t < i, k = 1 - (t : R) := by
  have h := sum_msn1Nat_mul_pow_eq_zero_iff hi k (1 : R)
  simp only [one_pow, mul_one] at h
  rw [h]
  refine ⟨fun ⟨t, ht, hk⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hk⟩ ↦ ⟨t, ht, ?_⟩⟩
  · linear_combination -hk
  · linear_combination -hk

/-- Column-zero evaluation at $k = 2$: $c_{i, 0, 2} = (-1)^i\, (i + 1)!$ over any commutative
ring $R$. -/
theorem msn1Nat_zero_right_two {R : Type*} [CommRing R] (i : ℕ) :
    msn1Nat i 0 (2 : R) = (-1 : R) ^ i * ((i + 1).factorial : R) := by
  have hfac := factorial_mul_ascPochhammer R 1 i
  rw [Nat.factorial_one, Nat.cast_one, one_mul, one_add_one_eq_two, Nat.add_comm 1 i] at hfac
  rw [msn1Nat_zero_right, descPochhammer_eval_neg, hfac]

end RowSums

/-! ### Convolution and triangular recurrences -/

section Recurrences

/-- Additive row-convolution identity
$c_{i + n, j, k} = \sum_{r=0}^{j} c_{n, r, k}\, c_{i, j - r, k + n}$ over any commutative ring
$R$. -/
theorem msn1Nat_add_left {R : Type*} [CommRing R] (i n j : ℕ) (k : R) :
    msn1Nat (i + n) j k =
      ∑ r ∈ Finset.range (j + 1), msn1Nat n r k * msn1Nat i (j - r) (k + n) := by
  have hc := congrArg (fun p : R[X] ↦ p.coeff j) (msn1GenPoly_add i n k)
  rw [coeff_msn1GenPoly, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at hc
  simpa only [coeff_msn1GenPoly] using hc

/-- Fixed-shift triangular recurrence on `ℕ`-indices for positive column index:
$c_{i + 1, j + 1, k} = c_{i, j, k} - (i + k)\, c_{i, j + 1, k}$ over any commutative ring $R$. -/
theorem msn1Nat_succ_succ {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1Nat (i + 1) (j + 1) k = msn1Nat i j k - ((i : R) + k) * msn1Nat i (j + 1) k := by
  have hc := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) (msn1GenPoly_succ_right i k)
  rw [coeff_msn1GenPoly, coeff_mul_X_sub_C_succ, coeff_msn1GenPoly, coeff_msn1GenPoly,
    add_comm k (i : R)] at hc
  exact hc

/-- Fixed-shift recurrence at column zero:
$c_{i + 1, 0, k} = -(i + k)\, c_{i, 0, k}$ over any commutative ring $R$. -/
theorem msn1Nat_succ_zero {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat (i + 1) 0 k = -((i : R) + k) * msn1Nat i 0 k := by
  have hc := congrArg (fun p : R[X] ↦ p.coeff 0) (msn1GenPoly_succ_right i k)
  rw [coeff_msn1GenPoly, coeff_mul_X_sub_C_zero, coeff_msn1GenPoly, add_comm k (i : R)] at hc
  exact hc

/-- Integer-indexed fixed-shift triangular recurrence:
$c_{i + 1, j, k} = c_{i, j - 1, k} - (i + k)\, c_{i, j, k}$ for all $i, j \in \mathbb{N}$ over any
commutative ring $R$. -/
theorem msn1_succ_left {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1 ((i : ℤ) + 1) (j : ℤ) k =
      msn1 (i : ℤ) ((j : ℤ) - 1) k - ((i : R) + k) * msn1 (i : ℤ) (j : ℤ) k := by
  have hi : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hi, msn1_natCast]
  cases j with
  | zero =>
    rw [msn1_natCast, Nat.cast_zero, zero_sub,
      msn1_of_lt_zero_right _ (by omega : (-1 : ℤ) < 0), zero_sub, ← neg_mul]
    exact msn1Nat_succ_zero i k
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right, msn1_natCast, ← Nat.cast_succ, msn1_natCast]
    exact msn1Nat_succ_succ i j k

/-- Parameter-shifted triangular recurrence on `ℕ`-indices for positive column index:
$c_{i + 1, j + 1, k} = c_{i, j, k + 1} - k\, c_{i, j + 1, k + 1}$ over any commutative ring
$R$. -/
theorem msn1Nat_succ_succ_shift {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1Nat (i + 1) (j + 1) k = msn1Nat i j (k + 1) - k * msn1Nat i (j + 1) (k + 1) := by
  have hp := msn1GenPoly_succ i k
  rw [msn1GenPoly_one, mul_comm] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff (j + 1)) hp
  simpa only [coeff_msn1GenPoly, coeff_mul_X_sub_C_succ] using hc

/-- Parameter-shifted recurrence at column zero:
$c_{i + 1, 0, k} = -k\, c_{i, 0, k + 1}$ over any commutative ring $R$. -/
theorem msn1Nat_succ_zero_shift {R : Type*} [CommRing R] (i : ℕ) (k : R) :
    msn1Nat (i + 1) 0 k = -k * msn1Nat i 0 (k + 1) := by
  have hp := msn1GenPoly_succ i k
  rw [msn1GenPoly_one, mul_comm] at hp
  have hc := congrArg (fun p : R[X] ↦ p.coeff 0) hp
  simpa only [coeff_msn1GenPoly, coeff_mul_X_sub_C_zero] using hc

/-- Integer-indexed parameter-shifted triangular recurrence:
$c_{i + 1, j, k} = c_{i, j - 1, k + 1} - k\, c_{i, j, k + 1}$ for all $i, j \in \mathbb{N}$ over
any commutative ring $R$. -/
theorem msn1_succ_left_shift {R : Type*} [CommRing R] (i j : ℕ) (k : R) :
    msn1 ((i : ℤ) + 1) (j : ℤ) k =
      msn1 (i : ℤ) ((j : ℤ) - 1) (k + 1) - k * msn1 (i : ℤ) (j : ℤ) (k + 1) := by
  have hi : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hi, msn1_natCast]
  cases j with
  | zero =>
    rw [msn1_natCast, Nat.cast_zero, zero_sub,
      msn1_of_lt_zero_right _ (by omega : (-1 : ℤ) < 0), zero_sub, ← neg_mul]
    exact msn1Nat_succ_zero_shift i k
  | succ j =>
    rw [Nat.cast_succ, add_sub_cancel_right, msn1_natCast, ← Nat.cast_succ, msn1_natCast]
    exact msn1Nat_succ_succ_shift i j k

end Recurrences

/-! ### Relationship to Broder's $r$-Stirling numbers of the first kind -/

section RStirling

/-- Sub-seed row vanishing $(-1)^{i - j} c_{i - r, j - r, r} = 0$ for $i < r$, proved directly
from negative-index vanishing of `msn1`. -/
theorem msn1_rStirling_lt_left {R : Type*} [Field R] {r i : ℕ} (h : i < r) (j : ℕ) :
    (-1 : R) ^ ((i : ℤ) - j) * msn1 ((i : ℤ) - r) ((j : ℤ) - r) (r : R) = 0 := by
  rw [msn1_of_lt_zero_left (by omega : (i : ℤ) - r < 0), mul_zero]

/-- Base-row Kronecker delta $(-1)^{r - j} c_{0, j - r, r} = \delta_{j, r}$, proved directly from
`msn1_of_lt_zero_right` and `msn1Nat_zero_left`. -/
theorem msn1_rStirling_self_left {R : Type*} [Field R] (r j : ℕ) :
    (-1 : R) ^ ((r : ℤ) - j) * msn1 ((r : ℤ) - r) ((j : ℤ) - r) (r : R) =
      if j = r then 1 else 0 := by
  rcases lt_or_ge j r with hj | hj
  · rw [msn1_of_lt_zero_right _ (by omega : (j : ℤ) - r < 0), mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne]
  · have hr0 : (r : ℤ) - r = ((0 : ℕ) : ℤ) := by omega
    have hsub : (j : ℤ) - r = ((j - r : ℕ) : ℤ) := by omega
    rw [hr0, hsub, msn1_natCast, msn1Nat_zero_left]
    rcases eq_or_lt_of_le hj with rfl | hgt
    · simp
    · have hne : j - r ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']

/-- Broder's triangular recurrence for the signed shifted array
$(-1)^{i - j} c_{i - r, j - r, r}$ when $r \le i$, proved directly from `msn1_succ_left`. -/
theorem msn1_rStirling_succ_succ {R : Type*} [Field R] {r i : ℕ} (h : r ≤ i) (j : ℕ) :
    (-1 : R) ^ (((i + 1 : ℕ) : ℤ) - (j + 1 : ℕ)) *
        msn1 (((i + 1 : ℕ) : ℤ) - r) (((j + 1 : ℕ) : ℤ) - r) (r : R) =
      (i : R) *
          ((-1 : R) ^ ((i : ℤ) - (j + 1 : ℕ)) *
            msn1 ((i : ℤ) - r) (((j + 1 : ℕ) : ℤ) - r) (r : R)) +
        (-1 : R) ^ ((i : ℤ) - j) * msn1 ((i : ℤ) - r) ((j : ℤ) - r) (r : R) := by
  rcases lt_or_ge (j + 1) r with hjr | hrj
  · rw [msn1_of_lt_zero_right _ (by omega : ((j + 1 : ℕ) : ℤ) - r < 0),
      msn1_of_lt_zero_right _ (by omega : ((j + 1 : ℕ) : ℤ) - r < 0),
      msn1_of_lt_zero_right _ (by omega : (j : ℤ) - r < 0)]
    ring
  · have hi1 : ((i + 1 : ℕ) : ℤ) - r = ((i - r : ℕ) : ℤ) + 1 := by omega
    have hi0 : (i : ℤ) - r = ((i - r : ℕ) : ℤ) := by omega
    have hj1 : ((j + 1 : ℕ) : ℤ) - r = ((j + 1 - r : ℕ) : ℤ) := by omega
    have hj0 : (j : ℤ) - r = ((j + 1 - r : ℕ) : ℤ) - 1 := by omega
    have hir : ((i - r : ℕ) : R) + (r : R) = (i : R) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel h]
    have hexp1 : ((i + 1 : ℕ) : ℤ) - (j + 1 : ℕ) = (i : ℤ) - j := by omega
    have hexp2 : (i : ℤ) - (j + 1 : ℕ) = ((i : ℤ) - j) - 1 := by omega
    have hrec := msn1_succ_left (i - r) (j + 1 - r) (r : R)
    rw [← hi1, ← hj0, ← hj1, ← hi0, hir] at hrec
    rw [hrec, hexp1, hexp2, zpow_sub_one₀ (neg_ne_zero.mpr one_ne_zero), inv_neg, inv_one]
    ring

private lemma msn1_rStirling_succ_zero {R : Type*} [Field R] (r i : ℕ) :
    (-1 : R) ^ (((i + 1 : ℕ) : ℤ) - (0 : ℕ)) *
        msn1 (((i + 1 : ℕ) : ℤ) - r) ((0 : ℤ) - r) (r : R) = 0 := by
  cases r with
  | zero =>
    have h0 : ∀ n : ℕ, msn1Nat (n + 1) 0 (0 : R) = 0 := by
      intro n
      induction n with
      | zero =>
        rw [msn1Nat_succ_zero]
        simp
      | succ n ih =>
        rw [msn1Nat_succ_zero, ih, mul_zero]
    rw [Nat.cast_zero, sub_zero, sub_zero, ← Nat.cast_zero, msn1_natCast, Nat.cast_zero,
      h0 i, mul_zero]
  | succ r =>
    rw [msn1_of_lt_zero_right _ (by omega : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) < 0), mul_zero]

/-- Unrestricted conversion between Broder's $r$-Stirling numbers of the first kind and `msn1`:
$\genfrac{[}{]}{0pt}{}{i}{j}_r = (-1)^{i - j}\, c_{i - r, j - r, r}$ for all
$r, i, j \in \mathbb{N}$ over any field $R$. -/
theorem rStirlingFirst_eq_neg_one_pow_mul_msn1 {R : Type*} [Field R] (r i j : ℕ) :
    (PaperLib.Nat.rStirlingFirst r i j : R) =
      (-1 : R) ^ ((i : ℤ) - j) * msn1 ((i : ℤ) - r) ((j : ℤ) - r) (r : R) := by
  induction i generalizing j with
  | zero =>
    cases r with
    | zero =>
      rw [PaperLib.Nat.rStirlingFirst_self_left, msn1_rStirling_self_left]
      split_ifs <;> simp
    | succ r =>
      rw [PaperLib.Nat.rStirlingFirst_eq_zero_of_lt_left (Nat.succ_pos r), Nat.cast_zero,
        msn1_rStirling_lt_left (Nat.succ_pos r)]
  | succ i ih =>
    rcases lt_trichotomy (i + 1) r with hlt | heq | hgt
    · rw [PaperLib.Nat.rStirlingFirst_eq_zero_of_lt_left hlt, Nat.cast_zero,
        msn1_rStirling_lt_left hlt]
    · rw [heq, PaperLib.Nat.rStirlingFirst_self_left, msn1_rStirling_self_left]
      split_ifs <;> simp
    · have hri : r ≤ i := Nat.lt_succ_iff.mp hgt
      cases j with
      | zero =>
        rw [PaperLib.Nat.rStirlingFirst_zero_right (Nat.succ_pos i), Nat.cast_zero]
        exact (msn1_rStirling_succ_zero (R := R) r i).symm
      | succ j =>
        rw [PaperLib.Nat.rStirlingFirst_succ_succ_of_le hri, Nat.cast_add, Nat.cast_mul,
          msn1_rStirling_succ_succ hri, ih (j + 1), ih j]

/-- Nonnegative-index conversion over $\mathbb{Z}$ between Broder's $r$-Stirling numbers of the
first kind and `msn1Nat`:
$\genfrac{[}{]}{0pt}{}{i}{j}_r = (-1)^{i - j}\, c_{i - r, j - r, r}$ whenever $r \le j \le i$. -/
theorem rStirlingFirst_eq_neg_one_pow_mul_msn1Nat_int {r i j : ℕ} (hrj : r ≤ j) (hji : j ≤ i) :
    (PaperLib.Nat.rStirlingFirst r i j : ℤ) =
      (-1 : ℤ) ^ (i - j) * msn1Nat (i - r) (j - r) (r : ℤ) := by
  have hq := rStirlingFirst_eq_neg_one_pow_mul_msn1 (R := ℚ) r i j
  have hi_sub : (i : ℤ) - r = ((i - r : ℕ) : ℤ) := by omega
  have hj_sub : (j : ℤ) - r = ((j - r : ℕ) : ℤ) := by omega
  have hij_sub : (i : ℤ) - j = ((i - j : ℕ) : ℤ) := by omega
  rw [hi_sub, hj_sub, hij_sub, zpow_natCast, msn1_natCast] at hq
  have hmap := map_msn1Nat (Int.castRingHom ℚ) (i - r) (j - r) (r : ℤ)
  simp only [eq_intCast, Int.cast_natCast] at hmap
  rw [← hmap] at hq
  apply Int.cast_injective (α := ℚ)
  push_cast
  exact hq

/-- Combinatorial cycle-partition interpretation transferred to `msn1Nat`: for $r \le j \le i$,
the number of permutations `σ : Equiv.Perm (Fin i)` with `j` disjoint cycles in which
`0, 1, ..., r - 1` belong to pairwise distinct cycles equals
$(-1)^{i - j}\, c_{i - r, j - r, r}$ in $\mathbb{Z}$. -/
theorem card_filter_orbitCount_not_sameCycle_eq_msn1Nat {r i j : ℕ} (hrj : r ≤ j) (hji : j ≤ i) :
    (#{σ : Equiv.Perm (Fin i) | TauCeti.orbitCount σ = j ∧
        Pairwise (fun a b : Fin r ↦
          ¬ σ.SameCycle (Fin.castLE (hrj.trans hji) a) (Fin.castLE (hrj.trans hji) b))} : ℤ) =
      (-1 : ℤ) ^ (i - j) * msn1Nat (i - r) (j - r) (r : ℤ) := by
  rw [PaperLib.Equiv.Perm.card_filter_orbitCount_pairwise_not_sameCycle (hrj.trans hji) j,
    rStirlingFirst_eq_neg_one_pow_mul_msn1Nat_int hrj hji]

end RStirling

/-! ### Non-vacuity witness on $\mathbb{R}$ and `Fin 4` -/

section Witness

/-- Joint non-vacuity witness on $\mathbb{R}$ and `Equiv.Perm (Fin 4)`: verifies derivative
extraction at $x = 0$, the positive-integer harmonic evaluation at $(i, k) = (2, 2)$ and
$(i, k) = (3, 1)$, non-integer weighted row summation and row-convolution at $k = 1 / 2$, and the
cycle-partition count `5 = (-1)^(4 - 3) * msn1Nat 2 1 2` on `Fin 4` with `2`-separated seeds. -/
theorem exists_msn1_identities_witness :
    iteratedDeriv 1 (fun x : ℝ ↦ (msn1GenPoly ℝ 2 (3 : ℝ)).eval x) 0 /
        ((1 : ℕ).factorial : ℝ) = -7 ∧
      msn1Nat 2 1 (2 : ℝ) = -5 ∧
      msn1Nat 3 1 (1 : ℝ) = 11 ∧
      ∑ r ∈ Finset.range 3, msn1Nat 2 r (1 / 2 : ℝ) * (5 / 2 : ℝ) ^ r = 2 ∧
      msn1Nat 3 1 (1 / 2 : ℝ) =
        ∑ r ∈ Finset.range 2, msn1Nat 1 r (1 / 2 : ℝ) * msn1Nat 2 (1 - r) (3 / 2 : ℝ) ∧
      (#{σ : Equiv.Perm (Fin 4) | TauCeti.orbitCount σ = 3 ∧
          Pairwise (fun a b : Fin 2 ↦
            ¬ σ.SameCycle (Fin.castLE (by decide) a) (Fin.castLE (by decide) b))} : ℤ) =
        (-1 : ℤ) ^ (4 - 3) * msn1Nat (4 - 2) (3 - 2) (2 : ℤ) ∧
      (#{σ : Equiv.Perm (Fin 4) | TauCeti.orbitCount σ = 3 ∧
          Pairwise (fun a b : Fin 2 ↦
            ¬ σ.SameCycle (Fin.castLE (by decide) a) (Fin.castLE (by decide) b))} : ℤ) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    card_filter_orbitCount_not_sameCycle_eq_msn1Nat (by decide) (by decide), ?_⟩
  · rw [iteratedDeriv_msn1GenPoly_zero_div_factorial, msn1Nat_succ_self_left]
    norm_num
  · have h := msn1Nat_one_right_natCast_pos (R := ℝ) 2 (by decide : 0 < 2)
    simp only [Nat.cast_ofNat, harmonic_succ, harmonic_zero] at h
    norm_num at h
    exact h
  · have h := msn1Nat_one_right_one (R := ℝ) 3
    simp only [harmonic_succ, harmonic_zero] at h
    norm_num at h
    exact h
  · rw [sum_msn1Nat_mul_pow, descPochhammer_succ_right, descPochhammer_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    norm_num
  · have h := msn1Nat_add_left 2 1 1 (1 / 2 : ℝ)
    norm_num at h ⊢
    exact h
  · rw [card_filter_orbitCount_not_sameCycle_eq_msn1Nat (by decide) (by decide),
      show (4 - 2 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl, msn1Nat_succ_self_left]
    norm_num

end Witness

end Papers.arxiv_2310_12607
