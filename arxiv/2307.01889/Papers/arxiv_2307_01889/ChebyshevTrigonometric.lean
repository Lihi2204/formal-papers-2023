module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Elizabeth Thomas, K Vishnu
   Namboothiri, "A computable formula for evaluating the mean square sum of $L$-functions",
   arXiv:2307.01889, https://arxiv.org/abs/2307.01889v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2307_01889.Defs

/-!
# Chebyshev Expansions, Exponential Derivatives, and Trigonometric Reductions

This module establishes the polynomial, analytic, and trigonometric identities from Sections 2–3
of Neha Elizabeth Thomas and K Vishnu Namboothiri, *A computable formula for evaluating the mean
square sum of $L$-functions* (`arXiv:2307.01889`):

1. **Explicit Chebyshev polynomial representations** (`chebyshevU_eq_sum`, `chebyshevT_eq_sum`,
   `sum_chebyshevT_coeff_eq`): closed-form binomial-factorial expansions of `Polynomial.Chebyshev.U`
   and `Polynomial.Chebyshev.T` over $\mathbb{R}$ and the $T_r(1) = 1$ coefficient evaluation.
2. **Euler factorization and trigonometric real parts** (`inv_cexp_two_pi_mul_sub_one_pow`,
   `re_inv_cexp_sub_one_pow_of_even`, `re_inv_cexp_sub_one_pow_of_odd`): expresses
   $\Re\bigl((e^{2\pi i m / k} - 1)^{-N}\bigr)$ as a finite linear combination of inverse powers
   $\sin(\pi m / k)^{-(N - 2d)}$ (for even $N$) and $\sin(\pi m / k)^{-(N - 2f - 1)}$ (for odd
   $N$).
3. **Alkan's higher-derivative identities** (`iteratedDeriv_inv_cexp_sub_one`,
   `sum_pow_mul_cexp_eq_iteratedDeriv`, `sum_pow_mul_cexp_eq_sum_alkanCoeff`): proves
   $\frac{d^q}{dw^q}(e^w - 1)^{-1} = \sum_{j=1}^{q+1} A_{q,j} (e^w - 1)^{-j}$ and deduces the
   power-weighted exponential sum identity via Leibniz's rule on $(e^{k w} - 1)(e^w - 1)^{-1}$.
4. **Real-part bilinear exponential sum** (`re_sum_coprime_mul_exp_sum`, Lemma 3.1): expands
   $\Re\sum_{(m, k) = 1}\bigl(\sum_{j=1}^{k-1} j^p e^{2\pi i m j / k}\bigr)
   \bigl(\sum_{s=1}^{k-1} s^q e^{2\pi i m s / k}\bigr)$ in terms of $\mathrm{SIN}(\cdot)$.

## Main declarations

- `Papers.arxiv_2307_01889.chebyshevU_eq_sum`, `Papers.arxiv_2307_01889.chebyshevT_eq_sum`:
  explicit polynomial expansions of $U_n(X)$ and $T_n(X)$.
- `Papers.arxiv_2307_01889.sum_chebyshevT_coeff_eq`: evaluation identity for $T_r(1)$ at $r \ge 2$
  (applied at even $r \ge 2$ in Lemma 3.3).
- `Papers.arxiv_2307_01889.re_inv_cexp_sub_one_pow_of_even`,
  `Papers.arxiv_2307_01889.re_inv_cexp_sub_one_pow_of_odd`: real parts of
  $(e^{2\pi i m / k} - 1)^{-N}$ in the even and odd parity cases.
- `Papers.arxiv_2307_01889.iteratedDeriv_inv_cexp_sub_one`,
  `Papers.arxiv_2307_01889.sum_pow_mul_cexp_eq_sum_alkanCoeff`: Alkan's derivative and
  power-weighted exponential sum identities.
- `Papers.arxiv_2307_01889.re_sum_coprime_mul_exp_sum`: Lemma 3.1.

## Source correspondence (`main.tex`, `arXiv:2307.01889`)

- Section 2 (lines 93, 97): `chebyshevT_eq_sum`, `chebyshevU_eq_sum`.
- Section 2 (`\label{alk1}`, lines 118–132):
  `sum_pow_mul_cexp_eq_iteratedDeriv`, `iteratedDeriv_inv_cexp_sub_one`,
  `sum_pow_mul_cexp_eq_sum_alkanCoeff`.
- Section 3 (`\label{1/e^w-1}`, lines 149–192):
  `inv_cexp_two_pi_mul_sub_one_pow`, `re_inv_cexp_sub_one_pow_of_even`,
  `re_inv_cexp_sub_one_pow_of_odd`.
- Section 3 (Lemma 3.1, lines 197–206): `re_sum_coprime_mul_exp_sum`.
- Section 3 (line 463): `sum_chebyshevT_coeff_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01889

open Finset Complex Polynomial
open scoped Real

/-! ### 1. Explicit Chebyshev polynomial expansions -/

section ChebyshevExpansion

/-- Explicit polynomial representation of the Chebyshev polynomial of the second kind $U_n(X)$
for $n \in \mathbb{N}$:
$$U_n(X) = \sum_{c=0}^{\lfloor n/2 \rfloor} (-1)^c \frac{(n - c)!}{c!(n - 2c)!} (2X)^{n - 2c}.$$ -/
noncomputable def chebyshevUPoly (n : ℕ) : ℝ[X] :=
  ∑ c ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((-1 : ℝ) ^ c * ((n - c).factorial : ℝ) /
      ((c.factorial : ℝ) * ((n - 2 * c).factorial : ℝ))) * (2 * Polynomial.X) ^ (n - 2 * c)

private lemma chebyshevUPoly_zero : chebyshevUPoly 0 = 1 := by
  simp [chebyshevUPoly]

private lemma chebyshevUPoly_one : chebyshevUPoly 1 = 2 * Polynomial.X := by
  simp [chebyshevUPoly]

private lemma chebyshevUPoly_add_two (n : ℕ) :
    chebyshevUPoly (n + 2) + chebyshevUPoly n = 2 * Polynomial.X * chebyshevUPoly (n + 1) := by
  have hdiv2 : (n + 2) / 2 = n / 2 + 1 := by omega
  have hdiv1 : (n + 1) / 2 ≤ n / 2 + 1 := by omega
  -- Pad `chebyshevUPoly n` and `chebyshevUPoly (n + 1)` to `range (n / 2 + 2)` with zero terms
  have hpad_n : chebyshevUPoly n =
      ∑ c ∈ Finset.range (n / 2 + 2),
        if c = 0 then 0 else
          Polynomial.C ((-1 : ℝ) ^ (c - 1) * ((n - (c - 1)).factorial : ℝ) /
            (((c - 1).factorial : ℝ) * ((n - 2 * (c - 1)).factorial : ℝ))) *
            (2 * Polynomial.X) ^ (n + 2 - 2 * c) := by
    rw [chebyshevUPoly]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [ite_true, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [ite_eq_right hne]
    have hsub : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
    simp [hsub]
  have hpad_n1 : 2 * Polynomial.X * chebyshevUPoly (n + 1) =
      ∑ c ∈ Finset.range (n / 2 + 2),
        if c ≤ (n + 1) / 2 then
          Polynomial.C ((-1 : ℝ) ^ c * ((n + 1 - c).factorial : ℝ) /
            ((c.factorial : ℝ) * ((n + 1 - 2 * c).factorial : ℝ))) *
            (2 * Polynomial.X) ^ (n + 2 - 2 * c)
        else 0 := by
    rw [chebyshevUPoly, Finset.mul_sum]
    have hsub_set : Finset.range ((n + 1) / 2 + 1) ⊆ Finset.range (n / 2 + 2) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub_set]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      have hle : c ≤ (n + 1) / 2 := by omega
      rw [ite_eq_left hle]
      have hexp : n + 1 - 2 * c + 1 = n + 2 - 2 * c := by omega
      calc
        2 * Polynomial.X *
            (Polynomial.C ((-1 : ℝ) ^ c * ((n + 1 - c).factorial : ℝ) /
              ((c.factorial : ℝ) * ((n + 1 - 2 * c).factorial : ℝ))) *
              (2 * Polynomial.X) ^ (n + 1 - 2 * c))
          = Polynomial.C ((-1 : ℝ) ^ c * ((n + 1 - c).factorial : ℝ) /
              ((c.factorial : ℝ) * ((n + 1 - 2 * c).factorial : ℝ))) *
              ((2 * Polynomial.X) ^ (n + 1 - 2 * c) * (2 * Polynomial.X)) := by ring
        _ = Polynomial.C ((-1 : ℝ) ^ c * ((n + 1 - c).factorial : ℝ) /
              ((c.factorial : ℝ) * ((n + 1 - 2 * c).factorial : ℝ))) *
              (2 * Polynomial.X) ^ (n + 2 - 2 * c) := by
            rw [← pow_succ, hexp]
    · intro x _ hx
      rw [Finset.mem_range] at hx
      exact ite_eq_right (by omega)
  rw [chebyshevUPoly, hdiv2, hpad_n, hpad_n1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [ite_true, pow_zero, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, Nat.zero_le, add_zero, mul_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 2))),
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
  · rw [ite_eq_right hc0]
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc1
    have hd_sub : 1 + d - 1 = d := by omega
    by_cases hle : 1 + d ≤ (n + 1) / 2
    · rw [ite_eq_left hle, ← add_mul, ← map_add]
      congr 2
      have hfac1 : ((n + 2 - (1 + d)).factorial : ℝ) =
          ((n + 2 - (1 + d) : ℕ) : ℝ) * ((n + 1 - (1 + d)).factorial : ℝ) := by
        have hstep : n + 2 - (1 + d) = (n + 1 - (1 + d)) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac2 : ((n + 2 - 2 * (1 + d)).factorial : ℝ) =
          ((n + 2 - 2 * (1 + d) : ℕ) : ℝ) * ((n + 1 - 2 * (1 + d)).factorial : ℝ) := by
        have hstep : n + 2 - 2 * (1 + d) = (n + 1 - 2 * (1 + d)) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfacc : ((1 + d).factorial : ℝ) = ((1 + d : ℕ) : ℝ) * (d.factorial : ℝ) := by
        have hstep : 1 + d = d + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.cast_mul]
      have hsub_n : n - d = n + 1 - (1 + d) := by omega
      have hsub_2n : n - 2 * d = n + 2 - 2 * (1 + d) := by omega
      have hpow_c : (-1 : ℝ) ^ (1 + d) = -((-1 : ℝ) ^ d) := by
        rw [add_comm, pow_succ']
        ring
      rw [hd_sub, hsub_n, hsub_2n, hfac1, hfac2, hfacc, hpow_c]
      have hne1 : ((n + 1 - 2 * (1 + d)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((1 + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne4 : ((n + 2 - 2 * (1 + d) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlin : ((n + 2 - (1 + d) : ℕ) : ℝ) - ((1 + d : ℕ) : ℝ) =
          ((n + 2 - 2 * (1 + d) : ℕ) : ℝ) := by
        have hnat : (n + 2 - (1 + d)) - (1 + d) = n + 2 - 2 * (1 + d) := by omega
        have hle_c : 1 + d ≤ n + 2 - (1 + d) := by omega
        rw [← Nat.cast_sub hle_c, hnat]
      field_simp
      rw [← hlin]
      ring
    · -- In this branch `1 + d = (n + 2) / 2` with `n = 2 * d`, so the two terms cancel
      rw [ite_eq_right hle, ← add_mul, ← map_add]
      have hn_eq : n = 2 * d := by omega
      have hsub_c : n + 2 - (1 + d) = 1 + d := by omega
      have hsub_n : n - d = d := by omega
      have hsub_2c : n + 2 - 2 * (1 + d) = 0 := by omega
      have hsub_2n : n - 2 * d = 0 := by omega
      have hpow_c : (-1 : ℝ) ^ (1 + d) = -((-1 : ℝ) ^ d) := by
        rw [add_comm, pow_succ']
        ring
      have hfacc : ((1 + d).factorial : ℝ) = ((1 + d : ℕ) : ℝ) * (d.factorial : ℝ) := by
        have hstep : 1 + d = d + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.cast_mul]
      rw [hd_sub, hsub_c, hsub_n, hsub_2c, hsub_2n, hpow_c, hfacc]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
      have hne1 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((1 + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzero : (-((-1 : ℝ) ^ d) * (((1 + d : ℕ) : ℝ) * (d.factorial : ℝ)) /
          (((1 + d : ℕ) : ℝ) * (d.factorial : ℝ)) +
          (-1 : ℝ) ^ d * (d.factorial : ℝ) / (d.factorial : ℝ)) = 0 := by
        field_simp
        ring
      rw [hzero, map_zero, zero_mul]

/-- Explicit polynomial expansion of the Chebyshev polynomial of the second kind `U ℝ n`
for every $n \in \mathbb{N}$ (Section 2, line 97 of `arXiv:2307.01889`). -/
theorem chebyshevU_eq_sum (n : ℕ) :
    Polynomial.Chebyshev.U ℝ n =
      ∑ c ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ c * ((n - c).factorial : ℝ) /
          ((c.factorial : ℝ) * ((n - 2 * c).factorial : ℝ))) *
            (2 * Polynomial.X) ^ (n - 2 * c) := by
  change Polynomial.Chebyshev.U ℝ n = chebyshevUPoly n
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevUPoly_zero]
  | one => simp [chebyshevUPoly_one]
  | more n ih1 ih2 =>
    have hrec := Polynomial.Chebyshev.U_add_two ℝ n
    have hpoly := chebyshevUPoly_add_two n
    push_cast at ih2 hrec ⊢
    linear_combination hrec + 2 * Polynomial.X * ih2 - ih1 - hpoly

/-- Explicit polynomial expansion of the Chebyshev polynomial of the first kind `T ℝ n`
for every $n \ge 1$ (Section 2, line 93 of `arXiv:2307.01889`):
$$T_n(X) = \frac{n}{2} \sum_{c=0}^{\lfloor n/2 \rfloor} (-1)^c \frac{(n - c - 1)!}{c!(n - 2c)!}
(2X)^{n - 2c}.$$ -/
theorem chebyshevT_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.Chebyshev.T ℝ n =
      ∑ c ∈ Finset.range (n / 2 + 1),
        Polynomial.C (((n : ℝ) / 2) * (-1 : ℝ) ^ c * ((n - c - 1).factorial : ℝ) /
          ((c.factorial : ℝ) * ((n - 2 * c).factorial : ℝ))) *
          (2 * Polynomial.X) ^ (n - 2 * c) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.cast_one, Nat.reduceDiv, zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero, mul_one, Nat.sub_self, Nat.factorial_zero, Nat.sub_zero, Nat.factorial_one,
      mul_zero, pow_one, Polynomial.Chebyshev.T_one]
    rw [← Polynomial.C_ofNat, ← mul_assoc, ← map_mul]
    norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    have hcast : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by
      push_cast
      ring
    have htwo : 2 * Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
        Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ m := by
      rw [hcast]
      simpa [add_comm] using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ m
    have hU2 := chebyshevU_eq_sum (m + 2)
    have hU0 := chebyshevU_eq_sum m
    have hdiv2 : (m + 2) / 2 = m / 2 + 1 := by omega
    have hU0_pad : Polynomial.Chebyshev.U ℝ m =
        ∑ c ∈ Finset.range (m / 2 + 2),
          if c = 0 then 0 else
            Polynomial.C ((-1 : ℝ) ^ (c - 1) * ((m - (c - 1)).factorial : ℝ) /
              (((c - 1).factorial : ℝ) * ((m - 2 * (c - 1)).factorial : ℝ))) *
              (2 * Polynomial.X) ^ (m + 2 - 2 * c) := by
      rw [hU0]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [ite_true, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [ite_eq_right hne]
      have hsub : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
      simp [hsub]
    have hsub_eq : Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) - Polynomial.Chebyshev.U ℝ m =
        2 * ∑ c ∈ Finset.range (m / 2 + 2),
          Polynomial.C ((((m + 2 : ℕ) : ℝ) / 2) * (-1 : ℝ) ^ c *
            ((m + 2 - c - 1).factorial : ℝ) /
            ((c.factorial : ℝ) * ((m + 2 - 2 * c).factorial : ℝ))) *
            (2 * Polynomial.X) ^ (m + 2 - 2 * c) := by
      rw [hU2, hdiv2, hU0_pad, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      rcases eq_or_ne c 0 with rfl | hc0
      · simp only [ite_true, sub_zero, pow_zero, mul_one, Nat.sub_zero,
          Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero]
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        have hfac : ((m + 2).factorial : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hsub1, hfac, ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul]
        congr 2
        field_simp
      · rw [ite_eq_right hc0]
        have hsub_m : m - (c - 1) = m + 1 - c := by omega
        have hsub_2m : m - 2 * (c - 1) = m + 2 - 2 * c := by omega
        have hsub_t : m + 2 - c - 1 = m + 1 - c := by omega
        have hpow_c : (-1 : ℝ) ^ c = -((-1 : ℝ) ^ (c - 1)) := by
          have hstep : c = (c - 1) + 1 := by omega
          conv_lhs => rw [hstep, pow_succ']
          ring
        have hfac1 : ((m + 2 - c).factorial : ℝ) =
            ((m + 2 - c : ℕ) : ℝ) * ((m + 1 - c).factorial : ℝ) := by
          have hstep : m + 2 - c = (m + 1 - c) + 1 := by omega
          rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfacc : (c.factorial : ℝ) = (c : ℝ) * ((c - 1).factorial : ℝ) := by
          have hstep : c = (c - 1) + 1 := by omega
          conv_lhs => rw [hstep, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          congr 1
          exact_mod_cast hstep.symm
        rw [hsub_m, hsub_2m, hsub_t, ← sub_mul, ← map_sub, ← mul_assoc, ← Polynomial.C_ofNat,
          ← map_mul]
        congr 2
        rw [hpow_c, hfac1, hfacc]
        have hne1 : ((m + 2 - 2 * c).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((c - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
        have hlin : ((m + 2 - c : ℕ) : ℝ) + (c : ℝ) = ((m + 2 : ℕ) : ℝ) := by
          have hnat : (m + 2 - c) + c = m + 2 := by omega
          exact_mod_cast hnat
        field_simp
        rw [← hlin]
        ring
    have hmul2 : (2 : ℝ[X]) * Polynomial.Chebyshev.T ℝ ((2 + m : ℕ) : ℤ) =
        (2 : ℝ[X]) * ∑ c ∈ Finset.range ((2 + m) / 2 + 1),
          Polynomial.C ((((2 + m : ℕ) : ℝ) / 2) * (-1 : ℝ) ^ c *
            ((2 + m - c - 1).factorial : ℝ) /
            ((c.factorial : ℝ) * ((2 + m - 2 * c).factorial : ℝ))) *
            (2 * Polynomial.X) ^ (2 + m - 2 * c) := by
      have hcomm : 2 + m = m + 2 := Nat.add_comm 2 m
      rw [hcomm, hdiv2]
      exact htwo.trans hsub_eq
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ[X]) ≠ 0) hmul2

/-- Coefficient evaluation identity from Section 3 (line 463 of `arXiv:2307.01889`): for any
$r \ge 2$ (applied at even $r \ge 2$ in Lemma 3.3),
$$r \sum_{c=0}^{r/2} \frac{(-1)^{c + r/2} (r - c - 1)!}{2^{2c + 1} c! (r - 2c)!} =
\frac{(-1)^{r/2}}{2^r}.$$ -/
theorem sum_chebyshevT_coeff_eq {r : ℕ} (hr : 2 ≤ r) :
    (r : ℝ) * ∑ c ∈ Finset.Icc 0 (r / 2),
        (-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ)) =
      (-1 : ℝ) ^ (r / 2) / (2 : ℝ) ^ r := by
  have heval1 : Polynomial.evalRingHom (1 : ℝ) (Polynomial.Chebyshev.T ℝ r) = 1 :=
    Polynomial.Chebyshev.T_eval_one ℝ r
  rw [chebyshevT_eq_sum (by omega)] at heval1
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_pow,
    map_ofNat, Polynomial.eval_X, mul_one] at heval1
  have hIcc : Finset.Icc 0 (r / 2) = Finset.range (r / 2 + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc]
  have hterm (c : ℕ) (hc : c ∈ Finset.range (r / 2 + 1)) :
      (r : ℝ) * ((-1 : ℝ) ^ (c + r / 2) * ((r - c - 1).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ))) =
        ((-1 : ℝ) ^ (r / 2) / (2 : ℝ) ^ r) *
          (((r : ℝ) / 2) * (-1 : ℝ) ^ c * ((r - c - 1).factorial : ℝ) /
            ((c.factorial : ℝ) * ((r - 2 * c).factorial : ℝ)) * (2 : ℝ) ^ (r - 2 * c)) := by
    rw [Finset.mem_range] at hc
    have hle : 2 * c ≤ r := by omega
    have hpow2 : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 2 * c) * (2 : ℝ) ^ (2 * c) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hpow2' : (2 : ℝ) ^ (2 * c + 1) = (2 : ℝ) ^ (2 * c) * 2 := by
      rw [pow_succ]
    rw [pow_add (-1 : ℝ) c (r / 2), hpow2, hpow2']
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have h2c_ne : (2 : ℝ) ^ (2 * c) ≠ 0 := pow_ne_zero _ h2ne
    have h2r_ne : (2 : ℝ) ^ (r - 2 * c) ≠ 0 := pow_ne_zero _ h2ne
    have hcfac : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrfac : ((r - 2 * c).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, heval1, mul_one]

end ChebyshevExpansion

/-! ### 2. Euler factorization and real parts of $(e^{2\pi i m / k} - 1)^{-N}$ -/

section TrigRealPart

/-- Euler-formula factorization (Equation `(7)`, line 149): for $k \ge 3$,
$m \in \mathrm{coprimeResidues}(k)$, and $N \in \mathbb{N}$,
$$\frac{1}{(e^{2\pi i m / k} - 1)^N} =
\frac{\cos\bigl(\frac{\pi m}{k} N\bigr) - i \sin\bigl(\frac{\pi m}{k} N\bigr)}
{(2i)^N \sin^N\bigl(\frac{\pi m}{k}\bigr)}.$$ -/
theorem inv_cexp_two_pi_mul_sub_one_pow {k m : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k)
    (N : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ N =
      (Complex.cos ((Real.pi * m / k) * N) - Complex.I * Complex.sin ((Real.pi * m / k) * N)) /
        ((2 * Complex.I) ^ N * (Real.sin (Real.pi * m / k)) ^ N) := by
  set θ : ℝ := Real.pi * m / k
  have hθc : (θ : ℂ) = Real.pi * m / k := by simp [θ]
  have hbase : Complex.exp (2 * Real.pi * Complex.I * m / k) - 1 =
      Complex.exp (θ * Complex.I) * (2 * Complex.I * Real.sin θ) := by
    have h2θ : (2 * Real.pi * Complex.I * m / k : ℂ) = θ * Complex.I + θ * Complex.I := by
      rw [hθc]
      ring
    have hneg : Complex.exp (-(θ * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
      have harg : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by simp
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    have hsin : (2 * Complex.I * Real.sin θ : ℂ) =
        Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.exp_mul_I, hneg, Complex.ofReal_sin]
      ring
    rw [h2θ, Complex.exp_add (θ * Complex.I) (θ * Complex.I), hsin, mul_sub,
      ← Complex.exp_add (θ * Complex.I) (-(θ * Complex.I)), add_neg_cancel, Complex.exp_zero]
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_div_ne_zero hk hm)
  have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hexp_ne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hinv_base : (Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ =
      Complex.exp (-(θ * Complex.I)) / (2 * Complex.I * Real.sin θ) := by
    rw [hbase, mul_inv, ← Complex.exp_neg, div_eq_inv_mul, mul_comm]
  rw [hinv_base, div_pow, ← Complex.exp_nat_mul, mul_pow]
  have heuler : Complex.exp ((N : ℂ) * -(θ * Complex.I)) =
      Complex.cos ((θ : ℂ) * N) - Complex.I * Complex.sin ((θ : ℂ) * N) := by
    have harg : (N : ℂ) * -(θ * Complex.I) = (((-(θ * N) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [heuler]
  congr 1
  simp [θ]

/-- Real part of $(e^{2\pi i m / k} - 1)^{-N}$ when $N \ge 2$ is even (Equation `(9)`, line 172). -/
theorem re_inv_cexp_sub_one_pow_of_even {k m N : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k)
    (hN_pos : 1 ≤ N) (hN : Even N) :
    ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ N).re =
      (N : ℝ) * ∑ c ∈ Finset.Icc 0 (N / 2),
        (-1 : ℝ) ^ (c + N / 2) * ((N - c - 1).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) * ((N - 2 * c).factorial : ℝ)) *
          ∑ d ∈ Finset.Icc 0 ((N - 2 * c) / 2),
            (-1 : ℝ) ^ d * (Nat.choose ((N - 2 * c) / 2) d : ℝ) /
              (Real.sin (Real.pi * m / k)) ^ (N - 2 * d) := by
  set θ : ℝ := Real.pi * m / k
  obtain ⟨M, hNM⟩ := hN
  have hM_eq : N / 2 = M := by omega
  rw [inv_cexp_two_pi_mul_sub_one_pow hk hm N]
  have hθN : ((Real.pi * m / k : ℂ) * N) = ((θ * N : ℝ) : ℂ) := by simp [θ]
  rw [hθN, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_pow]
  have hIN : (Complex.I : ℂ) ^ N = (((-1 : ℝ) ^ M : ℝ) : ℂ) := by
    rw [hNM, ← two_mul, pow_mul, Complex.I_sq]
    norm_cast
  rw [hIN]
  change ((Complex.ofReal (Real.cos (θ * N)) - Complex.I * Complex.ofReal (Real.sin (θ * N))) /
    ((2 : ℂ) ^ N * Complex.ofReal ((-1 : ℝ) ^ M) * (Complex.ofReal (Real.sin θ) ^ N))).re = _
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hre : ((Complex.ofReal (Real.cos (θ * N)) - Complex.I * Complex.ofReal (Real.sin (θ * N))) /
      Complex.ofReal ((2 : ℝ) ^ N * (-1 : ℝ) ^ M * (Real.sin θ) ^ N)).re =
      Real.cos (θ * N) / ((2 : ℝ) ^ N * (-1 : ℝ) ^ M * (Real.sin θ) ^ N) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, one_mul, Complex.ofReal_im, sub_self, div_eq_mul_inv]
  rw [hre]
  -- Express `Real.cos (θ * N)` via `Polynomial.Chebyshev.T`
  have hcos_cheb : Real.cos (θ * N) = (Polynomial.Chebyshev.T ℝ N).eval (Real.cos θ) := by
    rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    congr 1
    ring
  rw [hcos_cheb, chebyshevT_eq_sum hN_pos, ← Polynomial.coe_evalRingHom]
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_pow,
    map_ofNat, Polynomial.eval_X]
  have hIcc : Finset.Icc 0 (N / 2) = Finset.range (N / 2 + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  have hle2c : 2 * c ≤ N := by
    have := hM_eq
    omega
  have heven_exp : Even (N - 2 * c) := ⟨M - c, by omega⟩
  have hcos_pow : (Real.cos θ) ^ (N - 2 * c) =
      ∑ d ∈ Finset.Icc 0 ((N - 2 * c) / 2),
        (-1 : ℝ) ^ d * (Nat.choose ((N - 2 * c) / 2) d : ℝ) *
          (Real.sin θ) ^ (2 * d) := by
    have hhalf : 2 * ((N - 2 * c) / 2) = N - 2 * c := by omega
    calc
      (Real.cos θ) ^ (N - 2 * c) = ((Real.cos θ) ^ 2) ^ ((N - 2 * c) / 2) := by
        rw [← pow_mul, hhalf]
      _ = (1 - (Real.sin θ) ^ 2) ^ ((N - 2 * c) / 2) := by
        rw [Real.cos_sq']
      _ = (-(Real.sin θ) ^ 2 + 1) ^ ((N - 2 * c) / 2) := by ring_nf
      _ = ∑ d ∈ Finset.range ((N - 2 * c) / 2 + 1),
            (-(Real.sin θ) ^ 2) ^ d * (1 : ℝ) ^ ((N - 2 * c) / 2 - d) *
              (Nat.choose ((N - 2 * c) / 2) d : ℝ) := add_pow _ _ _
      _ = ∑ d ∈ Finset.Icc 0 ((N - 2 * c) / 2),
            (-1 : ℝ) ^ d * (Nat.choose ((N - 2 * c) / 2) d : ℝ) *
              (Real.sin θ) ^ (2 * d) := by
          have hIcc_d : Finset.Icc 0 ((N - 2 * c) / 2) =
              Finset.range ((N - 2 * c) / 2 + 1) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_range]
            omega
          rw [hIcc_d]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
          ring
  simp_rw [mul_pow, hcos_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  have h2d_le : 2 * d ≤ N := by omega
  have hsin_ne : Real.sin θ ≠ 0 := sin_pi_mul_div_ne_zero hk hm
  have hsin_split : (Real.sin θ) ^ N = (Real.sin θ) ^ (N - 2 * d) * (Real.sin θ) ^ (2 * d) := by
    rw [← pow_add, Nat.sub_add_cancel h2d_le]
  have hpow2_N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 2 * c) * (2 : ℝ) ^ (2 * c) := by
    rw [← pow_add, Nat.sub_add_cancel hle2c]
  have hpow2_c : (2 : ℝ) ^ (2 * c + 1) = (2 : ℝ) ^ (2 * c) * 2 := pow_succ _ _
  have hm1_M : (-1 : ℝ) ^ M ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm1_sq : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul M)]
  rw [hsin_split, hpow2_N, hpow2_c, hM_eq, pow_add (-1 : ℝ) c M]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2c_ne : (2 : ℝ) ^ (2 * c) ≠ 0 := pow_ne_zero _ h2ne
  have h2nc_ne : (2 : ℝ) ^ (N - 2 * c) ≠ 0 := pow_ne_zero _ h2ne
  have hcfac : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnfac : ((N - 2 * c).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs_nd : (Real.sin θ) ^ (N - 2 * d) ≠ 0 := pow_ne_zero _ hsin_ne
  have hs_2d : (Real.sin θ) ^ (2 * d) ≠ 0 := pow_ne_zero _ hsin_ne
  field_simp
  have hm1_sq' : ((-1 : ℝ) ^ M) ^ 2 = 1 := by
    rw [sq]
    exact hm1_sq
  rw [hm1_sq', mul_one]

/-- Real part of $(e^{2\pi i m / k} - 1)^{-N}$ when $N$ is odd (Equation `(10)`, line 189). -/
theorem re_inv_cexp_sub_one_pow_of_odd {k m N : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k)
    (hN : ¬ Even N) :
    ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ N).re =
      ∑ e ∈ Finset.Icc 0 ((N - 1) / 2),
        (-1 : ℝ) ^ (e + (N + 1) / 2) * ((N - e - 1).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) * ((N - 2 * e - 1).factorial : ℝ)) *
          ∑ f ∈ Finset.Icc 0 ((N - 2 * e - 1) / 2),
            (-1 : ℝ) ^ f * (Nat.choose ((N - 2 * e - 1) / 2) f : ℝ) /
              (Real.sin (Real.pi * m / k)) ^ (N - 2 * f - 1) := by
  set θ : ℝ := Real.pi * m / k
  obtain ⟨M, hNM⟩ := Nat.not_even_iff_odd.mp hN
  have hM1 : (N - 1) / 2 = M := by omega
  have hM2 : (N + 1) / 2 = M + 1 := by omega
  rw [inv_cexp_two_pi_mul_sub_one_pow hk hm N]
  have hθN : ((Real.pi * m / k : ℂ) * N) = ((θ * N : ℝ) : ℂ) := by simp [θ]
  rw [hθN, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_pow]
  have hIN : (Complex.I : ℂ) ^ N = (((-1 : ℝ) ^ M : ℝ) : ℂ) * Complex.I := by
    rw [hNM, pow_succ, pow_mul, Complex.I_sq]
    norm_cast
  rw [hIN]
  change ((Complex.ofReal (Real.cos (θ * N)) - Complex.I * Complex.ofReal (Real.sin (θ * N))) /
    ((2 : ℂ) ^ N * (Complex.ofReal ((-1 : ℝ) ^ M) * Complex.I) *
      (Complex.ofReal (Real.sin θ) ^ N))).re = _
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  have hre : ((Complex.ofReal (Real.cos (θ * N)) - Complex.I * Complex.ofReal (Real.sin (θ * N))) /
      (Complex.ofReal ((2 : ℝ) ^ N) * (Complex.ofReal ((-1 : ℝ) ^ M) * Complex.I) *
        Complex.ofReal ((Real.sin θ) ^ N))).re =
      (-1 : ℝ) ^ (M + 1) * Real.sin (θ * N) / ((2 : ℝ) ^ N * (Real.sin θ) ^ N) := by
    have hdiv :
        (Complex.ofReal (Real.cos (θ * N)) - Complex.I * Complex.ofReal (Real.sin (θ * N))) /
        (Complex.ofReal ((2 : ℝ) ^ N) * (Complex.ofReal ((-1 : ℝ) ^ M) * Complex.I) *
          Complex.ofReal ((Real.sin θ) ^ N)) =
        Complex.ofReal ((-1 : ℝ) ^ (M + 1) * Real.sin (θ * N) /
          ((2 : ℝ) ^ N * (Real.sin θ) ^ N)) +
          Complex.ofReal (-(Real.cos (θ * N)) /
            ((2 : ℝ) ^ N * (-1 : ℝ) ^ M * (Real.sin θ) ^ N)) * Complex.I := by
      have hm1_ne : ((-1 : ℝ) ^ M : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hm1_sq : ((-1 : ℝ) ^ M : ℂ) * ((-1 : ℝ) ^ M : ℂ) = 1 := by
        rw [← pow_add, ← two_mul]
        norm_cast
        exact Even.neg_one_pow (even_two_mul M)
      have h2_ne : ((2 : ℝ) ^ N : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0))
      have hs_ne : ((Real.sin θ) ^ N : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero N (sin_pi_mul_div_ne_zero hk hm)
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [pow_succ']
      field_simp
      have hm1_2m : ((-1 : ℂ) ^ M) ^ 2 = 1 := by
        rw [← pow_mul]
        exact Even.neg_one_pow ⟨M, by ring⟩
      rw [hm1_2m]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdiv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  -- Express `Real.sin (θ * N)` via `Polynomial.Chebyshev.U`
  have h1 : 1 ≤ N := by omega
  have hcastN : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hsin_cheb : Real.sin (θ * N) =
      (Polynomial.Chebyshev.U ℝ ((N : ℤ) - 1)).eval (Real.cos θ) * Real.sin θ := by
    have hU := Polynomial.Chebyshev.U_real_cos (n := ((N - 1 : ℕ) : ℤ)) (θ := θ)
    have hexp : (((((N - 1 : ℕ) : ℤ) : ℝ) + 1) * θ) = θ * N := by
      have hcast : ((((N - 1 : ℕ) : ℤ) : ℝ) + 1) = (N : ℝ) := by
        push_cast [Nat.cast_sub h1]
        ring
      rw [hcast, mul_comm]
    rw [hexp, hcastN] at hU
    exact hU.symm
  have hU_sum := chebyshevU_eq_sum (N - 1)
  rw [hcastN] at hU_sum
  rw [hsin_cheb, hU_sum, ← Polynomial.coe_evalRingHom]
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_pow,
    map_ofNat, Polynomial.eval_X]
  have hIcc : Finset.Icc 0 ((N - 1) / 2) = Finset.range ((N - 1) / 2 + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mem_range] at he
  have hle2e : 2 * e ≤ N - 1 := by omega
  have hcos_pow : (Real.cos θ) ^ (N - 1 - 2 * e) =
      ∑ f ∈ Finset.Icc 0 ((N - 2 * e - 1) / 2),
        (-1 : ℝ) ^ f * (Nat.choose ((N - 2 * e - 1) / 2) f : ℝ) *
          (Real.sin θ) ^ (2 * f) := by
    have hsub_eq : N - 1 - 2 * e = N - 2 * e - 1 := by omega
    have hhalf : 2 * ((N - 2 * e - 1) / 2) = N - 2 * e - 1 := by omega
    rw [hsub_eq]
    calc
      (Real.cos θ) ^ (N - 2 * e - 1) = ((Real.cos θ) ^ 2) ^ ((N - 2 * e - 1) / 2) := by
        rw [← pow_mul, hhalf]
      _ = (1 - (Real.sin θ) ^ 2) ^ ((N - 2 * e - 1) / 2) := by
        rw [Real.cos_sq']
      _ = (-(Real.sin θ) ^ 2 + 1) ^ ((N - 2 * e - 1) / 2) := by ring_nf
      _ = ∑ f ∈ Finset.range ((N - 2 * e - 1) / 2 + 1),
            (-(Real.sin θ) ^ 2) ^ f * (1 : ℝ) ^ ((N - 2 * e - 1) / 2 - f) *
              (Nat.choose ((N - 2 * e - 1) / 2) f : ℝ) := add_pow _ _ _
      _ = ∑ f ∈ Finset.Icc 0 ((N - 2 * e - 1) / 2),
            (-1 : ℝ) ^ f * (Nat.choose ((N - 2 * e - 1) / 2) f : ℝ) *
              (Real.sin θ) ^ (2 * f) := by
          have hIcc_f : Finset.Icc 0 ((N - 2 * e - 1) / 2) =
              Finset.range ((N - 2 * e - 1) / 2 + 1) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_range]
            omega
          rw [hIcc_f]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
          ring
  rw [mul_pow 2 (Real.cos θ), hcos_pow]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [Finset.mem_Icc] at hf
  have h2f_le : 2 * f + 1 ≤ N := by omega
  have hsin_ne : Real.sin θ ≠ 0 := sin_pi_mul_div_ne_zero hk hm
  have hsin_split : (Real.sin θ) ^ N =
      (Real.sin θ) ^ (N - 2 * f - 1) * ((Real.sin θ) ^ (2 * f) * Real.sin θ) := by
    have hexp : (N - 2 * f - 1) + (2 * f + 1) = N := by omega
    calc
      (Real.sin θ) ^ N = (Real.sin θ) ^ ((N - 2 * f - 1) + (2 * f + 1)) := by rw [hexp]
      _ = (Real.sin θ) ^ (N - 2 * f - 1) * (Real.sin θ) ^ (2 * f + 1) := pow_add _ _ _
      _ = (Real.sin θ) ^ (N - 2 * f - 1) * ((Real.sin θ) ^ (2 * f) * Real.sin θ) := by
          rw [pow_succ]
  have hpow2_N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1 - 2 * e) * (2 : ℝ) ^ (2 * e + 1) := by
    have hexp : (N - 1 - 2 * e) + (2 * e + 1) = N := by omega
    calc
      (2 : ℝ) ^ N = (2 : ℝ) ^ ((N - 1 - 2 * e) + (2 * e + 1)) := by rw [hexp]
      _ = (2 : ℝ) ^ (N - 1 - 2 * e) * (2 : ℝ) ^ (2 * e + 1) := pow_add _ _ _
  have hsub_e1 : N - 1 - e = N - e - 1 := by omega
  have hsub_2e1 : N - 1 - 2 * e = N - 2 * e - 1 := by omega
  rw [hsin_split, hpow2_N, hM2, pow_add (-1 : ℝ) e (M + 1), hsub_e1, hsub_2e1]
  have h2e_ne : (2 : ℝ) ^ (2 * e + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2ne_ne : (2 : ℝ) ^ (N - 2 * e - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hefac : (e.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnfac : ((N - 2 * e - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs_nf : (Real.sin θ) ^ (N - 2 * f - 1) ≠ 0 := pow_ne_zero _ hsin_ne
  have hs_2f : (Real.sin θ) ^ (2 * f) ≠ 0 := pow_ne_zero _ hsin_ne
  field_simp

end TrigRealPart

/-! ### 3. Alkan's derivative identities and Lemma 3.1 -/

section AlkanDerivativeAndLemma

private noncomputable def invExpSubOne (w : ℂ) : ℂ :=
  (Complex.exp w - 1)⁻¹

private lemma differentiableAt_invExpSubOne {w : ℂ} (hw : Complex.exp w ≠ 1) :
    DifferentiableAt ℂ invExpSubOne w := by
  have hsub : Complex.exp w - 1 ≠ 0 := sub_ne_zero.mpr hw
  exact ((Complex.differentiable_exp w).sub (differentiable_const 1 w)).inv hsub

private lemma deriv_invExpSubOne_pow {w : ℂ} (hw : Complex.exp w ≠ 1) (j : ℕ) :
    deriv (fun z ↦ invExpSubOne z ^ j) w =
      -(j : ℂ) * invExpSubOne w ^ j - (j : ℂ) * invExpSubOne w ^ (j + 1) := by
  have hd1 := differentiableAt_invExpSubOne hw
  have hder : deriv invExpSubOne w = -invExpSubOne w - invExpSubOne w ^ 2 := by
    have hsub : Complex.exp w - 1 ≠ 0 := sub_ne_zero.mpr hw
    have h1 : HasDerivAt (fun z ↦ Complex.exp z - 1) (Complex.exp w) w := by
      simpa using (Complex.hasDerivAt_exp w).sub_const 1
    have h2 : HasDerivAt invExpSubOne (-Complex.exp w / (Complex.exp w - 1) ^ 2) w :=
      h1.inv hsub
    rw [h2.deriv, invExpSubOne]
    field_simp
    ring
  have hpow : HasDerivAt (fun z ↦ invExpSubOne z ^ j)
      ((j : ℂ) * invExpSubOne w ^ (j - 1) * deriv invExpSubOne w) w :=
    (hd1.hasDerivAt).pow j
  rw [hpow.deriv, hder]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hsub : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
    have hsub2 : (j - 1) + 2 = j + 1 := by omega
    calc
      (j : ℂ) * invExpSubOne w ^ (j - 1) * (-invExpSubOne w - invExpSubOne w ^ 2)
        = -(j : ℂ) * (invExpSubOne w ^ (j - 1) * invExpSubOne w) -
            (j : ℂ) * (invExpSubOne w ^ (j - 1) * invExpSubOne w ^ 2) := by ring
      _ = -(j : ℂ) * invExpSubOne w ^ ((j - 1) + 1) -
            (j : ℂ) * invExpSubOne w ^ ((j - 1) + 2) := by
          rw [← pow_succ, ← pow_add]
      _ = -(j : ℂ) * invExpSubOne w ^ j - (j : ℂ) * invExpSubOne w ^ (j + 1) := by
          rw [hsub, hsub2]

/-- Alkan's higher-derivative formula (Equation `(3)`, line 123): for every
$q \in \mathbb{N}$ and $w \in \mathbb{C}$ with $e^w \neq 1$,
$$\frac{d^q}{dw^q}\left(\frac{1}{e^w - 1}\right) =
\sum_{j=1}^{q+1} \frac{A_{q,j}}{(e^w - 1)^j}.$$ -/
theorem iteratedDeriv_inv_cexp_sub_one (q : ℕ) {w : ℂ} (hw : Complex.exp w ≠ 1) :
    iteratedDeriv q (fun z ↦ (Complex.exp z - 1)⁻¹) w =
      ∑ j ∈ Finset.Icc 1 (q + 1), (alkanCoeff q j : ℂ) * (Complex.exp w - 1)⁻¹ ^ j := by
  change iteratedDeriv q invExpSubOne w =
    ∑ j ∈ Finset.Icc 1 (q + 1), (alkanCoeff q j : ℂ) * invExpSubOne w ^ j
  induction q generalizing w with
  | zero =>
    rw [iteratedDeriv_zero]
    simp
  | succ q ih =>
    have hopen : IsOpen {z : ℂ | Complex.exp z ≠ 1} :=
      isOpen_ne.preimage Complex.continuous_exp
    have hev : iteratedDeriv q invExpSubOne =ᶠ[nhds w]
        fun z ↦ ∑ j ∈ Finset.Icc 1 (q + 1), (alkanCoeff q j : ℂ) * invExpSubOne z ^ j := by
      filter_upwards [hopen.mem_nhds hw] with z hz using ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hder_sum : HasDerivAt
        (fun z ↦ ∑ j ∈ Finset.Icc 1 (q + 1), (alkanCoeff q j : ℂ) * invExpSubOne z ^ j)
        (∑ j ∈ Finset.Icc 1 (q + 1),
          (alkanCoeff q j : ℂ) *
            (-(j : ℂ) * invExpSubOne w ^ j - (j : ℂ) * invExpSubOne w ^ (j + 1))) w := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hj : HasDerivAt (fun z ↦ invExpSubOne z ^ j)
          (-(j : ℂ) * invExpSubOne w ^ j - (j : ℂ) * invExpSubOne w ^ (j + 1)) w := by
        rw [← deriv_invExpSubOne_pow hw j]
        exact ((differentiableAt_invExpSubOne hw).pow j).hasDerivAt
      exact hj.const_mul _
    rw [hder_sum.deriv]
    -- Reindex the sum into `Finset.Icc 1 (q + 2)` and apply `alkanCoeff_succ_of_two_le`
    have hsplit_sum :
        (∑ j ∈ Finset.Icc 1 (q + 1),
          (alkanCoeff q j : ℂ) *
            (-(j : ℂ) * invExpSubOne w ^ j - (j : ℂ) * invExpSubOne w ^ (j + 1))) =
          (∑ j ∈ Finset.Icc 1 (q + 1),
            -(j : ℂ) * (alkanCoeff q j : ℂ) * invExpSubOne w ^ j) -
          (∑ j ∈ Finset.Icc 1 (q + 1),
            (j : ℂ) * (alkanCoeff q j : ℂ) * invExpSubOne w ^ (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_sum]
    have hsum1 :
        (∑ j ∈ Finset.Icc 1 (q + 1), -(j : ℂ) * (alkanCoeff q j : ℂ) * invExpSubOne w ^ j) =
          ∑ j ∈ Finset.Icc 1 (q + 2), -(j : ℂ) * (alkanCoeff q j : ℂ) * invExpSubOne w ^ j := by
      have hIcc : Finset.Icc 1 (q + 2) = insert (q + 2) (Finset.Icc 1 (q + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), alkanCoeff_eq_zero_of_lt (by omega)]
      simp
    have hsum2 :
        (∑ j ∈ Finset.Icc 1 (q + 1), (j : ℂ) * (alkanCoeff q j : ℂ) * invExpSubOne w ^ (j + 1)) =
          ∑ j ∈ Finset.Icc 1 (q + 2),
            ((j - 1 : ℕ) : ℂ) * (alkanCoeff q (j - 1) : ℂ) * invExpSubOne w ^ j := by
      have hIcc : Finset.Icc 1 (q + 2) = insert 1 (Finset.Icc 2 (q + 2)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hgt
    · simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        alkanCoeff_one_right, pow_succ']
      push_cast
      ring
    · rw [alkanCoeff_succ_of_two_le q (by omega)]
      push_cast
      ring

private lemma cexp_two_pi_mul_div_ne_one {k m : ℕ} (hk : 3 ≤ k) (hm : m ∈ coprimeResidues k) :
    Complex.exp (2 * Real.pi * Complex.I * m / k) ≠ 1 := by
  rw [mem_coprimeResidues_iff] at hm
  have hmk : m ≠ k := by
    rintro rfl
    rw [Nat.coprime_self] at hm
    omega
  intro hw1
  rw [Complex.exp_eq_one_iff] at hw1
  obtain ⟨n, hn⟩ := hw1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (m : ℂ) = n * k := by
    have : (2 * Real.pi * Complex.I * m / k : ℂ) = n * (2 * Real.pi * Complex.I) := hn
    field_simp at this
    linear_combination this
  have hmul_int : (m : ℤ) = n * k := by exact_mod_cast hmul
  have hdiv : (k : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
  have hdiv_nat : k ∣ m := Int.ofNat_dvd.mp hdiv
  have hle := Nat.le_of_dvd (by omega) hdiv_nat
  omega

/-- Alkan's derivative representation of the power-weighted exponential sum (Equation `(2)`,
line 118): for $n \ge 1$, $k \ge 3$, and $m \in \mathrm{coprimeResidues}(k)$,
$$\sum_{j=1}^{k-1} j^n e^{2\pi i m j / k} =
\sum_{j=1}^n \binom{n}{j} k^j \left.\frac{d^{n-j}}{dw^{n-j}}\left(\frac{1}{e^w - 1}\right)
\right|_{w = 2\pi i m / k}.$$ -/
theorem sum_pow_mul_cexp_eq_iteratedDeriv {k m n : ℕ} (hk : 3 ≤ k)
    (hm : m ∈ coprimeResidues k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * m * j / k) =
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℂ) * (k : ℂ) ^ j *
        iteratedDeriv (n - j) (fun z ↦ (Complex.exp z - 1)⁻¹)
          (2 * Real.pi * Complex.I * m / k) := by
  set w₀ : ℂ := 2 * Real.pi * Complex.I * m / k
  have hw₀ : Complex.exp w₀ ≠ 1 := cexp_two_pi_mul_div_ne_one hk hm
  let F : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range k, Complex.exp ((j : ℂ) * w)
  let G : ℂ → ℂ := fun w ↦ (Complex.exp ((k : ℂ) * w) - 1) * invExpSubOne w
  have hopen : IsOpen {z : ℂ | Complex.exp z ≠ 1} :=
    isOpen_ne.preimage Complex.continuous_exp
  have hev : F =ᶠ[nhds w₀] G := by
    filter_upwards [hopen.mem_nhds hw₀] with w hw
    have hsub : Complex.exp w - 1 ≠ 0 := sub_ne_zero.mpr hw
    have hgeom : (Complex.exp w - 1) * F w = Complex.exp ((k : ℂ) * w) - 1 := by
      simp only [F]
      have hterm (j : ℕ) : Complex.exp ((j : ℂ) * w) = (Complex.exp w) ^ j := by
        rw [← Complex.exp_nat_mul]
      simp_rw [hterm]
      rw [mul_comm, geom_sum_mul, ← Complex.exp_nat_mul]
    dsimp only [G, invExpSubOne]
    rw [← hgeom]
    field_simp
  have hderiv_eq : iteratedDeriv n F w₀ = iteratedDeriv n G w₀ :=
    hev.iteratedDeriv_eq n
  -- Evaluate LHS: `iteratedDeriv n F w₀`
  have hF_eval : iteratedDeriv n F w₀ =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * m * j / k) := by
    have hF_sum : iteratedDeriv n F w₀ =
        ∑ j ∈ Finset.range k, iteratedDeriv n (fun w ↦ Complex.exp ((j : ℂ) * w)) w₀ := by
      dsimp only [F]
      rw [← Finset.sum_fn, iteratedDeriv_sum]
      intro j _
      exact ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).contDiff).contDiffAt
    rw [hF_sum]
    have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have h0 : iteratedDeriv n (fun w ↦ Complex.exp (((0 : ℕ) : ℂ) * w)) w₀ = 0 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1r : 1 + r = r + 1 := Nat.add_comm 1 r
      simp only [Nat.cast_zero, zero_mul, Complex.exp_zero, h1r]
      rw [iteratedDeriv_const]
      simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_cexp_const_mul]
    apply congr_arg (fun z ↦ (j : ℂ) ^ n * Complex.exp z)
    simp only [w₀]
    ring
  -- Evaluate RHS: `iteratedDeriv n G w₀` via Leibniz rule
  have hG_eval : iteratedDeriv n G w₀ =
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℂ) * (k : ℂ) ^ j *
        iteratedDeriv (n - j) invExpSubOne w₀ := by
    have hf1 : ContDiffAt ℂ n (fun w ↦ Complex.exp ((k : ℂ) * w) - 1) w₀ :=
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).sub
        (differentiable_const 1)).contDiff.contDiffAt
    have hf2 : ContDiffAt ℂ n invExpSubOne w₀ := by
      have hsub : Complex.exp w₀ - 1 ≠ 0 := sub_ne_zero.mpr hw₀
      exact ((Complex.differentiable_exp.sub (differentiable_const 1)).contDiff.contDiffAt).inv hsub
    have hleib := iteratedDeriv_mul (n := n) hf1 hf2 (x := w₀)
    have hG_fun : G = (fun w ↦ Complex.exp ((k : ℂ) * w) - 1) * invExpSubOne := rfl
    rw [hG_fun, hleib, Finset.sum_range_succ']
    have hkw₀ : Complex.exp ((k : ℂ) * w₀) = 1 := by
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (k : ℂ) * w₀ = ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [w₀]
        push_cast
        field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : (Nat.choose n 0 : ℂ) *
        iteratedDeriv 0 (fun w ↦ Complex.exp ((k : ℂ) * w) - 1) w₀ *
        iteratedDeriv (n - 0) invExpSubOne w₀ = 0 := by
      rw [iteratedDeriv_zero, hkw₀]
      simp
    rw [h0, add_zero]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, hy, hyx⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hder_i : iteratedDeriv (i + 1) (fun w ↦ Complex.exp ((k : ℂ) * w) - 1) w₀ =
        (k : ℂ) ^ (i + 1) := by
      have hsub_fn : (fun w ↦ Complex.exp ((k : ℂ) * w) - 1) =
          (fun w ↦ Complex.exp ((k : ℂ) * w)) - (fun _ ↦ (1 : ℂ)) := rfl
      rw [hsub_fn, iteratedDeriv_sub, iteratedDeriv_cexp_const_mul, iteratedDeriv_const]
      · simp [hkw₀]
      · exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).contDiff.contDiffAt
      · exact contDiff_const.contDiffAt
    rw [hder_i]
  rw [← hF_eval, hderiv_eq, hG_eval]
  rfl

/-- Combined power-weighted exponential sum formula (Equation `(5)`, line 131):
for $n \ge 1$, $k \ge 3$, and $m \in \mathrm{coprimeResidues}(k)$,
$$\sum_{j=1}^{k-1} j^n e^{2\pi i m j / k} =
\sum_{j=1}^n \binom{n}{j} k^j \sum_{\alpha=1}^{n - j + 1}
\frac{A_{n - j, \alpha}}{(e^{2\pi i m / k} - 1)^\alpha}.$$ -/
theorem sum_pow_mul_cexp_eq_sum_alkanCoeff {k m n : ℕ} (hk : 3 ≤ k)
    (hm : m ∈ coprimeResidues k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * m * j / k) =
      ∑ j ∈ Finset.Icc 1 n, (Nat.choose n j : ℂ) * (k : ℂ) ^ j *
        ∑ α ∈ Finset.Icc 1 (n - j + 1),
          (alkanCoeff (n - j) α : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ α := by
  rw [sum_pow_mul_cexp_eq_iteratedDeriv hk hm hn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_inv_cexp_sub_one (n - j) (cexp_two_pi_mul_div_ne_one hk hm)]

/-- **Lemma 3.1** (`\label{realjs}`, lines 197–206 of `arXiv:2307.01889`): for $k \ge 3$ and
positive integers $p, q \ge 1$,
$$\Re\left(\sum_{\substack{1 \le m \le k \\ (m, k) = 1}}
\left(\sum_{j=1}^{k-1} j^p e^{2\pi i m j / k}\right)
\left(\sum_{s=1}^{k-1} s^q e^{2\pi i m s / k}\right)\right)$$
evaluates in closed form in terms of the coefficients $A_{\cdot, \cdot}$ and
$\mathrm{SIN}(\cdot)$. -/
theorem re_sum_coprime_mul_exp_sum {k p q : ℕ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ m ∈ coprimeResidues k,
      (∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℂ) ^ p * Complex.exp (2 * Real.pi * Complex.I * m * j / k)) *
        (∑ s ∈ Finset.Icc 1 (k - 1),
          (s : ℂ) ^ q * Complex.exp (2 * Real.pi * Complex.I * m * s / k))).re =
      ∑ j ∈ Finset.Icc 1 p,
        ∑ s ∈ Finset.Icc 1 q,
          (Nat.choose p j : ℝ) * (Nat.choose q s : ℝ) * (k : ℝ) ^ (j + s) *
            ∑ α ∈ Finset.Icc 1 (p - j + 1),
              (alkanCoeff (p - j) α : ℝ) *
                ((∑ β ∈ (Finset.Icc 1 (q - s + 1)).filter (fun β ↦ Even (α + β)),
                    (alkanCoeff (q - s) β : ℝ) *
                      ∑ c ∈ Finset.Icc 0 ((α + β) / 2),
                        ((α + β : ℕ) : ℝ) *
                          ((-1 : ℝ) ^ (c + (α + β) / 2) * ((α + β - c - 1).factorial : ℝ) /
                            ((2 : ℝ) ^ (2 * c + 1) * (c.factorial : ℝ) *
                              ((α + β - 2 * c).factorial : ℝ))) *
                          ∑ d ∈ Finset.Icc 0 ((α + β - 2 * c) / 2),
                            (-1 : ℝ) ^ d * (Nat.choose ((α + β - 2 * c) / 2) d : ℝ) *
                              sinPowSum k (α + β - 2 * d)) +
                 (∑ β ∈ (Finset.Icc 1 (q - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
                    (alkanCoeff (q - s) β : ℝ) *
                      ∑ e ∈ Finset.Icc 0 ((α + β - 1) / 2),
                        ((-1 : ℝ) ^ (e + (α + β + 1) / 2) * ((α + β - e - 1).factorial : ℝ) /
                          ((2 : ℝ) ^ (2 * e + 1) * (e.factorial : ℝ) *
                            ((α + β - 2 * e - 1).factorial : ℝ))) *
                          ∑ f ∈ Finset.Icc 0 ((α + β - 2 * e - 1) / 2),
                            (-1 : ℝ) ^ f * (Nat.choose ((α + β - 2 * e - 1) / 2) f : ℝ) *
                              sinPowSum k (α + β - 2 * f - 1))) := by
  -- Step 1: Substitute Equation (5) for both inner sums and exchange finite sums
  have hsub (m : ℕ) (hm : m ∈ coprimeResidues k) :
      (∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℂ) ^ p * Complex.exp (2 * Real.pi * Complex.I * m * j / k)) *
        (∑ s ∈ Finset.Icc 1 (k - 1),
          (s : ℂ) ^ q * Complex.exp (2 * Real.pi * Complex.I * m * s / k)) =
      ∑ j ∈ Finset.Icc 1 p, ∑ s ∈ Finset.Icc 1 q,
        (((Nat.choose p j : ℝ) * (Nat.choose q s : ℝ) * (k : ℝ) ^ (j + s) : ℝ) : ℂ) *
          ∑ α ∈ Finset.Icc 1 (p - j + 1),
            ((alkanCoeff (p - j) α : ℝ) : ℂ) *
              ∑ β ∈ Finset.Icc 1 (q - s + 1),
                ((alkanCoeff (q - s) β : ℝ) : ℂ) *
                  ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β)) := by
    rw [sum_pow_mul_cexp_eq_sum_alkanCoeff hk hm hp, sum_pow_mul_cexp_eq_sum_alkanCoeff hk hm hq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h_prod (A B : ℂ) (S₁ S₂ : Finset ℕ) (f g : ℕ → ℂ) :
        (A * ∑ α ∈ S₁, f α) * (B * ∑ β ∈ S₂, g β) =
          ∑ α ∈ S₁, ∑ β ∈ S₂, (A * B) * (f α * g β) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [h_prod
      (f := fun α ↦ (alkanCoeff (p - j) α : ℂ) *
        ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ α))
      (g := fun β ↦ (alkanCoeff (q - s) β : ℂ) *
        ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ β))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℂ) rfl fun β _ ↦ ?_
    push_cast
    rw [pow_add (k : ℂ) j s, pow_add ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹) α β]
    ring
  rw [Finset.sum_congr rfl hsub]
  -- Step 2: Move `.re` inside the outer sums and swap the sum over `m` inward
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm (s := coprimeResidues k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm (s := coprimeResidues k)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Complex.re_ofReal_mul, ← Finset.mul_sum]
  congr 1
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm (s := coprimeResidues k)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [Finset.mem_Icc] at hα
  simp_rw [Complex.re_ofReal_mul, ← Finset.mul_sum]
  congr 1
  -- Split `β` into `Even (α + β)` and `¬ Even (α + β)`
  have hsplit_β (m : ℕ) :
      (∑ β ∈ Finset.Icc 1 (q - s + 1),
          ((alkanCoeff (q - s) β : ℝ) : ℂ) *
            ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β))).re =
        (∑ β ∈ (Finset.Icc 1 (q - s + 1)).filter (fun β ↦ Even (α + β)),
          (alkanCoeff (q - s) β : ℝ) *
            ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β)).re) +
        (∑ β ∈ (Finset.Icc 1 (q - s + 1)).filter (fun β ↦ ¬ Even (α + β)),
          (alkanCoeff (q - s) β : ℝ) *
            ((Complex.exp (2 * Real.pi * Complex.I * m / k) - 1)⁻¹ ^ (α + β)).re) := by
    rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun β ↦ Even (α + β))]
    simp
  simp_rw [hsplit_β, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
    simp_rw [← Finset.mul_sum]
    congr 1
    have hre_even (m : ℕ) (hm : m ∈ coprimeResidues k) :=
      re_inv_cexp_sub_one_pow_of_even hk hm (by omega : 1 ≤ α + β) hβ.2
    rw [Finset.sum_congr rfl fun m hm ↦ hre_even m hm]
    rw [← Finset.mul_sum (s := coprimeResidues k), Finset.sum_comm (s := coprimeResidues k),
      Finset.mul_sum (s := Finset.Icc 0 ((α + β) / 2))]
    refine Finset.sum_congr (M := ℝ) rfl fun c _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := coprimeResidues k)]
    congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun d _ ↦ ?_
    simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, sinPowSum_def]
    congr 1
    congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ ?_
    simp [div_eq_mul_inv, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    simp only [Finset.mem_filter] at hβ
    simp_rw [← Finset.mul_sum]
    congr 1
    have hre_odd (m : ℕ) (hm : m ∈ coprimeResidues k) :=
      re_inv_cexp_sub_one_pow_of_odd hk hm hβ.2
    rw [Finset.sum_congr rfl fun m hm ↦ hre_odd m hm, Finset.sum_comm (s := coprimeResidues k)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := coprimeResidues k)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum, sinPowSum_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [div_eq_mul_inv]

end AlkanDerivativeAndLemma

end Papers.arxiv_2307_01889
