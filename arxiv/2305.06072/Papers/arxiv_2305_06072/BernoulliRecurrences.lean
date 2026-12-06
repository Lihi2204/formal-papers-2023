module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Explicit,
   recurrent, determinantal expressions of the $k$th power of formal power series and
   applications to the generalized Bernoulli numbers", arXiv:2305.06072 (v1),
   https://arxiv.org/abs/2305.06072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneralizedBernoulli
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2305_06072.PowerSeriesInversion
public import Papers.arxiv_2305_06072.PowerSeriesRecurrences

/-!
# Recursive Identities for Generalized Bernoulli Numbers and Euler's Generalization

This module formalizes the second half of Section 2 (Euler's convolution formulas in lines 548–554
and Theorems 2.9–2.14) of Zriaa and Mouçouf (`arXiv:2305.06072v1`), deriving doubly-indexed and
single-indexed recurrences for the generalized (Nörlund) Bernoulli numbers $B_n^{(k)}$ and
$B_n^{(-k)}$, binomial relations among generalized Bernoulli numbers of varying orders, and the
generalized and classical Euler convolution identities.

## Main declarations

- `Papers.arxiv_2305_06072.generalized_ofNat_eq_sum`,
  `Papers.arxiv_2305_06072.generalized_neg_ofNat_eq_sum_repaired`,
  `Papers.arxiv_2305_06072.generalized_neg_two_two_ne_source_rhs`,
  `Papers.arxiv_2305_06072.not_source_generalized_neg_ofNat_eq_sum`: doubly-indexed recursive
  identities for $B_n^{(k)}$ and $B_n^{(-k)}$ (Theorem 2.9, including the repaired exponent,
  counterexample at $k = 2, n = 2$, and universal refutation of the un-repaired source formula).
- `Papers.arxiv_2305_06072.generalized_eq_sum_choose_mul_choose`,
  `Papers.arxiv_2305_06072.choose_mul_generalized_eq_sum`: finite binomial combinations of
  generalized Bernoulli numbers (Theorem 2.10).
- `Papers.arxiv_2305_06072.generalized_succ_eq_sum_bernoulli`,
  `Papers.arxiv_2305_06072.generalized_neg_succ_eq_sum_repaired`,
  `Papers.arxiv_2305_06072.generalized_neg_two_two_ne_source_recurrence_rhs`,
  `Papers.arxiv_2305_06072.not_source_generalized_neg_succ_eq_sum`: convolutions expressing
  $B_{n+1}^{(k)}$ and $B_{n+1}^{(-k)}$ in terms of order $k - 1$ and $-k + 1$ (Theorem 2.11,
  including the repaired exponent, counterexample at $k = 2, n = 1$, and universal refutation of
  the un-repaired source formula).
- `Papers.arxiv_2305_06072.generalized_succ_eq_sum_sub_choose`,
  `Papers.arxiv_2305_06072.generalized_neg_succ_eq_sum_sub_choose`: same-order recurrences for
  $B_{n+1}^{(k)}$ and $B_{n+1}^{(-k)}$ (Theorem 2.12).
- `Papers.arxiv_2305_06072.generalized_succ_order_paper`: order-shift recurrence
  $B_n^{(k+1)} = (1 - \frac{n}{k}) B_n^{(k)} - n B_{n-1}^{(k)}$ (Theorem 2.13).
- `Papers.arxiv_2305_06072.sum_choose_mul_bernoulli_mul_generalized_eq`,
  `Papers.arxiv_2305_06072.sum_Icc_choose_mul_bernoulli_mul_generalized_eq`: generalized Euler
  convolution identities (Theorem 2.14).
- `Papers.arxiv_2305_06072.sum_choose_mul_bernoulli_mul_bernoulli_eq`,
  `Papers.arxiv_2305_06072.sum_Icc_choose_mul_bernoulli_mul_bernoulli_eq`: classical $k = 1$
  Euler convolution identities (`\label{eulerr}`, lines 548–554), derived as corollaries of
  Theorem 2.14.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.06072v1`, Section 2):

- Classical Euler convolution identities (`\label{eulerr}`, lines 548–554):
  `sum_choose_mul_bernoulli_mul_bernoulli_eq`, `sum_Icc_choose_mul_bernoulli_mul_bernoulli_eq`.
- Theorem 2.9 (lines 791–800): `generalized_ofNat_eq_sum`,
  `generalized_neg_ofNat_eq_sum_repaired`, `generalized_neg_two_two_ne_source_rhs`,
  `not_source_generalized_neg_ofNat_eq_sum`.
- Theorem 2.10 (lines 818–827): `generalized_eq_sum_choose_mul_choose`,
  `choose_mul_generalized_eq_sum`.
- Theorem 2.11 (lines 829–838): `generalized_succ_eq_sum_bernoulli`,
  `generalized_neg_succ_eq_sum_repaired`, `generalized_neg_two_two_ne_source_recurrence_rhs`,
  `not_source_generalized_neg_succ_eq_sum`.
- Theorem 2.12 (lines 849–858): `generalized_succ_eq_sum_sub_choose`,
  `generalized_neg_succ_eq_sum_sub_choose`.
- Theorem 2.13 (`\label{Thm ooo}`, lines 877–882): `generalized_succ_order_paper`.
- Theorem 2.14 (lines 925–934): `sum_choose_mul_bernoulli_mul_generalized_eq`,
  `sum_Icc_choose_mul_bernoulli_mul_generalized_eq`.

## Formalization notes

1. In Section 2, Theorem 2.9 (`main.tex`, line 798,
   `arXiv:2305.06072v1`), the second identity writes $B_{n-i}^{(-k-l)}$ in the inner sum instead
   of $B_{n-i}^{(-(k-l))} = B_{n-i}^{(-k+l)}$. At $k = 2, n = 2$, $B_2^{(-2)} = 7/6$ whereas the
   stated expression gives $13/6$ (`generalized_neg_two_two_ne_source_rhs`, yielding the universal
   refutation `not_source_generalized_neg_ofNat_eq_sum`); replacing $-k - l$ by $-k + l$ yields
   the valid identity `generalized_neg_ofNat_eq_sum_repaired`.
2. In Section 2, Theorem 2.11 (`main.tex`, line 836,
   `arXiv:2305.06072v1`), the second identity writes $B_{n-i}^{(-k-1)}$ instead of
   $B_{n-i}^{(-(k-1))} = B_{n-i}^{(-k+1)}$. At $k = 2, n = 1$, $B_2^{(-2)} = 7/6$ whereas the
   stated expression gives $13/6$ (`generalized_neg_two_two_ne_source_recurrence_rhs`, yielding
   the universal refutation `not_source_generalized_neg_succ_eq_sum`); replacing $-k - 1$ by
   $-k + 1$ yields the valid identity `generalized_neg_succ_eq_sum_repaired`.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2305_06072

/-- **Theorem 2.9 (first identity, line 794)**: for all $k \ge 1$ and $n \ge 1$,
$B_n^{(k)} = \binom{k}{1} B_n + \sum_{i=1}^{n-1} \binom{n}{i} B_i \sum_{l=1}^{k-1} B_{n-i}^{(k-l)}$.
-/
theorem generalized_ofNat_eq_sum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Bernoulli.generalized (k : ℤ) n =
      (Nat.choose k 1 : ℚ) * bernoulli n +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          (n.choose i : ℚ) * bernoulli i *
            ∑ l ∈ Finset.Icc 1 (k - 1),
              Bernoulli.generalized ((k - l : ℕ) : ℤ) (n - i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrec := coeff_pow_succ_rec (bernoulliPowerSeries ℚ) (r + 1) m
  have hpow_coeff : ∀ s : ℕ, ∀ j : ℕ,
      PowerSeries.coeff j (bernoulliPowerSeries ℚ ^ s) =
        Bernoulli.generalized (s : ℤ) j / (j.factorial : ℚ) := by
    intro s j
    have hunit : bernoulliPowerSeries ℚ ^ s =
        ((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (s : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, PowerSeries.val_bernoulliPowerSeriesUnit]
    rw [hunit, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hc0 : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  rw [hpow_coeff (r + 1) (m + 1), hc0] at hrec
  have hm1_fac : ((m + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hmul := congrArg (· * ((m + 1).factorial : ℚ)) hrec
  rw [div_mul_cancel₀ _ hm1_fac, add_mul] at hmul
  rw [hmul, Finset.sum_mul]
  congr 1
  · simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply, one_pow, mul_one]
    field_simp [hm1_fac]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have him : i ≤ m + 1 := by omega
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmi0 : ((m + 1 - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - i))
    simp only [hpow_coeff]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply, one_pow, one_mul, Nat.cast_choose ℚ him]
    calc
      (bernoulli i / (i.factorial : ℚ) *
          ∑ l ∈ Finset.Icc 1 (r + 1 - 1),
            Bernoulli.generalized ((r + 1 - l : ℕ) : ℤ) (m + 1 - i) /
              ((m + 1 - i).factorial : ℚ)) * ((m + 1).factorial : ℚ)
        = (((m + 1).factorial : ℚ) / ((i.factorial : ℚ) * ((m + 1 - i).factorial : ℚ))) *
            bernoulli i *
            ∑ l ∈ Finset.Icc 1 (r + 1 - 1),
              Bernoulli.generalized ((r + 1 - l : ℕ) : ℤ) (m + 1 - i) := by
          rw [← Finset.sum_div]
          field_simp [hi0, hmi0]

/-- **Theorem 2.9 (repaired second identity, line 798)**: for all $k \ge 1$ and $n \ge 1$,
$B_n^{(-k)} = \binom{k}{1}\frac{1}{n+1} + \sum_{i=1}^{n-1} \frac{1}{i+1}\binom{n}{i}
\sum_{l=1}^{k-1} B_{n-i}^{(-(k-l))}$ (correcting the exponent typo $-k - l \mapsto -(k - l)$ in
the source). -/
theorem generalized_neg_ofNat_eq_sum_repaired {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Bernoulli.generalized (-(k : ℤ)) n =
      (Nat.choose k 1 : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          (1 / ((i + 1 : ℕ) : ℚ)) * (n.choose i : ℚ) *
            ∑ l ∈ Finset.Icc 1 (k - 1),
              Bernoulli.generalized (-((k - l : ℕ) : ℤ)) (n - i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrec := coeff_pow_succ_rec (Bernoulli.expDivX ℚ) (r + 1) m
  have hpow_coeff : ∀ s : ℕ, ∀ j : ℕ,
      PowerSeries.coeff j (Bernoulli.expDivX ℚ ^ s) =
        Bernoulli.generalized (-(s : ℤ)) j / (j.factorial : ℚ) := by
    intro s j
    have hunit : Bernoulli.expDivX ℚ ^ s =
        ((Bernoulli.expDivXUnit ℚ ^ (s : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, Bernoulli.val_expDivXUnit]
    rw [hunit]
    simpa [neg_neg] using
      (Bernoulli.coeff_expDivXUnit_neg_zpow (R := ℚ) (-(s : ℤ)) j)
  rw [hpow_coeff (r + 1) (m + 1), Bernoulli.constantCoeff_expDivX] at hrec
  have hm1_fac : ((m + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hmul := congrArg (· * ((m + 1).factorial : ℚ)) hrec
  rw [div_mul_cancel₀ _ hm1_fac, add_mul] at hmul
  rw [hmul, Finset.sum_mul]
  congr 1
  · simp only [Bernoulli.coeff_expDivX, Algebra.algebraMap_self, RingHom.id_apply, one_pow,
      mul_one, Nat.factorial_succ]
    push_cast
    field_simp [hm1_fac]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have him : i ≤ m + 1 := by omega
    have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmi0 : ((m + 1 - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - i))
    have hi10 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    simp only [Bernoulli.coeff_expDivX, Algebra.algebraMap_self, RingHom.id_apply, one_pow,
      one_mul, hpow_coeff, Nat.factorial_succ i]
    rw [← Finset.sum_div]
    push_cast
    calc
      1 / (((i : ℚ) + 1) * (i.factorial : ℚ)) *
          ((∑ l ∈ Finset.Icc 1 (r + 1 - 1),
              Bernoulli.generalized (-((r + 1 - l : ℕ) : ℤ)) (m + 1 - i)) /
            ((m + 1 - i).factorial : ℚ)) * ((m + 1).factorial : ℚ)
        = (1 / ((i : ℚ) + 1)) *
            (((m + 1).factorial : ℚ) / ((i.factorial : ℚ) * ((m + 1 - i).factorial : ℚ))) *
            ∑ l ∈ Finset.Icc 1 (r + 1 - 1),
              Bernoulli.generalized (-((r + 1 - l : ℕ) : ℤ)) (m + 1 - i) := by
          field_simp [hi0, hmi0, hi10]
      _ = (1 / ((i : ℚ) + 1)) * ((m + 1).choose i : ℚ) *
            ∑ l ∈ Finset.Icc 1 (r + 1 - 1),
              Bernoulli.generalized (-((r + 1 - l : ℕ) : ℤ)) (m + 1 - i) := by
          rw [Nat.cast_choose ℚ him]

/-- Disproof counterexample for the un-repaired second identity of Theorem 2.9
(`main.tex`, line 798) at $k = 2, n = 2$:
$B_2^{(-2)} = \frac{7}{6} \ne \frac{13}{6} = \binom{2}{1}\frac{1}{3} +
\frac{1}{2}\binom{2}{1} B_1^{(-3)}$. -/
theorem generalized_neg_two_two_ne_source_rhs :
    Bernoulli.generalized (-2) 2 ≠
      (Nat.choose 2 1 : ℚ) * (1 / 3) +
        ∑ i ∈ Finset.Icc 1 1,
          (1 / ((i + 1 : ℕ) : ℚ)) * ((2 : ℕ).choose i : ℚ) *
            ∑ l ∈ Finset.Icc 1 1, Bernoulli.generalized (-2 - (l : ℤ)) (2 - i) := by
  rw [Bernoulli.generalized_neg_two_two]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right,
    Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, Bernoulli.generalized_one_right]
  norm_num

/-- Universal refutation of the un-repaired second identity of Theorem 2.9
(`main.tex`, line 798), deduced from the counterexample at
$k = 2, n = 2$ (`generalized_neg_two_two_ne_source_rhs`). -/
theorem not_source_generalized_neg_ofNat_eq_sum :
    ¬ (∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      Bernoulli.generalized (-(k : ℤ)) n =
        (Nat.choose k 1 : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) +
          ∑ i ∈ Finset.Icc 1 (n - 1),
            (1 / ((i + 1 : ℕ) : ℚ)) * (n.choose i : ℚ) *
              ∑ l ∈ Finset.Icc 1 (k - 1),
                Bernoulli.generalized (-(k : ℤ) - (l : ℤ)) (n - i)) := by
  intro h
  have h22 := h 2 2 (by decide) (by decide)
  norm_num only [Nat.reduceAdd, Nat.reduceSub] at h22
  exact generalized_neg_two_two_ne_source_rhs h22

/-- **Theorem 2.10 (first identity, line 821)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$B_n^{(k)} = \sum_{j=0}^n \binom{k}{j} \binom{n - k}{n - j} B_n^{(j)}$. -/
theorem generalized_eq_sum_choose_mul_choose (k : ℤ) (n : ℕ) :
    Bernoulli.generalized k n =
      ∑ j ∈ Finset.range (n + 1),
        ((Ring.choose k j : ℤ) : ℚ) * ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : ℚ) *
          Bernoulli.generalized (j : ℤ) n := by
  have hu0 : PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      1 := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  have h := coeff_zpow_eq_sum_choose_mul_choose (PowerSeries.bernoulliPowerSeriesUnit ℚ) hu0 k n
  rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [div_mul_cancel₀ _ hfac, Finset.sum_mul] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_pow :
      ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) ^ j =
        ((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (j : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hj_pow, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply]
  field_simp [hfac]

/-- **Theorem 2.10 (second identity, line 825)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$\binom{n + k}{n} B_n^{(k)} = \sum_{j=0}^n \binom{n + k}{n + j} \binom{n + j}{n}
\binom{n - k}{n - j} B_n^{(j)}$. -/
theorem choose_mul_generalized_eq_sum (k : ℤ) (n : ℕ) :
    ((Ring.choose ((n : ℤ) + k) n : ℤ) : ℚ) * Bernoulli.generalized k n =
      ∑ j ∈ Finset.range (n + 1),
        ((Ring.choose ((n : ℤ) + k) (n + j) : ℤ) : ℚ) * (Nat.choose (n + j) n : ℚ) *
          ((Ring.choose ((n : ℤ) - k) (n - j) : ℤ) : ℚ) *
          Bernoulli.generalized (j : ℤ) n := by
  have hu0 : PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
      1 := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  have h := choose_mul_coeff_zpow_eq_sum (PowerSeries.bernoulliPowerSeriesUnit ℚ) hu0 k n
  rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [Finset.sum_mul] at hmul
  have hLHS :
      ((Ring.choose ((n : ℤ) + k) n : ℤ) : ℚ) *
          (Bernoulli.generalized k n / (n.factorial : ℚ)) * (n.factorial : ℚ) =
        ((Ring.choose ((n : ℤ) + k) n : ℤ) : ℚ) * Bernoulli.generalized k n := by
    field_simp [hfac]
  rw [hLHS] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_pow :
      ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) ^ j =
        ((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (j : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hj_pow, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply]
  field_simp [hfac]

private lemma succ_mul_div_factorial_succ_mul_factorial (n : ℕ) (x : ℚ) :
    ((n + 1 : ℕ) : ℚ) * (x / ((n + 1).factorial : ℚ)) * (n.factorial : ℚ) = x := by
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_n1 : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac_n1]
  field_simp [hn1, hn0]

/-- **Theorem 2.11 (first identity, line 832)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$B_{n+1}^{(k)} = k \sum_{i=0}^n \binom{n}{i} B_{i+1} B_{n-i}^{(k-1)}$. -/
theorem generalized_succ_eq_sum_bernoulli (k : ℤ) (n : ℕ) :
    Bernoulli.generalized k (n + 1) =
      (k : ℚ) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * bernoulli (i + 1) * Bernoulli.generalized (k - 1) (n - i) := by
  have h := nsmul_coeff_zpow_eq_sum (PowerSeries.bernoulliPowerSeriesUnit ℚ) k (Nat.succ_pos n)
  rw [Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [succ_mul_div_factorial_succ_mul_factorial] at hmul
  rw [hmul]
  have hreindex :
      (∑ j ∈ Finset.Icc 1 (n + 1),
          (j : ℚ) *
            PowerSeries.coeff j ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) *
            PowerSeries.coeff (n + 1 - j)
              (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (k - 1) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧))) *
          (n.factorial : ℚ) =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℚ) * bernoulli (i + 1) * Bernoulli.generalized (k - 1) (n - i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel i 1⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hin : i ≤ n := by omega
      rw [Nat.add_sub_cancel i 1, Nat.add_sub_add_right, PowerSeries.val_bernoulliPowerSeriesUnit,
        Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
        RingHom.id_apply, Nat.cast_choose ℚ hin]
      simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
        RingHom.id_apply, Nat.factorial_succ i]
      have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      have hi10 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      push_cast
      field_simp [hi0, hni0, hi10]
  rw [mul_assoc, hreindex]

/-- **Theorem 2.11 (repaired second identity, line 836)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$B_{n+1}^{(-k)} = k \sum_{i=0}^n \binom{n}{i} \frac{1}{i + 2} B_{n-i}^{(-k+1)}$
(correcting the exponent typo $-k - 1 \mapsto -k + 1$ in the source). -/
theorem generalized_neg_succ_eq_sum_repaired (k : ℤ) (n : ℕ) :
    Bernoulli.generalized (-k) (n + 1) =
      (k : ℚ) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℚ) * (1 / ((i + 2 : ℕ) : ℚ)) * Bernoulli.generalized (-k + 1) (n - i) := by
  have h := nsmul_coeff_zpow_eq_sum (Bernoulli.expDivXUnit ℚ) k (Nat.succ_pos n)
  conv_lhs at h => rw [show k = -(-k) by ring]
  rw [Bernoulli.coeff_expDivXUnit_neg_zpow, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [succ_mul_div_factorial_succ_mul_factorial] at hmul
  rw [hmul]
  have hreindex :
      (∑ j ∈ Finset.Icc 1 (n + 1),
          (j : ℚ) * PowerSeries.coeff j ((Bernoulli.expDivXUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) *
            PowerSeries.coeff (n + 1 - j)
              (((Bernoulli.expDivXUnit ℚ ^ (k - 1) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧))) *
          (n.factorial : ℚ) =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℚ) * (1 / ((i + 2 : ℕ) : ℚ)) * Bernoulli.generalized (-k + 1) (n - i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro i hi
      have hin : i < n + 1 := Finset.mem_range.mp hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel i 1⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hin : i ≤ n := by omega
      have hpow_eq : k - 1 = -(-k + 1) := by ring
      rw [Nat.add_sub_cancel i 1, Nat.add_sub_add_right, hpow_eq,
        Bernoulli.coeff_expDivXUnit_neg_zpow, Algebra.algebraMap_self, RingHom.id_apply,
        Nat.cast_choose ℚ hin]
      simp only [Bernoulli.val_expDivXUnit, Bernoulli.coeff_expDivX, Algebra.algebraMap_self,
        RingHom.id_apply, Nat.factorial_succ]
      have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      have hi10 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have hi20 : ((i + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (i + 1))
      push_cast
      field_simp [hi0, hni0, hi10, hi20]
      ring
  rw [mul_assoc, hreindex]

/-- Disproof counterexample for the un-repaired second identity of Theorem 2.11
(`main.tex`, line 836) at $k = 2, n = 1$:
$B_2^{(-2)} = \frac{7}{6} \ne \frac{13}{6} = 2 \sum_{i=0}^1 \binom{1}{i} \frac{1}{i+2}
B_{1-i}^{(-3)}$. -/
theorem generalized_neg_two_two_ne_source_recurrence_rhs :
    Bernoulli.generalized (-2) 2 ≠
      (2 : ℚ) * ∑ i ∈ Finset.range 2,
        ((1 : ℕ).choose i : ℚ) * (1 / ((i + 2 : ℕ) : ℚ)) *
          Bernoulli.generalized (-2 - 1) (1 - i) := by
  rw [Bernoulli.generalized_neg_two_two]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self, show (-2 : ℤ) - 1 = -3 by rfl,
    Bernoulli.generalized_one_right, Bernoulli.generalized_zero_right]
  norm_num

/-- Universal refutation of the un-repaired second identity of Theorem 2.11
(`main.tex`, line 836), deduced from the counterexample at
$k = 2, n = 1$ (`generalized_neg_two_two_ne_source_recurrence_rhs`). -/
theorem not_source_generalized_neg_succ_eq_sum :
    ¬ (∀ (k : ℤ) (n : ℕ),
      Bernoulli.generalized (-k) (n + 1) =
        (k : ℚ) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℚ) * (1 / ((i + 2 : ℕ) : ℚ)) *
            Bernoulli.generalized (-k - 1) (n - i)) := by
  intro h
  have h21 := h 2 1
  norm_num only [Int.cast_ofNat, Nat.reduceAdd] at h21
  exact generalized_neg_two_two_ne_source_recurrence_rhs h21

/-- **Theorem 2.12 (first identity, line 852)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$B_{n+1}^{(k)} = \sum_{i=0}^n \bigl(k \binom{n}{i} - \binom{n}{i + 1}\bigr) B_{i+1}
B_{n-i}^{(k)}$. -/
theorem generalized_succ_eq_sum_sub_choose (k : ℤ) (n : ℕ) :
    Bernoulli.generalized k (n + 1) =
      ∑ i ∈ Finset.range (n + 1),
        ((k : ℚ) * (n.choose i : ℚ) - (n.choose (i + 1) : ℚ)) *
          bernoulli (i + 1) * Bernoulli.generalized k (n - i) := by
  have h := nsmul_mul_coeff_zpow_succ_eq_sum (PowerSeries.bernoulliPowerSeriesUnit ℚ) k n
  have hc0 :
      PowerSeries.constantCoeff ((PowerSeries.bernoulliPowerSeriesUnit ℚ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) =
        1 := by
    rw [PowerSeries.val_bernoulliPowerSeriesUnit, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bernoulliPowerSeries]
  rw [hc0, mul_one, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [succ_mul_div_factorial_succ_mul_factorial, Finset.sum_mul] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [PowerSeries.val_bernoulliPowerSeriesUnit, Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow,
    Algebra.algebraMap_self, RingHom.id_apply]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial_succ i]
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hi10 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hch1 : ((n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ))) =
      (n.choose i : ℚ) := by
    rw [Nat.cast_choose ℚ hin]
  have hch2 : ((n - i : ℕ) : ℚ) * (n.factorial : ℚ) /
      (((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ)) =
      (n.choose (i + 1) : ℚ) := by
    by_cases hi1n : i + 1 ≤ n
    · have hfac_ni : ((n - i).factorial : ℚ) =
          ((n - i : ℕ) : ℚ) * ((n - (i + 1)).factorial : ℚ) := by
        have h1 : n - i = (n - (i + 1)) + 1 := by omega
        have h2 : (n - i).factorial = (n - i) * (n - (i + 1)).factorial := by
          conv_lhs => rw [h1]
          rw [Nat.factorial_succ, ← h1]
        exact_mod_cast h2
      have hni10 : ((n - (i + 1)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (i + 1)))
      have hni_pos : ((n - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_i1 : ((i + 1).factorial : ℚ) = ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ i
      rw [Nat.cast_choose ℚ hi1n, hfac_ni, hfac_i1]
      field_simp [hi0, hi10, hni10, hni_pos]
    · have hgt : n < i + 1 := Nat.not_le.mp hi1n
      have hni_eq : n - i = 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, hni_eq]
      simp
  push_cast
  calc
    (((k : ℚ) * ((i : ℚ) + 1) - ((n - i : ℕ) : ℚ)) *
        (bernoulli (i + 1) / (((i : ℚ) + 1) * (i.factorial : ℚ))) *
        (Bernoulli.generalized k (n - i) / ((n - i).factorial : ℚ))) * (n.factorial : ℚ)
      = ((k : ℚ) * ((n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ))) -
          ((n - i : ℕ) : ℚ) * (n.factorial : ℚ) /
            (((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ))) *
          bernoulli (i + 1) * Bernoulli.generalized k (n - i) := by
        push_cast
        field_simp [hi0, hni0, hi10]
    _ = ((k : ℚ) * (n.choose i : ℚ) - (n.choose (i + 1) : ℚ)) *
          bernoulli (i + 1) * Bernoulli.generalized k (n - i) := by
        rw [hch1, hch2]

/-- **Theorem 2.12 (second identity, line 856)**: for every $k \in \mathbb{Z}$ and
$n \in \mathbb{N}$,
$B_{n+1}^{(-k)} = \sum_{i=0}^n \bigl(k \binom{n}{i} - \binom{n}{i + 1}\bigr) \frac{1}{i + 2}
B_{n-i}^{(-k)}$. -/
theorem generalized_neg_succ_eq_sum_sub_choose (k : ℤ) (n : ℕ) :
    Bernoulli.generalized (-k) (n + 1) =
      ∑ i ∈ Finset.range (n + 1),
        ((k : ℚ) * (n.choose i : ℚ) - (n.choose (i + 1) : ℚ)) *
          (1 / ((i + 2 : ℕ) : ℚ)) * Bernoulli.generalized (-k) (n - i) := by
  have h := nsmul_mul_coeff_zpow_succ_eq_sum (Bernoulli.expDivXUnit ℚ) k n
  conv_lhs at h => rw [show k = -(-k) by ring]
  rw [Bernoulli.val_expDivXUnit, Bernoulli.constantCoeff_expDivX, mul_one,
    Bernoulli.coeff_expDivXUnit_neg_zpow, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hmul := congrArg (· * (n.factorial : ℚ)) h
  rw [succ_mul_div_factorial_succ_mul_factorial, Finset.sum_mul] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_lhs => rw [show k = -(-k) by ring]
  rw [Bernoulli.coeff_expDivXUnit_neg_zpow, Algebra.algebraMap_self, RingHom.id_apply]
  simp only [Bernoulli.coeff_expDivX, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ,
    neg_neg]
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hi10 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hi20 : ((i + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (i + 1))
  have hch1 : ((n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ))) =
      (n.choose i : ℚ) := by
    rw [Nat.cast_choose ℚ hin]
  have hch2 : ((n - i : ℕ) : ℚ) * (n.factorial : ℚ) /
      (((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ)) =
      (n.choose (i + 1) : ℚ) := by
    by_cases hi1n : i + 1 ≤ n
    · have hfac_ni : ((n - i).factorial : ℚ) =
          ((n - i : ℕ) : ℚ) * ((n - (i + 1)).factorial : ℚ) := by
        have h1 : n - i = (n - (i + 1)) + 1 := by omega
        have h2 : (n - i).factorial = (n - i) * (n - (i + 1)).factorial := by
          conv_lhs => rw [h1]
          rw [Nat.factorial_succ, ← h1]
        exact_mod_cast h2
      have hni10 : ((n - (i + 1)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (i + 1)))
      have hni_pos : ((n - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_i1 : ((i + 1).factorial : ℚ) = ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ i
      rw [Nat.cast_choose ℚ hi1n, hfac_ni, hfac_i1]
      field_simp [hi0, hi10, hni10, hni_pos]
    · have hgt : n < i + 1 := Nat.not_le.mp hi1n
      have hni_eq : n - i = 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, hni_eq]
      simp
  calc
    (((k : ℚ) * ((i + 1 : ℕ) : ℚ) - ((n - i : ℕ) : ℚ)) *
        (1 / (((i + 1 + 1) * ((i + 1) * i.factorial) : ℕ) : ℚ)) *
        (Bernoulli.generalized (-k) (n - i) / ((n - i).factorial : ℚ))) * (n.factorial : ℚ)
      = ((k : ℚ) * ((n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ))) -
          ((n - i : ℕ) : ℚ) * (n.factorial : ℚ) /
            (((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ))) *
          (1 / ((i + 2 : ℕ) : ℚ)) * Bernoulli.generalized (-k) (n - i) := by
        push_cast
        field_simp [hi0, hni0, hi10, hi20]
        ring
    _ = ((k : ℚ) * (n.choose i : ℚ) - (n.choose (i + 1) : ℚ)) *
          (1 / ((i + 2 : ℕ) : ℚ)) * Bernoulli.generalized (-k) (n - i) := by
        rw [hch1, hch2]

/-- **Theorem 2.13 (`Thm ooo`, line 880)**: for every nonzero $k \in \mathbb{Z}$ and every
$n \ge 1$ (and in fact all $n \in \mathbb{N}$),
$B_n^{(k + 1)} = \left(1 - \frac{n}{k}\right) B_n^{(k)} - n B_{n - 1}^{(k)}$. -/
theorem generalized_succ_order_paper {k : ℤ} (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Bernoulli.generalized (k + 1) n =
      (1 - (n : ℚ) / k) * Bernoulli.generalized k n -
        (n : ℚ) * Bernoulli.generalized k (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Bernoulli.generalized_succ_order hk (m + 1)

/-- **Theorem 2.14 (first identity, generalized Euler convolution, line 928)**: for every
nonzero $k \in \mathbb{Z}$ and every $n \in \mathbb{N}$,
$\sum_{i=0}^n \binom{n}{i} B_i B_{n - i}^{(k)} =
\left(1 - \frac{n}{k}\right) B_n^{(k)} - n B_{n - 1}^{(k)}$. -/
theorem sum_choose_mul_bernoulli_mul_generalized_eq {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℚ) * bernoulli i * Bernoulli.generalized k (n - i) =
      (1 - (n : ℚ) / k) * Bernoulli.generalized k n -
        (n : ℚ) * Bernoulli.generalized k (n - 1) := by
  have hadd := Bernoulli.generalized_add_left 1 k n
  rw [add_comm 1 k, Bernoulli.generalized_succ_order hk n] at hadd
  simp only [Bernoulli.generalized_one_left] at hadd
  exact hadd.symm

/-- **Theorem 2.14 (second identity, truncated generalized Euler convolution, line 932)**:
for every nonzero $k \in \mathbb{Z}$ and every $n \ge 4$,
$\sum_{i=2}^{n-2} \binom{n}{i} B_i B_{n - i}^{(k)} =
-\frac{n}{k} B_n^{(k)} - \frac{1}{2} n B_{n - 1}^{(k)} + \frac{1}{2} k n B_{n - 1} - B_n$. -/
theorem sum_Icc_choose_mul_bernoulli_mul_generalized_eq {k : ℤ} (hk : k ≠ 0) {n : ℕ} (hn : 4 ≤ n) :
    ∑ i ∈ Finset.Icc 2 (n - 2),
      (n.choose i : ℚ) * bernoulli i * Bernoulli.generalized k (n - i) =
      -((n : ℚ) / k) * Bernoulli.generalized k n -
        (1 / 2 : ℚ) * (n : ℚ) * Bernoulli.generalized k (n - 1) +
        (1 / 2 : ℚ) * (k : ℚ) * (n : ℚ) * bernoulli (n - 1) - bernoulli n := by
  have hfull := sum_choose_mul_bernoulli_mul_generalized_eq hk n
  have hsplit_bot :
      Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit_top :
      Finset.Icc 2 n = insert n (insert (n - 1) (Finset.Icc 2 (n - 2))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit_bot, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hsplit_top,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hfull
  have h0 : (n.choose 0 : ℚ) * bernoulli 0 * Bernoulli.generalized k (n - 0) =
      Bernoulli.generalized k n := by
    simp [bernoulli_zero]
  have h1 : (n.choose 1 : ℚ) * bernoulli 1 * Bernoulli.generalized k (n - 1) =
      -(1 / 2 : ℚ) * (n : ℚ) * Bernoulli.generalized k (n - 1) := by
    simp only [Nat.choose_one_right, bernoulli_one]
    ring
  have hn1 : (n.choose (n - 1) : ℚ) * bernoulli (n - 1) *
      Bernoulli.generalized k (n - (n - 1)) =
      -(1 / 2 : ℚ) * (k : ℚ) * (n : ℚ) * bernoulli (n - 1) := by
    have hch : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]
    have hsub : n - (n - 1) = 1 := by omega
    rw [hch, hsub, Bernoulli.generalized_one_right]
    ring
  have hn0 : (n.choose n : ℚ) * bernoulli n * Bernoulli.generalized k (n - n) =
      bernoulli n := by
    simp
  rw [h0, h1, hn1, hn0] at hfull
  linarith

/-- **Classical Euler convolution identity (`eulerr`, line 549)**: for every $n \in \mathbb{N}$,
$\sum_{i=0}^n \binom{n}{i} B_i B_{n - i} = (1 - n) B_n - n B_{n - 1}$, obtained as the $k = 1$
specialization of Theorem 2.14 (`sum_choose_mul_bernoulli_mul_generalized_eq`). -/
theorem sum_choose_mul_bernoulli_mul_bernoulli_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℚ) * bernoulli i * bernoulli (n - i) =
      (1 - (n : ℚ)) * bernoulli n - (n : ℚ) * bernoulli (n - 1) := by
  have h := sum_choose_mul_bernoulli_mul_generalized_eq (k := (1 : ℤ)) (by decide) n
  simp only [Bernoulli.generalized_one_left, Int.cast_one, div_one] at h
  exact h

/-- **Truncated classical Euler convolution identity (line 553)**: for every $n \ge 4$,
$\sum_{i=2}^{n-2} \binom{n}{i} B_i B_{n - i} = -(n + 1) B_n$, obtained as the $k = 1$
specialization of Theorem 2.14 (`sum_Icc_choose_mul_bernoulli_mul_generalized_eq`). -/
theorem sum_Icc_choose_mul_bernoulli_mul_bernoulli_eq {n : ℕ} (hn : 4 ≤ n) :
    ∑ i ∈ Finset.Icc 2 (n - 2),
      (n.choose i : ℚ) * bernoulli i * bernoulli (n - i) =
      -((n : ℚ) + 1) * bernoulli n := by
  have h := sum_Icc_choose_mul_bernoulli_mul_generalized_eq (k := (1 : ℤ)) (by decide) hn
  simp only [Bernoulli.generalized_one_left, Int.cast_one, div_one] at h
  rw [h]
  ring

end Papers.arxiv_2305_06072
