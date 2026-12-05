module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Algebraic
   identities on q-harmonic numbers and q-binomial coefficients", arXiv:2301.13747,
   https://arxiv.org/abs/2301.13747v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13747.ConfluentQBinomial

/-!
# Parametric $q$-Binomial Sums, $q$-Binomial Square Identities, and Parametric $q$-Harmonic Sums

This module formalizes Theorems 2.17, 2.18, and 2.19 from Section 2 of Said Zriaa and Mohammed
Mouçouf, *"Algebraic identities on q-harmonic numbers and q-binomial coefficients"*
(`arXiv:2301.13747v1`).

## Main declarations

* `Papers.arxiv_2301_13747.thm_parametricQBinomial_eval` and
  `Papers.arxiv_2301_13747.thm_parametricQBinomial`: parametric $q$-binomial partial fraction
  identity with parameter $y$ (Theorem 2.17).
* `Papers.arxiv_2301_13747.thm_qBinomialSq_partialFraction`,
  `Papers.arxiv_2301_13747.thm_qBinomialSq_vanishing`,
  `Papers.arxiv_2301_13747.thm_qBinomialSq_shiftedRatio_sum`, and
  `Papers.arxiv_2301_13747.thm_qBinomialSq_alternating_eq`: $y = q$ specialization, vanishing at
  $x = q^l$ ($1 \le l \le n$), shifted-ratio extraction, and $x \to 0$ alternating sum
  (Theorem 2.18 (1)–(4)).
* `Papers.arxiv_2301_13747.thm_paramQHarmonic_qBinomial_sum`: parametric $q$-harmonic difference
  sum identity extending Yan–Wei–Fan (Theorem 2.19).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.13747v1`, Section 2):
* Theorem 2.17: `thm_parametricQBinomial_eval`, `thm_parametricQBinomial`.
* Theorem 2.18, items (1)–(4): `thm_qBinomialSq_partialFraction`,
  `thm_qBinomialSq_vanishing`, `thm_qBinomialSq_shiftedRatio_sum`,
  `thm_qBinomialSq_alternating_eq`.
* Theorem 2.19: `thm_paramQHarmonic_qBinomial_sum`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2301_13747

open Finset
open scoped Polynomial

section Theorem217

private lemma qpow_choose_succ_sub_mul {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (j n : ℕ) :
    q ^ (j + 1).choose 2 * (q ^ (j * n))⁻¹ = q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
  rw [← Nat.cast_mul j n, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]

/-- General evaluation form of **Theorem 2.17** using `Harmonic.polyShiftedRootProd`, valid
for all $y, x \in K$ (including $x = 0$ and roots of $(y; q)_j = 0$) whenever $q \neq 0$,
$q^k \neq 1$ ($1 \le k \le n$), and $1 - x q^j \neq 0$ ($0 \le j \le n$). -/
theorem thm_parametricQBinomial_eval {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {x : K} (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
        TauCeti.qPochhammer (y * q ^ j) q n / (1 - x * q ^ j)) =
      TauCeti.qPochhammer q q n * (Harmonic.polyShiftedRootProd y q n).eval x /
        TauCeti.qPochhammer x q (n + 1) := by
  let Q : K[X] := Harmonic.polyShiftedRootProd y q n
  have hdeg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Harmonic.degree_polyShiftedRootProd]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
  have hcor := cor_qBinomialSimplePolePartialFraction hq0 hqk hdeg hx
  have hrhs :
      (∑ j ∈ Icc 0 n,
        (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (j + 1).choose 2 * Q.eval ((q ^ j)⁻¹) /
          (1 - x * q ^ j)) =
        ∑ j ∈ Icc 0 n,
          (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
            TauCeti.qPochhammer (y * q ^ j) q n / (1 - x * q ^ j) := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hQ : Q.eval ((q ^ j)⁻¹) = (q ^ (j * n))⁻¹ * TauCeti.qPochhammer (y * q ^ j) q n :=
      Harmonic.eval_polyShiftedRootProd_inv_pow y hq0 n j
    rw [hQ, ← qpow_choose_succ_sub_mul hq0 j n]
    ring
  rw [← hrhs, ← hcor]

/-- **Theorem 2.17**: Parametric $q$-binomial partial fraction expansion: for $q \neq 0$,
$q^k \neq 1$ ($1 \le k \le n$), $(y; q)_j \neq 0$ ($0 \le j \le n$), $x \neq 0$, and
$1 - x q^j \neq 0$ ($0 \le j \le n$),
$\sum_{j=0}^n (-1)^j \binom{n}{j}_q q^{\binom{j+1}{2} - j n}
\frac{(y; q)_{n + j}}{(y; q)_j (1 - x q^j)} =
\frac{(q; q)_n (y / x; q)_n x^n}{(x; q)_{n + 1}}$. -/
theorem thm_parametricQBinomial {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    (hyj : ∀ j ∈ Icc 0 n, TauCeti.qPochhammer y q j ≠ 0)
    {x : K} (hx0 : x ≠ 0) (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
        (TauCeti.qPochhammer y q (n + j) / (TauCeti.qPochhammer y q j * (1 - x * q ^ j)))) =
      TauCeti.qPochhammer q q n * TauCeti.qPochhammer (y / x) q n * x ^ n /
        TauCeti.qPochhammer x q (n + 1) := by
  have hmain := thm_parametricQBinomial_eval n y hq0 hqk hx
  rw [Harmonic.eval_polyShiftedRootProd_of_ne_zero y q hx0 n] at hmain
  calc
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
        (TauCeti.qPochhammer y q (n + j) / (TauCeti.qPochhammer y q j * (1 - x * q ^ j))))
      = ∑ j ∈ Icc 0 n,
          (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
            TauCeti.qPochhammer (y * q ^ j) q n / (1 - x * q ^ j) := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [Harmonic.qPochhammer_mul_pow_eq_div n (hyj j hj)]
        field_simp [hyj j hj, hx j hj]
    _ = TauCeti.qPochhammer q q n * (x ^ n * TauCeti.qPochhammer (y / x) q n) /
          TauCeti.qPochhammer x q (n + 1) := hmain
    _ = TauCeti.qPochhammer q q n * TauCeti.qPochhammer (y / x) q n * x ^ n /
          TauCeti.qPochhammer x q (n + 1) := by ring

end Theorem217

section Theorem218

/-- **Theorem 2.18 (`th: jjj`, Part 1)**: Specialization of Theorem 2.17 at $y = q$,
$\sum_{j=0}^n (-1)^j \binom{n}{j}_q \binom{n + j}{j}_q
\frac{q^{\binom{j+1}{2} - j n}}{1 - x q^j} = \frac{x^n (q / x; q)_n}{(x; q)_{n+1}}$. -/
theorem thm_qBinomialSq_partialFraction {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {x : K} (hx0 : x ≠ 0) (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
        (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - x * q ^ j))) =
      x ^ n * TauCeti.qPochhammer (q / x) q n / TauCeti.qPochhammer x q (n + 1) := by
  have hmain := thm_parametricQBinomial_eval n q hq0 hqk hx
  rw [Harmonic.eval_polyShiftedRootProd_of_ne_zero q q hx0 n] at hmain
  have hqn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk
  have hlhs :
      (∑ j ∈ Icc 0 n,
        (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
          TauCeti.qPochhammer (q * q ^ j) q n / (1 - x * q ^ j)) =
        TauCeti.qPochhammer q q n *
          ∑ j ∈ Icc 0 n,
            (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
              (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - x * q ^ j)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hqj_ne : TauCeti.qPochhammer q q j ≠ 0 :=
      Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one (mem_Icc.mp hj).2 hqk
    rw [← pow_succ', Harmonic.qPochhammer_pow_succ_eq n hqj_ne]
    ring
  rw [hlhs] at hmain
  apply mul_left_cancel₀ hqn_ne
  calc
    TauCeti.qPochhammer q q n *
        ∑ j ∈ Icc 0 n,
          (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - x * q ^ j))
      = TauCeti.qPochhammer q q n * (x ^ n * TauCeti.qPochhammer (q / x) q n) /
          TauCeti.qPochhammer x q (n + 1) := hmain
    _ = TauCeti.qPochhammer q q n *
          (x ^ n * TauCeti.qPochhammer (q / x) q n / TauCeti.qPochhammer x q (n + 1)) := by ring

/-- **Theorem 2.18 (`th: jjj`, Part 2)**: Setting $x = q^l$ for $1 \le l \le n$ gives
$\sum_{j=0}^n (-1)^j \binom{n}{j}_q \binom{n + j}{j}_q
\frac{q^{\binom{j+1}{2} - j n}}{1 - q^{j + l}} = 0$. -/
theorem thm_qBinomialSq_vanishing {K : Type*} [Field K] [CharZero K] {n l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 (n + l), q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
        (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - q ^ (j + l)))) = 0 := by
  have hqk_n : ∀ k ∈ Icc 1 n, q ^ k ≠ 1 :=
    fun k hk ↦ hqk k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩)
  have hxl : q ^ l ≠ 0 := pow_ne_zero l hq0
  have hx : ∀ j ∈ Icc 0 n, 1 - q ^ l * q ^ j ≠ 0 := by
    intro j hj
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    rw [← pow_add]
    exact sub_ne_zero.mpr (hqk (l + j) (mem_Icc.mpr ⟨by omega, by omega⟩)).symm
  have hmain := thm_qBinomialSq_partialFraction n hq0 hqk_n hxl hx
  have hzero : TauCeti.qPochhammer (q / q ^ l) q n = 0 := by
    rw [TauCeti.qPochhammer_eq_zero_iff]
    refine ⟨l - 1, by omega, ?_⟩
    have hql_eq : q * q ^ (l - 1) = q ^ l := by
      rw [← pow_succ', Nat.sub_add_cancel hl1]
    calc
      q / q ^ l * q ^ (l - 1) = q * q ^ (l - 1) / q ^ l := by ring
      _ = q ^ l / q ^ l := by rw [hql_eq]
      _ = 1 := div_self hxl
  rw [hzero, mul_zero, zero_div] at hmain
  rw [← hmain]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← pow_add, add_comm j l]

/-- **Theorem 2.18 (`th: jjj`, Part 3)**: Isolating the $j = n$ term from Part 2 for
$1 \le l \le n$ gives
$\sum_{j=0}^{n-1} (-1)^{n + 1 + j} \binom{n}{j}_q \binom{n + j}{j}_q
\frac{1 - q^{n + l}}{1 - q^{j + l}} q^{\binom{j + 1}{2} + n^2 - j n} =
\binom{2n}{n}_q q^{\binom{n + 1}{2}}$. -/
theorem thm_qBinomialSq_shiftedRatio_sum {K : Type*} [Field K] [CharZero K] {n l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 (n + l), q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 (n - 1),
      (-1 : K) ^ (n + 1 + j) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
        ((1 - q ^ (n + l)) / (1 - q ^ (j + l))) *
        q ^ ((j + 1).choose 2 + n ^ 2 - j * n)) =
      QAnalogue.qBinom q (2 * n) n * q ^ (n + 1).choose 2 := by
  have hvan := thm_qBinomialSq_vanishing hl1 hln hq0 hqk
  have hIcc_split : Icc 0 n = insert n (Icc 0 (n - 1)) := by
    ext j; simp only [mem_Icc, zero_le, true_and, mem_insert]; omega
  have hn_notin : n ∉ Icc 0 (n - 1) := by
    simp only [mem_Icc, zero_le, true_and, not_le]; omega
  rw [hIcc_split, sum_insert hn_notin] at hvan
  have hsum_eq := eq_neg_of_add_eq_zero_right hvan
  have hneg :
      -((-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2)) *
          (∑ j ∈ Icc 0 (n - 1),
            (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
              (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - q ^ (j + l)))) =
        (-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2) *
          ((-1 : K) ^ n * QAnalogue.qBinom q n n * QAnalogue.qBinom q (n + n) n *
            (q ^ (((n + 1).choose 2 : ℤ) - (n * n : ℤ)) / (1 - q ^ (n + l)))) := by
    rw [hsum_eq]
    ring
  have hlhs :
      -((-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2)) *
          (∑ j ∈ Icc 0 (n - 1),
            (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
              (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - q ^ (j + l)))) =
        ∑ j ∈ Icc 0 (n - 1),
          (-1 : K) ^ (n + 1 + j) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            ((1 - q ^ (n + l)) / (1 - q ^ (j + l))) *
            q ^ ((j + 1).choose 2 + n ^ 2 - j * n) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - 1 := (mem_Icc.mp hj).2
    have hjn_le : j * n ≤ n ^ 2 := by
      have : j ≤ n := by omega
      nlinarith
    have hexp :
        (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) + ((n ^ 2 : ℕ) : ℤ) =
          (((j + 1).choose 2 + n ^ 2 - j * n : ℕ) : ℤ) := by
      have hle : j * n ≤ (j + 1).choose 2 + n ^ 2 := le_trans hjn_le (Nat.le_add_left _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
      ring
    have hqpow :
        q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) * q ^ (n ^ 2) =
          q ^ ((j + 1).choose 2 + n ^ 2 - j * n) := by
      rw [← zpow_natCast q (n ^ 2), ← zpow_add₀ hq0, hexp, zpow_natCast]
    have hsign : -((-1 : K) ^ n * (-1 : K) ^ j) = (-1 : K) ^ (n + 1 + j) := by
      rw [← pow_add, show n + 1 + j = (n + j) + 1 by omega, pow_succ]
      ring
    calc
      -((-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2)) *
          ((-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - q ^ (j + l))))
        = (-((-1 : K) ^ n * (-1 : K) ^ j)) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            ((1 - q ^ (n + l)) / (1 - q ^ (j + l))) *
            (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) * q ^ (n ^ 2)) := by ring
      _ = _ := by rw [hsign, hqpow]
  have hrhs :
      (-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2) *
          ((-1 : K) ^ n * QAnalogue.qBinom q n n * QAnalogue.qBinom q (n + n) n *
            (q ^ (((n + 1).choose 2 : ℤ) - (n * n : ℤ)) / (1 - q ^ (n + l)))) =
        QAnalogue.qBinom q (2 * n) n * q ^ (n + 1).choose 2 := by
    have h1qnl : 1 - q ^ (n + l) ≠ 0 :=
      sub_ne_zero.mpr (hqk (n + l) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
    have hsign_sq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hqpow_n :
        q ^ (n ^ 2) * q ^ (((n + 1).choose 2 : ℤ) - (n * n : ℤ)) = q ^ (n + 1).choose 2 := by
      have hexp :
          ((n ^ 2 : ℕ) : ℤ) + (((n + 1).choose 2 : ℤ) - (n * n : ℤ)) =
            ((n + 1).choose 2 : ℤ) := by
        push_cast
        ring
      rw [← zpow_natCast q (n ^ 2), ← zpow_add₀ hq0, hexp, zpow_natCast]
    rw [QAnalogue.qBinom_self, mul_one, ← two_mul n]
    calc
      (-1 : K) ^ n * (1 - q ^ (n + l)) * q ^ (n ^ 2) *
          ((-1 : K) ^ n * QAnalogue.qBinom q (2 * n) n *
            (q ^ (((n + 1).choose 2 : ℤ) - (n * n : ℤ)) / (1 - q ^ (n + l))))
        = ((-1 : K) ^ n * (-1 : K) ^ n) * ((1 - q ^ (n + l)) / (1 - q ^ (n + l))) *
            QAnalogue.qBinom q (2 * n) n *
            (q ^ (n ^ 2) * q ^ (((n + 1).choose 2 : ℤ) - (n * n : ℤ))) := by ring
      _ = _ := by rw [hsign_sq, div_self h1qnl, hqpow_n, one_mul, one_mul]
  rw [← hlhs, ← hrhs]
  exact hneg

private lemma prod_range_pow_succ {K : Type*} [CommMonoid K] (q : K) (n : ℕ) :
    (∏ k ∈ range n, q ^ (k + 1)) = q ^ (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [prod_range_succ, ih, hch, pow_add q ((m + 1).choose 2) (m + 1)]

/-- **Theorem 2.18 (`th: jjj`, Part 4)**: Evaluating the polynomial form at $x = 0$ ($x \to 0$)
yields $q^{\binom{n + 1}{2}} = \sum_{j=0}^n (-1)^{n - j} \binom{n}{j}_q \binom{n + j}{j}_q
q^{\binom{j + 1}{2} - j n}$. -/
theorem thm_qBinomialSq_alternating_eq {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    q ^ (n + 1).choose 2 =
      ∑ j ∈ Icc 0 n,
        (-1 : K) ^ (n - j) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
          q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
  have hx0 : ∀ j ∈ Icc 0 n, 1 - (0 : K) * q ^ j ≠ 0 := fun _ _ ↦ by simp
  have hmain := thm_parametricQBinomial_eval n q hq0 hqk hx0
  have hqn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk
  have heval0 :
      (Harmonic.polyShiftedRootProd q q n).eval 0 = (-1 : K) ^ n * q ^ (n + 1).choose 2 := by
    rw [Harmonic.eval_polyShiftedRootProd]
    have hterm : ∀ k ∈ range n, (0 : K) - q * q ^ k = (-1 : K) * q ^ (k + 1) := fun k _ ↦ by
      rw [zero_sub, pow_succ']; ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range, prod_range_pow_succ]
  have hred :
      TauCeti.qPochhammer q q n * ((-1 : K) ^ n * q ^ (n + 1).choose 2) =
        TauCeti.qPochhammer q q n *
          ∑ j ∈ Icc 0 n,
            (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
              q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
    have hrhs :
        (∑ j ∈ Icc 0 n,
          (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) *
            TauCeti.qPochhammer (q * q ^ j) q n / (1 - (0 : K) * q ^ j)) =
          TauCeti.qPochhammer q q n *
            ∑ j ∈ Icc 0 n,
              (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hqj_ne : TauCeti.qPochhammer q q j ≠ 0 :=
        Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one (mem_Icc.mp hj).2 hqk
      rw [zero_mul, sub_zero, div_one, ← pow_succ', Harmonic.qPochhammer_pow_succ_eq n hqj_ne]
      ring
    rw [heval0, TauCeti.qPochhammer_zero_left, div_one] at hmain
    rw [← hrhs, hmain]
  have hcancelled := mul_left_cancel₀ hqn_ne hred
  have hmul_sign :
      (-1 : K) ^ n * ((-1 : K) ^ n * q ^ (n + 1).choose 2) =
        (-1 : K) ^ n *
          ∑ j ∈ Icc 0 n,
            (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
              q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) :=
    congrArg ((-1 : K) ^ n * ·) hcancelled
  have hsign_sq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← mul_assoc, hsign_sq, one_mul, mul_sum] at hmul_sign
  rw [hmul_sign]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  have hsign_nj : (-1 : K) ^ n * (-1 : K) ^ j = (-1 : K) ^ (n - j) := by
    have hj_sq : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : K) ^ n * (-1 : K) ^ j
        = (-1 : K) ^ (n - j + j) * (-1 : K) ^ j := by rw [Nat.sub_add_cancel hjn]
      _ = (-1 : K) ^ (n - j) * ((-1 : K) ^ j * (-1 : K) ^ j) := by rw [pow_add]; ring
      _ = (-1 : K) ^ (n - j) := by rw [hj_sq, mul_one]
  calc
    (-1 : K) ^ n *
        ((-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
          q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)))
      = ((-1 : K) ^ n * (-1 : K) ^ j) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
          q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by ring
    _ = _ := by rw [hsign_nj]

end Theorem218

section Theorem219

/-- **Theorem 2.19 (`thm: hhh`)**: Parametric $q$-harmonic difference sum identity extending
Theorem 5 of Yan–Wei–Fan: for $m, n \in \mathbb{N}$ (in particular $1 \le m \le n$), $q \neq 0$,
$q^k \neq 1$ ($1 \le k \le n$), and $1 - x q^r \neq 0$ ($1 \le r \le m + n$),
$\sum_{j=0}^n (-1)^j \binom{n}{j}_q \binom{n + j}{j}_q q^{\binom{j}{2} - j n}
\bigl(\mathcal{H}_{m+j, q}(x) - \mathcal{H}_{j, q}(x)\bigr) =
(-1)^n q^{\binom{n+1}{2}} \sum_{i=1}^m q^i \frac{(x q^{i-n}; q)_n}{(x q^i; q)_{n+1}}$. -/
theorem thm_paramQHarmonic_qBinomial_sum {K : Type*} [Field K] [CharZero K] (m n : ℕ)
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {x : K} (hx : ∀ r ∈ Icc 1 (m + n), 1 - x * q ^ r ≠ 0) :
    (∑ j ∈ Icc 0 n,
      (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
        q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) *
        (Harmonic.paramQHarmonic (m + j) q x - Harmonic.paramQHarmonic j q x)) =
      (-1 : K) ^ n * q ^ (n + 1).choose 2 *
        ∑ i ∈ Icc 1 m,
          q ^ i * (TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n /
            TauCeti.qPochhammer (x * q ^ i) q (n + 1)) := by
  have hrewrite :
      (∑ j ∈ Icc 0 n,
        (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
          q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) *
          (Harmonic.paramQHarmonic (m + j) q x - Harmonic.paramQHarmonic j q x)) =
        ∑ i ∈ Icc 1 m,
          q ^ i *
            ∑ j ∈ Icc 0 n,
              (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - (x * q ^ i) * q ^ j)) := by
    have hsplit : ∀ j ∈ Icc 0 n,
        (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) *
            (Harmonic.paramQHarmonic (m + j) q x - Harmonic.paramQHarmonic j q x) =
          ∑ i ∈ Icc 1 m,
            q ^ i *
              ((-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) /
                  (1 - (x * q ^ i) * q ^ j))) := by
      intro j _
      rw [Harmonic.paramQHarmonic_add_sub, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hzpow :
          q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) * q ^ j =
            q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
        have hch : (j + 1).choose 2 = j.choose 2 + j := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hexp :
            ((j.choose 2 : ℤ) - (j * n : ℤ)) + (j : ℤ) =
              ((j + 1).choose 2 : ℤ) - (j * n : ℤ) := by
          rw [hch]; push_cast; ring
        rw [← zpow_natCast q j, ← zpow_add₀ hq0, hexp]
      have hqi_add : q ^ (i + j) = q ^ i * q ^ j := pow_add q i j
      rw [hqi_add, mul_assoc x (q ^ i) (q ^ j)]
      calc
        (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) *
            (q ^ i * q ^ j / (1 - x * (q ^ i * q ^ j)))
          = q ^ i *
              ((-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                ((q ^ ((j.choose 2 : ℤ) - (j * n : ℤ)) * q ^ j) /
                  (1 - x * q ^ i * q ^ j))) := by ring
        _ = _ := by rw [hzpow, mul_assoc x (q ^ i) (q ^ j)]
    rw [sum_congr rfl hsplit, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum]
  rw [hrewrite, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have him : 1 ≤ i ∧ i ≤ m := mem_Icc.mp hi
  by_cases hx0 : x = 0
  · subst hx0
    have halt := thm_qBinomialSq_alternating_eq n hq0 hqk
    have hsum0 :
        (∑ j ∈ Icc 0 n,
          (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
            (q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) / (1 - (0 * q ^ i) * q ^ j))) =
          (-1 : K) ^ n * q ^ (n + 1).choose 2 := by
      have hmul :
          (-1 : K) ^ n * q ^ (n + 1).choose 2 =
            ∑ j ∈ Icc 0 n,
              (-1 : K) ^ j * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
        rw [halt, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := (mem_Icc.mp hj).2
        have hj_sq : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - j) = (-1 : K) ^ j := by
          have hn_sq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            (-1 : K) ^ n * (-1 : K) ^ (n - j)
              = (-1 : K) ^ n * (-1 : K) ^ (n - j) * ((-1 : K) ^ j * (-1 : K) ^ j) := by
                rw [hj_sq, mul_one]
            _ = (-1 : K) ^ n * ((-1 : K) ^ (n - j) * (-1 : K) ^ j) * (-1 : K) ^ j := by ring
            _ = ((-1 : K) ^ n * (-1 : K) ^ n) * (-1 : K) ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hjn]
            _ = (-1 : K) ^ j := by rw [hn_sq, one_mul]
        calc
          (-1 : K) ^ n *
              ((-1 : K) ^ (n - j) * QAnalogue.qBinom q n j * QAnalogue.qBinom q (n + j) j *
                q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)))
            = ((-1 : K) ^ n * (-1 : K) ^ (n - j)) * QAnalogue.qBinom q n j *
                QAnalogue.qBinom q (n + j) j * q ^ (((j + 1).choose 2 : ℤ) - (j * n : ℤ)) := by
              ring
          _ = _ := by rw [hsign]
      simp only [zero_mul, sub_zero, div_one]
      exact hmul.symm
    rw [hsum0]
    simp only [zero_mul, TauCeti.qPochhammer_zero_left, div_one, mul_one]
    ring
  · have hxi_ne : x * q ^ i ≠ 0 := mul_ne_zero hx0 (pow_ne_zero i hq0)
    have hxi_den : ∀ j ∈ Icc 0 n, 1 - (x * q ^ i) * q ^ j ≠ 0 := by
      intro j hj
      have hjn : j ≤ n := (mem_Icc.mp hj).2
      rw [mul_assoc, ← pow_add]
      exact hx (i + j) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hpart := thm_qBinomialSq_partialFraction n hq0 hqk hxi_ne hxi_den
    rw [hpart]
    have hrev := Harmonic.qPochhammer_div_mul_pow_eq hx0 hq0 i n
    have hchoose_n : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hx_pow : x ^ n * (x ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n hx0)
    have hq_pow : q ^ (i * n) * q ^ ((n : ℤ) - (i * n : ℤ)) = q ^ n := by
      have hcast : ((i * n : ℕ) : ℤ) = (i : ℤ) * (n : ℤ) := by push_cast; rfl
      rw [← zpow_natCast q (i * n), ← zpow_add₀ hq0]
      have hexp : ((i * n : ℕ) : ℤ) + ((n : ℤ) - (i * n : ℤ)) = (n : ℤ) := by
        rw [hcast]; ring
      rw [hexp, zpow_natCast]
    calc
      q ^ i *
          ((x * q ^ i) ^ n * TauCeti.qPochhammer (q / (x * q ^ i)) q n /
            TauCeti.qPochhammer (x * q ^ i) q (n + 1))
        = q ^ i *
            (x ^ n * q ^ (i * n) *
              ((-1 : K) ^ n * q ^ ((n : ℤ) - (i * n : ℤ)) * (x ^ n)⁻¹ * q ^ n.choose 2 *
                TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n) /
              TauCeti.qPochhammer (x * q ^ i) q (n + 1)) := by
            rw [hrev, mul_pow, ← pow_mul]
      _ = q ^ i *
            ((-1 : K) ^ n * (x ^ n * (x ^ n)⁻¹) *
              (q ^ (i * n) * q ^ ((n : ℤ) - (i * n : ℤ))) * q ^ n.choose 2 *
              TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n /
              TauCeti.qPochhammer (x * q ^ i) q (n + 1)) := by ring
      _ = (-1 : K) ^ n * q ^ (n + 1).choose 2 *
            (q ^ i * (TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n /
              TauCeti.qPochhammer (x * q ^ i) q (n + 1))) := by
            rw [hx_pow, hq_pow, mul_one, hchoose_n, pow_add q (n.choose 2) n]
            ring

end Theorem219

section NonVacuity

/-- Joint non-vacuity check on a non-degenerate object ($m = 2$, $n = 2$, $l = 1$, $q = 2$,
$x = 3$ over $\mathbb{Q}$) confirming that all hypotheses of Theorems 2.17, 2.18, and 2.19
are jointly satisfiable and yield non-trivial rational values. -/
theorem parametricQ_nonvacuity_witness :
    let q : ℚ := 2
    let x : ℚ := 3
    let y : ℚ := 5
    let m : ℕ := 2
    let n : ℕ := 2
    let l : ℕ := 1
    (1 ≤ l ∧ l ≤ n ∧ q ≠ 0 ∧ (∀ k ∈ Icc 1 (n + l), q ^ k ≠ 1) ∧
      (∀ j ∈ Icc 0 n, TauCeti.qPochhammer y q j ≠ 0) ∧
      x ≠ 0 ∧ (∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) ∧
      (∀ r ∈ Icc 1 (m + n), 1 - x * q ^ r ≠ 0)) ∧
      ((-1 : ℚ) ^ n * q ^ (n + 1).choose 2 *
          ∑ i ∈ Icc 1 m,
            q ^ i * (TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n /
              TauCeti.qPochhammer (x * q ^ i) q (n + 1)) =
        -2352 / 59455) := by
  refine ⟨⟨le_rfl, by omega, by norm_num, ?_, ?_, by norm_num, ?_, ?_⟩, ?_⟩
  · intro k hk; rw [mem_Icc] at hk; rcases hk with ⟨_, h2⟩; have : k ≤ 3 := by omega
    interval_cases k <;> norm_num
  · intro j hj; rw [mem_Icc] at hj; rcases hj with ⟨_, h2⟩; have : j ≤ 2 := by omega
    interval_cases j <;> norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
  · intro j hj; rw [mem_Icc] at hj; rcases hj with ⟨_, h2⟩; have : j ≤ 2 := by omega
    interval_cases j <;> norm_num
  · intro r hr; rw [mem_Icc] at hr; rcases hr with ⟨_, h2⟩; have : r ≤ 4 := by omega
    interval_cases r <;> norm_num
  · rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]

end NonVacuity

end Papers.arxiv_2301_13747
