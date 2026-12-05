module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu Liu and Chaoping Xing, "Nonlinear codes with low redundancy",
arXiv:2310.14219 (v1, 2023), https://arxiv.org/abs/2310.14219.
Original paper copyright (c) 2023 Shu Liu and Chaoping Xing, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_14219.Construction
public import Papers.arxiv_2310_14219.Defect

import Mathlib.Tactic.NormNum.Prime

/-!
# Section 3 (Comparisons): Redundancy Bounds, Corollaries, Remarks, and Examples

This module formalizes the comparisons between nonlinear and linear redundancies from Section 3 of
Shu Liu and Chaoping Xing, *"Nonlinear codes with low redundancy"* (`arXiv:2310.14219v1`, lines
434–600):

* Example 3.3 and Tables I–II (`example_3_3_q4_n22_23`, `example_3_3_q4_n24_29`,
  `example_3_3_q4_n30_31`, `example_3_3_item_4_not_prime_87`, `example_3_3_q4_n86_89`,
  `example_3_3_q4_n90_97`, `example_3_3_q3_n122_127`), proving both the Theorem 3.2 upper bounds
  and the exact linear redundancies $r_4^L(n, 3) \in \{4, 5\}$ and $r_3^L(n, 3) = 6$.
* Corollaries 3.4 and 3.5.
* Example 3.6, Table III, and Remark 1 (`example_3_6_q7`, `example_3_6_q8`, `example_3_6_q9_cor`,
  `table_III_q9_bound_discrepancy`, `remark_1_part_1`, `remark_1_part_2`).
* Corollary 3.7, Remark 2, and Example 3.8 conditional on
  `TauCeti.MainMDSConjectureFor F` (`corollary_3_7`, `corollary_3_7_odd_nat`,
  `corollary_3_7_boundary_q17_n19`, `remark_2_nonprime`, `remark_2_nonprime_real`,
  `example_3_8_q13_d5`, `example_3_8_q17_d5`, `example_3_8_q32_d7`).

## Main declarations

* `Papers.arxiv_2310_14219.example_3_3_q4_n22_23`,
  `Papers.arxiv_2310_14219.example_3_3_q4_n24_29`,
  `Papers.arxiv_2310_14219.example_3_3_q4_n30_31`,
  `Papers.arxiv_2310_14219.example_3_3_item_4_not_prime_87`,
  `Papers.arxiv_2310_14219.example_3_3_q4_n86_89`,
  `Papers.arxiv_2310_14219.example_3_3_q4_n90_97`,
  `Papers.arxiv_2310_14219.example_3_3_q3_n122_127`.
* `Papers.arxiv_2310_14219.corollary_3_4_card_lt_nat`,
  `Papers.arxiv_2310_14219.corollary_3_4_card_lt`,
  `Papers.arxiv_2310_14219.corollary_3_4_nat`, `Papers.arxiv_2310_14219.corollary_3_4`.
* `Papers.arxiv_2310_14219.corollary_3_5_card_lt_nat`,
  `Papers.arxiv_2310_14219.corollary_3_5_card_lt`,
  `Papers.arxiv_2310_14219.corollary_3_5_nat`, `Papers.arxiv_2310_14219.corollary_3_5`.
* `Papers.arxiv_2310_14219.example_3_6_q7`, `Papers.arxiv_2310_14219.example_3_6_q8`,
  `Papers.arxiv_2310_14219.example_3_6_q9_cor`,
  `Papers.arxiv_2310_14219.table_III_q9_bound_discrepancy`,
  `Papers.arxiv_2310_14219.remark_1_part_1`, `Papers.arxiv_2310_14219.remark_1_part_2`.
* `Papers.arxiv_2310_14219.mul_pow_lt_pow_of_le_of_prime`,
  `Papers.arxiv_2310_14219.corollary_3_7_nat`, `Papers.arxiv_2310_14219.corollary_3_7`,
  `Papers.arxiv_2310_14219.corollary_3_7_odd_nat`,
  `Papers.arxiv_2310_14219.corollary_3_7_boundary_q17_n19`,
  `Papers.arxiv_2310_14219.remark_2_nonprime`,
  `Papers.arxiv_2310_14219.remark_2_nonprime_real`,
  `Papers.arxiv_2310_14219.example_3_8_q13_d5`, `Papers.arxiv_2310_14219.example_3_8_q17_d5`,
  `Papers.arxiv_2310_14219.example_3_8_q32_d7`.

## Source correspondence

* `main.tex` (Section 3, lines 434–600):
  * Example 3.3 and Tables I–II (lines 434–507): `example_3_3_q4_n22_23`,
    `example_3_3_q4_n24_29`, `example_3_3_q4_n30_31`, `example_3_3_item_4_not_prime_87`,
    `example_3_3_q4_n86_89`, `example_3_3_q4_n90_97`, `example_3_3_q3_n122_127`.
  * Corollaries 3.4 (`\label{cor:3.4}`, lines 510–520) and 3.5
    (`\label{cor:3.5}`, lines 522–532), Example 3.6 (lines 535–563), and
    Remark 1 (lines 566–572): `corollary_3_4_card_lt`, `corollary_3_4`, `corollary_3_5_card_lt`,
    `corollary_3_5`, `example_3_6_q7`, `example_3_6_q8`, `example_3_6_q9_cor`, `remark_1_part_1`,
    `remark_1_part_2`.
  * Corollary 3.7 (`\label{cor:3.7}`, lines 576–584), Remark 2 (lines 586–589),
    and Example 3.8 (lines 591–599): `corollary_3_7`, `corollary_3_7_odd_nat`,
    `remark_2_nonprime`, `remark_2_nonprime_real`, `example_3_8_q13_d5`, `example_3_8_q17_d5`,
    `example_3_8_q32_d7`.

## Formalization Notes

* Example 3.3(i), item 4) (line 452) and Table I (lines 472–473): $\ell = 87 = 3 \times 29$ is
  composite (`example_3_3_item_4_not_prime_87`); the smallest prime $\ell \ge \max\{4, n\}$ for
  $n \in [86, 87]$ is $\ell = 89$, giving $r_4(n, 3) \le \log_4(623) < 5 = r_4^L(n, 3)$
  (`example_3_3_q4_n86_89`).
* Example 3.6, Table III, row $q = 9$ (line 544): lists $92 \le n \le 197$ under Corollary 3.5
  (and Remark 1(2), line 569, writes $n \in [92, 92]$), whereas
  $\lfloor 9^4 / (4 \cdot 9 - 2) \rfloor = 192$ (`table_III_q9_bound_discrepancy`). Remark 1(2)
  (`remark_1_part_2`) with $\ell = 383$ establishes $r_9(n, 3) < 4 = r_9^L(n, 3)$ for all
  $92 \le n \le 383$, including $92 \le n \le 197$.
* Example 3.8(2) (line 595): $n = 19 = q + 2$ for $q = 17$ lies on the boundary of the strict
  bound $q + 2 < n$ of Corollary 3.7 (`corollary_3_7_boundary_q17_n19`); since $q = 17$ is odd,
  `corollary_3_7_odd_nat` covers $n = 19$ (`example_3_8_q17_d5`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset

/-! ### 1. Example 3.3 and Tables I–II -/

section Example33

private lemma logb_lt_nat_of_lt_pow {b : ℝ} (hb : 1 < b) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hlt : x < b ^ k) : Real.logb b x < (k : ℝ) := by
  have h1 : Real.logb b x < Real.logb b (b ^ k) :=
    (Real.strictMonoOn_logb hb).lt_iff_lt hx (hx.trans hlt) |>.mpr hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one hb, mul_one] at h1

private lemma example_3_3_bound {F : Type*} [Field F] [Fintype F] {q n ℓ r : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    (hr : 2 ≤ r)
    (hlo : ∑ i ∈ Finset.range (r - 1), q ^ i < n)
    (hhi : n ≤ ∑ i ∈ Finset.range r, q ^ i)
    {c : ℝ} (hc : ((((3 - 1) * (q - 1) + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (3 - 2)) = c)
    (hc_pos : 0 < c) (hlt : c < (q : ℝ) ^ r) :
    TauCeti.minRedundancy q n 3 ≤ Real.logb q c ∧
      Real.logb q c < (r : ℝ) ∧
      TauCeti.minLinearRedundancy F n 3 = (r : ℝ) ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 := by
  have h1 : TauCeti.minRedundancy q n 3 ≤ Real.logb q c := by
    rw [← hc]
    exact minRedundancy_le_logb_of_prime hq2 le_rfl hℓ hqℓ hnℓ
  have h2 : Real.logb q c < (r : ℝ) := logb_lt_nat_of_lt_pow (by exact_mod_cast hq2) hc_pos hlt
  have h3 : TauCeti.minLinearRedundancy F n 3 = (r : ℝ) :=
    minLinearRedundancy_three_eq hr (by rw [hq]; exact hlo) (by rw [hq]; exact hhi)
  refine ⟨h1, h2, h3, ?_⟩
  rw [hq, h3]
  linarith

/-- **Example 3.3(i), item 3) and Table I (lines 448–451, 462–463)**: for $|F| = 4$, $d = 3$, and
$22 \le n \le 23$, taking $\ell = 23$ gives $r_4(n, 3) \le \log_4(161) < 4 = r_4^L(n, 3)$. -/
theorem example_3_3_q4_n22_23 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4)
    {n : ℕ} (hn1 : 22 ≤ n) (hn2 : n ≤ 23) :
    TauCeti.minRedundancy 4 n 3 ≤ Real.logb 4 161 ∧
      Real.logb 4 161 < 4 ∧
      TauCeti.minLinearRedundancy F n 3 = 4 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 4) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Example 3.3(i), item 2) and Table I (lines 444–445, 464–469)**: for $|F| = 4$, $d = 3$, and
$24 \le n \le 29$, taking $\ell = 29$ gives $r_4(n, 3) \le \log_4(203) < 4 = r_4^L(n, 3)$. -/
theorem example_3_3_q4_n24_29 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4)
    {n : ℕ} (hn1 : 24 ≤ n) (hn2 : n ≤ 29) :
    TauCeti.minRedundancy 4 n 3 ≤ Real.logb 4 203 ∧
      Real.logb 4 203 < 4 ∧
      TauCeti.minLinearRedundancy F n 3 = 4 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 4) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Example 3.3(i), item 1) and Table I (lines 440–441, 470–471)**: for $|F| = 4$, $d = 3$, and
$30 \le n \le 31$, taking $\ell = 31$ gives $r_4(n, 3) \le \log_4(217) < 4 = r_4^L(n, 3)$. -/
theorem example_3_3_q4_n30_31 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4)
    {n : ℕ} (hn1 : 30 ≤ n) (hn2 : n ≤ 31) :
    TauCeti.minRedundancy 4 n 3 ≤ Real.logb 4 217 ∧
      Real.logb 4 217 < 4 ∧
      TauCeti.minLinearRedundancy F n 3 = 4 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 4) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- Erratum witness for Example 3.3(i), item 4) (line 452): $87 = 3 \times 29$ is not prime, and the
smallest prime $\ell \ge \max\{4, n\}$ for $n \in \{86, 87\}$ is $\ell = 89$. -/
theorem example_3_3_item_4_not_prime_87 :
    ¬ Nat.Prime 87 ∧ codePrime 4 86 = 89 ∧ codePrime 4 87 = 89 := by
  have h89 : Nat.Prime 89 := by norm_num
  have hnot : ∀ p, 86 ≤ p → p < 89 → ¬ Nat.Prime p := by
    intro p hp1 hp2
    have : p = 86 ∨ p = 87 ∨ p = 88 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [codePrime_def]
    change leastPrimeGe 86 = 89
    by_contra hne
    exact hnot _ (le_leastPrimeGe 86)
      (lt_of_le_of_ne (leastPrimeGe_le_of_prime h89 (by norm_num)) hne) (prime_leastPrimeGe 86)
  · rw [codePrime_def]
    change leastPrimeGe 87 = 89
    by_contra hne
    exact hnot _ (le_trans (by norm_num) (le_leastPrimeGe 87))
      (lt_of_le_of_ne (leastPrimeGe_le_of_prime h89 (by norm_num)) hne) (prime_leastPrimeGe 87)

/-- **Example 3.3(i), item 4) and Table I (lines 452–454, 472–475)**: for $|F| = 4$, $d = 3$, and
$86 \le n \le 89$, taking the prime $\ell = 89$ gives
$r_4(n, 3) \le \log_4(623) < 5 = r_4^L(n, 3)$. -/
theorem example_3_3_q4_n86_89 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4)
    {n : ℕ} (hn1 : 86 ≤ n) (hn2 : n ≤ 89) :
    TauCeti.minRedundancy 4 n 3 ≤ Real.logb 4 623 ∧
      Real.logb 4 623 < 5 ∧
      TauCeti.minLinearRedundancy F n 3 = 5 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 5) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Example 3.3(i), Table I (lines 476–483)**: for $|F| = 4$, $d = 3$, and $90 \le n \le 97$,
taking $\ell = 97$ gives $r_4(n, 3) \le \log_4(679) < 5 = r_4^L(n, 3)$. -/
theorem example_3_3_q4_n90_97 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 4)
    {n : ℕ} (hn1 : 90 ≤ n) (hn2 : n ≤ 97) :
    TauCeti.minRedundancy 4 n 3 ≤ Real.logb 4 679 ∧
      Real.logb 4 679 < 5 ∧
      TauCeti.minLinearRedundancy F n 3 = 5 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 5) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Example 3.3(ii), Table II (lines 486–499)**: for $|F| = 3$, $d = 3$, and $122 \le n \le 127$,
taking $\ell = 127$ gives $r_3(n, 3) \le \log_3(635) < 6 = r_3^L(n, 3)$. -/
theorem example_3_3_q3_n122_127 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 3)
    {n : ℕ} (hn1 : 122 ≤ n) (hn2 : n ≤ 127) :
    TauCeti.minRedundancy 3 n 3 ≤ Real.logb 3 635 ∧
      Real.logb 3 635 < 6 ∧
      TauCeti.minLinearRedundancy F n 3 = 6 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 6) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

end Example33

/-! ### 2. Corollaries 3.4 & 3.5, Example 3.6 (Table III), and Remark 1 -/

section Corollaries34And35

private lemma pow_sub_lt_maxHammingCodeCard_of_lt {q n d ℓ r : ℕ} (hq : 0 < q) (hd : 3 ≤ d)
    (hrn : r ≤ n) (hℓ : Nat.Prime ℓ) (hqℓ : q ≤ ℓ) (hnℓ : n ≤ ℓ)
    (hden : ((d - 1) * (q - 1) + 1) * ℓ ^ (d - 2) < q ^ r) :
    q ^ (n - r) < TauCeti.maxHammingCodeCard q n d := by
  have hpow_lt : q ^ (n - r) * (((d - 1) * (q - 1) + 1) * ℓ ^ (d - 2)) < q ^ n := by
    calc q ^ (n - r) * (((d - 1) * (q - 1) + 1) * ℓ ^ (d - 2))
        < q ^ (n - r) * q ^ r := Nat.mul_lt_mul_of_pos_left hden (Nat.pow_pos hq)
      _ = q ^ (n - r + r) := (pow_add q (n - r) r).symm
      _ = q ^ n := by rw [Nat.sub_add_cancel hrn]
  exact lt_of_mul_lt_mul_right
    (hpow_lt.trans_le (theorem_3_2_nat hd hℓ hqℓ hnℓ)) (Nat.zero_le _)

private lemma vtModulus_three_mul_codePrime_lt {q n : ℕ} (hq2 : 2 ≤ q) (hn2 : 2 ≤ n)
    (hqn : q ≤ n) :
    ((3 - 1) * (q - 1) + 1) * codePrime q n ^ (3 - 2) < (4 * q - 2) * n := by
  have h1 : (3 - 1) * (q - 1) + 1 = 2 * q - 1 := by omega
  have h2 : (2 * q - 1) * 2 = 4 * q - 2 := by omega
  calc ((3 - 1) * (q - 1) + 1) * codePrime q n ^ (3 - 2)
      = (2 * q - 1) * codePrime q n := by rw [h1, show 3 - 2 = 1 from rfl, pow_one]
    _ < (2 * q - 1) * (2 * n) :=
        Nat.mul_lt_mul_of_pos_left (codePrime_lt_two_mul_right hn2 hqn) (by omega)
    _ = ((2 * q - 1) * 2) * n := (mul_assoc _ 2 n).symm
    _ = (4 * q - 2) * n := by rw [h2]

private lemma mul_le_pow_of_le_div {q n k : ℕ} (hq2 : 2 ≤ q)
    (hn_le : (n : ℝ) ≤ (q : ℝ) ^ k / (4 * (q : ℝ) - 2)) :
    (4 * q - 2) * n ≤ q ^ k := by
  have hq2_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hden_pos : (0 : ℝ) < 4 * (q : ℝ) - 2 := by linarith
  have hmul : (4 * (q : ℝ) - 2) * (n : ℝ) ≤ (q : ℝ) ^ k := by
    rw [mul_comm, ← le_div_iff₀ hden_pos]; exact hn_le
  have hcast : (((4 * q - 2) * n : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_pow]
    exact hmul
  exact_mod_cast hcast

/-- **Equation `\label{eq:3.4.1}` (lines 515–517)**: for any finite field `F` and block length `n`
satisfying `|F| + 2 ≤ n` and `(4 * |F| - 2) * n ≤ |F| ^ 3`,
$$K_q(n, 3) \le q^{n - 3} < A_q(n, 3).$$ -/
theorem corollary_3_4_card_lt_nat {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_ge : Fintype.card F + 2 ≤ n)
    (hn_le : (4 * Fintype.card F - 2) * n ≤ Fintype.card F ^ 3) :
    TauCeti.maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 3) ∧
      Fintype.card F ^ (n - 3) < TauCeti.maxHammingCodeCard (Fintype.card F) n 3 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨TauCeti.maxLinearCodeCard_three_le_pow_sub_three hn_ge, ?_⟩
  exact pow_sub_lt_maxHammingCodeCard_of_lt Fintype.card_pos (by norm_num) (by omega)
    (prime_codePrime _ n) (left_le_codePrime _ n) (right_le_codePrime _ n)
    ((vtModulus_three_mul_codePrime_lt hq2 (by omega) (by omega)).trans_le hn_le)

/-- **Equation `\label{eq:3.4.1}` (lines 515–517)** with the paper's real upper bound
`(n : ℝ) ≤ (|F| : ℝ) ^ 3 / (4 * (|F| : ℝ) - 2)`. -/
theorem corollary_3_4_card_lt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_ge : Fintype.card F + 2 ≤ n)
    (hn_le : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 / (4 * (Fintype.card F : ℝ) - 2)) :
    TauCeti.maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 3) ∧
      Fintype.card F ^ (n - 3) < TauCeti.maxHammingCodeCard (Fintype.card F) n 3 :=
  corollary_3_4_card_lt_nat hn_ge (mul_le_pow_of_le_div Fintype.one_lt_card hn_le)

/-- **Corollary 3.4 (`\label{cor:3.4}`, lines 510–520)** (natural-number bound formulation): for
`|F| + 2 ≤ n` and `(4 * |F| - 2) * n ≤ |F| ^ 3`, `r_q(n, 3) < r_q^L(n, 3)`. -/
theorem corollary_3_4_nat {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_ge : Fintype.card F + 2 ≤ n)
    (hn_le : (4 * Fintype.card F - 2) * n ≤ Fintype.card F ^ 3) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 := by
  obtain ⟨hle, hlt⟩ := corollary_3_4_card_lt_nat hn_ge hn_le
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt (hle.trans_lt hlt)

/-- **Corollary 3.4 (`\label{cor:3.4}`, lines 510–520)**: for any finite field `F` of size
$q = |F|$ and any $n$ with $q + 2 \le n \le \frac{q^3}{4q - 2}$,
$$r_q(n, 3) < r_q^L(n, 3).$$ -/
theorem corollary_3_4 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_ge : Fintype.card F + 2 ≤ n)
    (hn_le : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 / (4 * (Fintype.card F : ℝ) - 2)) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 := by
  obtain ⟨hle, hlt⟩ := corollary_3_4_card_lt hn_ge hn_le
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt (hle.trans_lt hlt)

/-- **Equation `\label{eq:3.5.1}` (lines 527–529)**: for any finite field `F` and block length `n`
satisfying `|F| ^ 2 + |F| + 1 < n` and `(4 * |F| - 2) * n ≤ |F| ^ 4`,
$$K_q(n, 3) \le q^{n - 4} < A_q(n, 3).$$ -/
theorem corollary_3_5_card_lt_nat {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_gt : Fintype.card F ^ 2 + Fintype.card F + 1 < n)
    (hn_le : (4 * Fintype.card F - 2) * n ≤ Fintype.card F ^ 4) :
    TauCeti.maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 4) ∧
      Fintype.card F ^ (n - 4) < TauCeti.maxHammingCodeCard (Fintype.card F) n 3 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqn : Fintype.card F + 4 ≤ n := by nlinarith
  refine ⟨TauCeti.maxLinearCodeCard_three_le_pow_sub_four hn_gt, ?_⟩
  exact pow_sub_lt_maxHammingCodeCard_of_lt Fintype.card_pos (by norm_num) (by omega)
    (prime_codePrime _ n) (left_le_codePrime _ n) (right_le_codePrime _ n)
    ((vtModulus_three_mul_codePrime_lt hq2 (by omega) (by omega)).trans_le hn_le)

/-- **Equation `\label{eq:3.5.1}` (lines 527–529)** with the paper's real upper bound
`(n : ℝ) ≤ (|F| : ℝ) ^ 4 / (4 * (|F| : ℝ) - 2)`. -/
theorem corollary_3_5_card_lt {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_gt : Fintype.card F ^ 2 + Fintype.card F + 1 < n)
    (hn_le : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 4 / (4 * (Fintype.card F : ℝ) - 2)) :
    TauCeti.maxLinearCodeCard F n 3 ≤ Fintype.card F ^ (n - 4) ∧
      Fintype.card F ^ (n - 4) < TauCeti.maxHammingCodeCard (Fintype.card F) n 3 :=
  corollary_3_5_card_lt_nat hn_gt (mul_le_pow_of_le_div Fintype.one_lt_card hn_le)

/-- **Corollary 3.5 (`\label{cor:3.5}`, lines 522–532)** (natural-number bound formulation): for
`|F| ^ 2 + |F| + 1 < n` and `(4 * |F| - 2) * n ≤ |F| ^ 4`, `r_q(n, 3) < r_q^L(n, 3)`. -/
theorem corollary_3_5_nat {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_gt : Fintype.card F ^ 2 + Fintype.card F + 1 < n)
    (hn_le : (4 * Fintype.card F - 2) * n ≤ Fintype.card F ^ 4) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 := by
  obtain ⟨hle, hlt⟩ := corollary_3_5_card_lt_nat hn_gt hn_le
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt (hle.trans_lt hlt)

/-- **Corollary 3.5 (`\label{cor:3.5}`, lines 522–532)**: for any finite field `F` of size
$q = |F|$ and any $n$ with $q^2 + q + 1 < n \le \frac{q^4}{4q - 2}$,
$$r_q(n, 3) < r_q^L(n, 3).$$ -/
theorem corollary_3_5 {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn_gt : Fintype.card F ^ 2 + Fintype.card F + 1 < n)
    (hn_le : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 4 / (4 * (Fintype.card F : ℝ) - 2)) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 := by
  obtain ⟨hle, hlt⟩ := corollary_3_5_card_lt hn_gt hn_le
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt (hle.trans_lt hlt)

/-- **Example 3.6, Table III, row $q = 7$ (line 542)**: when $|F| = 7$, $r_7(n, 3) < r_7^L(n, 3)$
holds for $9 \le n \le 13$ (by Corollary 3.4) and for $58 \le n \le 92$ (by Corollary 3.5). -/
theorem example_3_6_q7 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 7) {n : ℕ}
    (hn : (9 ≤ n ∧ n ≤ 13) ∨ (58 ≤ n ∧ n ≤ 92)) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  hn.elim (fun ⟨_, _⟩ ↦ corollary_3_4_nat (by rw [hq]; omega) (by rw [hq]; omega))
    (fun ⟨_, _⟩ ↦ corollary_3_5_nat (by rw [hq]; omega) (by rw [hq]; omega))

/-- **Example 3.6, Table III, row $q = 8$ (line 543)**: when $|F| = 8$, $r_8(n, 3) < r_8^L(n, 3)$
holds for $10 \le n \le 17$ (by Corollary 3.4) and for $74 \le n \le 136$ (by Corollary 3.5). -/
theorem example_3_6_q8 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 8) {n : ℕ}
    (hn : (10 ≤ n ∧ n ≤ 17) ∨ (74 ≤ n ∧ n ≤ 136)) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  hn.elim (fun ⟨_, _⟩ ↦ corollary_3_4_nat (by rw [hq]; omega) (by rw [hq]; omega))
    (fun ⟨_, _⟩ ↦ corollary_3_5_nat (by rw [hq]; omega) (by rw [hq]; omega))

/-- **Example 3.6, Table III, row $q = 9$ (line 544)** via Corollaries 3.4 and 3.5: when
$|F| = 9$, $r_9(n, 3) < r_9^L(n, 3)$ follows from Corollary 3.4 for $11 \le n \le 21$ and from
Corollary 3.5 for $92 \le n \le 192$. -/
theorem example_3_6_q9_cor {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 9) {n : ℕ}
    (hn : (11 ≤ n ∧ n ≤ 21) ∨ (92 ≤ n ∧ n ≤ 192)) :
    TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  hn.elim (fun ⟨_, _⟩ ↦ corollary_3_4_nat (by rw [hq]; omega) (by rw [hq]; omega))
    (fun ⟨_, _⟩ ↦ corollary_3_5_nat (by rw [hq]; omega) (by rw [hq]; omega))

/-- Erratum witness for Table III, row $q = 9$ (line 544):
$\lfloor 9^4 / (4 \cdot 9 - 2) \rfloor = 192$, so $n \in [193, 197]$ exceeds the hypothesis
$n \le q^4 / (4q - 2)$ of Corollary 3.5 (though $r_9(n, 3) < r_9^L(n, 3)$ still holds on
$[92, 197] \subseteq [92, 383]$ by Remark 1(2)). -/
theorem table_III_q9_bound_discrepancy :
    9 ^ 4 / (4 * 9 - 2) = 192 ∧
      ∀ n ∈ Finset.Icc (193 : ℕ) 197, ¬ ((n : ℝ) ≤ (9 : ℝ) ^ 4 / (4 * (9 : ℝ) - 2)) := by
  refine ⟨by norm_num, fun n hn hle ↦ ?_⟩
  rw [Finset.mem_Icc] at hn
  have hn_real : (193 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  linarith

/-- **Remark 1(1) (line 568)**: when $|F| = 9$ and $11 \le n \le 41$, applying Theorem 3.2 directly
with the prime $\ell = 41$ yields
$r_9(n, 3) \le \log_9(17 \times 41) < 3 = r_9^L(n, 3)$. -/
theorem remark_1_part_1 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 9) {n : ℕ}
    (hn1 : 11 ≤ n) (hn2 : n ≤ 41) :
    TauCeti.minRedundancy 9 n 3 ≤ Real.logb 9 (17 * 41) ∧
      Real.logb 9 (17 * 41) < 3 ∧
      TauCeti.minLinearRedundancy F n 3 = 3 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 3) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Remark 1(2) (line 569)**: when $|F| = 9$ and $92 \le n \le 383$, applying Theorem 3.2 directly
with the prime $\ell = 383$ yields
$r_9(n, 3) \le \log_9(17 \times 383) < 4 = r_9^L(n, 3)$ (covering in particular all
$92 \le n \le 197$ from Table III). -/
theorem remark_1_part_2 {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 9) {n : ℕ}
    (hn1 : 92 ≤ n) (hn2 : n ≤ 383) :
    TauCeti.minRedundancy 9 n 3 ≤ Real.logb 9 (17 * 383) ∧
      Real.logb 9 (17 * 383) < 4 ∧
      TauCeti.minLinearRedundancy F n 3 = 4 ∧
      TauCeti.minRedundancy (Fintype.card F) n 3 < TauCeti.minLinearRedundancy F n 3 :=
  example_3_3_bound hq (by norm_num) (by norm_num) (by norm_num) hn2 (r := 4) (by norm_num)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num [Finset.sum_range_succ]; omega)
    (by norm_num) (by norm_num) (by norm_num)

end Corollaries34And35

/-! ### 3. Corollary 3.7, Remark 2, and Example 3.8 (Conditional on the Main MDS Conjecture) -/

section Corollary37AndExample38

/-- Strict inequality in Equation `\label{eq:z}` (line 581): when `n` is a prime with
`|F| + 2 < n` and `3 ≤ d`, `((d - 1)(|F| - 1) + 1) * n ^ (d - 2)` is divisible by the prime
`n > |F|`, hence cannot equal `|F| ^ d`; consequently
`((d - 1)(|F| - 1) + 1) * n ^ (d - 2) ≤ |F| ^ d` implies strict inequality. -/
theorem mul_pow_lt_pow_of_le_of_prime {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hn_gt : Fintype.card F + 2 < n) (hd3 : 3 ≤ d)
    (hle : ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) ≤ Fintype.card F ^ d) :
    ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) < Fintype.card F ^ d := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdvd_lhs : n ∣ ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) :=
    dvd_mul_of_dvd_right (dvd_pow_self n (by omega)) _
  rw [heq] at hdvd_lhs
  have hle_q : n ≤ Fintype.card F :=
    Nat.le_of_dvd Fintype.card_pos (hn_prime.dvd_of_dvd_pow hdvd_lhs)
  omega

/-- **Corollary 3.7 (`\label{cor:3.7}`, lines 576–584)** (natural-number bound formulation): if `n`
is prime, `MainMDSConjectureFor F` holds, `|F| + 2 < n`,
`((d - 1)(|F| - 1) + 1) * n ^ (d - 2) ≤ |F| ^ d`, and `3 ≤ d ≤ n - 2`, then
`r_q(n, d) < r_q^L(n, d)`. -/
theorem corollary_3_7_nat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hmds : TauCeti.MainMDSConjectureFor F)
    (hn_gt : Fintype.card F + 2 < n)
    (hn_le : ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) ≤ Fintype.card F ^ d)
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.minRedundancy (Fintype.card F) n d < TauCeti.minLinearRedundancy F n d := by
  have hA_gt := pow_sub_lt_maxHammingCodeCard_of_lt Fintype.card_pos hd3 (by omega) hn_prime
    (by omega) le_rfl (mul_pow_lt_pow_of_le_of_prime hn_prime hn_gt hd3 hn_le)
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt
    ((hmds.maxLinearCodeCard_le_pow_sub hn_gt hd3 hdn).trans_lt hA_gt)

/-- **Corollary 3.7 (`\label{cor:3.7}`, lines 576–584)**: let $q = |F|$ be a prime power and $n$ be
a prime. If the Main MDS Conjecture holds for $q$-ary MDS codes (`TauCeti.MainMDSConjectureFor F`),
then for any prime $n$ satisfying
$$q + 2 < n \le \left(\frac{q^d}{(d - 1)(q - 1) + 1}\right)^{1 / (d - 2)}$$
and any integer $3 \le d \le n - 2$,
$$r_q(n, d) < r_q^L(n, d).$$ -/
theorem corollary_3_7 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hmds : TauCeti.MainMDSConjectureFor F)
    (hn_gt : Fintype.card F + 2 < n)
    (hn_le :
      (n : ℝ) ≤
        ((Fintype.card F : ℝ) ^ d /
          (((d - 1) * (Fintype.card F - 1) + 1 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)))
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.minRedundancy (Fintype.card F) n d < TauCeti.minLinearRedundancy F n d := by
  let A : ℝ := (Fintype.card F : ℝ) ^ d
  let B : ℝ := (((d - 1) * (Fintype.card F - 1) + 1 : ℕ) : ℝ)
  have hB_pos : 0 < B := by positivity
  have hdiv_nonneg : 0 ≤ A / B := div_nonneg (by positivity) hB_pos.le
  have hd2_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le (d - 2)
  rw [← Real.rpow_natCast ((A / B) ^ (1 / ((d - 2 : ℕ) : ℝ))) (d - 2),
    ← Real.rpow_mul hdiv_nonneg, one_div_mul_cancel hd2_ne, Real.rpow_one,
    le_div_iff₀ hB_pos, mul_comm] at hpow
  dsimp only [A, B] at hpow
  exact corollary_3_7_nat hn_prime hmds hn_gt (by exact_mod_cast hpow) hd3 hdn

/-- **Remark 2 (lines 586–589)** (natural-number formulation): for arbitrary (not necessarily
prime) block length `n` with `|F| + 2 < n`, `3 ≤ d ≤ n - 2`, and
`((d - 1)(|F| - 1) + 1) * (2 * n) ^ (d - 2) ≤ |F| ^ d`, replacing `n` by `2 * n` via Bertrand's
postulate (`codePrime |F| n < 2 * n`) shows that `MainMDSConjectureFor F` implies
`r_q(n, d) < r_q^L(n, d)`. -/
theorem remark_2_nonprime {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hmds : TauCeti.MainMDSConjectureFor F) (hn_gt : Fintype.card F + 2 < n)
    (hn_le : ((d - 1) * (Fintype.card F - 1) + 1) * (2 * n) ^ (d - 2) ≤ Fintype.card F ^ d)
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.minRedundancy (Fintype.card F) n d < TauCeti.minLinearRedundancy F n d := by
  have hℓ_lt : codePrime (Fintype.card F) n < 2 * n :=
    codePrime_lt_two_mul_right (by omega) (by omega)
  have hden_lt :
      ((d - 1) * (Fintype.card F - 1) + 1) * codePrime (Fintype.card F) n ^ (d - 2) <
        Fintype.card F ^ d :=
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hℓ_lt (by omega))
      (Nat.succ_pos _)).trans_le hn_le
  have hA_gt := pow_sub_lt_maxHammingCodeCard_of_lt Fintype.card_pos hd3 (by omega)
    (prime_codePrime _ n) (left_le_codePrime _ n) (right_le_codePrime _ n) hden_lt
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt
    ((hmds.maxLinearCodeCard_le_pow_sub hn_gt hd3 hdn).trans_lt hA_gt)

/-- **Remark 2 (lines 586–589)** (real-power formulation matching Corollary 3.7 with `2 * n` in
place of `n`). -/
theorem remark_2_nonprime_real {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hmds : TauCeti.MainMDSConjectureFor F) (hn_gt : Fintype.card F + 2 < n)
    (hn_le :
      (2 * (n : ℝ)) ≤
        ((Fintype.card F : ℝ) ^ d /
          (((d - 1) * (Fintype.card F - 1) + 1 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)))
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.minRedundancy (Fintype.card F) n d < TauCeti.minLinearRedundancy F n d := by
  let A : ℝ := (Fintype.card F : ℝ) ^ d
  let B : ℝ := (((d - 1) * (Fintype.card F - 1) + 1 : ℕ) : ℝ)
  have hB_pos : 0 < B := by positivity
  have hdiv_nonneg : 0 ≤ A / B := div_nonneg (by positivity) hB_pos.le
  have hd2_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)) hn_le (d - 2)
  rw [← Real.rpow_natCast ((A / B) ^ (1 / ((d - 2 : ℕ) : ℝ))) (d - 2),
    ← Real.rpow_mul hdiv_nonneg, one_div_mul_cancel hd2_ne, Real.rpow_one,
    le_div_iff₀ hB_pos, mul_comm] at hpow
  dsimp only [A, B] at hpow
  have hnat : ((d - 1) * (Fintype.card F - 1) + 1) * (2 * n) ^ (d - 2) ≤ Fintype.card F ^ d := by
    exact_mod_cast hpow
  exact remark_2_nonprime hmds hn_gt hnat hd3 hdn

private lemma maxLinearCodeDim_le_sub_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hmds : TauCeti.MainMDSConjectureFor F) (hodd : ¬ 2 ∣ Fintype.card F)
    (hn_gt : Fintype.card F + 1 < n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.maxLinearCodeDim F n d ≤ n - d := by
  refine TauCeti.maxLinearCodeDim_le_iff.mpr fun C hC ↦ ?_
  by_cases hbot : C = ⊥
  · subst hbot; simp
  · have hne_add : C.toAddSubgroup ≠ ⊥ := fun h0 ↦ hbot (Submodule.toAddSubgroup_injective h0)
    obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne_add
    have hnt : (C : Set (Fin n → F)).Nontrivial := ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    have hd_le : d ≤ (C : Set (Fin n → F)).hammingMinDist :=
      (Set.le_hammingMinDist_iff hnt).mpr hC
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot
    rw [Fintype.card_fin] at hsing
    by_contra hgt
    have hMDS : TauCeti.IsMDS C := by
      rw [TauCeti.isMDS_iff_of_ne_bot hbot, Fintype.card_fin]; omega
    have hlen := hmds n C hMDS (by omega) (by omega)
    simp only [TauCeti.mdsConjectureBound_def, hodd, false_and, ↓reduceIte] at hlen
    omega

/-- When `¬ 2 ∣ |F|`, `mdsConjectureBound |F| k = |F| + 1`, so `MainMDSConjectureFor F` implies
`r_q(n, d) < r_q^L(n, d)` under the weaker lower bound `|F| + 1 < n` (including `n = |F| + 2`,
as used in Example 3.8(2) for $q = 17, n = 19$). -/
theorem corollary_3_7_odd_nat {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hmds : TauCeti.MainMDSConjectureFor F)
    (hodd : ¬ 2 ∣ Fintype.card F) (hn_gt : Fintype.card F + 1 < n)
    (hn_le : ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) ≤ Fintype.card F ^ d)
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 2) :
    TauCeti.minRedundancy (Fintype.card F) n d < TauCeti.minLinearRedundancy F n d := by
  have hlt : ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) < Fintype.card F ^ d := by
    refine lt_of_le_of_ne hn_le fun heq ↦ ?_
    have hdvd_lhs : n ∣ ((d - 1) * (Fintype.card F - 1) + 1) * n ^ (d - 2) :=
      dvd_mul_of_dvd_right (dvd_pow_self n (by omega)) _
    rw [heq] at hdvd_lhs
    have hle_q : n ≤ Fintype.card F :=
      Nat.le_of_dvd Fintype.card_pos (hn_prime.dvd_of_dvd_pow hdvd_lhs)
    omega
  have hA_gt := pow_sub_lt_maxHammingCodeCard_of_lt Fintype.card_pos hd3 (by omega) hn_prime
    (by omega) le_rfl hlt
  have hK_le : TauCeti.maxLinearCodeCard F n d ≤ Fintype.card F ^ (n - d) := by
    rw [TauCeti.maxLinearCodeCard_eq_pow_maxLinearCodeDim]
    exact Nat.pow_le_pow_right Fintype.card_pos
      (maxLinearCodeDim_le_sub_of_odd hmds hodd hn_gt hd3 hdn)
  exact TauCeti.minRedundancy_lt_minLinearRedundancy_of_lt (hK_le.trans_lt hA_gt)

/-- Erratum witness for Corollary 3.7 and Example 3.8(2) (lines 576–578, 595): for $q = 17$,
$n = 19$ lies on the boundary of $q + 2 < n$, while $q = 17$ is odd and satisfies $q + 1 < 19$. -/
theorem corollary_3_7_boundary_q17_n19 :
    ¬ (17 + 2 < 19) ∧ ¬ (2 ∣ 17) ∧ 17 + 1 < 19 := by
  decide

private lemma d_le_minLinearRedundancy_of_dim_le {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (hdn : d ≤ n) (hdim : TauCeti.maxLinearCodeDim F n d ≤ n - d) :
    (d : ℝ) ≤ TauCeti.minLinearRedundancy F n d := by
  rw [TauCeti.minLinearRedundancy_eq_sub_maxLinearCodeDim]
  have hcast : (TauCeti.maxLinearCodeDim F n d : ℝ) ≤ ((n - d : ℕ) : ℝ) := by exact_mod_cast hdim
  rw [Nat.cast_sub hdn] at hcast
  linarith

/-- **Example 3.8(1) (line 594)**: for $|F| = 13$, $d = 5$, and $n \in \{17, 19\}$, under
`MainMDSConjectureFor F`, $r_{13}(n, 5) \le \log_{13}(49 n^3) < 5 \le r_{13}^L(n, 5)$. -/
theorem example_3_8_q13_d5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 13) (hmds : TauCeti.MainMDSConjectureFor F) {n : ℕ}
    (hn : n ∈ ({17, 19} : Finset ℕ)) :
    TauCeti.minRedundancy 13 n 5 ≤ Real.logb 13 (49 * (n : ℝ) ^ 3) ∧
      Real.logb 13 (49 * (n : ℝ) ^ 3) < 5 ∧
      (5 : ℝ) ≤ TauCeti.minLinearRedundancy F n 5 ∧
      TauCeti.minRedundancy (Fintype.card F) n 5 < TauCeti.minLinearRedundancy F n 5 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · have h1 : TauCeti.minRedundancy 13 17 5 ≤ Real.logb 13 (49 * (17 : ℝ) ^ 3) := by
      simpa using minRedundancy_le_logb_of_prime (q := 13) (n := 17) (d := 5) (ℓ := 17)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 13 (49 * (17 : ℝ) ^ 3) < 5 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 5) (by norm_num)
    have h3 : (5 : ℝ) ≤ TauCeti.minLinearRedundancy F 17 5 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩
  · have h1 : TauCeti.minRedundancy 13 19 5 ≤ Real.logb 13 (49 * (19 : ℝ) ^ 3) := by
      simpa using minRedundancy_le_logb_of_prime (q := 13) (n := 19) (d := 5) (ℓ := 19)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 13 (49 * (19 : ℝ) ^ 3) < 5 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 5) (by norm_num)
    have h3 : (5 : ℝ) ≤ TauCeti.minLinearRedundancy F 19 5 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩

/-- **Example 3.8(2) (line 595)**: for $|F| = 17$, $d = 5$, and $n \in \{19, 23\}$, under
`MainMDSConjectureFor F`, $r_{17}(n, 5) \le \log_{17}(65 n^3) < 5 \le r_{17}^L(n, 5)$. -/
theorem example_3_8_q17_d5 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 17) (hmds : TauCeti.MainMDSConjectureFor F) {n : ℕ}
    (hn : n ∈ ({19, 23} : Finset ℕ)) :
    TauCeti.minRedundancy 17 n 5 ≤ Real.logb 17 (65 * (n : ℝ) ^ 3) ∧
      Real.logb 17 (65 * (n : ℝ) ^ 3) < 5 ∧
      (5 : ℝ) ≤ TauCeti.minLinearRedundancy F n 5 ∧
      TauCeti.minRedundancy (Fintype.card F) n 5 < TauCeti.minLinearRedundancy F n 5 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · have h1 : TauCeti.minRedundancy 17 19 5 ≤ Real.logb 17 (65 * (19 : ℝ) ^ 3) := by
      simpa using minRedundancy_le_logb_of_prime (q := 17) (n := 19) (d := 5) (ℓ := 19)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 17 (65 * (19 : ℝ) ^ 3) < 5 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 5) (by norm_num)
    have h3 : (5 : ℝ) ≤ TauCeti.minLinearRedundancy F 19 5 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (maxLinearCodeDim_le_sub_of_odd hmds (by rw [hq]; norm_num) (by rw [hq]; norm_num)
          (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩
  · have h1 : TauCeti.minRedundancy 17 23 5 ≤ Real.logb 17 (65 * (23 : ℝ) ^ 3) := by
      simpa using minRedundancy_le_logb_of_prime (q := 17) (n := 23) (d := 5) (ℓ := 23)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 17 (65 * (23 : ℝ) ^ 3) < 5 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 5) (by norm_num)
    have h3 : (5 : ℝ) ≤ TauCeti.minLinearRedundancy F 23 5 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩

/-- **Example 3.8(3) (line 596)**: for $|F| = 32$, $d = 7$, and $n \in \{37, 41, 43\}$, under
`MainMDSConjectureFor F`, $r_{32}(n, 7) \le \log_{32}(187 n^5) < 7 \le r_{32}^L(n, 7)$. -/
theorem example_3_8_q32_d7 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 32) (hmds : TauCeti.MainMDSConjectureFor F) {n : ℕ}
    (hn : n ∈ ({37, 41, 43} : Finset ℕ)) :
    TauCeti.minRedundancy 32 n 7 ≤ Real.logb 32 (187 * (n : ℝ) ^ 5) ∧
      Real.logb 32 (187 * (n : ℝ) ^ 5) < 7 ∧
      (7 : ℝ) ≤ TauCeti.minLinearRedundancy F n 7 ∧
      TauCeti.minRedundancy (Fintype.card F) n 7 < TauCeti.minLinearRedundancy F n 7 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · have h1 : TauCeti.minRedundancy 32 37 7 ≤ Real.logb 32 (187 * (37 : ℝ) ^ 5) := by
      simpa using minRedundancy_le_logb_of_prime (q := 32) (n := 37) (d := 7) (ℓ := 37)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 32 (187 * (37 : ℝ) ^ 5) < 7 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 7) (by norm_num)
    have h3 : (7 : ℝ) ≤ TauCeti.minLinearRedundancy F 37 7 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩
  · have h1 : TauCeti.minRedundancy 32 41 7 ≤ Real.logb 32 (187 * (41 : ℝ) ^ 5) := by
      simpa using minRedundancy_le_logb_of_prime (q := 32) (n := 41) (d := 7) (ℓ := 41)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 32 (187 * (41 : ℝ) ^ 5) < 7 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 7) (by norm_num)
    have h3 : (7 : ℝ) ≤ TauCeti.minLinearRedundancy F 41 7 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩
  · have h1 : TauCeti.minRedundancy 32 43 7 ≤ Real.logb 32 (187 * (43 : ℝ) ^ 5) := by
      simpa using minRedundancy_le_logb_of_prime (q := 32) (n := 43) (d := 7) (ℓ := 43)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have h2 : Real.logb 32 (187 * (43 : ℝ) ^ 5) < 7 :=
      logb_lt_nat_of_lt_pow (by norm_num) (by norm_num) (k := 7) (by norm_num)
    have h3 : (7 : ℝ) ≤ TauCeti.minLinearRedundancy F 43 7 :=
      d_le_minLinearRedundancy_of_dim_le (by norm_num)
        (hmds.maxLinearCodeDim_le_sub (by rw [hq]; norm_num) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, by rw [hq]; linarith⟩

end Corollary37AndExample38

end Papers.arxiv_2310_14219
