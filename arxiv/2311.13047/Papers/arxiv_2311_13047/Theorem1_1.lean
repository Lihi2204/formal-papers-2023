module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2311_13047.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2311_13047.Sec3Bounds
import Papers.arxiv_2311_13047.Theorem1_2
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# Full Statements of Lemma 3.1 and Theorem 1.1

This module proves the complete statement of Lemma `\label{lem3.1}` (`main.tex:276–279`) for all
$s \ge 0$, and the full statement of Theorem `\label{1.1}` (`main.tex:58–64`) for all $k \ge 2$
and $n \ge k + 1$, combining `Sec3Bounds` (the case $P(L_n^{(k)}) \ge 8$) and `Theorem1_2`
(the case $P(L_n^{(k)}) \le 7$, where $n \le 15$).

## Main declarations

- `Papers.arxiv_2311_13047.lemma3_1`: Lemma `\label{lem3.1}` (`main.tex:276–279`) for all
  $s \ge 0$.
- `Papers.arxiv_2311_13047.theorem1_1_nat`: Theorem `\label{1.1}` for natural numbers
  $n \ge k + 1$.
- `Papers.arxiv_2311_13047.theorem1_1`: Theorem `\label{1.1}` (`main.tex:58–64`) for integer
  indices $n \ge k + 1$.

## Source correspondence

- Lemma `\label{lem3.1}` (`main.tex:276–279`): `lemma3_1`.
- Theorem `\label{1.1}` (`main.tex:58–64`): `theorem1_1_nat`, `theorem1_1`.
-/

public section

open Finset

namespace Papers.arxiv_2311_13047

/-- Lemma `\label{lem3.1}` (`main.tex:276–279`) for all $s \in \mathbb{N}$: if $k \ge 2$,
$n \ge k + 1$, and $L_n^{(k)} = \prod_{i=0}^{s-1} p_{i+1}^{\beta_i}$, then
$$\log n < 35 s \log s + 3 s \log k + 3 \log(12 s + k).$$ -/
theorem lemma3_1 {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    Real.log n < 35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log k +
      3 * Real.log (12 * (s : ℝ) + k) := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with rfl | rfl | hs
  · have hge4 := genLucasNat_ge_four hk hn
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hfact
    omega
  · have hpow2 : genLucasNat k n = 2 ^ β 0 := by
      simpa using hfact
    have hp2 : largestPrimeFactorNat (genLucasNat k n) ≤ 7 := by
      rw [largestPrimeFactorNat_le_iff (by rw [hpow2]; positivity) (by decide)]
      intro p hp hd
      rw [hpow2] at hd
      exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow hd)).le.trans (by decide)
    have hn15 : n ≤ 15 := seven_smooth_n_le_fifteen hk hn hp2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlogn_le : Real.log n ≤ Real.log 15 :=
      Real.log_le_log hn_pos (by exact_mod_cast hn15)
    have h15_lt : Real.log 15 < 3 * Real.log 2 + 3 * Real.log 14 := by
      have hid : 3 * Real.log 2 + 3 * Real.log 14 =
          Real.log ((2 : ℝ) ^ (3 : ℕ) * (14 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      rw [hid]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hlogk_le : Real.log 2 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hlog14_le : Real.log 14 ≤ Real.log (12 + (k : ℝ)) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 14 ≤ 12 + k))
    simp only [Nat.cast_one, mul_one, Real.log_one, mul_zero, zero_add]
    linarith
  · exact lemma3_1_of_two_le hk hn hs β hfact

/-- Theorem `\label{1.1}` (`main.tex:58–64`) in natural-number index form: for all $k \ge 2$ and
$n \ge k + 1$,
$$\frac{1}{86} \log \log n < P(L_n^{(k)}).$$ -/
theorem theorem1_1_nat {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (1 / 86 : ℝ) * Real.log (Real.log (n : ℝ)) <
      (largestPrimeFactor (genLucas k (n : ℤ)) : ℝ) := by
  by_cases hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7
  · have hn15 : n ≤ 15 := seven_smooth_n_le_fifteen hk hn hp
    have hge4 := genLucasNat_ge_four hk hn
    have hp2 : 2 ≤ largestPrimeFactorNat (genLucasNat k n) :=
      (largestPrimeFactorNat_prime (by omega : 2 ≤ genLucasNat k n)).two_le
    have hlpf_ge2 : (2 : ℝ) ≤ (largestPrimeFactor (genLucas k (n : ℤ)) : ℝ) := by
      have heq :
          largestPrimeFactor (genLucas k (n : ℤ)) = largestPrimeFactorNat (genLucasNat k n) := by
        rw [genLucas_natCast]
        rfl
      rw [heq]
      exact_mod_cast hp2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_le : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_lt3 : Real.log (n : ℝ) < 3 := by
      have he3 : (15 : ℝ) < Real.exp 3 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow3 : (2.7 : ℝ) ^ (3 : ℕ) ≤ Real.exp 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he1 3
        linarith [show (15 : ℝ) < (2.7 : ℝ) ^ (3 : ℕ) by norm_num]
      exact (Real.log_le_log hn_pos hn_le).trans_lt
        ((Real.log_lt_iff_lt_exp (by norm_num)).mpr he3)
    have hloglogn_lt3 : Real.log (Real.log (n : ℝ)) < 3 := by
      have h1 := Real.log_le_sub_one_of_pos hlogn_pos
      linarith
    linarith
  · exact theorem1_1_of_eight_le_lpf hk hn (by omega)

/-- Theorem `\label{1.1}` (`main.tex:58–64`): for all $k \ge 2$ and $n \ge k + 1$,
$$\frac{1}{86} \log \log n < P(L_n^{(k)}).$$ -/
theorem theorem1_1 {k : ℕ} {n : ℤ} (hk : 2 ≤ k) (hn : (k : ℤ) + 1 ≤ n) :
    (1 / 86 : ℝ) * Real.log (Real.log (n : ℝ)) < (largestPrimeFactor (genLucas k n) : ℝ) := by
  lift n to ℕ using (by omega)
  exact theorem1_1_nat hk (by exact_mod_cast hn)

end Papers.arxiv_2311_13047
