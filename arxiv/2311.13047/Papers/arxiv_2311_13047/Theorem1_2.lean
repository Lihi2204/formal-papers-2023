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

public import Papers.arxiv_2311_13047.Defs

import Mathlib.Tactic
import Papers.arxiv_2311_13047.MidKCerts1
import Papers.arxiv_2311_13047.MidKCerts2
import Papers.arxiv_2311_13047.MidKCerts3
import Papers.arxiv_2311_13047.MidKCerts4
import Papers.arxiv_2311_13047.MidKCerts5
import Papers.arxiv_2311_13047.MidKCerts6
import Papers.arxiv_2311_13047.MidKCerts7
import Papers.arxiv_2311_13047.MidKCerts8
import Papers.arxiv_2311_13047.MidKCerts9
import Papers.arxiv_2311_13047.MidKCerts10
import Papers.arxiv_2311_13047.MidKCerts11
import Papers.arxiv_2311_13047.MidKCerts12
import Papers.arxiv_2311_13047.MidKCerts13
import Papers.arxiv_2311_13047.MidKCerts14
import Papers.arxiv_2311_13047.MidKCerts15
import Papers.arxiv_2311_13047.MidKCerts16
import Papers.arxiv_2311_13047.MidKCerts17
import Papers.arxiv_2311_13047.MidKCerts18
import Papers.arxiv_2311_13047.SevenSmooth
import Papers.arxiv_2311_13047.SmallKCerts1
import Papers.arxiv_2311_13047.SmallKCerts2
import Papers.arxiv_2311_13047.SmallKCerts3
import Papers.arxiv_2311_13047.SmallKCore
import Papers.arxiv_2311_13047.SmoothBounds

/-!
# Theorem 1.2: Classification of $7$-Smooth $k$-Generalized Lucas Numbers

This module completes the proof of Theorem `\label{1.2}` (`\eqref{eq1.1}`, `main.tex:66–77`) of
Batte and Luca (`arXiv:2311.13047v1`), combining the 4D LLL upper bound `k ≤ 592`
(`SmoothBounds`), the 5D LLL reductions down to `n ≤ 620` (`SmallKCore`, `SmallKCerts1`–`3`,
`MidKCerts1`–`18`), the 4D LLL elimination of `59 ≤ k, n ≤ 620` (`SmoothBounds`), and the
certified finite search (`SevenSmooth`).

## Main declarations

- `Papers.arxiv_2311_13047.seven_smooth_k_le_58_and_n_le_620`: every $7$-smooth $L_n^{(k)}$ with
  $k \ge 2$ and $n \ge k + 1$ satisfies $k \le 58$ and $n \le 620$.
- `Papers.arxiv_2311_13047.seven_smooth_n_le_fifteen`: every $7$-smooth $L_n^{(k)}$ with
  $k \ge 2$ and $n \ge k + 1$ satisfies $n \le 15$.
- `Papers.arxiv_2311_13047.theorem1_2_nat`: complete classification `\label{eq1.1}` for
  `genLucasNat k n = 2^a * 3^b * 5^c * 7^d` with $k \ge 2$ and $n \ge k + 1$.
- `Papers.arxiv_2311_13047.theorem1_2`: full statement of Theorem `\label{1.2}` over `genLucas`,
  including the $2 \le n \le k$ family $L_n^{(k)} = 3 \cdot 2^{n - 2}$.

## Source correspondence

- Main Theorem `\label{1.2}`, `\eqref{eq1.1}` (`main.tex:66–77`): `theorem1_2_nat`, `theorem1_2`.
-/

public section

namespace Papers.arxiv_2311_13047

private lemma midK_le_620 {k n : ℕ} (hk59 : 59 ≤ k) (hk592 : k ≤ 592) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 := by
  by_cases h1 : k ≤ 88
  · exact smallK_59_to_88_le_620 hk59 h1 hn hp hn_ub
  · by_cases h2 : k ≤ 118
    · exact smallK_89_to_118_le_620 (by omega) h2 hn hp hn_ub
    · by_cases h3 : k ≤ 148
      · exact smallK_119_to_148_le_620 (by omega) h3 hn hp hn_ub
      · by_cases h4 : k ≤ 178
        · exact smallK_149_to_178_le_620 (by omega) h4 hn hp hn_ub
        · by_cases h5 : k ≤ 208
          · exact smallK_179_to_208_le_620 (by omega) h5 hn hp hn_ub
          · by_cases h6 : k ≤ 238
            · exact smallK_209_to_238_le_620 (by omega) h6 hn hp hn_ub
            · by_cases h7 : k ≤ 268
              · exact smallK_239_to_268_le_620 (by omega) h7 hn hp hn_ub
              · by_cases h8 : k ≤ 298
                · exact smallK_269_to_298_le_620 (by omega) h8 hn hp hn_ub
                · by_cases h9 : k ≤ 328
                  · exact smallK_299_to_328_le_620 (by omega) h9 hn hp hn_ub
                  · by_cases h10 : k ≤ 358
                    · exact smallK_329_to_358_le_620 (by omega) h10 hn hp hn_ub
                    · by_cases h11 : k ≤ 388
                      · exact smallK_359_to_388_le_620 (by omega) h11 hn hp hn_ub
                      · by_cases h12 : k ≤ 418
                        · exact smallK_389_to_418_le_620 (by omega) h12 hn hp hn_ub
                        · by_cases h13 : k ≤ 448
                          · exact smallK_419_to_448_le_620 (by omega) h13 hn hp hn_ub
                          · by_cases h14 : k ≤ 478
                            · exact smallK_449_to_478_le_620 (by omega) h14 hn hp hn_ub
                            · by_cases h15 : k ≤ 508
                              · exact smallK_479_to_508_le_620 (by omega) h15 hn hp hn_ub
                              · by_cases h16 : k ≤ 538
                                · exact smallK_509_to_538_le_620 (by omega) h16 hn hp hn_ub
                                · by_cases h17 : k ≤ 568
                                  · exact smallK_539_to_568_le_620 (by omega) h17 hn hp hn_ub
                                  · exact smallK_569_to_592_le_620 (by omega) hk592 hn hp hn_ub

/-- Every $7$-smooth $k$-generalized Lucas number $L_n^{(k)}$ with $k \ge 2$ and $n \ge k + 1$
satisfies $k \le 58$ and $n \le 620$. -/
theorem seven_smooth_k_le_58_and_n_le_620 {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) : k ≤ 58 ∧ n ≤ 620 := by
  have hk592 : k ≤ 592 := seven_smooth_k_le_592 hk hn hp
  have hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3 :=
    tight_seven_smooth_n_bound hk hn hp
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact ⟨by decide, smallK_two_le_620 (by omega) hp hn_ub⟩
  · by_cases hk14 : k ≤ 14
    · exact ⟨by omega, smallK_3_to_14_le_620 hk3 hk14 hn hp hn_ub⟩
    · by_cases hk36 : k ≤ 36
      · exact ⟨by omega, smallK_15_to_36_le_620 (by omega) hk36 hn hp hn_ub⟩
      · by_cases hk58 : k ≤ 58
        · exact ⟨hk58, smallK_37_to_58_le_620 (by omega) hk58 hn hp hn_ub⟩
        · exfalso
          have hn620 : n ≤ 620 := midK_le_620 (by omega) hk592 hn hp hn_ub
          exact no_seven_smooth_ge_59_le_620 (by omega) hn hn620 hp

/-- Every $7$-smooth $k$-generalized Lucas number $L_n^{(k)}$ with $k \ge 2$ and $n \ge k + 1$
satisfies $n \le 15$. -/
theorem seven_smooth_n_le_fifteen {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7) : n ≤ 15 := by
  obtain ⟨hk58, hn620⟩ := seven_smooth_k_le_58_and_n_le_620 hk hn hp
  rcases seven_smooth_solutions_small_k hk hk58 hn hn620 hp with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

private lemma lpf_le_seven_of_eq_2357 {x a b c d : ℕ}
    (hx : x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : largestPrimeFactorNat x ≤ 7 := by
  rw [largestPrimeFactorNat_le_iff (by rw [hx]; positivity) (by decide)]
  intro p hp hd
  rw [hx] at hd
  rcases hp.dvd_mul.mp hd with h235 | h7
  · rcases hp.dvd_mul.mp h235 with h23 | h5
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow h2)).le.trans (by decide)
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h3)).le.trans (by decide)
    · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
        (hp.dvd_of_dvd_pow h5)).le.trans (by decide)
  · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (hp.dvd_of_dvd_pow h7)).le

/-- Theorem `\label{1.2}` (`\eqref{eq1.1}`, `main.tex:66–77`) for `genLucasNat`: for $k \ge 2$
and $n \ge k + 1$, the only solutions to $L_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ are the
$10$ listed values. -/
theorem theorem1_2_nat {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    genLucasNat k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (k = 2 ∧ n = 3 ∧ a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 2 ∧ n = 4 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 4 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 3 ∧ n = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
        (k = 3 ∧ n = 7 ∧ a = 6 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 12 ∧ a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
        (k = 3 ∧ n = 15 ∧ a = 4 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨
        (k = 4 ∧ n = 8 ∧ a = 5 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 10 ∧ n = 15 ∧ a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 2) := by
  constructor
  · intro h
    have hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7 := lpf_le_seven_of_eq_2357 h
    obtain ⟨hk58, hn620⟩ := seven_smooth_k_le_58_and_n_le_620 hk hn hp
    exact (seven_smooth_iff_small_k hk hk58 hn hn620).mp h
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      exact (seven_smooth_iff_small_k hk (by omega) hn (by omega)).mpr (by simp)

/-- Theorem `\label{1.2}` (`\eqref{eq1.1}`, `main.tex:66–77`): complete solution to
$L_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ for $k \ge 2$ and $n \ge k + 1$, together with
the $2 \le n \le k$ formula $L_n^{(k)} = 3 \cdot 2^{n - 2}$. -/
theorem theorem1_2 {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (genLucas k (n : ℤ) = (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d : ℤ) ↔
      (k = 2 ∧ n = 3 ∧ a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 2 ∧ n = 4 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
        (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 4 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 3 ∧ n = 6 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
        (k = 3 ∧ n = 7 ∧ a = 6 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
        (k = 3 ∧ n = 12 ∧ a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
        (k = 3 ∧ n = 15 ∧ a = 4 ∧ b = 1 ∧ c = 2 ∧ d = 1) ∨
        (k = 4 ∧ n = 8 ∧ a = 5 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
        (k = 10 ∧ n = 15 ∧ a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 2)) ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ k → genLucas k (m : ℤ) = 3 * 2 ^ (m - 2)) := by
  refine ⟨?_, fun m hm2 hmk ↦ ?_⟩
  · rw [genLucas_natCast]
    norm_cast
    exact theorem1_2_nat hk hn
  · rw [genLucas_natCast, genLucasNat_eq_three_mul_two_pow hm2 hmk]
    norm_cast

end Papers.arxiv_2311_13047
