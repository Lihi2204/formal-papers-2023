module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Radical bound for Zaremba's
   conjecture", arXiv:2310.09801, https://arxiv.org/abs/2310.09801. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Zaremba.KorobovBound
public import Mathlib.RingTheory.Radical.NatInt

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2310_09801.RadicalBound

/-!
# Powers-of-Six Corollary, Prime-Power Comparison, and Squarefree-Seed Korobov Generalizations

Complete, `sorry`-free formalization of the Yodphotong–Laohakosol $6^n$ bound, the prime-power
comparison between the radical bound $p - 1$ and the Moshchevitin–Murphy–Shkredov Korobov bound
$O(\log q / \log \log q)$, the small-divisor finset $\mathcal{D}$, the standard Lean axioms
squarefree seed-lifting theorem, and the composite Korobov generalizations from Nikita Shulga,
*Radical bound for Zaremba's conjecture* (`main.tex`):

1. **Powers-of-$6$ corollary and prime-power radical vs. Korobov comparison (standard Lean axioms
   only)**:
   - Yodphotong–Laohakosol bound $K(a / 6^n) \le 5$ for all $n \ge 1$
     (`exists_coprime_six_pow_maxPartialQuotient_le_five`).
   - Radical specialization $K(a / p^n) \le p - 1$ for every prime $p \ge 5$ and $n \ge 1$
     (`exists_coprime_prime_pow_maxPartialQuotient_le_sub_one`,
     `hasBoundedZarembaNumerator_prime_pow_sub_one`).
   - Explicit standard Lean axioms logarithm lower bounds showing that at $n = p^2$ the Korobov
     scale exceeds $p^2 / 3$ (`sq_div_three_lt_korobov_pow_sq`), so $p - 1$ strictly beats
     $C \log(p^{p^2}) / \log \log(p^{p^2})$ whenever $p \ge 3 / C$
     (`prime_sub_one_lt_korobov_at_sq`), while for every fixed prime $p \ge 5$ and $C > 0$ the
     Korobov bound diverges as $n \to \infty$ (`sqrt_log_div_two_lt_log_div_log_log`,
     `eventually_lt_korobov_pow`) and eventually exceeds the constant radical bound $p - 1$
     (`eventually_prime_sub_one_lt_korobov_prime_pow`).
2. **Small divisors $\mathcal{D}$ and standard Lean axioms squarefree seed lifting**:
   - The small-divisor set `smallDivisors d B` of positive divisors $m \mid d$ with $m \le B$,
     together with membership, monotonicity, $1 \in \mathcal{D}$ nonemptiness, squarefree
     prime-product characterization, and positive/negative witnesses at $d = 30, B = 6$.
   - Standard Lean axioms seed-lifting theorem
     (`hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed`): any squarefree $d \ge 5$
     admitting a coprime numerator with partial quotients $\le M_0 \le d - 2$ lifts along $n$
     folding steps to every $q = \bigl(\prod_{p \in s} p^{e(p)}\bigr) d^{2^n}$ with
     $s \subseteq \mathrm{primeFactors}(d)$, $\prod_{p \in s} p \le M + 1$, $M_0 + 2 \le M$, and
     sharp no-carry exponents $e(p) < 2^n$, illustrated unconditionally at $d = 15$,
     $q = 5^3 \cdot 15^4$ with bound $5 < \mathrm{rad}(q) - 1 = 14$
     (`seed_lifting_fifteen_witness`).
3. **Moshchevitin–Murphy–Shkredov squarefree-seed generalizations (standard Lean axioms)**:
   - Taking the Moshchevitin–Murphy–Shkredov squarefree Korobov bound (Theorem 1.1; N. Moshchevitin,
     B. Murphy, and I. Shkredov, *On Korobov Bound Concerning Zaremba's Conjecture*, *IMRN*,
     Vol. 2026, Issue 6 (2026), rnag048, DOI `10.1093/imrn/rnag048`) as an explicit hypothesis
     together with standard Lean axioms seed lifting yields both the eventual ($d \ge D_0$) and
     uniform ($d \ge 3$) $O(\log d / \log \log d)$ bounds for
     $\bigl(\prod_{p \in s} p^{e(p)}\bigr) d^{2^n}$ whenever
     $\prod_{p \in s} p \in \mathcal{D}$ and $e(p) < 2^n$, together with the
     $s = \emptyset$ dyadic-power corollary for $d^{2^n}$.

## Main declarations (in `namespace Papers.arxiv_2310_09801`)

- `exists_coprime_six_pow_maxPartialQuotient_le_five`,
  `exists_coprime_prime_pow_maxPartialQuotient_le_sub_one`,
  `hasBoundedZarembaNumerator_prime_pow_sub_one`
- `sq_div_three_lt_korobov_pow_sq`, `prime_sub_one_lt_korobov_at_sq`,
  `sqrt_log_div_two_lt_log_div_log_log`, `eventually_lt_korobov_pow`,
  `eventually_prime_sub_one_lt_korobov_prime_pow`
- `smallDivisors`, `smallDivisors_def`, `mem_smallDivisors`,
  `smallDivisors_zero`, `smallDivisors_subset_divisors`, `smallDivisors_mono`,
  `one_mem_smallDivisors`, `smallDivisors_nonempty`, `prod_mem_smallDivisors_iff`,
  `smallDivisors_witness`
- `hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed`,
  `seed_lifting_fifteen_witness`,
  `hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_le_self`
- `moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow_eventually`,
  `moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow`,
  `moshchevitin_murphy_shkredov_pow_two_pow`

## Source correspondence

Corresponds to `main.tex`:
- Yodphotong–Laohakosol $q = 6^n$ bound (`main.tex`, line 431, via `\label{2n3m}`):
  `exists_coprime_six_pow_maxPartialQuotient_le_five`.
- Remark 1.5 comparing `\label{thmradical}` and `\label{shkredov}` on prime powers $q = p^n$
  (`main.tex`, lines 480--490):
  `exists_coprime_prime_pow_maxPartialQuotient_le_sub_one`,
  `hasBoundedZarembaNumerator_prime_pow_sub_one`,
  `sq_div_three_lt_korobov_pow_sq`,
  `prime_sub_one_lt_korobov_at_sq`,
  `sqrt_log_div_two_lt_log_div_log_log`,
  `eventually_lt_korobov_pow`,
  `eventually_prime_sub_one_lt_korobov_prime_pow`.
- Remark 2.6 (`\label{shkredov:generalization}`, `main.tex`, lines 690--716):
  `smallDivisors`, `smallDivisors_def`, `mem_smallDivisors`,
  `one_mem_smallDivisors`, `smallDivisors_nonempty`, `prod_mem_smallDivisors_iff`,
  `smallDivisors_witness`,
  `hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed`,
  `seed_lifting_fifteen_witness`,
  `hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_le_self`,
  `moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow_eventually`,
  `moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow`,
  `moshchevitin_murphy_shkredov_pow_two_pow`.

## Formalization notes

As established in `Papers/arxiv_2310_09801/IterativeDecomposition.lean`
(`Papers.arxiv_2310_09801.remark_2_6_carry_counterexample`), the general display in Remark 2.6
(`\label{shkredov:generalization}`, `main.tex`, lines 706--709) requires the sharp binary no-carry
condition $e(p) < 2^n$ on the extra prime-factor exponents $n_1, \dots, n_j$ so that $n$ folding
steps from the squarefree seed $d$ keep all intermediate squarefree factors inside $\mathcal{D}$;
the $s = \emptyset$ dyadic-power specialization $d^{2^n}$ (`main.tex`, lines 711--715) holds for all
$n \in \mathbb{N}$ without restriction.
-/

public section

namespace Papers.arxiv_2310_09801

open Nat PaperLib Zaremba

/-! ### 1. Powers-of-Six Corollary and Prime-Power Radical vs. Korobov Comparison -/

section PrimePowerComparison

/-- **Yodphotong–Laohakosol powers-of-`6` Zaremba bound**: for every `n ≥ 1`, there exists `a : ℕ`
with `1 ≤ a < 6 ^ n` and `a.Coprime (6 ^ n)` satisfying
`Rat.maxPartialQuotient (a / 6 ^ n) ≤ 5`. -/
theorem exists_coprime_six_pow_maxPartialQuotient_le_five {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 6 ^ n ∧ a.Coprime (6 ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((6 ^ n : ℕ) : ℚ)) ≤ 5 := by
  have h6 : 6 ^ n = 2 ^ n * 3 ^ n := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  rw [h6]
  exact exists_coprime_two_pow_mul_three_pow_pos_maxPartialQuotient_le_five hn hn

/-- **Prime-power radical Zaremba bound (`5 ≤ p`)**: for every prime `p ≥ 5` and every exponent
`n ≥ 1`, there exists `a : ℕ` with `1 ≤ a < p ^ n` and `a.Coprime (p ^ n)` satisfying
`Rat.maxPartialQuotient (a / p ^ n) ≤ p - 1`. -/
theorem exists_coprime_prime_pow_maxPartialQuotient_le_sub_one {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p ^ n ∧ a.Coprime (p ^ n) ∧
      Rat.maxPartialQuotient ((a : ℚ) / ((p ^ n : ℕ) : ℚ)) ≤ p - 1 := by
  have hq2 : 2 ≤ p ^ n :=
    le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) p)
  have hpow2 : ∀ k : ℕ, p ^ n ≠ 2 ^ k := fun k heq ↦ by
    have hdvd : p ∣ 2 := hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))
    have hle : p ≤ 2 := le_of_dvd (by omega) hdvd
    omega
  have hpow3 : ∀ k : ℕ, p ^ n ≠ 3 ^ k := fun k heq ↦ by
    have hdvd : p ∣ 3 := hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega))
    have hle : p ≤ 3 := le_of_dvd (by omega) hdvd
    omega
  have hrad : UniqueFactorizationMonoid.radical (p ^ n) = p := by
    rw [radical_eq_prod_primeFactors, primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
  simpa [hrad] using exists_coprime_maxPartialQuotient_le_radical_sub_one hq2 hpow2 hpow3

/-- `HasBoundedZarembaNumerator` formulation of the `p - 1` bound for prime powers `p ^ n` with
`p ≥ 5` prime and `n ≥ 1`. -/
theorem hasBoundedZarembaNumerator_prime_pow_sub_one {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n) :
    HasBoundedZarembaNumerator (p ^ n) ((p - 1 : ℕ) : ℝ) :=
  hasBoundedZarembaNumerator_iff_nat.mpr
    (exists_coprime_prime_pow_maxPartialQuotient_le_sub_one hp hp5 hn)

/-- For every integer `p ≥ 3`, `3 ≤ p ^ (p ^ 2)` and the Korobov scale at `q = p ^ (p ^ 2)`
satisfies `(p : ℝ) ^ 2 / 3 < Real.log (p ^ (p ^ 2)) / Real.log (Real.log (p ^ (p ^ 2)))`. -/
theorem sq_div_three_lt_korobov_pow_sq {p : ℕ} (hp : 3 ≤ p) :
    3 ≤ p ^ (p ^ 2) ∧
      (p : ℝ) ^ 2 / 3 <
        Real.log ((p ^ (p ^ 2) : ℕ) : ℝ) / Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ)) := by
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  have hq3 : 3 ≤ p ^ (p ^ 2) :=
    le_trans hp (Nat.le_self_pow (by omega) p)
  refine ⟨hq3, ?_⟩
  have hlogp1 : 1 < Real.log (p : ℝ) := one_lt_log_natCast_of_three_le hp
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_sq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  have hll_pos : 0 < Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ)) :=
    log_log_natCast_pos_of_three_le hq3
  have hlog_eq : Real.log ((p ^ (p ^ 2) : ℕ) : ℝ) = (p : ℝ) ^ 2 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow]
  have hll_lt : Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ)) < 3 * Real.log (p : ℝ) := by
    rw [hlog_eq, Real.log_mul hp_sq_pos.ne' hlogp_pos.ne', Real.log_pow]
    have hsub := Real.log_le_sub_one_of_pos hlogp_pos
    push_cast
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hll_pos]
  calc (p : ℝ) ^ 2 * Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ))
      < (p : ℝ) ^ 2 * (3 * Real.log (p : ℝ)) := mul_lt_mul_of_pos_left hll_lt hp_sq_pos
    _ = Real.log ((p ^ (p ^ 2) : ℕ) : ℝ) * 3 := by rw [hlog_eq]; ring

/-- At `n = p ^ 2`, for every `C > 0` and every prime `p ≥ 5` with `3 / C ≤ p`, the denominator
`q = p ^ (p ^ 2)` satisfies `HasBoundedZarembaNumerator q (p - 1)` while `p - 1` is strictly smaller
than the Korobov bound `C * (Real.log q / Real.log (Real.log q))`. -/
theorem prime_sub_one_lt_korobov_at_sq {C : ℝ} {p : ℕ} (hC : 0 < C)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hCp : 3 / C ≤ (p : ℝ)) :
    3 ≤ p ^ (p ^ 2) ∧
      HasBoundedZarembaNumerator (p ^ (p ^ 2)) ((p - 1 : ℕ) : ℝ) ∧
      ((p - 1 : ℕ) : ℝ) <
        C * (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ) /
          Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ))) := by
  obtain ⟨hq3, hkor⟩ := sq_div_three_lt_korobov_pow_sq (by omega : 3 ≤ p)
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  refine ⟨hq3, hasBoundedZarembaNumerator_prime_pow_sub_one hp hp5 hp2_pos, ?_⟩
  have h3_le : 3 ≤ C * (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hCp hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at hmul
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_le : (p : ℝ) ≤ C * ((p : ℝ) ^ 2 / 3) := by
    have hmul : 3 * (p : ℝ) ≤ C * (p : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right h3_le hp_pos.le
    linarith
  have hsub_lt : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    linarith
  calc ((p - 1 : ℕ) : ℝ)
      < (p : ℝ) := hsub_lt
    _ ≤ C * ((p : ℝ) ^ 2 / 3) := hp_le
    _ < C * (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ) /
          Real.log (Real.log ((p ^ (p ^ 2) : ℕ) : ℝ))) := mul_lt_mul_of_pos_left hkor hC

/-- Elementary square-root lower bound on the Korobov scale: for every integer `q ≥ 3`,
`Real.sqrt (Real.log q) / 2 < Real.log q / Real.log (Real.log q)`. -/
theorem sqrt_log_div_two_lt_log_div_log_log {q : ℕ} (hq : 3 ≤ q) :
    Real.sqrt (Real.log (q : ℝ)) / 2 <
      Real.log (q : ℝ) / Real.log (Real.log (q : ℝ)) := by
  set L : ℝ := Real.log (q : ℝ)
  have hL1 : 1 < L := one_lt_log_natCast_of_three_le hq
  have hL_pos : 0 < L := by linarith
  have hll_pos : 0 < Real.log L := log_log_natCast_pos_of_three_le hq
  set S : ℝ := Real.sqrt L
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hL_pos
  have hS_sq : S ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hlogS : Real.log S = Real.log L / 2 := Real.log_sqrt hL_pos.le
  have hll_lt : Real.log L < 2 * S := by
    have hle := Real.log_le_sub_one_of_pos hS_pos
    linarith
  rw [div_lt_div_iff₀ (by norm_num) hll_pos]
  calc S * Real.log L
      < S * (2 * S) := mul_lt_mul_of_pos_left hll_lt hS_pos
    _ = L * 2 := by rw [← hS_sq]; ring

/-- Unbounded growth of the Korobov bound along powers `p ^ n`: for every `C > 0`, integer `p ≥ 3`,
and target `B : ℝ`, there exists `N₀ ≥ 1` such that every `n ≥ N₀` satisfies `3 ≤ p ^ n` and
`B < C * (Real.log (p ^ n) / Real.log (Real.log (p ^ n)))`. -/
theorem eventually_lt_korobov_pow {C : ℝ} {p : ℕ} (hC : 0 < C) (hp3 : 3 ≤ p) (B : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      3 ≤ p ^ n ∧
        B < C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ))) := by
  set T : ℝ := max 1 (2 * B / C)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hTB : 2 * B / C ≤ T := le_max_right _ _
  set N₀ : ℕ := max 1 (Nat.ceil (T ^ 2))
  refine ⟨N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hq3 : 3 ≤ p ^ n := le_trans hp3 (Nat.le_self_pow (by omega) p)
  refine ⟨hq3, ?_⟩
  have hlogp1 : 1 < Real.log (p : ℝ) := one_lt_log_natCast_of_three_le hp3
  have hn_ceil : Nat.ceil (T ^ 2) ≤ n := le_trans (le_max_right _ _) hn
  have hT2_le_n : T ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil (T ^ 2)).trans (by exact_mod_cast hn_ceil)
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT2_le_log : T ^ 2 ≤ Real.log ((p ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    calc T ^ 2 ≤ (n : ℝ) * 1 := by linarith
      _ ≤ (n : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlogp1.le hn_nonneg
  have hT_le_sqrt : T ≤ Real.sqrt (Real.log ((p ^ n : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq hT_pos.le]
    exact Real.sqrt_le_sqrt hT2_le_log
  have hB_le : B ≤ C * (Real.sqrt (Real.log ((p ^ n : ℕ) : ℝ)) / 2) := by
    have h1 : 2 * B ≤ C * T := by
      have hmul := mul_le_mul_of_nonneg_left hTB hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at hmul
    have h2 : C * T ≤ C * Real.sqrt (Real.log ((p ^ n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hT_le_sqrt hC.le
    linarith
  have hkor := sqrt_log_div_two_lt_log_div_log_log hq3
  exact hB_le.trans_lt (mul_lt_mul_of_pos_left hkor hC)

/-- Eventual dominance of the constant radical bound `p - 1` over any Korobov bound along prime
powers `p ^ n`: for every `C > 0` and every prime `p ≥ 5`, there exists `N₀ ≥ 1` such that for all
`n ≥ N₀`, `3 ≤ p ^ n`, `HasBoundedZarembaNumerator (p ^ n) (p - 1)`, and
`p - 1 < C * (Real.log (p ^ n) / Real.log (Real.log (p ^ n)))`. -/
theorem eventually_prime_sub_one_lt_korobov_prime_pow {C : ℝ} {p : ℕ}
    (hC : 0 < C) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      3 ≤ p ^ n ∧
        HasBoundedZarembaNumerator (p ^ n) ((p - 1 : ℕ) : ℝ) ∧
        ((p - 1 : ℕ) : ℝ) <
          C * (Real.log ((p ^ n : ℕ) : ℝ) / Real.log (Real.log ((p ^ n : ℕ) : ℝ))) := by
  obtain ⟨N₀, hN₀, hkor⟩ := eventually_lt_korobov_pow hC (by omega : 3 ≤ p) ((p - 1 : ℕ) : ℝ)
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨hq3, hlt⟩ := hkor n hn
  exact ⟨hq3, hasBoundedZarembaNumerator_prime_pow_sub_one hp hp5 (le_trans hN₀ hn), hlt⟩

end PrimePowerComparison

/-! ### 2. Small Divisors Set and Standard Lean axioms Squarefree Seed-Lifting Theorem -/

section SmallDivisorsAndSeedLifting

/-- The finite set of positive divisors `m` of `d` satisfying `(m : ℝ) ≤ B` (`∅` at `d = 0` by the
`Nat.divisors 0 = ∅` convention). -/
@[expose] noncomputable def smallDivisors (d : ℕ) (B : ℝ) : Finset ℕ :=
  d.divisors.filter (fun m : ℕ ↦ (m : ℝ) ≤ B)

/-- Defining formula for `smallDivisors`. -/
theorem smallDivisors_def (d : ℕ) (B : ℝ) :
    smallDivisors d B = d.divisors.filter (fun m : ℕ ↦ (m : ℝ) ≤ B) :=
  rfl

/-- Membership characterization for `smallDivisors`: `m ∈ smallDivisors d B` holds if and only
if `m` divides `d`, `d ≠ 0`, and `(m : ℝ) ≤ B`. -/
@[simp, grind =]
theorem mem_smallDivisors {d m : ℕ} {B : ℝ} :
    m ∈ smallDivisors d B ↔ m ∣ d ∧ d ≠ 0 ∧ (m : ℝ) ≤ B := by
  rw [smallDivisors_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- By the `Nat.divisors 0 = ∅` convention, `smallDivisors 0 B` is empty for every `B`. -/
@[simp, grind =]
theorem smallDivisors_zero (B : ℝ) : smallDivisors 0 B = ∅ := by
  simp [smallDivisors_def]

/-- Every element of `smallDivisors d B` is a divisor of `d`. -/
theorem smallDivisors_subset_divisors (d : ℕ) (B : ℝ) :
    smallDivisors d B ⊆ d.divisors :=
  Finset.filter_subset _ _

/-- Monotonicity of `smallDivisors` with respect to the upper bound `B`. -/
theorem smallDivisors_mono {d : ℕ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    smallDivisors d B₁ ⊆ smallDivisors d B₂ := by
  intro m hm
  rw [mem_smallDivisors] at hm ⊢
  exact ⟨hm.1, hm.2.1, hm.2.2.trans hB⟩

/-- For every nonzero `d : ℕ` and bound `1 ≤ B`, `1` belongs to `smallDivisors d B`. -/
theorem one_mem_smallDivisors {d : ℕ} {B : ℝ} (hd : d ≠ 0) (hB : 1 ≤ B) :
    1 ∈ smallDivisors d B := by
  rw [mem_smallDivisors]
  exact ⟨one_dvd d, hd, by simpa using hB⟩

/-- For every nonzero `d : ℕ` and bound `1 ≤ B`, `smallDivisors d B` is nonempty. -/
theorem smallDivisors_nonempty {d : ℕ} {B : ℝ} (hd : d ≠ 0) (hB : 1 ≤ B) :
    (smallDivisors d B).Nonempty :=
  ⟨1, one_mem_smallDivisors hd hB⟩

/-- For a squarefree integer `d` and subset `s ⊆ d.primeFactors`, the prime product `∏ p ∈ s, p`
belongs to `smallDivisors d B` if and only if `((∏ p ∈ s, p : ℕ) : ℝ) ≤ B`. -/
theorem prod_mem_smallDivisors_iff {d : ℕ} {s : Finset ℕ} {B : ℝ}
    (hsq : Squarefree d) (hs : s ⊆ d.primeFactors) :
    (∏ p ∈ s, p) ∈ smallDivisors d B ↔ ((∏ p ∈ s, p : ℕ) : ℝ) ≤ B := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hdvd : (∏ p ∈ s, p) ∣ d := by
    conv_rhs => rw [← prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
  simp [hdvd, hd0]

/-- Concrete positive and negative membership witnesses for `smallDivisors` at `d = 30` and
`B = 6`: `6 ∈ smallDivisors 30 6`, whereas `10 ∉ smallDivisors 30 6` (divisor exceeding `B`) and
`4 ∉ smallDivisors 30 6` (small non-divisor). -/
theorem smallDivisors_witness :
    6 ∈ smallDivisors 30 6 ∧
      10 ∉ smallDivisors 30 6 ∧
      4 ∉ smallDivisors 30 6 := by
  simp only [mem_smallDivisors]
  refine ⟨⟨by decide, by decide, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨_, _, hle⟩; norm_num at hle
  · rintro ⟨hdvd, _, _⟩; revert hdvd; decide

/-- **Squarefree Seed-Lifting Theorem (under standard Lean axioms)**: if `d ≥ 5` is squarefree and
  satisfies
`HasBoundedZarembaNumerator d M₀` with `M₀ ≤ d - 2` and `M₀ + 2 ≤ M`, then for every
`s ⊆ d.primeFactors` with `∏ p ∈ s, p ≤ M + 1`, every `n : ℕ`, and every `e : ℕ → ℕ` satisfying
the sharp no-carry bound `∀ p ∈ s, e p < 2 ^ n`, the composite denominator
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` satisfies
`HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) M`. -/
theorem hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed
    {d M₀ M n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd5 : 5 ≤ d) (hsq : Squarefree d) (hM₀ : M₀ ≤ d - 2) (hM : M₀ + 2 ≤ M)
    (hseed : HasBoundedZarembaNumerator d (M₀ : ℝ))
    (hs : s ⊆ d.primeFactors) (hprod : ∏ p ∈ s, p ≤ M + 1)
    (he : ∀ p ∈ s, e p < 2 ^ n) :
    HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) (M : ℝ) := by
  obtain ⟨a, ha1, had, hcop, ha_le⟩ := hasBoundedZarembaNumerator_iff_nat.mp hseed
  have ha_ne1 : a ≠ 1 := by
    rintro rfl
    rw [Nat.cast_one, Rat.maxPartialQuotient_one_div (by omega)] at ha_le
    omega
  have ha_ne_sub1 : a ≠ d - 1 := by
    rintro rfl
    rw [Rat.maxPartialQuotient_sub_one_div (by omega)] at ha_le
    omega
  have ha2 : 2 ≤ a := by omega
  have had2 : a ≤ d - 2 := by omega
  obtain ⟨ha'2, h2a', hcop', hfold₀⟩ := Rat.isFoldableTail_min_sub_of_coprime ha2 had2 hcop
  set a' := min a (d - a)
  have hfold_M : GenContFract.IsFoldableTail (M₀ + 1) M
      (GenContFract.regularCF ((a' : ℚ) / d)).tail :=
    hfold₀.mono (by omega) (by omega)
  set q := (∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)
  have hq2 : 2 ≤ q := two_le_prod_pow_mul_pow_two_pow (by omega) hs e n
  have hsteps : iterSquarefreeSteps q = n :=
    iterSquarefreeSteps_prod_pow_mul_pow_two_pow (by omega) hsq hs he
  have hterm : terminalSquarefree q = d :=
    terminalSquarefree_prod_pow_mul_pow_two_pow (by omega) hsq hs he
  have hroot : iterSquareRoot q n = d := by
    rw [← hsteps, ← terminalSquarefree_def, hterm]
  have hfac : ∀ i < n, iterSquarefreeFactor q i ≤ M + 1 := fun i hi ↦
    (iterSquarefreeFactor_prod_pow_mul_pow_two_pow_le_prod (by omega) hsq hs he hi).trans hprod
  rw [hasBoundedZarembaNumerator_iff_nat]
  rw [← hroot] at hcop' hfold_M
  exact exists_coprime_maxPartialQuotient_le_of_iterSquareRoot (by omega : 0 < q) (by omega)
    (by omega : 1 ≤ a') (by rw [hroot]; omega) hcop' hfold_M hfac

/-- Unconditional composite seed-lifting witness at `d = 15`, `M₀ = 3`, `M = 5`, `s = {5}`,
`n = 2`, and `e = fun _ ↦ 3`: the seed `4 / 15 = [0; 3, 1, 3]` lifts to
`HasBoundedZarembaNumerator (5 ^ 3 * 15 ^ 4) 5`, strictly improving the radical bound
`UniqueFactorizationMonoid.radical (5 ^ 3 * 15 ^ 4) - 1 = 14`. -/
theorem seed_lifting_fifteen_witness :
    Squarefree 15 ∧
      HasBoundedZarembaNumerator 15 3 ∧
      5 ∈ smallDivisors 15 6 ∧
      15 ∉ smallDivisors 15 6 ∧
      HasBoundedZarembaNumerator (5 ^ 3 * 15 ^ (2 ^ 2)) 5 ∧
      UniqueFactorizationMonoid.radical (5 ^ 3 * 15 ^ (2 ^ 2)) - 1 = 14 := by
  have h5_prime : Nat.Prime 5 := by decide
  have hsq15 : Squarefree (15 : ℕ) :=
    show Squarefree (3 * 5) from
      squarefree_mul_iff.mpr ⟨by decide, prime_three.squarefree, h5_prime.squarefree⟩
  have hrc : GenContFract.regularCF ((4 : ℚ) / 15) = [0, 3, 1, 3] := by
    rw [GenContFract.regularCF_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [GenContFract.isRegularCF_cons_iff]
      refine ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · simp only [List.getLast_cons_cons, List.getLast_singleton]
        omega
    · simp only [List.map_cons, List.map_nil, Int.cast_zero, Int.cast_ofNat, Int.cast_one,
        GenContFract.evalCF_cons_cons, GenContFract.evalCF_singleton]
      norm_num
  have hseed15 : HasBoundedZarembaNumerator 15 ((3 : ℕ) : ℝ) := by
    rw [hasBoundedZarembaNumerator_iff_nat]
    refine ⟨4, by omega, by omega, by decide, ?_⟩
    rw [show ((4 : ℕ) : ℚ) = 4 by norm_num, show ((15 : ℕ) : ℚ) = 15 by norm_num,
      Rat.maxPartialQuotient_of_regularCF_eq hrc]
    decide
  have hs_sub : ({5} : Finset ℕ) ⊆ (15 : ℕ).primeFactors := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact mem_primeFactors.mpr ⟨h5_prime, by decide, by decide⟩
  have hlift : HasBoundedZarembaNumerator ((∏ p ∈ ({5} : Finset ℕ), p ^ 3) * 15 ^ (2 ^ 2))
      ((5 : ℕ) : ℝ) :=
    hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed
      (M₀ := 3) (M := 5) (e := fun _ ↦ 3) (by omega) hsq15 (by omega) (by omega) hseed15
      hs_sub (by simp) (by simp)
  have hrad : UniqueFactorizationMonoid.radical (5 ^ 3 * 15 ^ (2 ^ 2)) = 15 := by
    have hpf : (5 ^ 3 * 15 ^ (2 ^ 2) : ℕ).primeFactors = ({3, 5} : Finset ℕ) := by
      change (3 ^ 4 * 5 ^ 7 : ℕ).primeFactors = {3, 5}
      rw [primeFactors_mul (by decide) (by decide),
        primeFactors_prime_pow (by decide) prime_three,
        primeFactors_prime_pow (by decide) h5_prime]
      rfl
    rw [radical_eq_prod_primeFactors, hpf]
    decide
  refine ⟨hsq15, by simpa using hseed15, ?_, ?_, by simpa using hlift, by omega⟩
  · rw [mem_smallDivisors]
    exact ⟨by decide, by decide, by norm_num⟩
  · rw [mem_smallDivisors]
    rintro ⟨_, _, hle⟩
    norm_num at hle

end SmallDivisorsAndSeedLifting

/-! ### 3. Squarefree-Seed Generalizations of the Moshchevitin–Murphy–Shkredov Bound -/

section KorobovGeneralizations

/-- Standard Lean axioms self-bound for small squarefree seeds: for every squarefree integer `d ≥
  3`, subset
`s ⊆ d.primeFactors`, exponent function `e : ℕ → ℕ`, and `n : ℕ`, the composite denominator
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` satisfies
`HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) d`. -/
theorem hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_le_self
    {d n : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hd3 : 3 ≤ d) (hsq : Squarefree d) (hs : s ⊆ d.primeFactors) :
    HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) (d : ℝ) := by
  set q : ℕ := (∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hd_pow_ge3 : 3 ≤ d ^ (2 ^ n) := le_trans hd3 (Nat.le_self_pow (by omega) d)
  have hprod_pos : 1 ≤ ∏ p ∈ s, p ^ e p :=
    Finset.one_le_prod fun p hp ↦ Nat.one_le_pow _ _ (pos_of_mem_primeFactors (hs hp))
  have hq3 : 3 ≤ q := le_trans hd_pow_ge3 (Nat.le_mul_of_pos_left _ hprod_pos)
  have hpf_eq : q.primeFactors = d.primeFactors := by
    ext p
    simp only [mem_primeFactors, ne_eq]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, ?_, by omega⟩, fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, ?_, by omega⟩⟩
    · rcases hp.dvd_mul.mp hdvd with hprod_dvd | hpow_dvd
      · have hdvd_ex : ∀ t : Finset ℕ, p ∣ ∏ r ∈ t, r ^ e r → ∃ r ∈ t, p ∣ r ^ e r := by
          classical
          intro t
          induction t using Finset.induction_on with
          | empty => intro h1; exact absurd h1 hp.not_dvd_one
          | insert a u ha ih =>
            rw [Finset.prod_insert ha]
            intro hmul
            rcases hp.dvd_mul.mp hmul with hpa | hpu
            · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
            · obtain ⟨r, hru, hpr⟩ := ih hpu
              exact ⟨r, Finset.mem_insert_of_mem hru, hpr⟩
        obtain ⟨r, hrs, hp_rpow⟩ := hdvd_ex s hprod_dvd
        exact (hp.dvd_of_dvd_pow hp_rpow).trans (dvd_of_mem_primeFactors (hs hrs))
      · exact hp.dvd_of_dvd_pow hpow_dvd
    · exact (hdvd.trans (dvd_pow_self d (by omega))).trans (dvd_mul_left _ _)
  have hrad_q : UniqueFactorizationMonoid.radical q = d := by
    rw [radical_eq_prod_primeFactors, hpf_eq, prod_primeFactors_of_squarefree hsq]
  rcases eq_or_ne d 3 with rfl | hd_ne3
  · have hs3 : s ⊆ ({3} : Finset ℕ) := by rwa [prime_three.primeFactors] at hs
    have hq_pow3 : ∃ k : ℕ, 1 ≤ k ∧ q = 3 ^ k := by
      rcases Finset.subset_singleton_iff.mp hs3 with rfl | rfl
      · exact ⟨2 ^ n, h2n_pos, by simp [q]⟩
      · exact ⟨e 3 + 2 ^ n, by omega, by simp [q, pow_add]⟩
    obtain ⟨k, hk1, hq_eq⟩ := hq_pow3
    rw [hq_eq, hasBoundedZarembaNumerator_iff_nat]
    exact exists_coprime_three_pow_maxPartialQuotient_le_three hk1
  · have hpow2 : ∀ k : ℕ, q ≠ 2 ^ k := fun k heq ↦ by
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hrad2 : UniqueFactorizationMonoid.radical (2 ^ k) = 2 := by
        rw [radical_eq_prod_primeFactors, primeFactors_prime_pow hk0 prime_two,
          Finset.prod_singleton]
      rw [heq, hrad2] at hrad_q
      omega
    have hpow3 : ∀ k : ℕ, q ≠ 3 ^ k := fun k heq ↦ by
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hrad3 : UniqueFactorizationMonoid.radical (3 ^ k) = 3 := by
        rw [radical_eq_prod_primeFactors, primeFactors_prime_pow hk0 prime_three,
          Finset.prod_singleton]
      rw [heq, hrad3] at hrad_q
      exact hd_ne3 hrad_q.symm
    obtain ⟨a, ha1, halt, hcop, hle⟩ :=
      exists_coprime_maxPartialQuotient_le_radical_sub_one (by omega : 2 ≤ q) hpow2 hpow3
    rw [hrad_q] at hle
    exact hasBoundedZarembaNumerator_iff_nat.mpr ⟨a, ha1, halt, hcop, hle.trans (Nat.sub_le d 1)⟩

private lemma korobov_lt_sub_two_of_ge {C₀ : ℝ} {d : ℕ} (hd27 : 27 ≤ d)
    (hd_ceil : Nat.ceil (4 * (max 1 C₀) ^ 2) + 5 ≤ d) :
    C₀ * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) < ((d - 2 : ℕ) : ℝ) := by
  set A : ℝ := max 1 C₀
  have hA1 : 1 ≤ A := le_max_left 1 C₀
  have hAC₀ : C₀ ≤ A := le_max_right 1 C₀
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hd_gt : 4 * A ^ 2 + 4 < (d : ℝ) := by
    have h1 : 4 * A ^ 2 ≤ (Nat.ceil (4 * A ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (4 * A ^ 2) + 5 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ceil
    push_cast at h2
    linarith
  have hll_gt1 : 1 < Real.log (Real.log (d : ℝ)) := by
    have hlog27 : Real.exp 1 < Real.log (27 : ℝ) := by
      have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.exp_one_lt_d9, Real.log_three_gt_d9]
    have hexp_lt : Real.exp 1 < Real.log (d : ℝ) :=
      hlog27.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hd27))
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogd_pos : 0 < Real.log (d : ℝ) :=
    zero_lt_one.trans (one_lt_log_natCast_of_three_le (by omega))
  have hdiv_lt : Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) < Real.log (d : ℝ) :=
    _root_.div_lt_self hlogd_pos hll_gt1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h2A_pos : 0 < 2 * A := by positivity
  have hlog_bound : A * Real.log (d : ℝ) < 2 * A ^ 2 + (d : ℝ) / 2 := by
    have hsplit : Real.log (d : ℝ) = Real.log (2 * A) + Real.log ((d : ℝ) / (2 * A)) := by
      rw [← Real.log_mul h2A_pos.ne' (_root_.div_pos hd_pos h2A_pos).ne',
        mul_div_cancel₀ _ h2A_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos h2A_pos
    have h2 := Real.log_le_sub_one_of_pos (_root_.div_pos hd_pos h2A_pos)
    have hsum : Real.log (d : ℝ) < 2 * A + (d : ℝ) / (2 * A) := by linarith
    have hmul : A * Real.log (d : ℝ) < A * (2 * A + (d : ℝ) / (2 * A)) :=
      mul_lt_mul_of_pos_left hsum hA_pos
    have hsimp : A * (2 * A + (d : ℝ) / (2 * A)) = 2 * A ^ 2 + (d : ℝ) / 2 := by
      have hA_ne : A ≠ 0 := hA_pos.ne'
      field_simp
    linarith
  have hL_pos : 0 < Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)) :=
    _root_.div_pos hlogd_pos (by linarith)
  have hcast_sub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
  rw [hcast_sub]
  calc C₀ * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ)))
      ≤ A * (Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hAC₀ hL_pos.le
    _ < A * Real.log (d : ℝ) := mul_lt_mul_of_pos_left hdiv_lt hA_pos
    _ < 2 * A ^ 2 + (d : ℝ) / 2 := hlog_bound
    _ < (d : ℝ) - 2 := by linarith

private lemma korobov_seed_lift_of_ge {C₀ C : ℝ} {d : ℕ}
    (hC₀ : 0 < C₀) (hC : C₀ + 2 ≤ C) (hd27 : 27 ≤ d)
    (hd_ceil : Nat.ceil (4 * (max 1 C₀) ^ 2) + 5 ≤ d) (hsq : Squarefree d)
    (hseed : HasBoundedZarembaNumerator d (C₀ * (Real.log d / Real.log (Real.log d)))) :
    1 ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) ∧
      ∀ (s : Finset ℕ) (e : ℕ → ℕ) (n : ℕ),
        s ⊆ d.primeFactors →
        (∏ p ∈ s, p) ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) →
        (∀ p ∈ s, e p < 2 ^ n) →
        HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n))
          (C * (Real.log d / Real.log (Real.log d))) := by
  set L : ℝ := Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))
  have hL1 : 1 < L := one_lt_log_div_log_log_of_three_le (by omega)
  have hC₀L_nonneg : 0 ≤ C₀ * L := by positivity
  have hCL_ge2 : 2 ≤ C * L := by nlinarith
  have hCL_nonneg : 0 ≤ C * L := by linarith
  refine ⟨one_mem_smallDivisors (by omega) (by linarith), fun s e n hs hmem he ↦ ?_⟩
  set M₀ : ℕ := Nat.floor (C₀ * L)
  set M : ℕ := Nat.floor (C * L)
  have hseed_nat : HasBoundedZarembaNumerator d (M₀ : ℝ) := by
    obtain ⟨a, ha1, had, hcop, hle⟩ := hseed
    exact hasBoundedZarembaNumerator_iff_nat.mpr
      ⟨a, ha1, had, hcop, (Nat.le_floor_iff hC₀L_nonneg).mpr hle⟩
  have hM₀_le : M₀ ≤ d - 2 := by
    have hlt := (Nat.floor_le hC₀L_nonneg).trans_lt (korobov_lt_sub_two_of_ge hd27 hd_ceil)
    exact_mod_cast hlt.le
  have hM_ge : M₀ + 2 ≤ M := by
    refine Nat.le_floor ?_
    push_cast
    have hfl : (M₀ : ℝ) ≤ C₀ * L := Nat.floor_le hC₀L_nonneg
    nlinarith
  have hprod_le : ∏ p ∈ s, p ≤ M + 1 := by
    have hle_CL : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ C * L := (mem_smallDivisors.mp hmem).2.2
    exact (Nat.le_floor hle_CL).trans (Nat.le_succ M)
  have hlift := hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_of_seed
    (by omega : 5 ≤ d) hsq hM₀_le hM_ge hseed_nat hs hprod_le he
  exact hlift.mono (Nat.floor_le hCL_nonneg)

/-- **Eventual squarefree-seed generalization of the Moshchevitin–Murphy–Shkredov Korobov bound**:
assuming the Moshchevitin–Murphy–Shkredov squarefree Korobov bound (Theorem 1.1; N. Moshchevitin,
B. Murphy, and I. Shkredov, *On Korobov Bound Concerning Zaremba's Conjecture*, *IMRN*, Vol. 2026,
Issue 6 (2026), rnag048, DOI `10.1093/imrn/rnag048`), there exist an absolute constant `C > 0` and
a threshold `D₀ ≥ 3` such that for every squarefree integer `d ≥ D₀`, `1` belongs to
`smallDivisors d (C * (log d / log log d))` and every composite denominator
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` with `s ⊆ d.primeFactors`,
`(∏ p ∈ s, p) ∈ smallDivisors d (C * (log d / log log d))`, and `∀ p ∈ s, e p < 2 ^ n` satisfies
`HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) (C * (log d / log log d))`. -/
theorem moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow_eventually
    (hMMS : ∃ C₀ > (0 : ℝ), ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ d : ℕ, Q₀ ≤ d → Squarefree d →
        HasBoundedZarembaNumerator d (C₀ * (Real.log d / Real.log (Real.log d)))) :
    ∃ C > (0 : ℝ), ∃ D₀ : ℕ, 3 ≤ D₀ ∧
      ∀ d : ℕ, D₀ ≤ d → Squarefree d →
        1 ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) ∧
        ∀ (s : Finset ℕ) (e : ℕ → ℕ) (n : ℕ),
          s ⊆ d.primeFactors →
          (∏ p ∈ s, p) ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) →
          (∀ p ∈ s, e p < 2 ^ n) →
          HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n))
            (C * (Real.log d / Real.log (Real.log d))) := by
  obtain ⟨C₀, hC₀, Q₀, hQ₀, h_sqf⟩ := hMMS
  set D₀ : ℕ := max Q₀ (max 27 (Nat.ceil (4 * (max 1 C₀) ^ 2) + 5))
  refine ⟨C₀ + 2, by linarith, D₀, le_trans hQ₀ (le_max_left _ _), fun d hdD hsq ↦ ?_⟩
  have hdQ : Q₀ ≤ d := le_trans (le_max_left _ _) hdD
  have hd_rest : max 27 (Nat.ceil (4 * (max 1 C₀) ^ 2) + 5) ≤ d :=
    le_trans (le_max_right _ _) hdD
  exact korobov_seed_lift_of_ge hC₀ le_rfl (le_trans (le_max_left _ _) hd_rest)
    (le_trans (le_max_right _ _) hd_rest) hsq (h_sqf d hdQ hsq)

/-- **Uniform squarefree-seed generalization of the Moshchevitin–Murphy–Shkredov Korobov bound**:
assuming the Moshchevitin–Murphy–Shkredov squarefree Korobov bound (Theorem 1.1; N. Moshchevitin,
B. Murphy, and I. Shkredov, *On Korobov Bound Concerning Zaremba's Conjecture*, *IMRN*, Vol. 2026,
Issue 6 (2026), rnag048, DOI `10.1093/imrn/rnag048`), there exists an absolute constant `C > 0`
such that for every squarefree integer `d ≥ 3`, `1` belongs to
`smallDivisors d (C * (log d / log log d))` and every composite denominator
`(∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)` with `s ⊆ d.primeFactors`,
`(∏ p ∈ s, p) ∈ smallDivisors d (C * (log d / log log d))`, and `∀ p ∈ s, e p < 2 ^ n` satisfies
`HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) (C * (log d / log log d))`. -/
theorem moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow
    (hMMS : ∃ C₀ > (0 : ℝ), ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ d : ℕ, Q₀ ≤ d → Squarefree d →
        HasBoundedZarembaNumerator d (C₀ * (Real.log d / Real.log (Real.log d)))) :
    ∃ C > (0 : ℝ), ∀ d : ℕ, 3 ≤ d → Squarefree d →
      1 ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) ∧
      ∀ (s : Finset ℕ) (e : ℕ → ℕ) (n : ℕ),
        s ⊆ d.primeFactors →
        (∏ p ∈ s, p) ∈ smallDivisors d (C * (Real.log d / Real.log (Real.log d))) →
        (∀ p ∈ s, e p < 2 ^ n) →
        HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n))
          (C * (Real.log d / Real.log (Real.log d))) := by
  obtain ⟨C₀, hC₀, Q₀, _, h_sqf⟩ := hMMS
  set D₀ : ℕ := max Q₀ (max 27 (Nat.ceil (4 * (max 1 C₀) ^ 2) + 5))
  set C : ℝ := max (C₀ + 2) (D₀ : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith : 0 < C₀ + 2) (le_max_left _ _)
  refine ⟨C, hC_pos, fun d hd3 hsq ↦ ?_⟩
  by_cases hdD : D₀ ≤ d
  · have hdQ : Q₀ ≤ d := le_trans (le_max_left _ _) hdD
    have hd_rest : max 27 (Nat.ceil (4 * (max 1 C₀) ^ 2) + 5) ≤ d :=
      le_trans (le_max_right _ _) hdD
    exact korobov_seed_lift_of_ge hC₀ (le_max_left _ _) (le_trans (le_max_left _ _) hd_rest)
      (le_trans (le_max_right _ _) hd_rest) hsq (h_sqf d hdQ hsq)
  · set L : ℝ := Real.log (d : ℝ) / Real.log (Real.log (d : ℝ))
    have hL1 : 1 < L := one_lt_log_div_log_log_of_three_le hd3
    have hC_ge2 : 2 ≤ C := le_trans (by linarith : (2 : ℝ) ≤ C₀ + 2) (le_max_left _ _)
    refine ⟨one_mem_smallDivisors (by omega) (by nlinarith), fun s e n hs _ _ ↦ ?_⟩
    have hself : HasBoundedZarembaNumerator ((∏ p ∈ s, p ^ e p) * d ^ (2 ^ n)) (d : ℝ) :=
      hasBoundedZarembaNumerator_prod_pow_mul_pow_two_pow_le_self hd3 hsq hs
    have hd_le_D₀ : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : d ≤ D₀)
    have hD₀_le_C : (D₀ : ℝ) ≤ C := le_max_right _ _
    have hd_le_CL : (d : ℝ) ≤ C * L := by
      calc (d : ℝ) ≤ (D₀ : ℝ) * 1 := by linarith
        _ ≤ (D₀ : ℝ) * L := mul_le_mul_of_nonneg_left hL1.le (Nat.cast_nonneg D₀)
        _ ≤ C * L := mul_le_mul_of_nonneg_right hD₀_le_C (by linarith)
    exact hself.mono hd_le_CL

/-- **Dyadic-power squarefree Korobov corollary (`s = ∅`)**: assuming the
Moshchevitin–Murphy–Shkredov squarefree Korobov bound (Theorem 1.1; N. Moshchevitin, B. Murphy, and
I. Shkredov, *On Korobov Bound Concerning Zaremba's Conjecture*, *IMRN*, Vol. 2026, Issue 6 (2026),
rnag048, DOI `10.1093/imrn/rnag048`), there exists an absolute constant `C > 0` such that for every
squarefree integer `d ≥ 3` and every `n : ℕ`, the dyadic power `d ^ (2 ^ n)` satisfies
`HasBoundedZarembaNumerator (d ^ (2 ^ n)) (C * (log d / log log d))` with a bound independent of
`n`. -/
theorem moshchevitin_murphy_shkredov_pow_two_pow
    (hMMS : ∃ C₀ > (0 : ℝ), ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ d : ℕ, Q₀ ≤ d → Squarefree d →
        HasBoundedZarembaNumerator d (C₀ * (Real.log d / Real.log (Real.log d)))) :
    ∃ C > (0 : ℝ), ∀ d : ℕ, 3 ≤ d → Squarefree d → ∀ n : ℕ,
      HasBoundedZarembaNumerator (d ^ (2 ^ n))
        (C * (Real.log d / Real.log (Real.log d))) := by
  obtain ⟨C, hC, hunif⟩ := moshchevitin_murphy_shkredov_prod_pow_mul_pow_two_pow hMMS
  refine ⟨C, hC, fun d hd3 hsq n ↦ ?_⟩
  obtain ⟨h1_mem, hgen⟩ := hunif d hd3 hsq
  simpa using hgen ∅ (fun _ ↦ 0) n (Finset.empty_subset _) (by simpa using h1_mem) (by simp)

end KorobovGeneralizations

end Papers.arxiv_2310_09801
