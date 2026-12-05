module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_03988.SergeevConstruction

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev Prime Bounds and Asymptotic Density of Sergeev's $B_k$-Sequence

This module formalizes the Chebyshev prime upper bound and the $n^{k + o(k)}$ asymptotic
density estimates for Sergeev's explicit finite $B_k$-sequence $H[n, k]$ from Igor S. Sergeev,
*An explicit finite $B_k$-sequence* (`arXiv:2304.03988`, 2023-04-08 preprint).

## Main results

* `nth_prime_lt_two_mul_logb`: Chebyshev upper bound
  $p_n < 2 n \log_2 (n + 2)$ for all $n \ge 1$.
* `sergeevModulus_lt_pow_lt`: Modulus and prime-power chain
  $2^{r-2} < p_n^k < (2 n \log_2 (n + 2))^k$ for $n, k \ge 1$.
* `sergeevFinset_lt_bound` and `intSergeevFinset_natAbs_lt_bound`: Elementwise upper bounds
  $h < (2 n \log_2 (n + 2))^k$ for `sergeevFinset n k` and `intSergeevFinset n k`.
* `tendsto_sergeev_exponent_excess`: Convergence
  $\log(2 \log_2 (n + 2)) / \log n \to 0$ as $n \to \infty$.
* `sergeev_density_asymptotic` and `intSergeev_density_asymptotic`: For every $\varepsilon > 0$,
  for sufficiently large $n$ and all $k \ge 1$, the modulus and all elements of $H[n, k]$ are
  strictly bounded by $n^{(1 + \varepsilon) k}$.
-/

public section

namespace Papers.arxiv_2304_03988

private lemma div_log_le_div_log {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hexp : Real.exp 1 < a := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) ha
  have hlog_a_gt : 1 < Real.log a := (Real.lt_log_iff_exp_lt ha0).mpr hexp
  have hlog_a : 0 < Real.log a := by linarith
  have hlog_b : 0 < Real.log b := lt_of_lt_of_le hlog_a (Real.log_le_log ha0 hab)
  have hsub : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hmul : a * (Real.log b - Real.log a) ≤ (b - a) * Real.log a := by
    calc a * (Real.log b - Real.log a)
        ≤ a * ((b - a) / a) := mul_le_mul_of_nonneg_left hsub ha0.le
      _ = b - a := by field_simp
      _ ≤ (b - a) * Real.log a := le_mul_of_one_le_right (sub_nonneg.mpr hab) hlog_a_gt.le
  rw [div_le_div_iff₀ hlog_a hlog_b]
  linarith

private lemma logb_two_le_sub_one {y : ℝ} (hy : 2 ≤ y) :
    Real.logb 2 y ≤ y - 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set t : ℝ := y - 2
  have ht0 : 0 ≤ t := sub_nonneg.mpr hy
  have hy_eq : y = 2 * (1 + t / 2) := by ring
  have h1t : 0 < 1 + t / 2 := by linarith
  have hlog_y : Real.log y ≤ (y - 1) * Real.log 2 := by
    conv_lhs => rw [hy_eq, Real.log_mul (by norm_num) h1t.ne']
    have hle1 : Real.log (1 + t / 2) ≤ t / 2 := by
      linarith [Real.log_le_sub_one_of_pos h1t]
    have hle2 : t / 2 ≤ t * Real.log 2 := by
      calc t / 2 = t * (1 / 2) := by ring
        _ ≤ t * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_half ht0
    calc Real.log 2 + Real.log (1 + t / 2)
        ≤ Real.log 2 + t * Real.log 2 := by linarith
      _ = (y - 1) * Real.log 2 := by ring
  rw [← Real.log_div_log, div_le_iff₀ hlog2_pos]
  exact hlog_y

private lemma two_le_logb_two_add_two {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Real.logb 2 (n + 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow, Nat.cast_ofNat] at h4
  rw [← Real.log_div_log, le_div_iff₀ hlog2_pos]
  exact h4

private lemma nat_mul_logb_two_sub_one_lt {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.logb 2 (2 * (n : ℝ) * Real.logb 2 (n + 2) - 1) <
      2 * (n : ℝ) * Real.logb 2 (n + 2) - 1 := by
  set y : ℝ := Real.logb 2 (n + 2)
  set u : ℝ := 2 * (n : ℝ) * y
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy_ge : 2 ≤ y := two_le_logb_two_add_two hn
  have hy_pos : 0 < y := by linarith
  have hu_ge : 8 ≤ u := by
    calc (8 : ℝ) = 2 * 2 * 2 := by norm_num
      _ ≤ 2 * (n : ℝ) * y := by gcongr
  have hu1_pos : 0 < u - 1 := by linarith
  have hA : (n : ℝ) * (1 + Real.logb 2 y) ≤ (n : ℝ) * y :=
    mul_le_mul_of_nonneg_left (by linarith [logb_two_le_sub_one hy_ge]) hn_pos.le
  have hB : 1 < (n : ℝ) * (y - Real.logb 2 n) := by
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hlog_neg : Real.log ((n : ℝ) / ((n : ℝ) + 2)) ≤ -(2 / ((n : ℝ) + 2)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn2_pos)
      have heq : (n : ℝ) / ((n : ℝ) + 2) - 1 = -(2 / ((n : ℝ) + 2)) := by field_simp; ring
      linarith
    have hsub_log : 2 / ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - Real.log n := by
      rw [← Real.log_div hn2_pos.ne' hn_pos.ne',
        show ((n : ℝ) + 2) / (n : ℝ) = ((n : ℝ) / ((n : ℝ) + 2))⁻¹ by field_simp,
        Real.log_inv]
      linarith
    have hmul_sub : 1 ≤ (n : ℝ) * (Real.log ((n : ℝ) + 2) - Real.log n) := by
      have h2n : 1 ≤ 2 * (n : ℝ) / ((n : ℝ) + 2) := (le_div_iff₀ hn2_pos).mpr (by linarith)
      calc (1 : ℝ) ≤ 2 * (n : ℝ) / ((n : ℝ) + 2) := h2n
        _ = (n : ℝ) * (2 / ((n : ℝ) + 2)) := by ring
        _ ≤ (n : ℝ) * (Real.log ((n : ℝ) + 2) - Real.log n) :=
          mul_le_mul_of_nonneg_left hsub_log hn_pos.le
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hdiff_eq : (n : ℝ) * (y - Real.logb 2 n) =
        ((n : ℝ) * (Real.log ((n : ℝ) + 2) - Real.log n)) / Real.log 2 := by
      simp only [y]
      rw [← Real.log_div_log, ← Real.log_div_log]
      ring
    rw [hdiff_eq, lt_div_iff₀ hlog2_pos, one_mul]
    exact lt_of_lt_of_le hlog2_lt hmul_sub
  have hlogu_eq : Real.logb 2 u = 1 + Real.logb 2 n + Real.logb 2 y := by
    have h2n_ne : (2 * (n : ℝ)) ≠ 0 := by positivity
    rw [← Real.log_div_log, ← Real.log_div_log, ← Real.log_div_log]
    simp only [u]
    rw [Real.log_mul h2n_ne hy_pos.ne', Real.log_mul (by norm_num) hn_pos.ne']
    field_simp
  have hlt_u : (n : ℝ) * Real.logb 2 u < u - 1 := by
    calc (n : ℝ) * Real.logb 2 u
        = (n : ℝ) * (1 + Real.logb 2 y) + (n : ℝ) * Real.logb 2 n := by rw [hlogu_eq]; ring
      _ ≤ (n : ℝ) * y + (n : ℝ) * Real.logb 2 n := by linarith
      _ < (n : ℝ) * y + (n : ℝ) * Real.logb 2 n + ((n : ℝ) * (y - Real.logb 2 n) - 1) := by
          linarith
      _ = u - 1 := by simp only [u]; ring
  have hlog_mono : Real.logb 2 (u - 1) < Real.logb 2 u := by
    rw [← Real.log_div_log, ← Real.log_div_log, div_lt_div_iff_of_pos_right hlog2_pos]
    exact Real.log_lt_log hu1_pos (by linarith)
  calc (n : ℝ) * Real.logb 2 (u - 1)
      < (n : ℝ) * Real.logb 2 u := mul_lt_mul_of_pos_left hlog_mono hn_pos
    _ < u - 1 := hlt_u

/-- Chebyshev upper bound on the `n`-th odd prime (`Nat.nth Nat.Prime n`, where `n ≥ 1`):
$p_n < 2 n \log_2 (n + 2)$. -/
theorem nth_prime_lt_two_mul_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime n : ℝ) < 2 * (n : ℝ) * Real.logb 2 (n + 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.nth_prime_one_eq_three]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pow : (3 : ℝ) * Real.log 2 < (2 : ℝ) * Real.log 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num, ← Real.log_div_log,
      mul_one, ← mul_div_assoc, lt_div_iff₀ hlog2_pos]
    exact hlog_pow
  · by_contra! hge
    set p : ℕ := Nat.nth Nat.Prime n
    have hp5 : 5 ≤ p := by
      have : Nat.nth Nat.Prime 2 ≤ p := Nat.nth_monotone Nat.infinite_setOfPred_prime hn2
      rwa [Nat.nth_prime_two_eq_five] at this
    set m : ℕ := p - 1
    have hm4 : 4 ≤ m := by omega
    have hm_cast : (m : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcheb : (m : ℝ) * Real.log 2 / Real.log m ≤ (Nat.primeCounting m : ℝ) :=
      Chebyshev.pi_ge_of_four_le hm4
    have hpi_eq : Nat.primeCounting m = n := by
      simp only [m, p]
      rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq]
    rw [hpi_eq] at hcheb
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hm_div : (m : ℝ) / Real.log m ≤ (n : ℝ) / Real.log 2 := by
      rw [div_le_div_iff₀ hlogm_pos hlog2_pos]
      exact (div_le_iff₀ hlogm_pos).mp hcheb
    set u : ℝ := 2 * (n : ℝ) * Real.logb 2 (n + 2)
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hy_ge : 2 ≤ Real.logb 2 (n + 2) := two_le_logb_two_add_two hn2
    have hu_ge : 8 ≤ u := by
      calc (8 : ℝ) = 2 * 2 * 2 := by norm_num
        _ ≤ 2 * (n : ℝ) * Real.logb 2 (n + 2) := by gcongr
    have hmono : (u - 1) / Real.log (u - 1) ≤ (m : ℝ) / Real.log m :=
      div_log_le_div_log (by linarith) (by linarith)
    have hstrict : (n : ℝ) / Real.log 2 < (u - 1) / Real.log (u - 1) := by
      have hlog_u1_pos : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
      rw [div_lt_div_iff₀ hlog2_pos hlog_u1_pos]
      have hlt := nat_mul_logb_two_sub_one_lt hn2
      rw [← Real.log_div_log] at hlt
      calc (n : ℝ) * Real.log (u - 1)
          = ((n : ℝ) * (Real.log (u - 1) / Real.log 2)) * Real.log 2 := by field_simp
        _ < (u - 1) * Real.log 2 := mul_lt_mul_of_pos_right hlt hlog2_pos
    linarith

/-- For `1 ≤ n` and `1 ≤ k`, Sergeev's modulus satisfies
`sergeevModulus n k < (Nat.nth Nat.Prime n) ^ k < (2 * n * log_2 (n + 2)) ^ k`. -/
theorem sergeevModulus_lt_pow_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (sergeevModulus n k : ℝ) < (Nat.nth Nat.Prime n : ℝ) ^ k ∧
      (Nat.nth Nat.Prime n : ℝ) ^ k < (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k :=
  ⟨by exact_mod_cast two_pow_sub_two_lt_nth_prime_pow hn hk,
   pow_lt_pow_left₀ (nth_prime_lt_two_mul_logb hn) (Nat.cast_nonneg _) (by omega)⟩

/-- Every element `h ∈ sergeevFinset n k` satisfies `h < (2 * n * log_2 (n + 2)) ^ k`. -/
theorem sergeevFinset_lt_bound {n k h : ℕ} (hh : h ∈ sergeevFinset n k) :
    (h : ℝ) < (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k := by
  obtain ⟨i, hi, rfl⟩ := mem_sergeevFinset_iff.mp hh
  have hn : 1 ≤ n := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hlt_mod : (sergeevTerm n k i : ℝ) < (sergeevModulus n k : ℝ) := by
    exact_mod_cast sergeevTerm_lt n k i
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hmod1 : sergeevModulus n 0 = 1 := by
      rw [sergeevModulus_def, sergeevBitLen_def, pow_zero, Nat.clog_one_right]
      norm_num
    rw [pow_zero]
    rw [hmod1, Nat.cast_one] at hlt_mod
    exact hlt_mod
  · obtain ⟨h1, h2⟩ := sergeevModulus_lt_pow_lt hn hk
    exact hlt_mod.trans (h1.trans h2)

/-- Every element `x ∈ intSergeevFinset n k` satisfies
`x.natAbs < (2 * n * log_2 (n + 2)) ^ k`. -/
theorem intSergeevFinset_natAbs_lt_bound {n k : ℕ} {x : ℤ} (hx : x ∈ intSergeevFinset n k) :
    (x.natAbs : ℝ) < (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k := by
  rw [intSergeevFinset_def, Finset.mem_image] at hx
  obtain ⟨h, hh, rfl⟩ := hx
  rw [Int.natAbs_natCast]
  exact sergeevFinset_lt_bound hh

/-- The relative exponent excess `log (2 * log_2 (n + 2)) / log n` tends to `0` as `n → ∞`. -/
theorem tendsto_sergeev_exponent_excess :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * Real.logb 2 (n + 2)) / Real.log n)
      Filter.atTop (nhds 0) := by
  have hlog_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_log :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlog_nat ((max b 0) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 4 / Real.log 2
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ Real.log C / Real.log (n : ℝ) + 2 / Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog_nat).add
      (tendsto_const_nhds.div_atTop hsqrt_log)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨3, fun n hn ↦ ?_⟩
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have h2logb_gt : 1 < 2 * Real.logb 2 (n + 2) := by
      have hlog_n2 : Real.log 2 < Real.log ((n : ℝ) + 2) :=
        Real.log_lt_log (by norm_num) (by linarith)
      rw [← Real.log_div_log]
      have h1 : 1 < Real.log ((n : ℝ) + 2) / Real.log 2 := (one_lt_div hlog2_pos).mpr hlog_n2
      linarith
    exact div_nonneg (Real.log_nonneg h2logb_gt.le) hlogn_pos.le
  · rw [Filter.eventually_atTop]
    refine ⟨3, fun n hn ↦ ?_⟩
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hexp : Real.exp 1 < (n : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hn3
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlog_n2_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have h2logb_pos : 0 < 2 * Real.logb 2 (n + 2) := by
      have : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      rw [← Real.log_div_log]
      positivity
    have h2logb_le : 2 * Real.logb 2 (n + 2) ≤ C * Real.log (n : ℝ) := by
      simp only [C]
      rw [← Real.log_div_log]
      calc 2 * (Real.log ((n : ℝ) + 2) / Real.log 2)
          = (2 / Real.log 2) * Real.log ((n : ℝ) + 2) := by ring
        _ ≤ (2 / Real.log 2) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_n2_le (by positivity)
        _ = (4 / Real.log 2) * Real.log (n : ℝ) := by ring
    have hlog_prod : Real.log (2 * Real.logb 2 (n + 2)) ≤
        Real.log C + Real.log (Real.log (n : ℝ)) := by
      calc Real.log (2 * Real.logb 2 (n + 2))
          ≤ Real.log (C * Real.log (n : ℝ)) := Real.log_le_log h2logb_pos h2logb_le
        _ = Real.log C + Real.log (Real.log (n : ℝ)) :=
            Real.log_mul (by positivity) hlogn_pos.ne'
    have hlog_log_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
      set u : ℝ := Real.log (n : ℝ)
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hlogn_pos
      have hle1 : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      calc Real.log u = Real.log (Real.sqrt u ^ (2 : ℕ)) := by rw [Real.sq_sqrt hlogn_pos.le]
        _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow, Nat.cast_ofNat]
        _ ≤ 2 * Real.sqrt u := by linarith
    have hdiv_sqrt :
        2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) =
          2 / Real.sqrt (Real.log (n : ℝ)) := by
      have hsqrt_ne : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogn_pos).ne'
      rw [div_eq_div_iff hlogn_pos.ne' hsqrt_ne, mul_assoc, Real.mul_self_sqrt hlogn_pos.le,
        mul_comm]
    calc Real.log (2 * Real.logb 2 (n + 2)) / Real.log (n : ℝ)
        ≤ (Real.log C + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_prod hlogn_pos.le
      _ ≤ (Real.log C + 2 * Real.sqrt (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlogn_pos.le
      _ = Real.log C / Real.log (n : ℝ) + 2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
            ring
      _ = Real.log C / Real.log (n : ℝ) + 2 / Real.sqrt (Real.log (n : ℝ)) := by
            rw [hdiv_sqrt]

/-- Asymptotic $n^{k + o(k)}$ density bound for `sergeevModulus n k` and `sergeevFinset n k`:
for every `ε > 0`, for all sufficiently large `n` and all `k ≥ 1`, both `sergeevModulus n k`
and every element of `sergeevFinset n k` are strictly bounded by `n ^ (k + ε * k)`. -/
theorem sergeev_density_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k →
      (sergeevModulus n k : ℝ) < (n : ℝ) ^ ((k : ℝ) + ε * k) ∧
        ∀ h ∈ sergeevFinset n k, (h : ℝ) < (n : ℝ) ^ ((k : ℝ) + ε * k) := by
  have hev := (tendsto_order.1 tendsto_sergeev_exponent_excess).2 ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max N₁ 2, fun n hn k hk ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_lt : Real.log (2 * Real.logb 2 (n + 2)) < ε * Real.log (n : ℝ) :=
    (div_lt_iff₀ hlogn_pos).mp (hN₁ n hn1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2logb_pos : 0 < 2 * Real.logb 2 (n + 2) := by
    have : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
    rw [← Real.log_div_log]
    positivity
  have hbase_lt : 2 * (n : ℝ) * Real.logb 2 (n + 2) < (n : ℝ) ^ (1 + ε) := by
    have hprod_pos : 0 < 2 * (n : ℝ) * Real.logb 2 (n + 2) := by nlinarith
    have hlog_prod : Real.log (2 * (n : ℝ) * Real.logb 2 (n + 2)) < Real.log (n : ℝ) * (1 + ε) := by
      rw [show 2 * (n : ℝ) * Real.logb 2 (n + 2) = (n : ℝ) * (2 * Real.logb 2 (n + 2)) by ring,
        Real.log_mul hn_pos.ne' h2logb_pos.ne']
      linarith
    rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hprod_pos]
    exact Real.exp_lt_exp.mpr hlog_prod
  have hpow_lt : (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k < (n : ℝ) ^ ((k : ℝ) + ε * k) := by
    have hk_lt : (2 * (n : ℝ) * Real.logb 2 (n + 2)) ^ k < ((n : ℝ) ^ (1 + ε)) ^ k :=
      pow_lt_pow_left₀ hbase_lt (by nlinarith) (by omega)
    have hrpow_eq : ((n : ℝ) ^ (1 + ε)) ^ k = (n : ℝ) ^ ((k : ℝ) + ε * k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    rwa [hrpow_eq] at hk_lt
  obtain ⟨hmod_lt, hp_lt⟩ := sergeevModulus_lt_pow_lt (by omega : 1 ≤ n) hk
  have hmod_bound : (sergeevModulus n k : ℝ) < (n : ℝ) ^ ((k : ℝ) + ε * k) :=
    hmod_lt.trans (hp_lt.trans hpow_lt)
  refine ⟨hmod_bound, fun h hh ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_sergeevFinset_iff.mp hh
  have hterm_lt : (sergeevTerm n k i : ℝ) < (sergeevModulus n k : ℝ) := by
    exact_mod_cast sergeevTerm_lt n k i
  exact hterm_lt.trans hmod_bound

/-- Asymptotic $n^{k + o(k)}$ density bound for `intSergeevFinset n k`:
for every `ε > 0`, for all sufficiently large `n` and all `k ≥ 1`, every element `x` of
`intSergeevFinset n k` satisfies `x.natAbs < n ^ (k + ε * k)`. -/
theorem intSergeev_density_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k →
      ∀ x ∈ intSergeevFinset n k, (x.natAbs : ℝ) < (n : ℝ) ^ ((k : ℝ) + ε * k) := by
  obtain ⟨N, hN⟩ := sergeev_density_asymptotic hε
  refine ⟨N, fun n hn k hk x hx ↦ ?_⟩
  rw [intSergeevFinset_def, Finset.mem_image] at hx
  obtain ⟨h, hh, rfl⟩ := hx
  rw [Int.natAbs_natCast]
  exact (hN n hn k hk).2 h hh

end Papers.arxiv_2304_03988
