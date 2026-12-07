module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Papers.arxiv_2303_15478.FloorGenerating

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Logarithmic and Binomial-Fibonacci Floor Series

This module formalizes the logarithmic telescoping floor series, half-integer logarithmic series,
numerical golden-ratio series evaluations, the corrected Prudnikov–Brychkov–Marichev evaluation
with a concrete counterexample for the omitted polynomial prefix when `m ≥ 3`, and the
Fibonacci-valued binomial-floor power series from Section 2 of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`).

## Main declarations

* `complex_hasSum_div_mul_pow_div_sub`, `complex_tsum_div_mul_pow_div_sub`,
  `complex_hasSum_neg_one_pow_mul_div_mul_pow_div_add`,
  `complex_tsum_neg_one_pow_mul_div_mul_pow_div_add`, `real_hasSum_div_mul_pow_div_sub`,
  `real_tsum_div_mul_pow_div_sub`, `real_hasSum_neg_one_pow_mul_div_mul_pow_div_add`,
  `real_tsum_neg_one_pow_mul_div_mul_pow_div_add`: telescoping logarithmic floor power series over
  `ℂ` and `ℝ`.
* `hasSum_div_two_mul_pow_div`, `tsum_div_two_mul_pow_div`,
  `hasSum_neg_one_pow_mul_div_two_mul_pow_div`,
  `tsum_neg_one_pow_mul_div_two_mul_pow_div`: logarithmic floor series with divisor `2`.
* `hasSum_one_fifth_pow_mul_div_two_mul_add_one`,
  `tsum_one_fifth_pow_mul_div_two_mul_add_one`,
  `hasSum_five_ninths_pow_mul_div_two_mul_add_one`,
  `tsum_five_ninths_pow_mul_div_two_mul_add_one`,
  `hasSum_four_fifths_pow_mul_div_two_mul_add_one`,
  `tsum_four_fifths_pow_mul_div_two_mul_add_one`,
  `hasSum_forty_five_forty_ninths_pow_mul_div_two_mul_add_one`,
  `tsum_forty_five_forty_ninths_pow_mul_div_two_mul_add_one`: golden-ratio logarithmic series at
  `x ∈ {1 / 5, 5 / 9, 4 / 5, 45 / 49}`.
* `hasSum_pow_div_two_mul_add`, `tsum_pow_div_two_mul_add`, `tsum_pow_div_two_mul_add_of_le_two`,
  `tsum_one_fifth_pow_div_two_mul_add_three_ne`, `hasSum_one_div_two_mul_add_one_mul_five_pow`,
  `tsum_one_div_two_mul_add_one_mul_five_pow`: exact evaluation of `∑_{k = 0}^∞ x^k / (2k + m)` for
  `1 ≤ m` and `x ∈ (0, 1)`, matching the unadjusted source expression for `m ∈ {1, 2}` and refuting
  it at `(m, x) = (3, 1 / 5)`.
* `hasSum_div_five_pow_mul_choose_two_mul_add_one`,
  `tsum_div_five_pow_mul_choose_two_mul_add_one`, `hasSum_div_five_pow_mul_choose_two_mul`,
  `tsum_div_five_pow_mul_choose_two_mul`: Fibonacci-valued binomial floor series over `5^{n + 2}`.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`):
  * Section 2, Example 3, Remark 3 (lines 276–310).
  * Section 2, binomial-Fibonacci identities (lines 363–369).
  * Section 2, Lemma 5 (Equation (14), lines 405–422).

## Formalization Notes

* Section 2, Remark 3 (`main.tex` line 302, citing Prudnikov–Brychkov–Marichev Formula 5.2.4): the
  displayed identity
  `∑_{k = 0}^∞ x^k / (2k + m) = (1 / (2 x^{m / 2})) (-log(1 - √x) + (-1)^{m + 1} log(1 + √x))`
  omits the finite initial Taylor partial sum
  `∑_{j = 0}^{m - 2} (1 + (-1)^{m + j + 1}) (√x)^{j + 1} / (j + 1)` inside the parentheses. For
  `m = 1` and `m = 2` (including the `m = 1, x = 1 / 5` specialization), the omitted finite sum is
  identically zero (`tsum_pow_div_two_mul_add_of_le_two`); for `m ≥ 3` it is nonzero (e.g. at
  `m = 3, x = 1 / 5` the two sides differ by `5`, `tsum_one_fifth_pow_div_two_mul_add_three_ne`).
  The exact identity for all `m ≥ 1` and `x ∈ (0, 1)` is formalized in `tsum_pow_div_two_mul_add`.
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Complex telescoping logarithmic floor series -/

section ComplexLogSeries

private theorem tendsto_log_one_sub_mul_pow_add_one {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ)))
      Filter.atTop (nhds (-(1 / (k : ℂ)) * Complex.log (1 - z ^ k))) := by
  have hzk : ‖z ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hlog : HasSum (fun q : ℕ ↦ z ^ (k * (q + 1)) / ((q + 1 : ℕ) : ℂ))
      (-Complex.log (1 - z ^ k)) := by
    refine (Complex.hasSum_taylorSeries_neg_log' hzk).congr_fun fun q ↦ ?_
    rw [← pow_mul]; simp
  have hlog_div : HasSum (fun q : ℕ ↦ (1 / (k : ℂ)) * (z ^ (k * (q + 1)) / ((q + 1 : ℕ) : ℂ)))
      (-(1 / (k : ℂ)) * Complex.log (1 - z ^ k)) := by
    simpa [mul_neg] using hlog.mul_left (1 / (k : ℂ))
  have htend : Filter.Tendsto (fun M : ℕ ↦ ∑ q ∈ Finset.range M,
      (1 / (k : ℂ)) * (z ^ (k * (q + 1)) / ((q + 1 : ℕ) : ℂ)))
      Filter.atTop (nhds (-(1 / (k : ℂ)) * Complex.log (1 - z ^ k))) :=
    hlog_div.tendsto_sum_nat
  have hrew (N : ℕ) :
      ∑ n ∈ Finset.range N, (((n + 1) / k : ℕ) : ℂ) *
          (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ)) =
        (∑ q ∈ Finset.range (N / k),
            (1 / (k : ℂ)) * (z ^ (k * (q + 1)) / ((q + 1 : ℕ) : ℂ))) -
          ((N / k : ℕ) : ℂ) * z ^ (N + 1) / ((N + 1 : ℕ) : ℂ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hdiv : k ∣ N + 1
      · obtain ⟨q, hq⟩ := hdiv
        have hq_pos : 1 ≤ q := by
          rcases q with _ | q'
          · simp at hq
          · omega
        have hN_div : N / k = q - 1 := by
          have h1 : k * (q - 1) ≤ N := by
            have := Nat.mul_sub_left_distrib k q 1
            omega
          have h2 : N < k * (q - 1) + k := by
            have := Nat.mul_sub_left_distrib k q 1
            omega
          rw [show N = k * (q - 1) + (N - k * (q - 1)) by omega, Nat.mul_add_div hk,
            Nat.div_eq_of_lt (by omega), add_zero]
        have hN1_div : (N + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
        have hq_succ : q = (q - 1) + 1 := by omega
        rw [hN_div, hN1_div]
        conv_rhs => rw [hq_succ, Finset.sum_range_succ, ← hq_succ]
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_cast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
          rw [Nat.cast_sub hq_pos, Nat.cast_one]
        have hN1_cast : ((N + 1 : ℕ) : ℂ) = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
        have hN1c : (N : ℂ) + 1 = (k : ℂ) * (q : ℂ) := by exact_mod_cast hq
        have hN2c : (N : ℂ) + 2 = (k : ℂ) * (q : ℂ) + 1 := by
          have : N + 2 = k * q + 1 := by omega
          exact_mod_cast this
        have hN1_1c : ((N + 1 + 1 : ℕ) : ℂ) = (k : ℂ) * (q : ℂ) + 1 := by
          have : N + 1 + 1 = k * q + 1 := by omega
          exact_mod_cast this
        rw [← hq, hq_cast, hN1_cast, hN1c, hN2c, hN1_1c]
        field_simp
        ring
      · have hN_div : (N + 1) / k = N / k := by
          have hrem_pos : 0 < (N + 1) % k :=
            Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
          have hmod : (N + 1) = k * ((N + 1) / k) + (N + 1) % k :=
            (Nat.div_add_mod (N + 1) k).symm
          have hN_eq : N = k * ((N + 1) / k) + ((N + 1) % k - 1) := by omega
          have hlt : (N + 1) % k - 1 < k := by
            have := Nat.mod_lt (N + 1) hk
            omega
          conv_rhs => rw [hN_eq, Nat.mul_add_div hk, Nat.div_eq_of_lt hlt, add_zero]
        rw [hN_div]
        have hN1c : ((N + 1 : ℕ) : ℂ) = (N : ℂ) + 1 := by push_cast; ring
        have hN2c : ((N + 2 : ℕ) : ℂ) = (N : ℂ) + 2 := by push_cast; ring
        rw [hN1c, hN2c]
        ring
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ ((N / k : ℕ) : ℂ) * z ^ (N + 1) / ((N + 1 : ℕ) : ℂ))
      Filter.atTop (nhds 0) := by
    have hnorm : Filter.Tendsto
        (fun N : ℕ ↦ ‖((N / k : ℕ) : ℂ) * z ^ (N + 1) / ((N + 1 : ℕ) : ℂ)‖)
        Filter.atTop (nhds 0) := by
      have hb : ∀ N : ℕ, ‖((N / k : ℕ) : ℂ) * z ^ (N + 1) / ((N + 1 : ℕ) : ℂ)‖ ≤ ‖z‖ ^ N := by
        intro N
        rw [norm_div, norm_mul, norm_natCast, norm_natCast, norm_pow]
        have hle1 : ((N / k : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (Nat.div_le_self N k).trans (Nat.le_succ N)
        calc
          ((N / k : ℕ) : ℝ) * ‖z‖ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)
            = (((N / k : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) * (‖z‖ ^ N * ‖z‖) := by
                rw [pow_succ]; ring
          _ ≤ 1 * (‖z‖ ^ N * 1) := by gcongr
          _ = ‖z‖ ^ N := by ring
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hb
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hdiv_tend : Filter.Tendsto (fun N : ℕ ↦ N / k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨k * b, fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using hn)
  have hmain := (htend.comp hdiv_tend).sub htail
  rw [sub_zero] at hmain
  exact hmain.congr fun N ↦ (hrew N).symm

/-- Complex logarithmic telescoping floor series for `1 ≤ k` and `‖z‖ < 1` (`HasSum` form). -/
theorem complex_hasSum_div_mul_pow_div_sub {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ)))
      (-(1 / (k : ℂ)) * Complex.log (1 - z ^ k)) := by
  have hsumm : Summable (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℂ) *
      (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * ‖z‖ ^ (n + 1)) ?_ ?_
    · exact ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
        Nat.succ_injective).mul_left 2
    · intro n
      have hn1_le : (((n + 1) / k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.div_le_self (n + 1) k
      have hn2_le : (((n + 1) / k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (Nat.div_le_self (n + 1) k).trans (Nat.le_succ (n + 1))
      have hz_succ : ‖z‖ ^ (n + 2) ≤ ‖z‖ ^ (n + 1) := by
        calc ‖z‖ ^ (n + 2) = ‖z‖ ^ (n + 1) * ‖z‖ := pow_succ _ _
          _ ≤ ‖z‖ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hz.le (pow_nonneg (norm_nonneg _) _)
          _ = ‖z‖ ^ (n + 1) := mul_one _
      calc
        ‖(((n + 1) / k : ℕ) : ℂ) * (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ))‖
          ≤ (((n + 1) / k : ℕ) : ℝ) *
              (‖z ^ (n + 1) / (n + 1 : ℂ)‖ + ‖z ^ (n + 2) / (n + 2 : ℂ)‖) := by
              rw [norm_mul, norm_natCast]
              exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)
        _ = (((n + 1) / k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1) +
              (((n + 1) / k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * ‖z‖ ^ (n + 2) := by
              simp only [norm_div, norm_pow]
              have hc1 : ‖(n : ℂ) + 1‖ = ((n + 1 : ℕ) : ℝ) := by
                rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
              have hc2 : ‖(n : ℂ) + 2‖ = ((n + 2 : ℕ) : ℝ) := by
                rw [show (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
              rw [hc1, hc2]; ring
        _ ≤ 1 * ‖z‖ ^ (n + 1) + 1 * ‖z‖ ^ (n + 1) := by gcongr
        _ = 2 * ‖z‖ ^ (n + 1) := by ring
  exact hsumm.hasSum_iff_tendsto_nat.mpr (tendsto_log_one_sub_mul_pow_add_one hk hz)

/-- Complex logarithmic telescoping floor series for `1 ≤ k` and `‖z‖ < 1`. -/
theorem complex_tsum_div_mul_pow_div_sub {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / (n + 1 : ℂ) - z ^ (n + 2) / (n + 2 : ℂ)) =
      (-(1 / (k : ℂ)) * Complex.log (1 - z ^ k)) :=
  (complex_hasSum_div_mul_pow_div_sub hk hz).tsum_eq

/-- Alternating complex logarithmic telescoping floor series for `1 ≤ k` and `‖z‖ < 1`
(`HasSum` form). -/
theorem complex_hasSum_neg_one_pow_mul_div_mul_pow_div_add {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / (n + 1 : ℂ) + z ^ (n + 2) / (n + 2 : ℂ)))
      ((1 / (k : ℂ)) * Complex.log (1 - (-1 : ℂ) ^ k * z ^ k)) := by
  have h := (complex_hasSum_div_mul_pow_div_sub hk (z := -z) (by simpa using hz)).neg
  have hpow : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, show -(-(1 / (k : ℂ)) * Complex.log (1 - (-1 : ℂ) ^ k * z ^ k)) =
      (1 / (k : ℂ)) * Complex.log (1 - (-1 : ℂ) ^ k * z ^ k) by ring] at h
  exact h.congr_fun fun n ↦ by
    rw [neg_eq_neg_one_mul z, mul_pow, mul_pow, pow_succ (-1 : ℂ) n, pow_succ (-1 : ℂ) (n + 1)]
    ring

/-- Alternating complex logarithmic telescoping floor series for `1 ≤ k` and `‖z‖ < 1`. -/
theorem complex_tsum_neg_one_pow_mul_div_mul_pow_div_add {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (((n + 1) / k : ℕ) : ℂ) *
        (z ^ (n + 1) / (n + 1 : ℂ) + z ^ (n + 2) / (n + 2 : ℂ)) =
      (1 / (k : ℂ)) * Complex.log (1 - (-1 : ℂ) ^ k * z ^ k) :=
  (complex_hasSum_neg_one_pow_mul_div_mul_pow_div_add hk hz).tsum_eq

end ComplexLogSeries

/-! ### Real telescoping logarithmic floor series -/

section RealLogAndBinomialSeries

/-- Real logarithmic telescoping floor series for `1 ≤ k` and `|x| < 1` (`HasSum` form). -/
theorem real_hasSum_div_mul_pow_div_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / (n + 1 : ℝ) - x ^ (n + 2) / (n + 2 : ℝ)))
      (-(1 / (k : ℝ)) * Real.log (1 - x ^ k)) := by
  have hcx : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hc := Complex.reCLM.hasSum (complex_hasSum_div_mul_pow_div_sub hk hcx)
  have hpos : 0 ≤ 1 - x ^ k := by
    have hxk : |x ^ k| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
    linarith [(abs_lt.mp hxk).2]
  have hlog : (-(1 / (k : ℂ)) * Complex.log (1 - (x : ℂ) ^ k)) =
      ((-(1 / (k : ℝ)) * Real.log (1 - x ^ k) : ℝ) : ℂ) := by
    have harg : (1 - (x : ℂ) ^ k) = ((1 - x ^ k : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_log hpos]; push_cast; ring
  rw [hlog] at hc
  simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re] using hc

/-- Real logarithmic telescoping floor series for `1 ≤ k` and `|x| < 1`. -/
theorem real_tsum_div_mul_pow_div_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / (n + 1 : ℝ) - x ^ (n + 2) / (n + 2 : ℝ)) =
      (-(1 / (k : ℝ)) * Real.log (1 - x ^ k)) :=
  (real_hasSum_div_mul_pow_div_sub hk hx).tsum_eq

/-- Alternating real logarithmic telescoping floor series for `1 ≤ k` and `|x| < 1`
(`HasSum` form). -/
theorem real_hasSum_neg_one_pow_mul_div_mul_pow_div_add {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / (n + 1 : ℝ) + x ^ (n + 2) / (n + 2 : ℝ)))
      ((1 / (k : ℝ)) * Real.log (1 - (-1 : ℝ) ^ k * x ^ k)) := by
  have h := (real_hasSum_div_mul_pow_div_sub hk (x := -x) (by simpa using hx)).neg
  have hpow : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow, show -(-(1 / (k : ℝ)) * Real.log (1 - (-1 : ℝ) ^ k * x ^ k)) =
      (1 / (k : ℝ)) * Real.log (1 - (-1 : ℝ) ^ k * x ^ k) by ring] at h
  exact h.congr_fun fun n ↦ by
    rw [neg_eq_neg_one_mul x, mul_pow, mul_pow, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) (n + 1)]
    ring

/-- Alternating real logarithmic telescoping floor series for `1 ≤ k` and `|x| < 1`. -/
theorem real_tsum_neg_one_pow_mul_div_mul_pow_div_add {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1) / k : ℕ) : ℝ) *
        (x ^ (n + 1) / (n + 1 : ℝ) + x ^ (n + 2) / (n + 2 : ℝ)) =
      (1 / (k : ℝ)) * Real.log (1 - (-1 : ℝ) ^ k * x ^ k) :=
  (real_hasSum_neg_one_pow_mul_div_mul_pow_div_add hk hx).tsum_eq

/-! ### Logarithmic floor series (Lemma 3, Equations (5)–(6), and Example 3) -/

/-- Logarithmic floor power series
`∑_{n = 1}^∞ ⌊n / 2⌋ x^n / n = (1 / 4) log |(1 - x) / (1 + x)| + x / (2 (1 - x))` for `|x| < 1`
(`HasSum` form). -/
theorem hasSum_div_two_mul_pow_div {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) * x ^ (n + 1) / (n + 1 : ℝ))
      (1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 - x))) := by
  have hx1_pos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hxp1_pos : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hgeom := (hasSum_geometric_of_abs_lt_one hx).mul_left (x / 2)
  have hlog1 := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left (-1 / 4 : ℝ)
  have hlog2 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by simpa using hx)).mul_left
    (1 / 4 : ℝ)
  have hcomb := (hgeom.add hlog1).add hlog2
  have habs : |(1 - x) / (1 + x)| = (1 - x) / (1 + x) :=
    abs_of_pos (div_pos hx1_pos hxp1_pos)
  have hrhs : x / 2 * (1 - x)⁻¹ + -1 / 4 * -Real.log (1 - x) + 1 / 4 * -Real.log (1 - -x) =
      1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 - x)) := by
    rw [habs, Real.log_div hx1_pos.ne' hxp1_pos.ne', sub_neg_eq_add, div_mul_eq_div_div]
    ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hfl := four_mul_div_two_cast (R := ℝ) (n + 1)
  have hn1 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hn1, pow_succ (-1 : ℝ) n] at hfl
  rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) n, pow_succ' x n]
  field_simp
  linear_combination 2 * (x * x ^ n) * hfl

/-- Logarithmic floor power series (`tsum` form) for `|x| < 1`. -/
theorem tsum_div_two_mul_pow_div {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (((n + 1) / 2 : ℕ) : ℝ) * x ^ (n + 1) / (n + 1 : ℝ) =
      1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 - x)) :=
  (hasSum_div_two_mul_pow_div hx).tsum_eq

/-- Alternating logarithmic floor power series
`∑_{n = 1}^∞ (-1)^{n - 1} ⌊n / 2⌋ x^n / n = (1 / 4) log |(1 - x) / (1 + x)| + x / (2 (1 + x))`
for `|x| < 1` (`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_div_two_mul_pow_div {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (((n + 1) / 2 : ℕ) : ℝ) * x ^ (n + 1) / (n + 1 : ℝ))
      (1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 + x))) := by
  have hx1_pos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hxp1_pos : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have h := (hasSum_div_two_mul_pow_div (x := -x) (by simpa using hx)).neg
  have hlog_inv : Real.log |(1 - -x) / (1 + -x)| = -Real.log |(1 - x) / (1 + x)| := by
    rw [sub_neg_eq_add, ← sub_eq_add_neg, abs_of_pos (div_pos hxp1_pos hx1_pos),
      abs_of_pos (div_pos hx1_pos hxp1_pos), Real.log_div hxp1_pos.ne' hx1_pos.ne',
      Real.log_div hx1_pos.ne' hxp1_pos.ne']
    ring
  have hrhs : -(1 / 4 * Real.log |(1 - -x) / (1 + -x)| + -x / (2 * (1 - -x))) =
      1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 + x)) := by
    rw [hlog_inv, sub_neg_eq_add]; ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℝ) n]; ring

/-- Alternating logarithmic floor power series (`tsum` form) for `|x| < 1`. -/
theorem tsum_neg_one_pow_mul_div_two_mul_pow_div {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * (((n + 1) / 2 : ℕ) : ℝ) * x ^ (n + 1) / (n + 1 : ℝ) =
      1 / 4 * Real.log |(1 - x) / (1 + x)| + x / (2 * (1 + x)) :=
  (hasSum_neg_one_pow_mul_div_two_mul_pow_div hx).tsum_eq

private theorem hasSum_odd_rational_log_aux {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ (z ^ 2) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
      (1 / (2 * (1 - z ^ 2)) - 1 / (4 * z) * Real.log ((1 + z) / (1 - z))) := by
  have hz_abs : |z| < 1 := by rw [abs_of_pos hz0]; exact hz1
  have hz_ne : z ≠ 0 := hz0.ne'
  have hsum := ((hasSum_div_two_mul_pow_div hz_abs).add
    (hasSum_neg_one_pow_mul_div_two_mul_pow_div hz_abs)).mul_left (1 / (2 * z))
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp at h; omega
  have hsub := (hinj.hasSum_iff ?_).mpr hsum
  · have hx1_pos : 0 < 1 - z := by linarith
    have hxp1_pos : 0 < 1 + z := by linarith
    have hz2 : 1 - z ^ 2 ≠ 0 := by nlinarith
    have hrhs : 1 / (2 * z) * (1 / 4 * Real.log |(1 - z) / (1 + z)| + z / (2 * (1 - z)) +
        (1 / 4 * Real.log |(1 - z) / (1 + z)| + z / (2 * (1 + z)))) =
        1 / (2 * (1 - z ^ 2)) - 1 / (4 * z) * Real.log ((1 + z) / (1 - z)) := by
      rw [abs_of_pos (div_pos hx1_pos hxp1_pos), Real.log_div hx1_pos.ne' hxp1_pos.ne',
        Real.log_div hxp1_pos.ne' hx1_pos.ne']
      have hfrac : 1 / (2 * z) * (z / (2 * (1 - z)) + z / (2 * (1 + z))) =
          1 / (2 * (1 - z ^ 2)) := by field_simp; ring
      have hlog_part : 1 / (2 * z) * (1 / 4 * (Real.log (1 - z) - Real.log (1 + z)) +
          1 / 4 * (Real.log (1 - z) - Real.log (1 + z))) =
          -(1 / (4 * z) * (Real.log (1 + z) - Real.log (1 - z))) := by ring
      linarith
    rw [hrhs] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    dsimp [Function.comp_def]
    have hdiv : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hexp : z ^ (2 * (k + 1) + 1) = z * (z ^ 2) ^ (k + 1) := by
      rw [← pow_mul, ← pow_succ']
    have hden : (2 * (k + 1) : ℕ) + (1 : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hd_ne : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hdiv, hpow1, one_mul, hexp, hden]; field_simp; ring
  · intro m hm
    rcases m.even_or_odd' with ⟨q, rfl | rfl⟩
    · rcases q with _ | k
      · simp
      · exfalso; exact hm ⟨k, rfl⟩
    · rw [pow_add (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq, one_pow, pow_one]; ring

private theorem sqrt_five_bounds : 2 < √5 ∧ √5 < 3 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  constructor <;> nlinarith

/-- Golden-ratio rational series `∑_{n = 1}^∞ (1 / 5)^n * (n / (2n + 1)) = 5 / 8 - (√5 / 2) log φ`
(`HasSum` form). -/
theorem hasSum_one_fifth_pow_mul_div_two_mul_add_one :
    HasSum (fun n : ℕ ↦ (1 / 5 : ℝ) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
      (5 / 8 - √5 / 2 * Real.log φ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ⟨_, hlt3⟩ := sqrt_five_bounds
  have h := hasSum_odd_rational_log_aux (show 0 < √5 / 5 by positivity) (by linarith)
  have hz2 : (√5 / 5) ^ 2 = (1 / 5 : ℝ) := by linear_combination h5 / 25
  have hlog : Real.log ((1 + √5 / 5) / (1 - √5 / 5)) = 2 * Real.log φ := by
    have hratio : (1 + √5 / 5) / (1 - √5 / 5) = φ ^ 2 := by
      have hne : 5 - √5 ≠ 0 := by linarith
      rw [show (1 + √5 / 5) / (1 - √5 / 5) = (5 + √5) / (5 - √5) by field_simp,
        Real.goldenRatio_sq]; dsimp [Real.goldenRatio]
      field_simp; linear_combination h5
    rw [hratio, Real.log_pow]; norm_num
  have hrhs : 1 / (2 * (1 - (√5 / 5) ^ 2)) -
      1 / (4 * (√5 / 5)) * Real.log ((1 + √5 / 5) / (1 - √5 / 5)) =
      5 / 8 - √5 / 2 * Real.log φ := by
    rw [hz2, hlog]
    have h5ne : (√5 : ℝ) ≠ 0 := by positivity
    have h1 : 1 / (2 * (1 - (1 / 5 : ℝ))) = 5 / 8 := by norm_num
    have h2 : 1 / (4 * (√5 / 5)) * 2 = √5 / 2 := by field_simp; linear_combination -4 * h5
    rw [h1, ← mul_assoc, h2]
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [hz2]

/-- Golden-ratio rational series `∑' n, (1 / 5)^{n + 1} * ((n + 1) / (2n + 3))`. -/
theorem tsum_one_fifth_pow_mul_div_two_mul_add_one :
    ∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
      5 / 8 - √5 / 2 * Real.log φ :=
  hasSum_one_fifth_pow_mul_div_two_mul_add_one.tsum_eq

/-- Golden-ratio rational series
`∑_{n = 1}^∞ (5 / 9)^n * (n / (2n + 1)) = 9 / 8 - (3 √5 / 5) log φ` (`HasSum` form). -/
theorem hasSum_five_ninths_pow_mul_div_two_mul_add_one :
    HasSum (fun n : ℕ ↦ (5 / 9 : ℝ) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
      (9 / 8 - 3 * √5 / 5 * Real.log φ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ⟨_, hlt3⟩ := sqrt_five_bounds
  have h := hasSum_odd_rational_log_aux (show 0 < √5 / 3 by positivity) (by linarith)
  have hz2 : (√5 / 3) ^ 2 = (5 / 9 : ℝ) := by linear_combination h5 / 9
  have hlog : Real.log ((1 + √5 / 3) / (1 - √5 / 3)) = 4 * Real.log φ := by
    have hratio : (1 + √5 / 3) / (1 - √5 / 3) = φ ^ 4 := by
      have hne : 3 - √5 ≠ 0 := by linarith
      have hphi4 : φ ^ 4 = (7 + 3 * √5) / 2 := by
        calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
          _ = (φ + 1) ^ 2 := by rw [Real.goldenRatio_sq]
          _ = (7 + 3 * √5) / 2 := by dsimp [Real.goldenRatio]; linear_combination h5 / 4
      rw [show (1 + √5 / 3) / (1 - √5 / 3) = (3 + √5) / (3 - √5) by field_simp, hphi4]
      field_simp; linear_combination 3 * h5
    rw [hratio, Real.log_pow]; norm_num
  have hrhs : 1 / (2 * (1 - (√5 / 3) ^ 2)) -
      1 / (4 * (√5 / 3)) * Real.log ((1 + √5 / 3) / (1 - √5 / 3)) =
      9 / 8 - 3 * √5 / 5 * Real.log φ := by
    rw [hz2, hlog]
    have h5ne : (√5 : ℝ) ≠ 0 := by positivity
    have h1 : 1 / (2 * (1 - (5 / 9 : ℝ))) = 9 / 8 := by norm_num
    have h2 : 1 / (4 * (√5 / 3)) * 4 = 3 * √5 / 5 := by field_simp; linear_combination -h5
    rw [h1, ← mul_assoc, h2]
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [hz2]

/-- Golden-ratio rational series `∑' n, (5 / 9)^{n + 1} * ((n + 1) / (2n + 3))`. -/
theorem tsum_five_ninths_pow_mul_div_two_mul_add_one :
    ∑' n : ℕ, (5 / 9 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
      9 / 8 - 3 * √5 / 5 * Real.log φ :=
  hasSum_five_ninths_pow_mul_div_two_mul_add_one.tsum_eq

/-- Golden-ratio rational series
`∑_{n = 1}^∞ (4 / 5)^n * (n / (2n + 1)) = 5 / 2 - (3 √5 / 4) log φ` (`HasSum` form). -/
theorem hasSum_four_fifths_pow_mul_div_two_mul_add_one :
    HasSum (fun n : ℕ ↦ (4 / 5 : ℝ) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
      (5 / 2 - 3 * √5 / 4 * Real.log φ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have h := hasSum_odd_rational_log_aux (show 0 < 2 / √5 by positivity)
    ((div_lt_one (by positivity)).mpr hgt2)
  have hz2 : (2 / √5) ^ 2 = (4 / 5 : ℝ) := by field_simp; linear_combination -4 * h5
  have hlog : Real.log ((1 + 2 / √5) / (1 - 2 / √5)) = 6 * Real.log φ := by
    have hratio : (1 + 2 / √5) / (1 - 2 / √5) = φ ^ 6 := by
      have hne : √5 - 2 ≠ 0 := by linarith
      have hphi6 : φ ^ 6 = 9 + 4 * √5 := by
        calc φ ^ 6 = ((φ ^ 2) ^ 2) * (φ ^ 2) := by ring
          _ = ((φ + 1) ^ 2) * (φ + 1) := by rw [Real.goldenRatio_sq]
          _ = 9 + 4 * √5 := by dsimp [Real.goldenRatio]; linear_combination (9 + √5) * h5 / 8
      rw [show (1 + 2 / √5) / (1 - 2 / √5) = (√5 + 2) / (√5 - 2) by field_simp, hphi6]
      field_simp; linear_combination -4 * h5
    rw [hratio, Real.log_pow]; norm_num
  have hrhs : 1 / (2 * (1 - (2 / √5) ^ 2)) -
      1 / (4 * (2 / √5)) * Real.log ((1 + 2 / √5) / (1 - 2 / √5)) =
      5 / 2 - 3 * √5 / 4 * Real.log φ := by
    rw [hz2, hlog]; field_simp; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [hz2]

/-- Golden-ratio rational series `∑' n, (4 / 5)^{n + 1} * ((n + 1) / (2n + 3))`. -/
theorem tsum_four_fifths_pow_mul_div_two_mul_add_one :
    ∑' n : ℕ, (4 / 5 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
      5 / 2 - 3 * √5 / 4 * Real.log φ :=
  hasSum_four_fifths_pow_mul_div_two_mul_add_one.tsum_eq

/-- Golden-ratio rational series
`∑_{n = 1}^∞ (45 / 49)^n * (n / (2n + 1)) = 49 / 8 - (14 √5 / 15) log φ` (`HasSum` form). -/
theorem hasSum_forty_five_forty_ninths_pow_mul_div_two_mul_add_one :
    HasSum (fun n : ℕ ↦ (45 / 49 : ℝ) ^ (n + 1) *
        (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)))
      (49 / 8 - 14 * √5 / 15 * Real.log φ) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  have hlt : 3 * √5 < 7 := by nlinarith
  have h := hasSum_odd_rational_log_aux (show 0 < 3 * √5 / 7 by positivity) (by linarith)
  have hz2 : (3 * √5 / 7) ^ 2 = (45 / 49 : ℝ) := by linear_combination 9 / 49 * h5
  have hlog : Real.log ((1 + 3 * √5 / 7) / (1 - 3 * √5 / 7)) = 8 * Real.log φ := by
    have hratio : (1 + 3 * √5 / 7) / (1 - 3 * √5 / 7) = φ ^ 8 := by
      have hne : 7 - 3 * √5 ≠ 0 := by linarith
      have hphi8 : φ ^ 8 = (47 + 21 * √5) / 2 := by
        have hphi4 : φ ^ 4 = (7 + 3 * √5) / 2 := by
          calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
            _ = (φ + 1) ^ 2 := by rw [Real.goldenRatio_sq]
            _ = (7 + 3 * √5) / 2 := by dsimp [Real.goldenRatio]; linear_combination h5 / 4
        calc φ ^ 8 = (φ ^ 4) ^ 2 := by ring
          _ = (47 + 21 * √5) / 2 := by rw [hphi4]; linear_combination 9 / 4 * h5
      rw [show (1 + 3 * √5 / 7) / (1 - 3 * √5 / 7) = (7 + 3 * √5) / (7 - 3 * √5) by field_simp,
        hphi8]
      field_simp; linear_combination 63 * h5
    rw [hratio, Real.log_pow]; norm_num
  have hrhs : 1 / (2 * (1 - (3 * √5 / 7) ^ 2)) -
      1 / (4 * (3 * √5 / 7)) * Real.log ((1 + 3 * √5 / 7) / (1 - 3 * √5 / 7)) =
      49 / 8 - 14 * √5 / 15 * Real.log φ := by
    rw [hz2, hlog]
    have h5ne : (√5 : ℝ) ≠ 0 := by positivity
    have h1 : 1 / (2 * (1 - (45 / 49 : ℝ))) = 49 / 8 := by norm_num
    have h2 : 1 / (4 * (3 * √5 / 7)) * 8 = 14 * √5 / 15 := by
      field_simp; linear_combination -168 * h5
    rw [h1, ← mul_assoc, h2]
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [hz2]

/-- Golden-ratio rational series `∑' n, (45 / 49)^{n + 1} * ((n + 1) / (2n + 3))`. -/
theorem tsum_forty_five_forty_ninths_pow_mul_div_two_mul_add_one :
    ∑' n : ℕ, (45 / 49 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
      49 / 8 - 14 * √5 / 15 * Real.log φ :=
  hasSum_forty_five_forty_ninths_pow_mul_div_two_mul_add_one.tsum_eq

/-- Exact evaluation of `∑_{k = 0}^∞ x^k / (2k + m)` for all `1 ≤ m` and `x ∈ (0, 1)`
(`HasSum` form), including the finite initial Taylor partial sum for `m ≥ 3`. -/
theorem hasSum_pow_div_two_mul_add {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ x ^ k / (2 * (k : ℝ) + (m : ℝ)))
      ((1 / (2 * x ^ ((m : ℝ) / 2))) *
        (-Real.log (1 - √x) + (-1 : ℝ) ^ (m + 1) * Real.log (1 + √x) -
          ∑ j ∈ Finset.range (m - 1),
            (1 + (-1 : ℝ) ^ (m + j + 1)) * (√x) ^ (j + 1) / ((j : ℝ) + 1))) := by
  set y := √x
  have hy0 : 0 < y := Real.sqrt_pos.mpr hx0
  have hy1 : y < 1 := by
    have : √x < √1 := Real.sqrt_lt_sqrt hx0.le hx1
    rwa [Real.sqrt_one] at this
  have hy_abs : |y| < 1 := by rw [abs_of_pos hy0]; exact hy1
  have hy_sq : y ^ 2 = x := Real.sq_sqrt hx0.le
  have hpow_m : x ^ ((m : ℝ) / 2) = y ^ m := by
    rw [← hy_sq, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    push_cast
    rw [show (2 : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by ring, Real.rpow_natCast]
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one hy_abs
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -y) (by simpa using hy_abs)).mul_left
    (-((-1 : ℝ) ^ (m + 1)))
  have hcomb : HasSum (fun j : ℕ ↦ (1 + (-1 : ℝ) ^ (m + j + 1)) * y ^ (j + 1) / ((j : ℝ) + 1))
      (-Real.log (1 - y) + (-1 : ℝ) ^ (m + 1) * Real.log (1 + y)) := by
    have hc := h1.add h2
    have hr : -Real.log (1 - y) + -((-1 : ℝ) ^ (m + 1)) * -Real.log (1 - -y) =
        -Real.log (1 - y) + (-1 : ℝ) ^ (m + 1) * Real.log (1 + y) := by
      rw [sub_neg_eq_add]; ring
    rw [hr] at hc
    refine hc.congr_fun fun j ↦ ?_
    rw [neg_eq_neg_one_mul y, mul_pow, show m + j + 1 = m + (j + 1) by omega,
      pow_add (-1 : ℝ) m (j + 1), pow_succ (-1 : ℝ) m]
    ring
  have hshift := ((hasSum_nat_add_iff' (m - 1)).mpr hcomb).mul_left (1 / (2 * y ^ m))
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ (by omega)
  have heven := (hinj.hasSum_iff ?_).mpr hshift
  · rw [hpow_m]
    refine heven.congr_fun fun k ↦ ?_
    dsimp [Function.comp_def]
    have hpar : (-1 : ℝ) ^ (m + (2 * k + (m - 1)) + 1) = 1 := by
      have hexp : Even (m + (2 * k + (m - 1)) + 1) := ⟨k + m, by omega⟩
      exact hexp.neg_one_pow
    have hy_pow : y ^ (2 * k + (m - 1) + 1) = y ^ m * x ^ k := by
      rw [show 2 * k + (m - 1) + 1 = m + 2 * k by omega, pow_add, pow_mul, hy_sq]
    have hden : (((2 * k + (m - 1) : ℕ) : ℝ) + 1) = 2 * (k : ℝ) + (m : ℝ) := by
      exact_mod_cast (show 2 * k + (m - 1) + 1 = 2 * k + m by omega)
    have hym_ne : y ^ m ≠ 0 := pow_ne_zero m hy0.ne'
    have hden_ne : 2 * (k : ℝ) + (m : ℝ) ≠ 0 := by positivity
    rw [hpar, hy_pow, hden]; field_simp; ring
  · intro n hn
    rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
    · exfalso; exact hn ⟨k, rfl⟩
    · have hexp : Odd (m + (2 * k + 1 + (m - 1)) + 1) := ⟨k + m, by omega⟩
      change 1 / (2 * y ^ m) *
          ((1 + (-1 : ℝ) ^ (m + (2 * k + 1 + (m - 1)) + 1)) *
            y ^ (2 * k + 1 + (m - 1) + 1) / (((2 * k + 1 + (m - 1) : ℕ) : ℝ) + 1)) = 0
      rw [hexp.neg_one_pow]; norm_num

/-- Exact evaluation of `∑' k, x^k / (2k + m)` for all `1 ≤ m` and `x ∈ (0, 1)`. -/
theorem tsum_pow_div_two_mul_add {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' k : ℕ, x ^ k / (2 * (k : ℝ) + (m : ℝ)) =
      (1 / (2 * x ^ ((m : ℝ) / 2))) *
        (-Real.log (1 - √x) + (-1 : ℝ) ^ (m + 1) * Real.log (1 + √x) -
          ∑ j ∈ Finset.range (m - 1),
            (1 + (-1 : ℝ) ^ (m + j + 1)) * (√x) ^ (j + 1) / ((j : ℝ) + 1)) :=
  (hasSum_pow_div_two_mul_add hm hx0 hx1).tsum_eq

/-- For `1 ≤ m ≤ 2` and `x ∈ (0, 1)`, the finite initial Taylor partial sum vanishes so
`∑' k, x^k / (2k + m)` equals `(1 / (2 x^{m / 2})) (-log (1 - √x) + (-1)^{m + 1} log (1 + √x))`.
-/
theorem tsum_pow_div_two_mul_add_of_le_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' k : ℕ, x ^ k / (2 * (k : ℝ) + (m : ℝ)) =
      (1 / (2 * x ^ ((m : ℝ) / 2))) *
        (-Real.log (1 - √x) + (-1 : ℝ) ^ (m + 1) * Real.log (1 + √x)) := by
  rw [tsum_pow_div_two_mul_add hm1 hx0 hx1]
  have hzero : ∑ j ∈ Finset.range (m - 1),
      (1 + (-1 : ℝ) ^ (m + j + 1)) * (√x) ^ (j + 1) / ((j : ℝ) + 1) = 0 := by
    interval_cases m <;> norm_num
  rw [hzero, sub_zero]

/-- Counterexample witness showing that for `m = 3` and `x = 1 / 5`, the series
`∑' k, x^k / (2k + m)` differs from
`(1 / (2 x^{m / 2})) (-log (1 - √x) + (-1)^{m + 1} log (1 + √x))` (their difference is `-5`). -/
theorem tsum_one_fifth_pow_div_two_mul_add_three_ne :
    (∑' k : ℕ, (1 / 5 : ℝ) ^ k / (2 * (k : ℝ) + 3)) ≠
      (1 / (2 * (1 / 5 : ℝ) ^ ((3 : ℝ) / 2))) *
        (-Real.log (1 - √(1 / 5 : ℝ)) + (-1 : ℝ) ^ (3 + 1) * Real.log (1 + √(1 / 5 : ℝ))) := by
  have heq := tsum_pow_div_two_mul_add (m := 3) (by omega)
    (show (0 : ℝ) < 1 / 5 by norm_num) (show (1 / 5 : ℝ) < 1 by norm_num)
  push_cast at heq
  rw [heq, show ∑ j ∈ Finset.range (3 - 1),
      (1 + (-1 : ℝ) ^ (3 + j + 1)) * (√(1 / 5 : ℝ)) ^ (j + 1) / ((j : ℝ) + 1) =
      2 * √(1 / 5 : ℝ) by simp [Finset.sum_range_succ]; ring]
  have hpos1 : (0 : ℝ) < (1 / 5 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos2 : (0 : ℝ) < √(1 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  intro hcontra
  have hmul := congrArg (fun t ↦ t * (2 * (1 / 5 : ℝ) ^ ((3 : ℝ) / 2))) hcontra
  have hne : 2 * (1 / 5 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  dsimp at hmul
  rw [div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hne,
    div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hne] at hmul
  linarith

/-- Golden-ratio specialization `∑_{k = 0}^∞ 1 / ((2k + 1) 5^k) = √5 log φ` (`HasSum` form). -/
theorem hasSum_one_div_two_mul_add_one_mul_five_pow :
    HasSum (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) * (5 : ℝ) ^ k)) (√5 * Real.log φ) := by
  have h := hasSum_pow_div_two_mul_add (m := 1) (by omega)
    (show (0 : ℝ) < 1 / 5 by norm_num) (show (1 / 5 : ℝ) < 1 by norm_num)
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_one] at h
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  have hgt1 : 1 < √5 := by linarith
  have hsq15 : √(1 / 5 : ℝ) = 1 / √5 := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hrpow : (1 / 5 : ℝ) ^ ((1 : ℝ) / 2) = 1 / √5 := by rw [← Real.sqrt_eq_rpow, hsq15]
  have hsub_pos : 0 < 1 - 1 / √5 := by
    have : 1 / √5 < 1 := (div_lt_one (by positivity)).mpr hgt1; linarith
  have hadd_pos : 0 < 1 + 1 / √5 := by positivity
  have hlog : -Real.log (1 - 1 / √5) + (-1 : ℝ) ^ (1 + 1) * Real.log (1 + 1 / √5) =
      2 * Real.log φ := by
    have hratio : (1 + 1 / √5) / (1 - 1 / √5) = φ ^ 2 := by
      have hne : √5 - 1 ≠ 0 := by linarith
      rw [show (1 + 1 / √5) / (1 - 1 / √5) = (√5 + 1) / (√5 - 1) by field_simp,
        Real.goldenRatio_sq]; dsimp [Real.goldenRatio]
      field_simp; linear_combination -h5
    rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul,
      show -Real.log (1 - 1 / √5) + Real.log (1 + 1 / √5) =
        Real.log ((1 + 1 / √5) / (1 - 1 / √5)) by
          rw [Real.log_div hadd_pos.ne' hsub_pos.ne']; ring,
      hratio, Real.log_pow]; norm_num
  rw [hrpow, hsq15, hlog, show 1 / (2 * (1 / √5)) * (2 * Real.log φ) = √5 * Real.log φ by
    field_simp] at h
  exact h.congr_fun fun k ↦ by rw [one_div_pow]; field_simp

/-- Golden-ratio specialization `∑' k, 1 / ((2k + 1) 5^k) = √5 log φ`. -/
theorem tsum_one_div_two_mul_add_one_mul_five_pow :
    ∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) * (5 : ℝ) ^ k) = √5 * Real.log φ :=
  hasSum_one_div_two_mul_add_one_mul_five_pow.tsum_eq

/-! ### Fibonacci-valued binomial floor series -/

private theorem inv_one_sub_inv_sqrt_five_pow (k : ℕ) :
    1 / (1 - 1 / √5) ^ k = (√5 * φ / 2) ^ k := by
  rw [one_div, ← inv_pow]
  congr 1
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  have hgt1 : 1 < √5 := by linarith
  have hne : 1 - 1 / √5 ≠ 0 := by
    have : 1 / √5 < 1 := (div_lt_one (by positivity)).mpr hgt1; linarith
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hne' : √5 - 1 ≠ 0 := by linarith
  rw [show (1 - 1 / √5)⁻¹ = √5 / (√5 - 1) by field_simp]
  dsimp [Real.goldenRatio]; field_simp; linear_combination -h5

private theorem neg_one_div_one_add_inv_sqrt_five_pow (k : ℕ) :
    (-1 : ℝ) ^ k / (1 + 1 / √5) ^ k = (√5 * ψ / 2) ^ k := by
  rw [← div_pow]
  congr 1
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : 1 + 1 / √5 ≠ 0 := by positivity
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hne' : √5 + 1 ≠ 0 := by positivity
  rw [show -1 / (1 + 1 / √5) = -√5 / (√5 + 1) by field_simp]
  dsimp [Real.goldenConj]; field_simp; linear_combination h5

private theorem binet_lucas_succ_eq_fib (m : ℕ) :
    φ ^ (m + 1) + ψ ^ (m + 1) =
      (φ ^ (m + 1) - ψ ^ (m + 1) + 2 * (φ ^ m - ψ ^ m)) / √5 := by
  have h2 := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_fib_succ m)
  have hf := congrArg (Nat.cast (R := ℝ)) (Nat.fib_add_two (n := m))
  push_cast at h2 hf
  have hl1 := Real.coe_lucas_eq (m + 1)
  have hl2 : (Nat.lucas (m + 1) : ℝ) = (Nat.fib (m + 1) : ℝ) + 2 * (Nat.fib m : ℝ) := by
    have h2' := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_fib_succ (m + 1))
    push_cast at h2'
    linarith
  rw [← hl1, hl2, Real.coe_fib_eq (m + 1), Real.coe_fib_eq m]; ring

private theorem binet_lucas_add_two_eq_fib (m : ℕ) :
    φ ^ (m + 2) + ψ ^ (m + 2) =
      (3 * (φ ^ (m + 1) - ψ ^ (m + 1)) + (φ ^ m - ψ ^ m)) / √5 := by
  have hl := binet_lucas_succ_eq_fib (m + 1)
  have hphi2 : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m := by
    rw [pow_add φ m 2, Real.goldenRatio_sq, pow_succ φ m]; ring
  have hpsi2 : ψ ^ (m + 2) = ψ ^ (m + 1) + ψ ^ m := by
    rw [pow_add ψ m 2, Real.goldenConj_sq, pow_succ ψ m]; ring
  rw [show m + 1 + 1 = m + 2 from rfl] at hl
  rw [hl, hphi2, hpsi2]; ring

/-- Fibonacci-valued binomial floor series (`HasSum` form):
`∑_{n = 1}^∞ (n / 5^{n + 1}) binom(2n + 1, m) = ((5m + 1) F_{m + 1} + (5m - 3) F_m) / 2^{m + 4}`.
-/
theorem hasSum_div_five_pow_mul_choose_two_mul_add_one (m : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (n + 2) *
        ((2 * (n + 1) + 1).choose m : ℝ))
      (((5 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
        (5 * (m : ℝ) - 3) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  have hgt1 : 1 < √5 := by linarith
  set z : ℝ := 1 / √5
  have hz_pos : 0 < z := by positivity
  have hz_abs : |z| < 1 := by
    rw [abs_of_pos hz_pos]; exact (div_lt_one (by positivity)).mpr hgt1
  have hsum := ((hasSum_div_two_mul_choose_mul_zpow (𝕜 := ℝ) m
      (by rwa [Real.norm_eq_abs])).add
    (hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow (𝕜 := ℝ) m
      (by rwa [Real.norm_eq_abs]))).mul_left (z ^ ((m : ℤ) + 1) / 2)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1) + 1) := fun a b h ↦ by dsimp at h; omega
  have hsub := (hinj.hasSum_iff ?_).mpr hsum
  · have hz_m1 : z ^ ((m : ℤ) + 1) = (1 / √5) ^ (m + 1) := by
      exact_mod_cast zpow_natCast z (m + 1)
    have hrew1 := inv_one_sub_inv_sqrt_five_pow (m + 1)
    have hrew2 := inv_one_sub_inv_sqrt_five_pow (m + 2)
    have hrew3 : (-1 : ℝ) ^ m / (1 + z) ^ (m + 1) = -((√5 * ψ / 2) ^ (m + 1)) := by
      rw [← neg_one_div_one_add_inv_sqrt_five_pow (m + 1), pow_succ (-1 : ℝ) m]; ring
    have hrew4 : (-1 : ℝ) ^ m / (1 + z) ^ (m + 2) = (√5 * ψ / 2) ^ (m + 2) := by
      rw [← neg_one_div_one_add_inv_sqrt_five_pow (m + 2), show m + 2 = m + 1 + 1 from rfl,
        pow_succ (-1 : ℝ) (m + 1), pow_succ (-1 : ℝ) m]; ring
    have hc1 : (1 / √5) ^ (m + 1) * (√5 * φ / 2) ^ (m + 1) = (φ / 2) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    have hc2 : (1 / √5) ^ (m + 1) * (√5 * ψ / 2) ^ (m + 1) = (ψ / 2) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    have hc3 : (1 / √5) ^ (m + 1) * (√5 * φ / 2) ^ (m + 2) =
        (√5 / 2) * (φ / 2) ^ (m + 1) * φ := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ (√5 * φ / 2), ← mul_assoc, hc1]; ring
    have hc4 : (1 / √5) ^ (m + 1) * (√5 * ψ / 2) ^ (m + 2) =
        (√5 / 2) * (ψ / 2) ^ (m + 1) * ψ := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ (√5 * ψ / 2), ← mul_assoc, hc2]; ring
    have hrhs : z ^ ((m : ℤ) + 1) / 2 *
        ((-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
          ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) +
        ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
          (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2)))) =
        (((5 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
          (5 * (m : ℝ) - 3) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) := by
      rw [hz_m1]
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hz_abs).2])
      have hp1z : 1 + z ≠ 0 := by linarith [(abs_lt.mp hz_abs).1]
      have halg : (-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
            ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) +
          ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
            (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2))) =
          -(1 / (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (1 + z) ^ (m + 1) +
            ((m : ℝ) + 1) / 2 * (1 / (1 - z) ^ (m + 2)) -
            ((m : ℝ) + 1) / 2 * ((-1 : ℝ) ^ m / (1 + z) ^ (m + 2)) := by
        field_simp
        ring
      have hsimp_lhs : (1 / √5) ^ (m + 1) / 2 *
          ((-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
            ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) +
          ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
            (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2)))) =
          (-(φ ^ (m + 1)) - ψ ^ (m + 1) +
            ((m : ℝ) + 1) * √5 / 4 * (φ ^ (m + 2) - ψ ^ (m + 2))) / 2 ^ (m + 2) := by
        rw [halg]
        calc
          _ = (-((1 / √5) ^ (m + 1) * (√5 * φ / 2) ^ (m + 1)) -
                (1 / √5) ^ (m + 1) * (√5 * ψ / 2) ^ (m + 1) +
                ((m : ℝ) + 1) / 2 * ((1 / √5) ^ (m + 1) * (√5 * φ / 2) ^ (m + 2)) -
                ((m : ℝ) + 1) / 2 * ((1 / √5) ^ (m + 1) * (√5 * ψ / 2) ^ (m + 2))) / 2 := by
              dsimp only [z]; rw [hrew1, hrew2, hrew3, hrew4]; ring
          _ = (-(φ ^ (m + 1)) - ψ ^ (m + 1) +
                ((m : ℝ) + 1) * √5 / 4 * (φ ^ (m + 2) - ψ ^ (m + 2))) / 2 ^ (m + 2) := by
              rw [hc1, hc2, hc3, hc4]
              have hp2 := pow_succ φ (m + 1)
              have hq2 := pow_succ ψ (m + 1)
              have hdiv_p := div_pow φ 2 (m + 1)
              have hdiv_q := div_pow ψ 2 (m + 1)
              have h2p := pow_succ (2 : ℝ) (m + 1)
              rw [hdiv_p, hdiv_q, show m + 2 = (m + 1) + 1 from rfl, hp2, hq2, h2p]
              field_simp; ring
      rw [hsimp_lhs, Real.coe_fib_eq (m + 1), Real.coe_fib_eq m]
      have hphi2 : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m := by
        rw [pow_add φ m 2, Real.goldenRatio_sq, pow_succ φ m]; ring
      have hpsi2 : ψ ^ (m + 2) = ψ ^ (m + 1) + ψ ^ m := by
        rw [pow_add ψ m 2, Real.goldenConj_sq, pow_succ ψ m]; ring
      rw [hphi2, hpsi2, show -(φ ^ (m + 1)) - ψ ^ (m + 1) = -(φ ^ (m + 1) + ψ ^ (m + 1)) by ring,
        binet_lucas_succ_eq_fib m,
        show (2 : ℝ) ^ (m + 4) = 2 ^ (m + 2) * 4 by
          rw [show m + 4 = (m + 2) + 2 by omega, pow_add]; norm_num]
      set F1 := φ ^ (m + 1) - ψ ^ (m + 1)
      set F0 := φ ^ m - ψ ^ m
      have hsub2 : φ ^ (m + 1) + φ ^ m - (ψ ^ (m + 1) + ψ ^ m) = F1 + F0 := by
        dsimp [F1, F0]; ring
      rw [hsub2]
      have h5mul : √5 * √5 = 5 := by rw [← sq]; exact h5
      calc
        (-((F1 + 2 * F0) / √5) + ((m : ℝ) + 1) * √5 / 4 * (F1 + F0)) / 2 ^ (m + 2)
          = (-4 * (F1 + 2 * F0) + ((m : ℝ) + 1) * (√5 * √5) * (F1 + F0)) /
              (√5 * (2 ^ (m + 2) * 4)) := by field_simp
        _ = ((5 * (m : ℝ) + 1) * (F1 / √5) + (5 * (m : ℝ) - 3) * (F0 / √5)) /
              (2 ^ (m + 2) * 4) := by rw [h5mul]; field_simp; ring
    rw [hrhs] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    change ((k + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (k + 2) * ((2 * (k + 1) + 1).choose m : ℝ) =
      z ^ ((m : ℤ) + 1) / 2 *
        ((((2 * (k + 1) + 1) / 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1).choose m : ℝ) *
          z ^ (((2 * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ)) +
        (-1 : ℝ) ^ (2 * (k + 1) + 1 + 1) * (((2 * (k + 1) + 1) / 2 : ℕ) : ℝ) *
          ((2 * (k + 1) + 1).choose m : ℝ) *
          z ^ (((2 * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ)))
    have hdiv : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * (k + 1) + 1 + 1) = 1 := by
      rw [show 2 * (k + 1) + 1 + 1 = 2 * (k + 2) by omega, pow_mul, neg_one_sq, one_pow]
    have hzp : z ^ ((m : ℤ) + 1) * z ^ (((2 * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ)) =
        (1 / 5 : ℝ) ^ (k + 2) := by
      rw [← zpow_add₀ hz_pos.ne',
        show (m : ℤ) + 1 + (((2 * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ)) = (2 * (k + 2) : ℕ) by omega,
        zpow_natCast, pow_mul,
        show z ^ 2 = 1 / 5 by dsimp [z]; field_simp; linear_combination -h5]
    rw [hdiv, hpow1, one_mul]
    calc
      ((k + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (k + 2) * ((2 * (k + 1) + 1).choose m : ℝ)
        = ((k + 1 : ℕ) : ℝ) * (z ^ ((m : ℤ) + 1) *
            z ^ (((2 * (k + 1) + 1 : ℕ) : ℤ) - (m : ℤ))) *
            ((2 * (k + 1) + 1).choose m : ℝ) := by rw [hzp, one_div_pow]; ring
      _ = _ := by ring
  · intro n hn
    rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
    · rw [pow_add (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq, one_pow, pow_one]; ring
    · rcases q with _ | k
      · simp
      · exfalso; exact hn ⟨k, rfl⟩

/-- Fibonacci-valued binomial floor series (`tsum` form):
`∑' n, ((n + 1) / 5^{n + 2}) binom(2n + 2 + 1, m)`. -/
theorem tsum_div_five_pow_mul_choose_two_mul_add_one (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (n + 2) * ((2 * (n + 1) + 1).choose m : ℝ) =
      (((5 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
        (5 * (m : ℝ) - 3) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) :=
  (hasSum_div_five_pow_mul_choose_two_mul_add_one m).tsum_eq

/-- Fibonacci-valued binomial floor series (`HasSum` form):
`∑_{n = 1}^∞ (n / 5^{n + 1}) binom(2n, m) = ((3m + 1) F_{m + 1} + (m + 1) F_m) / 2^{m + 4}`. -/
theorem hasSum_div_five_pow_mul_choose_two_mul (m : ℕ) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (n + 2) *
        ((2 * (n + 1)).choose m : ℝ))
      (((3 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
        ((m : ℝ) + 1) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  have hgt1 : 1 < √5 := by linarith
  set z : ℝ := 1 / √5
  have hz_pos : 0 < z := by positivity
  have hz_abs : |z| < 1 := by
    rw [abs_of_pos hz_pos]; exact (div_lt_one (by positivity)).mpr hgt1
  have hsum := ((hasSum_div_two_mul_choose_mul_zpow (𝕜 := ℝ) m
      (by rwa [Real.norm_eq_abs])).sub
    (hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow (𝕜 := ℝ) m
      (by rwa [Real.norm_eq_abs]))).mul_left (z ^ ((m : ℤ) + 2) / 2)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp at h; omega
  have hsub := (hinj.hasSum_iff ?_).mpr hsum
  · have hz_m2 : z ^ ((m : ℤ) + 2) = (1 / √5) ^ (m + 2) := by
      exact_mod_cast zpow_natCast z (m + 2)
    have hrew1 := inv_one_sub_inv_sqrt_five_pow (m + 1)
    have hrew2 := inv_one_sub_inv_sqrt_five_pow (m + 2)
    have hrew3 : (-1 : ℝ) ^ m / (1 + z) ^ (m + 1) = -((√5 * ψ / 2) ^ (m + 1)) := by
      rw [← neg_one_div_one_add_inv_sqrt_five_pow (m + 1), pow_succ (-1 : ℝ) m]; ring
    have hrew4 : (-1 : ℝ) ^ m / (1 + z) ^ (m + 2) = (√5 * ψ / 2) ^ (m + 2) := by
      rw [← neg_one_div_one_add_inv_sqrt_five_pow (m + 2), show m + 2 = m + 1 + 1 from rfl,
        pow_succ (-1 : ℝ) (m + 1), pow_succ (-1 : ℝ) m]; ring
    have hc1 : (1 / √5) ^ (m + 2) * (√5 * φ / 2) ^ (m + 1) =
        (1 / √5) * (φ / 2) ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ' (1 / √5), mul_assoc, ← mul_pow]
      congr 2; field_simp
    have hc2 : (1 / √5) ^ (m + 2) * (√5 * ψ / 2) ^ (m + 1) =
        (1 / √5) * (ψ / 2) ^ (m + 1) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ' (1 / √5), mul_assoc, ← mul_pow]
      congr 2; field_simp
    have hc3 : (1 / √5) ^ (m + 2) * (√5 * φ / 2) ^ (m + 2) = (φ / 2) ^ (m + 2) := by
      rw [← mul_pow]; congr 1; field_simp
    have hc4 : (1 / √5) ^ (m + 2) * (√5 * ψ / 2) ^ (m + 2) = (ψ / 2) ^ (m + 2) := by
      rw [← mul_pow]; congr 1; field_simp
    have hrhs : z ^ ((m : ℤ) + 2) / 2 *
        ((-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
          ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) -
        ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
          (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2)))) =
        (((3 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
          ((m : ℝ) + 1) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) := by
      rw [hz_m2]
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by linarith [(abs_lt.mp hz_abs).2])
      have hp1z : 1 + z ≠ 0 := by linarith [(abs_lt.mp hz_abs).1]
      have halg : (-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
            ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) -
          ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
            (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2))) =
          -(1 / 2) * (1 / (1 - z) ^ (m + 1)) -
            1 / 2 * ((-1 : ℝ) ^ m / (1 + z) ^ (m + 1)) +
            ((m : ℝ) + 1) / 2 * (1 / (1 - z) ^ (m + 2)) +
            ((m : ℝ) + 1) / 2 * ((-1 : ℝ) ^ m / (1 + z) ^ (m + 2)) := by
        field_simp
        ring
      have hsimp_lhs : (1 / √5) ^ (m + 2) / 2 *
          ((-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : ℝ) ^ m / (4 * (1 + z) ^ (m + 1)) +
            ((m : ℝ) + 1) / (2 * (1 - z) ^ (m + 2))) -
          ((-1 : ℝ) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
            (-1 : ℝ) ^ m * ((m : ℝ) + 1) / (2 * (1 + z) ^ (m + 2)))) =
          (-(φ ^ (m + 1) - ψ ^ (m + 1)) / √5 +
            ((m : ℝ) + 1) / 2 * (φ ^ (m + 2) + ψ ^ (m + 2))) / 2 ^ (m + 3) := by
        rw [halg]
        calc
          _ = (-(1 / 2) * ((1 / √5) ^ (m + 2) * (√5 * φ / 2) ^ (m + 1)) +
                1 / 2 * ((1 / √5) ^ (m + 2) * (√5 * ψ / 2) ^ (m + 1)) +
                ((m : ℝ) + 1) / 2 * ((1 / √5) ^ (m + 2) * (√5 * φ / 2) ^ (m + 2)) +
                ((m : ℝ) + 1) / 2 * ((1 / √5) ^ (m + 2) * (√5 * ψ / 2) ^ (m + 2))) / 2 := by
              dsimp only [z]; rw [hrew1, hrew2, hrew3, hrew4]; ring
          _ = (-(φ ^ (m + 1) - ψ ^ (m + 1)) / √5 +
                ((m : ℝ) + 1) / 2 * (φ ^ (m + 2) + ψ ^ (m + 2))) / 2 ^ (m + 3) := by
              rw [hc1, hc2, hc3, hc4]
              have hd1 := div_pow φ 2 (m + 1)
              have hd2 := div_pow ψ 2 (m + 1)
              have hd3 := div_pow φ 2 (m + 2)
              have hd4 := div_pow ψ 2 (m + 2)
              rw [hd1, hd2, hd3, hd4,
                show (2 : ℝ) ^ (m + 3) = 2 ^ (m + 1) * 4 by
                  rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; norm_num,
                show (2 : ℝ) ^ (m + 2) = 2 ^ (m + 1) * 2 by rw [pow_succ]]
              field_simp; ring
      rw [hsimp_lhs, Real.coe_fib_eq (m + 1), Real.coe_fib_eq m, binet_lucas_add_two_eq_fib m,
        show (2 : ℝ) ^ (m + 4) = 2 ^ (m + 3) * 2 by rw [pow_succ]]
      field_simp; ring
    rw [hrhs] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    change ((k + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (k + 2) * ((2 * (k + 1)).choose m : ℝ) =
      z ^ ((m : ℤ) + 2) / 2 *
        ((((2 * (k + 1)) / 2 : ℕ) : ℝ) * ((2 * (k + 1)).choose m : ℝ) *
          z ^ (((2 * (k + 1) : ℕ) : ℤ) - (m : ℤ)) -
        (-1 : ℝ) ^ (2 * (k + 1) + 1) * (((2 * (k + 1)) / 2 : ℕ) : ℝ) *
          ((2 * (k + 1)).choose m : ℝ) *
          z ^ (((2 * (k + 1) : ℕ) : ℤ) - (m : ℤ)))
    have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hzp : z ^ ((m : ℤ) + 2) * z ^ (((2 * (k + 1) : ℕ) : ℤ) - (m : ℤ)) =
        (1 / 5 : ℝ) ^ (k + 2) := by
      rw [← zpow_add₀ hz_pos.ne',
        show (m : ℤ) + 2 + (((2 * (k + 1) : ℕ) : ℤ) - (m : ℤ)) = (2 * (k + 2) : ℕ) by omega,
        zpow_natCast, pow_mul,
        show z ^ 2 = 1 / 5 by dsimp [z]; field_simp; linear_combination -h5]
    rw [hdiv, hpow1]
    calc
      ((k + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (k + 2) * ((2 * (k + 1)).choose m : ℝ)
        = ((k + 1 : ℕ) : ℝ) * (z ^ ((m : ℤ) + 2) *
            z ^ (((2 * (k + 1) : ℕ) : ℤ) - (m : ℤ))) *
            ((2 * (k + 1)).choose m : ℝ) := by rw [hzp, one_div_pow]; ring
      _ = _ := by ring
  · intro n hn
    rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
    · rcases q with _ | k
      · simp
      · exfalso; exact hn ⟨k, rfl⟩
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, pow_mul (-1 : ℝ), neg_one_sq, one_pow]; ring

/-- Fibonacci-valued binomial floor series (`tsum` form):
`∑' n, ((n + 1) / 5^{n + 2}) binom(2n + 2, m)`. -/
theorem tsum_div_five_pow_mul_choose_two_mul (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) / (5 : ℝ) ^ (n + 2) * ((2 * (n + 1)).choose m : ℝ) =
      (((3 * (m : ℝ) + 1) * (Nat.fib (m + 1) : ℝ) +
        ((m : ℝ) + 1) * (Nat.fib m : ℝ)) / (2 : ℝ) ^ (m + 4)) :=
  (hasSum_div_five_pow_mul_choose_two_mul m).tsum_eq

end RealLogAndBinomialSeries

end Papers.arxiv_2303_15478
