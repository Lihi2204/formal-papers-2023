module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Papers.arxiv_2306_08533.BinarySplittingEvaluators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Numerical Malfunction Bounds and USB 2.0 FPGA Reliability Analysis

This module proves certified rational and scientific-notation two-sided bounds on the
early-stopped Berlekamp--Massey malfunction approximations `malfunctionKLApprox` and
`malfunctionBinomialApprox` across all code lengths, field degrees, consecutive-zero window
sizes, and hardware test-sample regimes reported in Hong-fu Chou, *Early-Stopped Technique for
BCH Decoding Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.bch31_klApprox_at_cent`,
  `Papers.arxiv_2306_08533.bch31_binomialApprox_at_cent`,
  `Papers.arxiv_2306_08533.bch31_eq4_vs_eq5_discrepancy`,
  `Papers.arxiv_2306_08533.bch31_klApprox_at_ten_pow_neg_five`: certified sandwiches for the
  primitive $\mathrm{GF}(2^5)$ BCH parameters `(n, m, t, κ, sMax) = (31, 5, 3, 2, 1)` at
  `ε = 1 / 100` (`1.25561 × 10⁻⁴ < P_KL < 1.25562 × 10⁻⁴` vs.
  `3.724 × 10⁻⁵ < P_bin < 3.725 × 10⁻⁵`) and at `ε = 1 / 100000`.
* `Papers.arxiv_2306_08533.bch1024_t17_k1_at_peak`,
  `Papers.arxiv_2306_08533.bch1024_t17_k2_at_peak`,
  `Papers.arxiv_2306_08533.bch1024_t17_k3_at_peak`,
  `Papers.arxiv_2306_08533.bch1024_t17_k4_at_peak`,
  `Papers.arxiv_2306_08533.bch1024_t17_k6_at_peak`,
  `Papers.arxiv_2306_08533.bch1024_fixed_t17_bounds`,
  `Papers.arxiv_2306_08533.bch1024_fixed_t17_reported_bounds`,
  `Papers.arxiv_2306_08533.bch1024_fixed_t17_k4_discrepancy`,
  `Papers.arxiv_2306_08533.bch1024_fig3_k1_peak`,
  `Papers.arxiv_2306_08533.bch1024_fig3_k2_peak`,
  `Papers.arxiv_2306_08533.bch1024_fig3_k3_peak`,
  `Papers.arxiv_2306_08533.bch1024_fig3_k4_peak`,
  `Papers.arxiv_2306_08533.bch1024_fig3_grid_peaks`: certified bounds for the
  $\mathrm{GF}(2^{10})$ BCH length `n = 1024` at `ε = 3 / 400`, covering both fixed
  `(t, sMax) = (17, 17 - κ)` for `κ ∈ {1, 2, 3, 4, 6}` and fixed `sMax = 12` with
  `t' = 12 + κ` for `κ ∈ {1, 2, 3, 4}`.
* `Papers.arxiv_2306_08533.bch16384_t72_k6_at_crossover`,
  `Papers.arxiv_2306_08533.bch16384_t72_k6_order_of_magnitude`,
  `Papers.arxiv_2306_08533.bch16383_t72_k6_at_crossover`,
  `Papers.arxiv_2306_08533.bch16383_t72_k6_order_of_magnitude`: tight six-digit sandwiches
  for the $\mathrm{GF}(2^{14})$ BCH codes of lengths `16384` and `16383` with `t = 72, κ = 6`
  at `ε = 1 / 400` (`6.49436 × 10⁻¹¹⁹ < P_KL < 6.49437 × 10⁻¹¹⁹` and
  `6.46997 × 10⁻¹¹⁹ < P_KL < 6.46998 × 10⁻¹¹⁹`).
* `Papers.arxiv_2306_08533.one_sub_one_sub_pow_nonneg`,
  `Papers.arxiv_2306_08533.one_sub_one_sub_pow_le_mul`,
  `Papers.arxiv_2306_08533.sum_biUnion_fin_le_mul`,
  `Papers.arxiv_2306_08533.usbExpectedBlockFaultBound`,
  `Papers.arxiv_2306_08533.usb_fpga_reliability_bound`,
  `Papers.arxiv_2306_08533.usb_fpga_bernoulli_fault_bound`: Bernoulli and finite-union
  multi-block fault bounds across `5.9793 × 10³⁵` USB 2.0 test samples of `3` BCH blocks each,
  bounding total aggregate fault probability strictly below `1.2 × 10⁻⁸²`.

## Source correspondence

Formalizes all numerical malfunction evaluations and FPGA reliability bounds in
`esbm010821.tex` (`arXiv:2306.08533v1`), Abstract (line 64),
Section 4 (lines 188–225, Figures 2–4: `BCHt4.eps`, `ESBM1.eps`, `ESBM.eps`), and Conclusion
(line 230).

## Formalization Notes

* **Equation (4) vs. Equation (5) attribution at `(n, m, t, κ) = (31, 5, 3, 2)`**
  (`esbm010821.tex` v1, Section 4, line 201 & Fig. 2 `BCHt4.eps`): Line 201 states that the
  failure rate $P_o$ is illustrated based on Equation (4) (`malfunctionBinomialApprox`) with
  bound $1.25562 \times 10^{-4}$. At the right-endpoint crossover probability
  $\varepsilon = 10^{-2}$ (`sMax = t - κ = 1`), Equation (4) actually evaluates to
  $\approx 3.7242 \times 10^{-5} < 10^{-4}$ (`bch31_binomialApprox_at_cent`), whereas
  $1.25562 \times 10^{-4}$ is the six-digit rounded value of the Equation (5) relative-entropy
  approximation `malfunctionKLApprox 31 5 3 2 1 (1 / 100)`
  ($\approx 1.255618 \times 10^{-4}$, `bch31_klApprox_at_cent`,
  `bch31_eq4_vs_eq5_discrepancy`).
* **Parameterization shift between `κ ∈ {1, 2, 3, 4}` and `κ = 6` in Figure 3**
  (`esbm010821.tex` v1, Section 4, lines 207–212 & Fig. 3 `ESBM1.eps`): At
  $(n, m) = (1024, 10)$ and grid peak $\varepsilon = 3/400 = 0.0075$, holding $t = 17$ and
  $s_{\max} = 17 - \kappa$ fixed matches the reported $\kappa = 6$ peak
  $1.85605 \times 10^{-26}$ (`bch1024_t17_k6_at_peak`), whereas for $\kappa \in \{1, 2, 3, 4\}$
  holding $t = 17$ and $s_{\max} = 17 - \kappa$ produces strictly smaller values (in particular
  $< 1.3 \times 10^{-22} < 10^{-21} < 1.7005 \times 10^{-21}$ at $\kappa = 4$,
  `bch1024_fixed_t17_k4_discrepancy`); the four reported peaks $1.63752 \times 10^{-12}$,
  $1.7629 \times 10^{-15}$, $1.77413 \times 10^{-18}$, and $1.7005 \times 10^{-21}$ match
  $(t', s_{\max}) = (12 + \kappa, 12)$ at $\varepsilon = 3/400$ (`bch1024_fig3_grid_peaks`).
* **Abstract order-of-magnitude rounding and `16383` vs. `16384` block length**
  (`esbm010821.tex` v1, Abstract line 64 vs. Section 4 lines 214, 220, Fig. 4 `ESBM.eps`, and
  Conclusion line 230): At $\varepsilon = 2.5 \times 10^{-3} = 1/400$, Equation (5) with
  $(m, t, \kappa, s_{\max}) = (14, 72, 6, 66)$ evaluates to
  $\approx 6.494369 \times 10^{-119}$ for $n = 16384$ (`bch16384_t72_k6_at_crossover`) and
  $\approx 6.469975 \times 10^{-119}$ for primitive length $n = 16383$
  (`bch16383_t72_k6_at_crossover`); both satisfy $10^{-119} < P_{\mathrm{KL}} < 10^{-118}$
  (`bch16384_t72_k6_order_of_magnitude`, `bch16383_t72_k6_order_of_magnitude`), clarifying the
  Abstract's dropped-mantissa phrasing `"lower than 10^{-119}"`.
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset

/-! ### 1. Exponent-Safe Decimal Comparison Helpers -/

section DecimalHelpers

/-- Exponent-difference comparison `a / 10 ^ e₁ < b / 10 ^ e₂` when `e₁ ≤ e₂`, avoiding
expansion of large decimal powers in `norm_num`. -/
private lemma div_pow10_lt_of_le (a b : ℝ) (e₁ e₂ : ℕ) (he : e₁ ≤ e₂)
    (hab : a * (10 : ℝ) ^ (e₂ - e₁) < b) :
    a / (10 : ℝ) ^ e₁ < b / (10 : ℝ) ^ e₂ := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ e₁ := by positivity
  have h10' : (0 : ℝ) < (10 : ℝ) ^ (e₂ - e₁) := by positivity
  rw [show e₂ = e₁ + (e₂ - e₁) by omega, pow_add, div_lt_div_iff₀ h10 (mul_pos h10 h10')]
  nlinarith

/-- Exponent-difference comparison `a / 10 ^ e₁ < b / 10 ^ e₂` when `e₂ ≤ e₁`, avoiding
expansion of large decimal powers in `norm_num`. -/
private lemma div_pow10_lt_of_ge (a b : ℝ) (e₁ e₂ : ℕ) (he : e₂ ≤ e₁)
    (hab : a < b * (10 : ℝ) ^ (e₁ - e₂)) :
    a / (10 : ℝ) ^ e₁ < b / (10 : ℝ) ^ e₂ := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ e₂ := by positivity
  have h10' : (0 : ℝ) < (10 : ℝ) ^ (e₁ - e₂) := by positivity
  rw [show e₁ = e₂ + (e₁ - e₂) by omega, pow_add, div_lt_div_iff₀ (mul_pos h10 h10') h10]
  nlinarith

private lemma klApprox_sandwich_of_pow10
    {scaleExp n m t κ sMax epsNum epsDen lowNum highNum exp10 : ℕ} {ε : ℝ}
    (hε : ε = (epsNum : ℝ) / (epsDen : ℝ)) (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hlo : (lowNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ) <
      malfunctionKLSumLowerInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ))
    (hhi : malfunctionKLSumUpperInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ) <
      (highNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    (lowNum : ℝ) / (10 : ℝ) ^ exp10 < malfunctionKLApprox n m t κ sMax ε ∧
      malfunctionKLApprox n m t κ sMax ε < (highNum : ℝ) / (10 : ℝ) ^ exp10 :=
  ⟨lt_malfunctionKLApprox_of_pow10 hε heps0 heps1 hsn htn hlo,
    malfunctionKLApprox_lt_of_pow10 hε heps0 heps1 hsn htn hhi⟩

end DecimalHelpers

/-! ### 2. Short Primitive BCH `(n = 31, m = 5, t = 3)` Malfunction Bounds -/

section ShortBCH31

/-- Tight six-digit sandwich for the relative-entropy malfunction approximation
`malfunctionKLApprox 31 5 3 2 1 (1 / 100)`, certifying
`1.25561 × 10⁻⁴ < malfunctionKLApprox 31 5 3 2 1 (1 / 100) < 1.25562 × 10⁻⁴`. -/
theorem bch31_klApprox_at_cent :
    (125561 : ℝ) / (10 : ℝ) ^ 9 < malfunctionKLApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionKLApprox 31 5 3 2 1 (1 / 100) < (125562 : ℝ) / (10 : ℝ) ^ 9 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 20) (epsNum := 1) (epsDen := 100)
    (lowNum := 125561) (highNum := 125562) (exp10 := 9) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Tight four-digit sandwich for the exact binomial-tail malfunction approximation
`malfunctionBinomialApprox 31 5 3 2 1 (1 / 100)`, certifying
`3.724 × 10⁻⁵ < malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) < 3.725 × 10⁻⁵`. -/
theorem bch31_binomialApprox_at_cent :
    (3724 : ℝ) / (10 : ℝ) ^ 8 < malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) < (3725 : ℝ) / (10 : ℝ) ^ 8 := by
  refine ⟨?_, ?_⟩
  · simpa using lt_malfunctionBinomialApprox_of_pow10 (epsNum := 1) (epsDen := 100)
      (lowNum := 3724) (exp10 := 8) (by norm_num) (by decide) (by decide) (by decide)
  · simpa using malfunctionBinomialApprox_lt_of_pow10 (epsNum := 1) (epsDen := 100)
      (highNum := 3725) (exp10 := 8) (by norm_num) (by decide) (by decide) (by decide)

/-- Strict separation at `(n, m, t, κ, sMax) = (31, 5, 3, 2, 1)` and `ε = 1 / 100` across the
threshold `10⁻⁴`: the binomial-tail approximation lies strictly below `1 / 10 ^ 4`, whereas the
relative-entropy approximation lies strictly above `1 / 10 ^ 4`, so
`malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) ≠ 125562 / 10 ^ 9`. -/
theorem bch31_eq4_vs_eq5_discrepancy :
    malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) < (1 : ℝ) / (10 : ℝ) ^ 4 ∧
      (1 : ℝ) / (10 : ℝ) ^ 4 < malfunctionKLApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) <
        malfunctionKLApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) ≠ (125562 : ℝ) / (10 : ℝ) ^ 9 := by
  have hbin : malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) < (1 : ℝ) / (10 : ℝ) ^ 4 :=
    bch31_binomialApprox_at_cent.2.trans
      (div_pow10_lt_of_ge 3725 1 8 4 (by omega) (by norm_num))
  have hkl : (1 : ℝ) / (10 : ℝ) ^ 4 < malfunctionKLApprox 31 5 3 2 1 (1 / 100) :=
    (div_pow10_lt_of_le 1 125561 4 9 (by omega) (by norm_num)).trans bch31_klApprox_at_cent.1
  have h125 : (1 : ℝ) / (10 : ℝ) ^ 4 < (125562 : ℝ) / (10 : ℝ) ^ 9 :=
    div_pow10_lt_of_le 1 125562 4 9 (by omega) (by norm_num)
  exact ⟨hbin, hkl, hbin.trans hkl, (hbin.trans h125).ne⟩

/-- Five-digit sandwich for `malfunctionKLApprox 31 5 3 2 1 (1 / 100000)` at the left crossover
endpoint `ε = 10⁻⁵`, certifying `5.4869 × 10⁻¹⁰ < P_KL < 5.4870 × 10⁻¹⁰`. -/
theorem bch31_klApprox_at_ten_pow_neg_five :
    (54869 : ℝ) / (10 : ℝ) ^ 14 < malfunctionKLApprox 31 5 3 2 1 (1 / 100000) ∧
      malfunctionKLApprox 31 5 3 2 1 (1 / 100000) < (54870 : ℝ) / (10 : ℝ) ^ 14 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 22) (epsNum := 1) (epsDen := 100000)
    (lowNum := 54869) (highNum := 54870) (exp10 := 14) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end ShortBCH31

/-! ### 3. Medium BCH `(n = 1024, m = 10, t = 17)` Malfunction Bounds -/

section MediumBCH1024

/-- Tight five-digit sandwich for `malfunctionKLApprox 1024 10 17 1 16 (3 / 400)` under fixed
`(t, sMax) = (17, 16)` at `κ = 1` and `ε = 3 / 400 = 0.0075`. -/
theorem bch1024_t17_k1_at_peak :
    (37603 : ℝ) / (10 : ℝ) ^ 21 < malfunctionKLApprox 1024 10 17 1 16 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 1 16 (3 / 400) < (37604 : ℝ) / (10 : ℝ) ^ 21 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 37603) (highNum := 37604) (exp10 := 21) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Tight five-digit sandwich for `malfunctionKLApprox 1024 10 17 2 15 (3 / 400)` under fixed
`(t, sMax) = (17, 15)` at `κ = 2` and `ε = 3 / 400 = 0.0075`. -/
theorem bch1024_t17_k2_at_peak :
    (59564 : ℝ) / (10 : ℝ) ^ 23 < malfunctionKLApprox 1024 10 17 2 15 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 2 15 (3 / 400) < (59565 : ℝ) / (10 : ℝ) ^ 23 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 59564) (highNum := 59565) (exp10 := 23) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Tight five-digit sandwich for `malfunctionKLApprox 1024 10 17 3 14 (3 / 400)` under fixed
`(t, sMax) = (17, 14)` at `κ = 3` and `ε = 3 / 400 = 0.0075`. -/
theorem bch1024_t17_k3_at_peak :
    (88366 : ℝ) / (10 : ℝ) ^ 25 < malfunctionKLApprox 1024 10 17 3 14 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 3 14 (3 / 400) < (88367 : ℝ) / (10 : ℝ) ^ 25 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 88366) (highNum := 88367) (exp10 := 25) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Tight five-digit sandwich for `malfunctionKLApprox 1024 10 17 4 13 (3 / 400)` under fixed
`(t, sMax) = (17, 13)` at `κ = 4` and `ε = 3 / 400 = 0.0075`. -/
theorem bch1024_t17_k4_at_peak :
    (12223 : ℝ) / (10 : ℝ) ^ 26 < malfunctionKLApprox 1024 10 17 4 13 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 4 13 (3 / 400) < (12224 : ℝ) / (10 : ℝ) ^ 26 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 12223) (highNum := 12224) (exp10 := 26) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Tight six-digit sandwich for `malfunctionKLApprox 1024 10 17 6 11 (3 / 400)` under fixed
`(t, sMax) = (17, 11)` at `κ = 6` and `ε = 3 / 400 = 0.0075`, certifying
`1.85604 × 10⁻²⁶ < malfunctionKLApprox 1024 10 17 6 11 (3 / 400) < 1.85605 × 10⁻²⁶`. -/
theorem bch1024_t17_k6_at_peak :
    (185604 : ℝ) / (10 : ℝ) ^ 31 < malfunctionKLApprox 1024 10 17 6 11 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 6 11 (3 / 400) < (185605 : ℝ) / (10 : ℝ) ^ 31 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 30) (epsNum := 3) (epsDen := 400)
    (lowNum := 185604) (highNum := 185605) (exp10 := 31) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Sharp scientific-notation upper bounds for
`malfunctionKLApprox 1024 10 17 κ (17 - κ) (3 / 400)` across `κ ∈ {1, 2, 3, 4, 6}` when
`t = 17` and `sMax = 17 - κ` are held fixed. -/
theorem bch1024_fixed_t17_bounds :
    malfunctionKLApprox 1024 10 17 1 16 (3 / 400) < (38 : ℝ) / (10 : ℝ) ^ 18 ∧
      malfunctionKLApprox 1024 10 17 2 15 (3 / 400) < (6 : ℝ) / (10 : ℝ) ^ 19 ∧
      malfunctionKLApprox 1024 10 17 3 14 (3 / 400) < (89 : ℝ) / (10 : ℝ) ^ 22 ∧
      malfunctionKLApprox 1024 10 17 4 13 (3 / 400) < (13 : ℝ) / (10 : ℝ) ^ 23 ∧
      malfunctionKLApprox 1024 10 17 6 11 (3 / 400) < (185605 : ℝ) / (10 : ℝ) ^ 31 :=
  ⟨bch1024_t17_k1_at_peak.2.trans (div_pow10_lt_of_ge 37604 38 21 18 (by omega) (by norm_num)),
    bch1024_t17_k2_at_peak.2.trans (div_pow10_lt_of_ge 59565 6 23 19 (by omega) (by norm_num)),
    bch1024_t17_k3_at_peak.2.trans (div_pow10_lt_of_ge 88367 89 25 22 (by omega) (by norm_num)),
    bch1024_t17_k4_at_peak.2.trans (div_pow10_lt_of_ge 12224 13 26 23 (by omega) (by norm_num)),
    bch1024_t17_k6_at_peak.2⟩

/-- A fortiori satisfaction of all five reported thresholds `1.63752 × 10⁻¹²`, `1.7629 × 10⁻¹⁵`,
`1.77413 × 10⁻¹⁸`, `1.7005 × 10⁻²¹`, and `1.85605 × 10⁻²⁶` by
`malfunctionKLApprox 1024 10 17 κ (17 - κ) (3 / 400)` for `κ ∈ {1, 2, 3, 4, 6}`. -/
theorem bch1024_fixed_t17_reported_bounds :
    malfunctionKLApprox 1024 10 17 1 16 (3 / 400) < (163752 : ℝ) / (10 : ℝ) ^ 17 ∧
      malfunctionKLApprox 1024 10 17 2 15 (3 / 400) < (17629 : ℝ) / (10 : ℝ) ^ 19 ∧
      malfunctionKLApprox 1024 10 17 3 14 (3 / 400) < (177413 : ℝ) / (10 : ℝ) ^ 23 ∧
      malfunctionKLApprox 1024 10 17 4 13 (3 / 400) < (17005 : ℝ) / (10 : ℝ) ^ 25 ∧
      malfunctionKLApprox 1024 10 17 6 11 (3 / 400) < (185605 : ℝ) / (10 : ℝ) ^ 31 :=
  ⟨bch1024_fixed_t17_bounds.1.trans
      (div_pow10_lt_of_ge 38 163752 18 17 (by omega) (by norm_num)),
    bch1024_fixed_t17_bounds.2.1.trans
      (div_pow10_lt_of_ge 6 17629 19 19 (by omega) (by norm_num)),
    bch1024_fixed_t17_bounds.2.2.1.trans
      (div_pow10_lt_of_le 89 177413 22 23 (by omega) (by norm_num)),
    bch1024_fixed_t17_bounds.2.2.2.1.trans
      (div_pow10_lt_of_le 13 17005 23 25 (by omega) (by norm_num)),
    bch1024_t17_k6_at_peak.2⟩

/-- Strict separation at `κ = 4` when `t = 17` and `sMax = 13` are held fixed:
`malfunctionKLApprox 1024 10 17 4 13 (3 / 400) < 10⁻²¹ < 1.7005 × 10⁻²¹`. -/
theorem bch1024_fixed_t17_k4_discrepancy :
    malfunctionKLApprox 1024 10 17 4 13 (3 / 400) < (1 : ℝ) / (10 : ℝ) ^ 21 ∧
      (1 : ℝ) / (10 : ℝ) ^ 21 < (17005 : ℝ) / (10 : ℝ) ^ 25 :=
  ⟨bch1024_fixed_t17_bounds.2.2.2.1.trans
      (div_pow10_lt_of_ge 13 1 23 21 (by omega) (by norm_num)),
    div_pow10_lt_of_le 1 17005 21 25 (by omega) (by norm_num)⟩

/-- Exact five-digit sandwich at `(n, m, t', κ, sMax) = (1024, 10, 13, 1, 12)` and
`ε = 3 / 400` (`1.63751 × 10⁻¹² < P_KL < 1.63753 × 10⁻¹²`). -/
theorem bch1024_fig3_k1_peak :
    (163751 : ℝ) / (10 : ℝ) ^ 17 < malfunctionKLApprox 1024 10 13 1 12 (3 / 400) ∧
      malfunctionKLApprox 1024 10 13 1 12 (3 / 400) < (163753 : ℝ) / (10 : ℝ) ^ 17 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 163751) (highNum := 163753) (exp10 := 17) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact five-digit sandwich at `(n, m, t', κ, sMax) = (1024, 10, 14, 2, 12)` and
`ε = 3 / 400` (`1.76289 × 10⁻¹⁵ < P_KL < 1.76291 × 10⁻¹⁵`). -/
theorem bch1024_fig3_k2_peak :
    (176289 : ℝ) / (10 : ℝ) ^ 20 < malfunctionKLApprox 1024 10 14 2 12 (3 / 400) ∧
      malfunctionKLApprox 1024 10 14 2 12 (3 / 400) < (176291 : ℝ) / (10 : ℝ) ^ 20 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 176289) (highNum := 176291) (exp10 := 20) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact five-digit sandwich at `(n, m, t', κ, sMax) = (1024, 10, 15, 3, 12)` and
`ε = 3 / 400` (`1.77412 × 10⁻¹⁸ < P_KL < 1.77414 × 10⁻¹⁸`). -/
theorem bch1024_fig3_k3_peak :
    (177412 : ℝ) / (10 : ℝ) ^ 23 < malfunctionKLApprox 1024 10 15 3 12 (3 / 400) ∧
      malfunctionKLApprox 1024 10 15 3 12 (3 / 400) < (177414 : ℝ) / (10 : ℝ) ^ 23 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 177412) (highNum := 177414) (exp10 := 23) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Exact five-digit sandwich at `(n, m, t', κ, sMax) = (1024, 10, 16, 4, 12)` and
`ε = 3 / 400` (`1.70049 × 10⁻²¹ < P_KL < 1.70051 × 10⁻²¹`). -/
theorem bch1024_fig3_k4_peak :
    (170049 : ℝ) / (10 : ℝ) ^ 26 < malfunctionKLApprox 1024 10 16 4 12 (3 / 400) ∧
      malfunctionKLApprox 1024 10 16 4 12 (3 / 400) < (170051 : ℝ) / (10 : ℝ) ^ 26 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 3) (epsDen := 400)
    (lowNum := 170049) (highNum := 170051) (exp10 := 26) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Combined five-digit sandwiches at `(n, m, t', κ, sMax) = (1024, 10, 12 + κ, κ, 12)` and
`ε = 3 / 400` across `κ ∈ {1, 2, 3, 4}`. -/
theorem bch1024_fig3_grid_peaks :
    ((163751 : ℝ) / (10 : ℝ) ^ 17 < malfunctionKLApprox 1024 10 13 1 12 (3 / 400) ∧
        malfunctionKLApprox 1024 10 13 1 12 (3 / 400) < (163753 : ℝ) / (10 : ℝ) ^ 17) ∧
      ((176289 : ℝ) / (10 : ℝ) ^ 20 < malfunctionKLApprox 1024 10 14 2 12 (3 / 400) ∧
        malfunctionKLApprox 1024 10 14 2 12 (3 / 400) < (176291 : ℝ) / (10 : ℝ) ^ 20) ∧
      ((177412 : ℝ) / (10 : ℝ) ^ 23 < malfunctionKLApprox 1024 10 15 3 12 (3 / 400) ∧
        malfunctionKLApprox 1024 10 15 3 12 (3 / 400) < (177414 : ℝ) / (10 : ℝ) ^ 23) ∧
      ((170049 : ℝ) / (10 : ℝ) ^ 26 < malfunctionKLApprox 1024 10 16 4 12 (3 / 400) ∧
        malfunctionKLApprox 1024 10 16 4 12 (3 / 400) < (170051 : ℝ) / (10 : ℝ) ^ 26) :=
  ⟨bch1024_fig3_k1_peak, bch1024_fig3_k2_peak, bch1024_fig3_k3_peak, bch1024_fig3_k4_peak⟩

end MediumBCH1024

/-! ### 4. Long BCH `(n = 16384` and `n = 16383, m = 14, t = 72, κ = 6)` Bounds -/

section LongBCH16384

/-- Tight six-digit sandwich for `malfunctionKLApprox 16384 14 72 6 66 (1 / 400)` at crossover
probability `ε = 1 / 400 = 2.5 × 10⁻³`, certifying
`6.49436 × 10⁻¹¹⁹ < malfunctionKLApprox 16384 14 72 6 66 (1 / 400) < 6.49437 × 10⁻¹¹⁹`. -/
theorem bch16384_t72_k6_at_crossover :
    (649436 : ℝ) / (10 : ℝ) ^ 124 < malfunctionKLApprox 16384 14 72 6 66 (1 / 400) ∧
      malfunctionKLApprox 16384 14 72 6 66 (1 / 400) < (649437 : ℝ) / (10 : ℝ) ^ 124 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 1) (epsDen := 400)
    (lowNum := 649436) (highNum := 649437) (exp10 := 124) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Strict order-of-magnitude bounds placing `malfunctionKLApprox 16384 14 72 6 66 (1 / 400)`
strictly between `10⁻¹¹⁹` and `10⁻¹¹⁸`. -/
theorem bch16384_t72_k6_order_of_magnitude :
    (1 : ℝ) / (10 : ℝ) ^ 119 < malfunctionKLApprox 16384 14 72 6 66 (1 / 400) ∧
      malfunctionKLApprox 16384 14 72 6 66 (1 / 400) < (1 : ℝ) / (10 : ℝ) ^ 118 :=
  ⟨(div_pow10_lt_of_le 1 649436 119 124 (by omega) (by norm_num)).trans
      bch16384_t72_k6_at_crossover.1,
    bch16384_t72_k6_at_crossover.2.trans
      (div_pow10_lt_of_ge 649437 1 124 118 (by omega) (by norm_num))⟩

/-- Tight six-digit sandwich for the primitive block length `n = 2 ^ 14 - 1 = 16383` at
`(m, t, κ, sMax) = (14, 72, 6, 66)` and `ε = 1 / 400 = 2.5 × 10⁻³`, certifying
`6.46997 × 10⁻¹¹⁹ < malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < 6.46998 × 10⁻¹¹⁹`. -/
theorem bch16383_t72_k6_at_crossover :
    (646997 : ℝ) / (10 : ℝ) ^ 124 < malfunctionKLApprox 16383 14 72 6 66 (1 / 400) ∧
      malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < (646998 : ℝ) / (10 : ℝ) ^ 124 := by
  simpa using klApprox_sandwich_of_pow10 (scaleExp := 25) (epsNum := 1) (epsDen := 400)
    (lowNum := 646997) (highNum := 646998) (exp10 := 124) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Strict order-of-magnitude comparison for the primitive block length `n = 16383`, certifying
`10⁻¹¹⁹ < malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < 6.49437 × 10⁻¹¹⁹ < 10⁻¹¹⁸`. -/
theorem bch16383_t72_k6_order_of_magnitude :
    (1 : ℝ) / (10 : ℝ) ^ 119 < malfunctionKLApprox 16383 14 72 6 66 (1 / 400) ∧
      malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < (649437 : ℝ) / (10 : ℝ) ^ 124 ∧
      malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < (1 : ℝ) / (10 : ℝ) ^ 118 := by
  have hlt : malfunctionKLApprox 16383 14 72 6 66 (1 / 400) < (649437 : ℝ) / (10 : ℝ) ^ 124 :=
    bch16383_t72_k6_at_crossover.2.trans
      (div_pow10_lt_of_le 646998 649437 124 124 (by omega) (by norm_num))
  exact ⟨(div_pow10_lt_of_le 1 646997 119 124 (by omega) (by norm_num)).trans
      bch16383_t72_k6_at_crossover.1,
    hlt, hlt.trans (div_pow10_lt_of_ge 649437 1 124 118 (by omega) (by norm_num))⟩

end LongBCH16384

/-! ### 5. USB 2.0 FPGA Multi-Block Union and Bernoulli Reliability Bounds -/

section USBReliabilityBound

/-- Nonnegativity of the `N`-block independent Bernoulli fault probability `1 - (1 - p) ^ N`
for `0 ≤ p ≤ 1`. -/
theorem one_sub_one_sub_pow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    0 ≤ 1 - (1 - p) ^ N :=
  sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

/-- Bernoulli upper bound `1 - (1 - p) ^ N ≤ N * p` bounding the probability of at least one
block malfunction across `N` independent blocks by the expected fault count `N * p`. -/
theorem one_sub_one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    1 - (1 - p) ^ N ≤ (N : ℝ) * p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1p : 0 ≤ 1 - p := by linarith
    have hstep : 1 - (1 - p) ^ (N + 1) = (1 - (1 - p) ^ N) * (1 - p) + p := by
      rw [pow_succ]; ring
    rw [hstep, Nat.cast_succ]
    have hmul : (1 - (1 - p) ^ N) * (1 - p) ≤ ((N : ℝ) * p) * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    have hquad : ((N : ℝ) * p) * (1 - p) ≤ (N : ℝ) * p :=
      mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg N) hp0) (by linarith)
    linarith

private lemma sum_biUnion_le_sum {ι Ω : Type*} [DecidableEq Ω] (s : Finset ι)
    (E : ι → Finset Ω) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) :
    ∑ ω ∈ s.biUnion E, w ω ≤ ∑ j ∈ s, ∑ ω ∈ E j, w ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hunion : E j ∪ s.biUnion E = E j ∪ (s.biUnion E \ E j) :=
      Finset.union_sdiff_self_eq_union.symm
    rw [Finset.biUnion_insert, hunion, Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_insert hj]
    have hsdiff : ∑ ω ∈ s.biUnion E \ E j, w ω ≤ ∑ ω ∈ s.biUnion E, w ω :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ω _ _ ↦ hw ω
    linarith

/-- Finite discrete union bound over `N` possibly dependent block-fault events
`E : Fin N → Finset Ω` weighted by any nonnegative probability mass function `w : Ω → ℝ`. -/
theorem sum_biUnion_fin_le_mul {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) {N : ℕ} (E : Fin N → Finset Ω) {p : ℝ}
    (hE : ∀ j : Fin N, ∑ ω ∈ E j, w ω ≤ p) :
    ∑ ω ∈ Finset.univ.biUnion E, w ω ≤ (N : ℝ) * p := by
  refine (sum_biUnion_le_sum Finset.univ E hw).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ hE j).trans ?_
  simp

/-- Expected block-fault count (and first-moment union bound)
`samples * blocksPerSample * pBlock` for `samples` multi-block test packages of
`blocksPerSample` BCH codewords each. -/
def usbExpectedBlockFaultBound (samples : ℝ) (blocksPerSample : ℕ) (pBlock : ℝ) : ℝ :=
  samples * (blocksPerSample : ℝ) * pBlock

/-- Definitional expansion of `usbExpectedBlockFaultBound`. -/
theorem usbExpectedBlockFaultBound_def (samples : ℝ) (blocksPerSample : ℕ) (pBlock : ℝ) :
    usbExpectedBlockFaultBound samples blocksPerSample pBlock =
      samples * (blocksPerSample : ℝ) * pBlock := by
  rfl

/-- Evaluation of `usbExpectedBlockFaultBound` at zero blocks per sample. -/
@[simp, grind =]
theorem usbExpectedBlockFaultBound_zero_blocks (samples pBlock : ℝ) :
    usbExpectedBlockFaultBound samples 0 pBlock = 0 := by
  simp [usbExpectedBlockFaultBound_def]

/-- Evaluation of `usbExpectedBlockFaultBound` at zero per-block fault probability. -/
@[simp, grind =]
theorem usbExpectedBlockFaultBound_zero_prob (samples : ℝ) (blocksPerSample : ℕ) :
    usbExpectedBlockFaultBound samples blocksPerSample 0 = 0 := by
  simp [usbExpectedBlockFaultBound_def]

/-- Monotonicity of `usbExpectedBlockFaultBound` in the per-block fault probability `pBlock`
when `0 ≤ samples`. -/
theorem usbExpectedBlockFaultBound_mono_prob {samples : ℝ} (hs : 0 ≤ samples)
    (blocksPerSample : ℕ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    usbExpectedBlockFaultBound samples blocksPerSample p₁ ≤
      usbExpectedBlockFaultBound samples blocksPerSample p₂ := by
  rw [usbExpectedBlockFaultBound_def, usbExpectedBlockFaultBound_def]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg hs (Nat.cast_nonneg _))

/-- Domination of the independent Bernoulli failure probability across
`samples * blocksPerSample` blocks by `usbExpectedBlockFaultBound` when `0 ≤ pBlock ≤ 1`. -/
theorem one_sub_one_sub_pow_le_usbExpectedBlockFaultBound (samples blocksPerSample : ℕ)
    {pBlock : ℝ} (hp0 : 0 ≤ pBlock) (hp1 : pBlock ≤ 1) :
    1 - (1 - pBlock) ^ (samples * blocksPerSample) ≤
      usbExpectedBlockFaultBound (samples : ℝ) blocksPerSample pBlock := by
  refine (one_sub_one_sub_pow_le_mul hp0 hp1 (samples * blocksPerSample)).trans ?_
  rw [usbExpectedBlockFaultBound_def, Nat.cast_mul]

private lemma usb_fpga_reliability_bound_of_le {pBlock : ℝ}
    (hp : pBlock ≤ (649437 : ℝ) / (10 : ℝ) ^ 124) :
    usbExpectedBlockFaultBound ((59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35) 3 pBlock <
      (12 : ℝ) / (10 : ℝ) ^ 83 := by
  have hs : 0 ≤ (59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35 := by positivity
  refine (usbExpectedBlockFaultBound_mono_prob hs 3 hp).trans_lt ?_
  rw [usbExpectedBlockFaultBound_def]
  have hrew : ((59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35) * (3 : ℕ) *
      ((649437 : ℝ) / (10 : ℝ) ^ 124) =
      (59793 * 3 * 649437 : ℝ) / (10 : ℝ) ^ 93 := by
    have h35 : (10 : ℝ) ^ 35 = (10 : ℝ) ^ 4 * (10 : ℝ) ^ 31 := by rw [← pow_add]
    have h124 : (10 : ℝ) ^ 124 = (10 : ℝ) ^ 31 * (10 : ℝ) ^ 93 := by rw [← pow_add]
    have h4ne : (10 : ℝ) ^ 4 ≠ 0 := by positivity
    have h31ne : (10 : ℝ) ^ 31 ≠ 0 := by positivity
    rw [h35, h124, Nat.cast_ofNat]
    field_simp [h4ne, h31ne]
  rw [hrew]
  exact div_pow10_lt_of_ge (59793 * 3 * 649437) 12 93 83 (by omega) (by norm_num)

/-- Certified USB 2.0 FPGA union bound across `5.9793 × 10³⁵` test samples of `3` BCH code
blocks each (`1.79379 × 10³⁶` blocks in total): at the `6.49437 × 10⁻¹¹⁹` per-block ceiling and
for both the `n = 16384` and primitive `n = 16383` $\mathrm{GF}(2^{14})$ BCH codes (`t = 72,
κ = 6, sMax = 66`) at `ε = 1 / 400`, the aggregate expected / union-bounded fault probability
is strictly less than `1.2 × 10⁻⁸²`. -/
theorem usb_fpga_reliability_bound :
    usbExpectedBlockFaultBound ((59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35) 3
        ((649437 : ℝ) / (10 : ℝ) ^ 124) <
      (12 : ℝ) / (10 : ℝ) ^ 83 ∧
      usbExpectedBlockFaultBound ((59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35) 3
        (malfunctionKLApprox 16384 14 72 6 66 (1 / 400)) <
      (12 : ℝ) / (10 : ℝ) ^ 83 ∧
      usbExpectedBlockFaultBound ((59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35) 3
        (malfunctionKLApprox 16383 14 72 6 66 (1 / 400)) <
      (12 : ℝ) / (10 : ℝ) ^ 83 :=
  ⟨usb_fpga_reliability_bound_of_le le_rfl,
    usb_fpga_reliability_bound_of_le bch16384_t72_k6_at_crossover.2.le,
    usb_fpga_reliability_bound_of_le bch16383_t72_k6_order_of_magnitude.2.1.le⟩

/-- Concrete aggregate independent-block Bernoulli malfunction probability bounds across all
`59793 * 10 ^ 31 * 3` (`= 5.9793 × 10³⁵ × 3`) BCH code blocks for both `n = 16384` and
`n = 16383` at `ε = 1 / 400`. -/
theorem usb_fpga_bernoulli_fault_bound :
    let N := 59793 * 10 ^ 31 * 3
    let p16384 := malfunctionKLApprox 16384 14 72 6 66 (1 / 400)
    let p16383 := malfunctionKLApprox 16383 14 72 6 66 (1 / 400)
    0 ≤ 1 - (1 - p16384) ^ N ∧ 1 - (1 - p16384) ^ N < (12 : ℝ) / (10 : ℝ) ^ 83 ∧
      0 ≤ 1 - (1 - p16383) ^ N ∧ 1 - (1 - p16383) ^ N < (12 : ℝ) / (10 : ℝ) ^ 83 := by
  dsimp only
  have h118_lt_one : (1 : ℝ) / (10 : ℝ) ^ 118 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hp84_0 : 0 ≤ malfunctionKLApprox 16384 14 72 6 66 (1 / 400) :=
    le_trans (by positivity) bch16384_t72_k6_at_crossover.1.le
  have hp84_1 : malfunctionKLApprox 16384 14 72 6 66 (1 / 400) ≤ 1 :=
    (bch16384_t72_k6_order_of_magnitude.2.trans h118_lt_one).le
  have hp83_0 : 0 ≤ malfunctionKLApprox 16383 14 72 6 66 (1 / 400) :=
    le_trans (by positivity) bch16383_t72_k6_at_crossover.1.le
  have hp83_1 : malfunctionKLApprox 16383 14 72 6 66 (1 / 400) ≤ 1 :=
    (bch16383_t72_k6_order_of_magnitude.2.2.trans h118_lt_one).le
  have hsamples : ((59793 * 10 ^ 31 : ℕ) : ℝ) =
      (59793 : ℝ) / (10 : ℝ) ^ 4 * (10 : ℝ) ^ 35 := by
    have h35 : (10 : ℝ) ^ 35 = (10 : ℝ) ^ 4 * (10 : ℝ) ^ 31 := by rw [← pow_add]
    have h4ne : (10 : ℝ) ^ 4 ≠ 0 := by positivity
    rw [h35, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    field_simp [h4ne]
  refine ⟨one_sub_one_sub_pow_nonneg hp84_0 hp84_1 _, ?_,
    one_sub_one_sub_pow_nonneg hp83_0 hp83_1 _, ?_⟩
  · refine (one_sub_one_sub_pow_le_usbExpectedBlockFaultBound
      (59793 * 10 ^ 31) 3 hp84_0 hp84_1).trans_lt ?_
    rw [hsamples]
    exact usb_fpga_reliability_bound.2.1
  · refine (one_sub_one_sub_pow_le_usbExpectedBlockFaultBound
      (59793 * 10 ^ 31) 3 hp83_0 hp83_1).trans_lt ?_
    rw [hsamples]
    exact usb_fpga_reliability_bound.2.2

end USBReliabilityBound

end Papers.arxiv_2306_08533

end
