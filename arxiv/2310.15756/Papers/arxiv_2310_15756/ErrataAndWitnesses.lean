module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import Papers.arxiv_2310_15756.ChannelModel
public import Papers.arxiv_2310_15756.PoissonAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

Formalizes counterexamples to four intermediate inequality claims in Section 3.2 of Longguang Li,
*On the Low-SNR Asymptotic Capacity of Two Types of Optical Wireless Channels under
Average-Intensity Constraints* (`arXiv:2310.15756v1`), together with repaired lower-tail bounds,
domain-authentic non-vacuity witnesses for both channel models, and an explicit additive Gaussian
channel coupling under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_15756.exists_lt_poissonOpticalKernel_real_div`,
  `Papers.arxiv_2310_15756.not_bddAbove_poissonOpticalKernel_real_div`,
  `Papers.arxiv_2310_15756.not_paper_poisson_slope_claim`: unboundedness as $X \to 0^+$ and
  concrete violation at $(\lambda, \eta, X) = (4, 12, 5)$ of the claimed Poisson PMF slope bound
  on `poissonOpticalKernel`.
- `Papers.arxiv_2310_15756.exists_lt_exp_neg_mul_pow_div`,
  `Papers.arxiv_2310_15756.not_paper_exp_pow_slope_claim`: unboundedness as $X \to 0^+$ and
  concrete violation at $(\lambda, \eta, X) = (4, 11, 5)$ of the claimed exponential-polynomial
  secant slope bound.
- `Papers.arxiv_2310_15756.not_paper_one_add_log_sup_claim`: concrete violation at
  $(\lambda, \eta) = (1, 3)$ and $X = 5/2$ of the claimed supremum attainment at
  $X = \eta + 1 - \lambda$.
- `Papers.arxiv_2310_15756.strictMonoOn_lowerTailChernoffExp`,
  `Papers.arxiv_2310_15756.not_paper_lower_tail_chernoff_mono_claim`,
  `Papers.arxiv_2310_15756.not_paper_lower_tail_line1388_literal_claim`,
  `Papers.arxiv_2310_15756.repaired_poisson_lower_tail_bound`: strict monotonicity of the
  lower-tail Chernoff exponent $g(\xi) = -\xi\log(\xi/\rho) + \xi - \rho$ on $(0, \rho)$,
  concrete counterexamples to replacing $\eta$ by $\eta' - 1 < \eta$, and the repaired
  lower-tail Chernoff bound via `poissonMeasure_real_le_le` at
  $\xi = \eta - 1 \le \eta' - 1 < \rho$.
- `Papers.arxiv_2310_15756.exists_nontrivial_gaussian_and_poisson_admissible_witness`:
  non-degenerate binary input distribution `binaryInputMeasure (1/100) 2` admissible under budget
  $1/50$ with positive expectation $1/50$, strictly positive mutual information over both
  `gaussianOpticalKernel` and `poissonOpticalKernel 1`, and concrete threshold existence.
- `Papers.arxiv_2310_15756.exists_additive_gaussian_channel_coupling`: explicit product
  probability space $(\Omega, P)$ with independent $X \sim \mathrm{binaryInputMeasure}(1/100, 2)$
  and $Z \sim \mathcal{N}(0, 1)$ matching `channelMutualInfo _ gaussianOpticalKernel` and
  proving finiteness.

## Source correspondence

- `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):
  - Section 3.2.1, eqs. `eq:addm1245` and `eq:supachi1`–`eq:supachi2` (lines 971 & 990–994):
    `exists_lt_poissonOpticalKernel_real_div`, `not_paper_poisson_slope_claim`.
  - Section 3.2.1, eq. `eq:firref2` (lines 1073 & 1083–1088):
    `exists_lt_exp_neg_mul_pow_div`, `not_paper_exp_pow_slope_claim`.
  - Section 3.2.1, eqs. `eq:supachi`–`eq:m34d` (lines 1145–1150 & 1158):
    `not_paper_one_add_log_sup_claim`.
  - Section 3.2.2, eq. `eq:mm444` (line 1388):
    `strictMonoOn_lowerTailChernoffExp`, `not_paper_lower_tail_chernoff_mono_claim`,
    `not_paper_lower_tail_line1388_literal_claim`, `repaired_poisson_lower_tail_bound`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2310_15756

/-! ### Shared exponential numerical bound -/

section SharedBounds

private lemma exp_six_mul_four_pow_eleven_add_lt :
    Real.exp 6 * (4 : ℝ) ^ 11 + (5 / 6 : ℝ) * (10 : ℝ) ^ 11 < Real.exp 1 * (9 : ℝ) ^ 11 := by
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hpow6 : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [hexp6]
  linarith

end SharedBounds

/-! ### Counterexample 1: Poisson PMF secant slope and supremum claim -/

section Counterexample1

/-- For any positive dark current `lam > 0` and integer threshold `η ≥ 1`, the ratio
`(poissonOpticalKernel lam x).real {η - 1} / x` is unbounded above as `x → 0⁺`. -/
theorem exists_lt_poissonOpticalKernel_real_div {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ} (hη : 1 ≤ η) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ M < (poissonOpticalKernel lam x).real {η - 1} / x := by
  have hη_pos : 0 < η := hη
  set c : ℝ := Real.exp (-(lam + 1)) * lam ^ (η - 1) / ((η - 1)! : ℝ)
  have hc_pos : 0 < c := by positivity
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_right M 1)
  set x : ℝ := min 1 (c / (2 * M'))
  have hx_pos : 0 < x := lt_min zero_lt_one (div_pos hc_pos (by positivity))
  have hx_le_one : x ≤ 1 := min_le_left 1 (c / (2 * M'))
  have hx_le_div : x ≤ c / (2 * M') := min_le_right 1 (c / (2 * M'))
  refine ⟨x, hx_pos, ?_⟩
  rw [poissonOpticalKernel_real_singleton (by linarith : 0 ≤ lam + x) (η - 1)]
  have hexp_le : Real.exp (-(lam + 1)) ≤ Real.exp (-(lam + x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : lam ^ (η - 1) ≤ (lam + x) ^ (η - 1) :=
    pow_le_pow_left₀ hlam.le (by linarith) (η - 1)
  have hc_le : c ≤ Real.exp (-(lam + x)) * (lam + x) ^ (η - 1) / ((η - 1)! : ℝ) := by
    dsimp only [c]
    gcongr
  have h2M'_le : 2 * M' ≤ c / x := (le_div_iff₀ hx_pos).mpr
    ((mul_le_mul_of_nonneg_left hx_le_div (by positivity)).trans_eq
      (mul_div_cancel₀ c (by positivity)))
  have hc_div_le : c / x ≤ (Real.exp (-(lam + x)) * (lam + x) ^ (η - 1) / ((η - 1)! : ℝ)) / x :=
    div_le_div_of_nonneg_right hc_le hx_pos.le
  have hM_lt : M < 2 * M' := lt_of_le_of_lt (le_max_left M 1) (by linarith)
  exact hM_lt.trans_le (h2M'_le.trans hc_div_le)

/-- For `lam > 0` and `η ≥ 1`, the set of ratios
`{(poissonOpticalKernel lam x).real {η - 1} / x | x > 0}` is not bounded above. -/
theorem not_bddAbove_poissonOpticalKernel_real_div {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ} (hη : 1 ≤ η) :
    ¬ BddAbove ((fun x : ℝ ↦ (poissonOpticalKernel lam x).real {η - 1} / x) '' Set.Ioi 0) := by
  rw [not_bddAbove_iff]
  intro M
  obtain ⟨x, hx, hlt⟩ := exists_lt_poissonOpticalKernel_real_div hlam hη M
  exact ⟨_, ⟨x, hx, rfl⟩, hlt⟩

/-- Concrete violation at `(lam, η, x) = (4, 12, 5)` of the claimed Poisson PMF slope inequality
`Poi_{lam + x}(η - 1) ≤ Poi_{lam}(η - 1) + (Poi_{η - 2}(η - 1) / (η - lam - 2)) * x`. -/
theorem not_paper_poisson_slope_claim :
    ¬ ((poissonOpticalKernel 4 5).real {11} ≤
      (poissonOpticalKernel 4 0).real {11} +
        ((poissonOpticalKernel 10 0).real {11} / ((12 : ℝ) - 4 - 2)) * 5) := by
  rw [poissonOpticalKernel_real_singleton (by norm_num) 11,
    poissonOpticalKernel_real_singleton (by norm_num) 11,
    poissonOpticalKernel_real_singleton (by norm_num) 11]
  intro hle
  have hscale : 0 < ((11 ! : ℝ) * Real.exp 10) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hscale.le
  have hfac_ne : ((11 ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 11)
  have hexp9 : Real.exp (-(4 + 5 : ℝ)) * Real.exp 10 = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp4 : Real.exp (-(4 + 0 : ℝ)) * Real.exp 10 = Real.exp 6 := by
    rw [← Real.exp_add]
    norm_num
  have hexp10 : Real.exp (-(10 + 0 : ℝ)) * Real.exp 10 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlhs :
      (Real.exp (-(4 + 5 : ℝ)) * (4 + 5 : ℝ) ^ 11 / (11 ! : ℝ)) * ((11 ! : ℝ) * Real.exp 10) =
        Real.exp 1 * (9 : ℝ) ^ 11 := by
    calc
      (Real.exp (-(4 + 5 : ℝ)) * (4 + 5 : ℝ) ^ 11 / (11 ! : ℝ)) * ((11 ! : ℝ) * Real.exp 10)
        = (Real.exp (-(4 + 5 : ℝ)) * Real.exp 10) * (4 + 5 : ℝ) ^ 11 *
            ((11 ! : ℝ) / (11 ! : ℝ)) := by ring
      _ = Real.exp 1 * (9 : ℝ) ^ 11 := by
          rw [hexp9, div_self hfac_ne]
          norm_num
  have hrhs :
      (Real.exp (-(4 + 0 : ℝ)) * (4 + 0 : ℝ) ^ 11 / (11 ! : ℝ) +
          (Real.exp (-(10 + 0 : ℝ)) * (10 + 0 : ℝ) ^ 11 / (11 ! : ℝ) / ((12 : ℝ) - 4 - 2)) * 5) *
          ((11 ! : ℝ) * Real.exp 10) =
        Real.exp 6 * (4 : ℝ) ^ 11 + (5 / 6 : ℝ) * (10 : ℝ) ^ 11 := by
    calc
      (Real.exp (-(4 + 0 : ℝ)) * (4 + 0 : ℝ) ^ 11 / (11 ! : ℝ) +
          (Real.exp (-(10 + 0 : ℝ)) * (10 + 0 : ℝ) ^ 11 / (11 ! : ℝ) / ((12 : ℝ) - 4 - 2)) * 5) *
          ((11 ! : ℝ) * Real.exp 10)
        = (Real.exp (-(4 + 0 : ℝ)) * Real.exp 10) * (4 + 0 : ℝ) ^ 11 * ((11 ! : ℝ) / (11 ! : ℝ)) +
            (5 / ((12 : ℝ) - 4 - 2)) * (Real.exp (-(10 + 0 : ℝ)) * Real.exp 10) *
              (10 + 0 : ℝ) ^ 11 * ((11 ! : ℝ) / (11 ! : ℝ)) := by ring
      _ = Real.exp 6 * (4 : ℝ) ^ 11 + (5 / 6 : ℝ) * (10 : ℝ) ^ 11 := by
          rw [hexp4, hexp10, div_self hfac_ne]
          norm_num
  rw [hlhs, hrhs] at hmul
  linarith [exp_six_mul_four_pow_eleven_add_lt]

end Counterexample1

/-! ### Counterexample 2: Exponential-polynomial secant slope claim -/

section Counterexample2

/-- For `0 < lam` and `lam + 1 < η`, the ratio `exp (-(lam + x)) * (lam + x) ^ η / x` is
unbounded above on `(0, η - lam]`. -/
theorem exists_lt_exp_neg_mul_pow_div {lam : ℝ} (hlam : 0 < lam)
    {η : ℕ} (hη : lam + 1 < η) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ (η : ℝ) - lam ∧
      M < Real.exp (-(lam + x)) * (lam + x) ^ η / x := by
  set c : ℝ := Real.exp (-(η : ℝ)) * lam ^ η
  have hc_pos : 0 < c := by positivity
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_right M 1)
  have hgap : 0 < (η : ℝ) - lam := by linarith
  set x : ℝ := min ((η : ℝ) - lam) (c / (2 * M'))
  have hx_pos : 0 < x := lt_min hgap (div_pos hc_pos (by positivity))
  have hx_le_gap : x ≤ (η : ℝ) - lam := min_le_left ((η : ℝ) - lam) (c / (2 * M'))
  have hx_le_div : x ≤ c / (2 * M') := min_le_right ((η : ℝ) - lam) (c / (2 * M'))
  refine ⟨x, hx_pos, hx_le_gap, ?_⟩
  have hexp_le : Real.exp (-(η : ℝ)) ≤ Real.exp (-(lam + x)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : lam ^ η ≤ (lam + x) ^ η :=
    pow_le_pow_left₀ hlam.le (by linarith) η
  have hc_le : c ≤ Real.exp (-(lam + x)) * (lam + x) ^ η := by
    dsimp only [c]
    gcongr
  have h2M'_le : 2 * M' ≤ c / x := (le_div_iff₀ hx_pos).mpr
    ((mul_le_mul_of_nonneg_left hx_le_div (by positivity)).trans_eq
      (mul_div_cancel₀ c (by positivity)))
  have hc_div_le : c / x ≤ Real.exp (-(lam + x)) * (lam + x) ^ η / x :=
    div_le_div_of_nonneg_right hc_le hx_pos.le
  have hM_lt : M < 2 * M' := lt_of_le_of_lt (le_max_left M 1) (by linarith)
  exact hM_lt.trans_le (h2M'_le.trans hc_div_le)

/-- Concrete violation at `(lam, η, x) = (4, 11, 5)` (with `0 < 5 ≤ 11 - 4`) of the claimed
exponential-polynomial slope inequality. -/
theorem not_paper_exp_pow_slope_claim :
    ¬ (Real.exp (-(4 + 5)) * (4 + 5 : ℝ) ^ 11 ≤
      Real.exp (-4) * (4 : ℝ) ^ 11 +
        (Real.exp (-((11 : ℝ) - 1)) * ((11 : ℝ) - 1) ^ 11 / ((11 : ℝ) - 4 - 1)) * 5) := by
  intro hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos 10).le
  have hexp9 : Real.exp (-(4 + 5 : ℝ)) * Real.exp 10 = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp4 : Real.exp (-4 : ℝ) * Real.exp 10 = Real.exp 6 := by
    rw [← Real.exp_add]
    norm_num
  have hexp10 : Real.exp (-((11 : ℝ) - 1)) * Real.exp 10 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlhs :
      (Real.exp (-(4 + 5)) * (4 + 5 : ℝ) ^ 11) * Real.exp 10 = Real.exp 1 * (9 : ℝ) ^ 11 := by
    calc
      (Real.exp (-(4 + 5)) * (4 + 5 : ℝ) ^ 11) * Real.exp 10
        = (Real.exp (-(4 + 5 : ℝ)) * Real.exp 10) * (4 + 5 : ℝ) ^ 11 := by ring
      _ = Real.exp 1 * (9 : ℝ) ^ 11 := by
          rw [hexp9]
          norm_num
  have hrhs :
      (Real.exp (-4) * (4 : ℝ) ^ 11 +
          (Real.exp (-((11 : ℝ) - 1)) * ((11 : ℝ) - 1) ^ 11 / ((11 : ℝ) - 4 - 1)) * 5) *
          Real.exp 10 =
        Real.exp 6 * (4 : ℝ) ^ 11 + (5 / 6 : ℝ) * (10 : ℝ) ^ 11 := by
    calc
      (Real.exp (-4) * (4 : ℝ) ^ 11 +
          (Real.exp (-((11 : ℝ) - 1)) * ((11 : ℝ) - 1) ^ 11 / ((11 : ℝ) - 4 - 1)) * 5) *
          Real.exp 10
        = (Real.exp (-4 : ℝ) * Real.exp 10) * (4 : ℝ) ^ 11 +
            (5 / ((11 : ℝ) - 4 - 1)) * (Real.exp (-((11 : ℝ) - 1)) * Real.exp 10) *
              ((11 : ℝ) - 1) ^ 11 := by ring
      _ = Real.exp 6 * (4 : ℝ) ^ 11 + (5 / 6 : ℝ) * (10 : ℝ) ^ 11 := by
          rw [hexp4, hexp10]
          norm_num
  rw [hlhs, hrhs] at hmul
  linarith [exp_six_mul_four_pow_eleven_add_lt]

end Counterexample2

/-!
### Counterexample 3: Supremum attainment claim for
`(1 + log(1 + x / lam)) * exp(-(lam + x)) * (lam + x) ^ η`
-/

section Counterexample3

/-- Concrete violation at `lam = 1`, `η = 3`, `x = 5 / 2` (with `3 - 1 < 5 / 2`) showing that
`(1 + log(1 + x / lam)) * ((poissonOpticalKernel lam x).real {η} * η)` strictly exceeds its value
at the claimed maximizer `x = η + 1 - lam = 3`. -/
theorem not_paper_one_add_log_sup_claim :
    (1 + Real.log (1 + ((3 + 1 - 1 : ℝ)) / 1)) * ((poissonOpticalKernel 1 3).real {3} * 3) <
      (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * ((poissonOpticalKernel 1 (5 / 2)).real {3} * 3) := by
  rw [poissonOpticalKernel_real_singleton (by norm_num) 3,
    poissonOpticalKernel_real_singleton (by norm_num) 3]
  have hlog4 : Real.log (1 + ((3 + 1 - 1 : ℝ)) / 1) = 2 * Real.log 2 := by
    have h4 : (1 + ((3 + 1 - 1 : ℝ)) / 1) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog72 : 2 * Real.log 2 - 1 / 7 ≤ Real.log (1 + (5 / 2 : ℝ) / 1) := by
    have hdiv : (1 + (5 / 2 : ℝ) / 1) = 4 / (8 / 7) := by norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h87 : Real.log (8 / 7) ≤ 1 / 7 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
    rw [hdiv, Real.log_div (by norm_num) (by norm_num), h4]
    linarith
  have hexp_half : (79 / 48 : ℝ) ≤ Real.exp (1 / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
    have hval : ∑ i ∈ Finset.range 4, (1 / 2 : ℝ) ^ i / (i ! : ℝ) = 79 / 48 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hcore :
      (1 + 2 * Real.log 2) * 64 < (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * Real.exp (1 / 2) *
        (7 / 2 : ℝ) ^ 3 := by
    have h1 : (1 + 2 * Real.log 2) * 64 < 15273 / 100 := by linarith
    have h2 : (224 / 100 : ℝ) < 1 + Real.log (1 + (5 / 2 : ℝ) / 1) := by linarith
    have h3 : (15273 / 100 : ℝ) < (224 / 100 : ℝ) * (79 / 48 : ℝ) * (7 / 2 : ℝ) ^ 3 := by
      norm_num
    have h4 : (224 / 100 : ℝ) * (79 / 48 : ℝ) * (7 / 2 : ℝ) ^ 3 ≤
        (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * Real.exp (1 / 2) * (7 / 2 : ℝ) ^ 3 := by
      gcongr
    linarith
  have hscale : 0 < (2 * Real.exp 4) := by positivity
  refine lt_of_mul_lt_mul_right ?_ hscale.le
  have hexp4_3 : Real.exp (-(1 + 3 : ℝ)) * Real.exp 4 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp4_52 : Real.exp (-(1 + 5 / 2 : ℝ)) * Real.exp 4 = Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  have h3fac : ((3 ! : ℝ)) = 6 := by norm_num [Nat.factorial]
  have hlhs :
      (1 + Real.log (1 + ((3 + 1 - 1 : ℝ)) / 1)) *
          ((Real.exp (-(1 + 3 : ℝ)) * (1 + 3 : ℝ) ^ 3 / (3 ! : ℝ)) * 3) * (2 * Real.exp 4) =
        (1 + 2 * Real.log 2) * 64 := by
    rw [hlog4, h3fac]
    calc
      (1 + 2 * Real.log 2) * ((Real.exp (-(1 + 3 : ℝ)) * (1 + 3 : ℝ) ^ 3 / 6) * 3) *
          (2 * Real.exp 4)
        = (1 + 2 * Real.log 2) * (Real.exp (-(1 + 3 : ℝ)) * Real.exp 4) * (1 + 3 : ℝ) ^ 3 := by
          ring
      _ = (1 + 2 * Real.log 2) * 64 := by
          rw [hexp4_3]
          norm_num
  have hrhs :
      (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) *
          ((Real.exp (-(1 + 5 / 2 : ℝ)) * (1 + 5 / 2 : ℝ) ^ 3 / (3 ! : ℝ)) * 3) *
          (2 * Real.exp 4) =
        (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * Real.exp (1 / 2) * (7 / 2 : ℝ) ^ 3 := by
    rw [h3fac]
    calc
      (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) *
          ((Real.exp (-(1 + 5 / 2 : ℝ)) * (1 + 5 / 2 : ℝ) ^ 3 / 6) * 3) * (2 * Real.exp 4)
        = (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * (Real.exp (-(1 + 5 / 2 : ℝ)) * Real.exp 4) *
            (1 + 5 / 2 : ℝ) ^ 3 := by
          ring
      _ = (1 + Real.log (1 + (5 / 2 : ℝ) / 1)) * Real.exp (1 / 2) * (7 / 2 : ℝ) ^ 3 := by
          rw [hexp4_52]
          norm_num
  rw [hlhs, hrhs]
  exact hcore

end Counterexample3

/-! ### Counterexample 4: Lower-tail Chernoff exponent monotonicity and repaired bound -/

section Counterexample4

/-- For `0 < rho`, the lower-tail Chernoff exponent `ξ ↦ -ξ * Real.log (ξ / rho) + ξ - rho`
is strictly increasing on `(0, rho)`. -/
theorem strictMonoOn_lowerTailChernoffExp {rho : ℝ} (hrho : 0 < rho) :
    StrictMonoOn (fun ξ : ℝ ↦ -ξ * Real.log (ξ / rho) + ξ - rho) (Set.Ioo 0 rho) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  set g : ℝ → ℝ := fun ξ ↦ -ξ * Real.log (ξ / rho) + ξ - rho
  set g' : ℝ → ℝ := fun ξ ↦ -Real.log (ξ / rho)
  have hg_deriv : ∀ ξ : ℝ, 0 < ξ → HasDerivAt g (g' ξ) ξ := by
    intro ξ hξ
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / rho) (1 / rho) ξ :=
      (hasDerivAt_id ξ).div_const rho
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / rho)) (1 / ξ) ξ := by
      convert hdiv.log (div_pos hξ hrho).ne' using 1
      field_simp [hξ.ne', hrho.ne']
    have hmul : HasDerivAt (fun t : ℝ ↦ -t * Real.log (t / rho))
        ((-1) * Real.log (ξ / rho) + (-ξ) * (1 / ξ)) ξ :=
      (hasDerivAt_id ξ).neg.mul hlog
    have hadd := hmul.add ((hasDerivAt_id ξ).sub_const rho)
    have hder : (-1 * Real.log (ξ / rho) + -ξ * (1 / ξ)) + 1 = g' ξ := by
      dsimp only [g']
      field_simp [hξ.ne']
      ring
    rw [← hder]
    refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply, id_eq, g]
    ring
  have hcont : ContinuousOn g (Set.Icc ξ₁ ξ₂) :=
    fun ξ hξ ↦ (hg_deriv ξ (hξ₁.1.trans_le hξ.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
    (fun ξ hξ ↦ hg_deriv ξ (hξ₁.1.trans hξ.1))
  have hc_pos : 0 < c := hξ₁.1.trans hc_mem.1
  have hc_lt : c < rho := hc_mem.2.trans hξ₂.2
  have hlog_neg : Real.log (c / rho) < 0 :=
    Real.log_neg (div_pos hc_pos hrho) ((div_lt_one hrho).mpr hc_lt)
  have hg'c : 0 < g' c := by dsimp only [g']; linarith
  have hsub_pos : 0 < g ξ₂ - g ξ₁ := by
    have h1 : (g ξ₂ - g ξ₁) / (ξ₂ - ξ₁) = g' c := hc_eq.symm
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp (h1 ▸ hg'c)
  linarith

/-- For `0 < rho`, the lower-tail Chernoff exponent `ξ ↦ -ξ * Real.log (ξ / rho) + ξ - rho`
is monotone increasing on `[0, rho)`. -/
theorem monotoneOn_lowerTailChernoffExp {rho : ℝ} (hrho : 0 < rho) :
    MonotoneOn (fun ξ : ℝ ↦ -ξ * Real.log (ξ / rho) + ξ - rho) (Set.Ico 0 rho) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases hξ₁.1.eq_or_lt with rfl | hξ₁_pos
    · have hξ₂_pos : 0 < ξ₂ := hlt
      have hlog_neg : Real.log (ξ₂ / rho) < 0 :=
        Real.log_neg (div_pos hξ₂_pos hrho) ((div_lt_one hrho).mpr hξ₂.2)
      have hmul_pos : 0 < -ξ₂ * Real.log (ξ₂ / rho) :=
        mul_pos_of_neg_of_neg (neg_neg_of_pos hξ₂_pos) hlog_neg
      simp only [neg_zero, zero_mul, zero_add]
      linarith
    · exact (strictMonoOn_lowerTailChernoffExp hrho ⟨hξ₁_pos, hξ₁.2⟩
        ⟨hξ₁_pos.trans hlt, hξ₂.2⟩ hlt).le

/-- Concrete violation at `(lam, η₀, η', η) = (1, 10, 49 / 10, 4)` (where
`η' - 1 = 39 / 10 < 4 = η ≤ 49 / 10 < 11`) of replacing `η` by `η' - 1` inside the lower-tail
Chernoff exponent `g(ξ) = -ξ * Real.log (ξ / 11) + ξ - 11`. -/
theorem not_paper_lower_tail_chernoff_mono_claim :
    Real.exp (-((49 / 10 : ℝ) - 1) * Real.log (((49 / 10 : ℝ) - 1) / 11) +
      ((49 / 10 : ℝ) - 1) - 10 - 1) <
    Real.exp (-(4 : ℝ) * Real.log ((4 : ℝ) / 11) + 4 - 10 - 1) := by
  have hlt := strictMonoOn_lowerTailChernoffExp (by norm_num : (0 : ℝ) < 11)
    (⟨by norm_num, by norm_num⟩ : ((49 / 10 : ℝ) - 1) ∈ Set.Ioo 0 11)
    (⟨by norm_num, by norm_num⟩ : (4 : ℝ) ∈ Set.Ioo 0 11)
    (by norm_num)
  rw [Real.exp_lt_exp]
  linarith

/-- Concrete violation at `(lam, η₀, η', η) = (1, 20, 41 / 10, 4)` (where
`η' - 1 = 31 / 10 < 4 = η ≤ 41 / 10 < 21`) even for the literal unparenthesized exponent
`-(η' - 1) * Real.log ((η' - 1) / (lam + η₀)) + η' - η₀ - lam`. -/
theorem not_paper_lower_tail_line1388_literal_claim :
    Real.exp (-((41 / 10 : ℝ) - 1) * Real.log (((41 / 10 : ℝ) - 1) / 21) +
      (41 / 10 : ℝ) - 20 - 1) <
    Real.exp (-(4 : ℝ) * Real.log ((4 : ℝ) / 21) + 4 - 20 - 1) := by
  rw [Real.exp_lt_exp]
  have hdiv1 : ((41 / 10 : ℝ) - 1) / 21 = 31 / 210 := by norm_num
  have hlog_split : Real.log (31 / 210) = Real.log (4 / 21) - Real.log (40 / 31) := by
    have h1 : (31 / 210 : ℝ) = (4 / 21) / (40 / 31) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num)]
  have hlog40 : Real.log (40 / 31) ≤ 9 / 31 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40 / 31)]
  have hlog21 : 2 * Real.log 2 < Real.log (21 / 4) := by
    have h4 : (2 : ℝ) ^ 2 < 21 / 4 := by norm_num
    have hpow : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) h4
  have hlog_neg : Real.log (4 / 21) = -Real.log (21 / 4) := by
    rw [← Real.log_inv]
    norm_num
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [hdiv1, hlog_split, hlog_neg]
  linarith

/-- Repaired Poisson lower-tail Chernoff bound: for `1 ≤ η`, `(η : ℝ) ≤ η'`, and
`η' - 1 < lam + η₀`, applying `poissonMeasure_real_le_le` at the exact threshold
`ξ = (η : ℝ) - 1 ≤ η' - 1 < lam + η₀` and using monotonicity on `[0, lam + η₀)` yields
`(poissonMeasure (lam + η₀).toNNReal).real {y : ℕ | y < η} ≤
Real.exp (-(η' - 1) * Real.log ((η' - 1) / (lam + η₀)) + (η' - 1) - (lam + η₀))`. -/
theorem repaired_poisson_lower_tail_bound {lam η₀ η' : ℝ} {η : ℕ}
    (hη1 : 1 ≤ η) (hη_le : (η : ℝ) ≤ η') (hη'_lt : η' - 1 < lam + η₀) :
    (poissonMeasure (lam + η₀).toNNReal).real {y : ℕ | y < η} ≤
      Real.exp (-(η' - 1) * Real.log ((η' - 1) / (lam + η₀)) +
        (η' - 1) - (lam + η₀)) := by
  have hξ0 : 0 ≤ (η : ℝ) - 1 := by
    have : (1 : ℝ) ≤ η := Nat.one_le_cast.mpr hη1
    linarith
  have hξ_le : (η : ℝ) - 1 ≤ η' - 1 := by linarith
  have hξ_lt : (η : ℝ) - 1 < lam + η₀ := hξ_le.trans_lt hη'_lt
  have hρ : 0 < lam + η₀ := hξ0.trans_lt hξ_lt
  have hset : ({y : ℕ | y < η} : Set ℕ) = {y : ℕ | (y : ℝ) ≤ (η : ℝ) - 1} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hy
      have hy1 : (y : ℝ) + 1 ≤ η := by exact_mod_cast hy
      linarith
    · intro hy
      have hy1 : (y : ℝ) < η := by linarith
      exact_mod_cast hy1
  rw [hset]
  refine (poissonMeasure_real_le_le hρ hξ0 hξ_lt).trans ?_
  rw [Real.exp_le_exp]
  exact monotoneOn_lowerTailChernoffExp hρ ⟨hξ0, hξ_lt⟩ ⟨hξ0.trans hξ_le, hη'_lt⟩ hξ_le

end Counterexample4

/-! ### Domain-authentic non-vacuity and additive-channel bridge witnesses -/

section NonVacuityAndBridgeWitnesses

private lemma gaussianReal_zero_one_Ici_ten_le :
    (gaussianReal 0 1).real (Set.Ici (10 : ℝ)) ≤ Real.exp (-50) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (10 * x)
  have hf_nn : 0 ≤ᵐ[gaussianReal 0 1] f := ae_of_all _ fun x ↦ (Real.exp_pos _).le
  have hf_int : Integrable f (gaussianReal 0 1) := integrable_exp_mul_gaussianReal 10
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (Real.exp 100)
  have hset : {x : ℝ | Real.exp 100 ≤ f x} = Set.Ici (10 : ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, f, Real.exp_le_exp]
    constructor <;> intro hx <;> linarith
  have hint : ∫ x, f x ∂(gaussianReal 0 1) = Real.exp 50 := by
    have hmgf := mgf_fun_id_gaussianReal (μ := 0) (v := 1)
    have hval := congr_fun hmgf 10
    have hval' : ∫ x, f x ∂(gaussianReal 0 1) = Real.exp (10 ^ 2 / 2) := by
      simpa [mgf, f] using hval
    rw [hval']
    norm_num
  rw [hset, hint] at hmarkov
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-100)).le
  have hexp1 : Real.exp (-100) * (Real.exp 100 * (gaussianReal 0 1).real (Set.Ici 10)) =
      (gaussianReal 0 1).real (Set.Ici 10) := by
    rw [← mul_assoc, ← Real.exp_add]
    norm_num
  have hexp2 : Real.exp (-100) * Real.exp 50 = Real.exp (-50) := by
    rw [← Real.exp_add]
    norm_num
  rwa [hexp1, hexp2] at hmul

private lemma gaussianReal_two_one_Ici_ten_ge :
    (1 / 3 : ℝ) * Real.exp (-(81 / 2)) ≤ (gaussianReal 2 1).real (Set.Ici (10 : ℝ)) := by
  have hmono : (gaussianReal 2 1).real (Set.Icc (10 : ℝ) 11) ≤
      (gaussianReal 2 1).real (Set.Ici (10 : ℝ)) :=
    measureReal_mono Set.Icc_subset_Ici_self
  have happly : (gaussianReal 2 1).real (Set.Icc (10 : ℝ) 11) =
      ∫ x in Set.Icc (10 : ℝ) 11, gaussianPDFReal 2 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 2 one_ne_zero (Set.Icc (10 : ℝ) 11),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg _ _ _)]
  have hsqrt_lt : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.pi_lt_four]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hsqrt_pos hsqrt_lt.le
  have hpt : ∀ x ∈ Set.Icc (10 : ℝ) 11,
      (1 / 3 : ℝ) * Real.exp (-(81 / 2)) ≤ gaussianPDFReal 2 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    have hsq : (x - 2) ^ 2 ≤ 81 := by nlinarith [hx.1, hx.2]
    have hexp : Real.exp (-(81 / 2)) ≤ Real.exp (-(x - 2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      rw [Real.exp_le_exp]
      simp only [NNReal.coe_one, mul_one]
      linarith
    exact mul_le_mul hinv_ge hexp (Real.exp_pos _).le (by norm_num)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 / 3 : ℝ) * Real.exp (-(81 / 2)))
      (Set.Icc (10 : ℝ) 11) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hint_pdf : IntegrableOn (gaussianPDFReal 2 1) (Set.Icc (10 : ℝ) 11) :=
    (integrable_gaussianPDFReal 2 1).integrableOn
  have hint_le := setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hpt
  have hconst_val :
      (∫ _ in Set.Icc (10 : ℝ) 11, (1 / 3 : ℝ) * Real.exp (-(81 / 2))) =
        (1 / 3 : ℝ) * Real.exp (-(81 / 2)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    ring
  linarith

private lemma gaussian_binary_witness_mi_pos :
    channelMutualInfo (binaryInputMeasure (1 / 100) 2) gaussianOpticalKernel ≠ ⊤ ∧
      0 < (channelMutualInfo (binaryInputMeasure (1 / 100) 2) gaussianOpticalKernel).toReal := by
  have hfano := binary_fano_lower_bound gaussianOpticalKernel
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2) (measurableSet_Ici (a := (10 : ℝ)))
  refine ⟨hfano.1, ?_⟩
  set q : ℝ :=
    (1 - 1 / 100) * (gaussianOpticalKernel 0).real (Set.Ici 10) +
      (1 / 100) * (gaussianOpticalKernel 2).real (Set.Ici 10)ᶜ
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hcompl : (gaussianOpticalKernel 2).real (Set.Ici 10)ᶜ =
      1 - (gaussianOpticalKernel 2).real (Set.Ici 10) := by
    rw [gaussianOpticalKernel_apply, measureReal_compl measurableSet_Ici]
    simp [Measure.real]
  have h0_le : (gaussianOpticalKernel 0).real (Set.Ici 10) ≤ Real.exp (-50) := by
    rw [gaussianOpticalKernel_apply]
    exact gaussianReal_zero_one_Ici_ten_le
  have h2_ge : (1 / 3 : ℝ) * Real.exp (-(81 / 2)) ≤
      (gaussianOpticalKernel 2).real (Set.Ici 10) := by
    rw [gaussianOpticalKernel_apply]
    exact gaussianReal_two_one_Ici_ten_ge
  have hexp_diff : Real.exp (-(81 / 2)) = Real.exp (-50) * Real.exp (19 / 2) := by
    rw [← Real.exp_add]
    norm_num
  have hexp9 : (512 : ℝ) ≤ Real.exp (19 / 2) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hpow : (2 : ℝ) ^ 9 ≤ Real.exp 9 := by
      have : Real.exp 9 = Real.exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) h2 9
    have hle : Real.exp 9 ≤ Real.exp (19 / 2) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hq_lt : q < 1 / 100 := by
    dsimp only [q]
    rw [hcompl]
    have hstep1 :
        (1 - 1 / 100 : ℝ) * (gaussianOpticalKernel 0).real (Set.Ici 10) +
          (1 / 100 : ℝ) * (1 - (gaussianOpticalKernel 2).real (Set.Ici 10)) ≤
        (1 - 1 / 100 : ℝ) * Real.exp (-50) +
          (1 / 100 : ℝ) * (1 - (1 / 3 : ℝ) * Real.exp (-(81 / 2))) := by
      gcongr
    have hstep2 :
        (1 - 1 / 100 : ℝ) * Real.exp (-50) +
          (1 / 100 : ℝ) * (1 - (1 / 3 : ℝ) * Real.exp (-(81 / 2))) =
        1 / 100 + Real.exp (-50) * (99 / 100 - (1 / 300) * Real.exp (19 / 2)) := by
      rw [hexp_diff]
      ring
    have hexp50_pos : 0 < Real.exp (-50) := Real.exp_pos (-50)
    have hneg : Real.exp (-50) * (99 / 100 - (1 / 300) * Real.exp (19 / 2)) < 0 := by
      nlinarith
    linarith
  have hent_lt : Real.binEntropy q < Real.binEntropy (1 / 100) :=
    Real.binEntropy_strictMonoOn ⟨hq_nonneg, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq_lt
  linarith [hfano.2]

private lemma poisson_range_six_sum (x : ℝ) (hx : 0 ≤ 1 + x) :
    (poissonOpticalKernel 1 x).real (Set.Ici 6)ᶜ =
      ∑ k ∈ Finset.range 6, Real.exp (-(1 + x)) * (1 + x) ^ k / (k ! : ℝ) := by
  have hset : (Set.Ici (6 : ℕ))ᶜ = ⋃ k ∈ Finset.range 6, ({k} : Set ℕ) := by
    ext n
    simp
  rw [hset, measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
    (fun _ _ ↦ measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact poissonOpticalKernel_real_singleton hx k

private lemma poisson_binary_witness_mi_pos :
    channelMutualInfo (binaryInputMeasure (1 / 100) 2) (poissonOpticalKernel 1) ≠ ⊤ ∧
      0 < (channelMutualInfo (binaryInputMeasure (1 / 100) 2) (poissonOpticalKernel 1)).toReal := by
  have hfano := binary_fano_lower_bound (poissonOpticalKernel 1)
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2) (measurableSet_Ici (a := (6 : ℕ)))
  refine ⟨hfano.1, ?_⟩
  set q : ℝ :=
    (1 - 1 / 100) * (poissonOpticalKernel 1 0).real (Set.Ici 6) +
      (1 / 100) * (poissonOpticalKernel 1 2).real (Set.Ici 6)ᶜ
  have hq_nonneg : 0 ≤ q := by
    dsimp only [q]
    positivity
  have h0_eq : (poissonOpticalKernel 1 0).real (Set.Ici 6) =
      1 - Real.exp (-1) * (163 / 60) := by
    have hcompl : (poissonOpticalKernel 1 0).real (Set.Ici 6) +
        (poissonOpticalKernel 1 0).real (Set.Ici 6)ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right measurableSet_Ici.compl,
        Set.union_compl_self]
      simp [Measure.real]
    have hsum : (poissonOpticalKernel 1 0).real (Set.Ici 6)ᶜ = Real.exp (-1) * (163 / 60) := by
      rw [poisson_range_six_sum 0 (by norm_num)]
      norm_num [Finset.sum_range_succ, Nat.factorial]
      ring
    linarith
  have h2_eq : (poissonOpticalKernel 1 2).real (Set.Ici 6)ᶜ =
      Real.exp (-3) * (92 / 5) := by
    rw [poisson_range_six_sum 2 (by norm_num)]
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_neg1 : (1 / 2.7182818286 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) h1
  have hexp_neg3 : Real.exp (-3) < (1 / 2.7182818283 : ℝ) ^ 3 := by
    have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
      rw [hexp3]
      exact pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    have hinv : (Real.exp 3)⁻¹ < ((2.7182818283 : ℝ) ^ 3)⁻¹ :=
      inv_strictAnti₀ (by positivity) hpow3
    rw [Real.exp_neg]
    simpa only [one_div, inv_pow] using hinv
  have hq_lt : q < 1 / 100 := by
    dsimp only [q]
    rw [h0_eq, h2_eq]
    linarith
  have hent_lt : Real.binEntropy q < Real.binEntropy (1 / 100) :=
    Real.binEntropy_strictMonoOn ⟨hq_nonneg, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq_lt
  linarith [hfano.2]

/-- Domain-authentic non-vacuity witness: `binaryInputMeasure (1 / 100) 2` is a non-Dirac
admissible input distribution under average-intensity budget `1 / 50` with positive expectation
`1 / 50`, strictly positive finite mutual information over both `gaussianOpticalKernel` and
`poissonOpticalKernel 1`, and well-defined threshold roots `poissonEtaReal 1 2 (1 / 1000)` and
`poissonLowerEta0 1 2 (1 / 1000)`. -/
theorem exists_nontrivial_gaussian_and_poisson_admissible_witness :
    ∃ μ : Measure ℝ,
      IsAdmissibleInput (1 / 50) μ ∧
      0 < ∫ x, x ∂μ ∧
      (∫ x, x ∂μ = 1 / 50) ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧
      channelMutualInfo μ gaussianOpticalKernel ≠ ⊤ ∧
      0 < (channelMutualInfo μ gaussianOpticalKernel).toReal ∧
      channelMutualInfo μ (poissonOpticalKernel 1) ≠ ⊤ ∧
      0 < (channelMutualInfo μ (poissonOpticalKernel 1)).toReal ∧
      (1 < poissonEtaReal 1 2 (1 / 1000) ∧
        (poissonEtaReal 1 2 (1 / 1000) - 1) * Real.log (poissonEtaReal 1 2 (1 / 1000) / 1) =
          2 * Real.log (1 / (1 / 1000))) ∧
      (1 < poissonLowerEta0 1 2 (1 / 1000) ∧
        poissonLowerEta0 1 2 (1 / 1000) * Real.log (poissonLowerEta0 1 2 (1 / 1000) / 1) =
          2 * Real.log (1 / (1 / 1000))) := by
  refine ⟨binaryInputMeasure (1 / 100) 2, ?_⟩
  have hadm : IsAdmissibleInput (1 / 50) (binaryInputMeasure (1 / 100) 2) :=
    isAdmissibleInput_binaryInputMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hexp : ∫ x, x ∂(binaryInputMeasure (1 / 100) 2) = 1 / 50 := by
    rw [integral_binaryInputMeasure (by norm_num) (by norm_num) 2 (fun x ↦ x)]
    norm_num
  have hexp_pos : 0 < ∫ x, x ∂(binaryInputMeasure (1 / 100) 2) := by
    rw [hexp]
    norm_num
  have hnondirac : ∀ x : ℝ, binaryInputMeasure (1 / 100) 2 ≠ Measure.dirac x := by
    intro x hx
    have h0 := DFunLike.congr_fun hx {0}
    rw [binaryInputMeasure_apply] at h0
    have hnot : ¬ (2 : ℝ) ∈ ({0} : Set ℝ) := by norm_num
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one,
      hnot, not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero] at h0
    by_cases hx0 : x = 0
    · subst hx0
      have hdir : (Measure.dirac (0 : ℝ)) {0} = 1 := by simp
      rw [hdir] at h0
      have hreal := congrArg ENNReal.toReal h0
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100),
        ENNReal.toReal_one] at hreal
      norm_num at hreal
    · have hdir : (Measure.dirac x) {0} = 0 := by simp [hx0]
      rw [hdir] at h0
      have hreal := congrArg ENNReal.toReal h0
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100),
        ENNReal.toReal_zero] at hreal
      norm_num at hreal
  exact ⟨hadm, hexp_pos, hexp, hnondirac,
    gaussian_binary_witness_mi_pos.1, gaussian_binary_witness_mi_pos.2,
    poisson_binary_witness_mi_pos.1, poisson_binary_witness_mi_pos.2,
    poissonEtaReal_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    poissonLowerEta0_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Explicit additive Gaussian channel coupling: constructs a product probability space `(Ω, P)`
and independent random variables `X, Z : Ω → ℝ` with `P.map X = binaryInputMeasure (1 / 100) 2`
and `HasLaw Z (gaussianReal 0 1) P`, verifying that `mutualInfoRV X (fun ω ↦ X ω + Z ω) P`
equals `channelMutualInfo (binaryInputMeasure (1 / 100) 2) gaussianOpticalKernel` and is finite.
-/
theorem exists_additive_gaussian_channel_coupling :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ X Z : Ω → ℝ,
        Measurable X ∧
        Measurable Z ∧
        P.map X = binaryInputMeasure (1 / 100) 2 ∧
        HasLaw Z (gaussianReal 0 1) P ∧
        X ⟂ᵢ[P] Z ∧
        mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
          channelMutualInfo (binaryInputMeasure (1 / 100) 2) gaussianOpticalKernel ∧
        channelMutualInfo (binaryInputMeasure (1 / 100) 2) gaussianOpticalKernel ≠ ⊤ := by
  let μ : Measure ℝ := binaryInputMeasure (1 / 100) 2
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryInputMeasure (by norm_num) (by norm_num) 2
  let P : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  have hmapX : P.map Prod.fst = μ := by
    simp [P]
  have hZ : HasLaw Prod.snd (gaussianReal 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hind : Prod.fst ⟂ᵢ[P] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hmapX, hZ.map_eq,
      show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
  have hmi : mutualInfoRV Prod.fst (fun ω ↦ Prod.fst ω + Prod.snd ω) P =
      channelMutualInfo μ gaussianOpticalKernel := by
    rw [channelMutualInfo_gaussianOpticalKernel_eq_mutualInfoRV measurable_fst hZ hind, hmapX]
  exact ⟨ℝ × ℝ, inferInstance, P, hP, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, hmapX, hZ, hind, hmi, gaussian_binary_witness_mi_pos.1⟩

end NonVacuityAndBridgeWitnesses

end Papers.arxiv_2310_15756

end
