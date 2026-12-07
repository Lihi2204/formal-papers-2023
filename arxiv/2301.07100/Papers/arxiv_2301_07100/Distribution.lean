/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Nick Laskin, "A New Family of Fractional Counting Probability Distributions",
   arXiv:2301.07100 (v2), https://arxiv.org/abs/2301.07100. Copyright (c) 2023 Nick Laskin
   (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PrabhakarMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Probability.Distributions.Poisson.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional Generalized Counting Probability Distributions

Formalizes Sections 2, 3, and 4 of Nick Laskin, *A New Family of Fractional Counting Probability
Distributions* (`arXiv:2301.07100v2`), constructing the four-parameter fractional generalized
counting distribution on `ℕ` based on the three-parameter Prabhakar generalized Mittag-Leffler
function `Real.prabhakar`, together with its `PMF ℕ` and `Measure ℕ` carriers, specializations,
probability and moment generating functions, and mean, second moment, and variance.

## Main declarations

- **Weights, PMF, and Measure (`ProbabilityTheory`)**: `frGenCountProb`, `frGenDistProb`,
  `ascPochhammer_eval_eq_gamma_div`, `hasSum_prabhakar_gamma_ratio`, `hasSum_frGenCountProb_one`,
  `frGenCountProb_nonneg`, `frGenCountProb_pos`, `frGenCountPMF`, `frGenDistPMF`,
  `frGenCountMeasure`, `frGenDistMeasure`, `isProbabilityMeasure_frGenCountMeasure`,
  `frGenCountPMF_toMeasure`.
- **Shift, series, and specializations**: `frGenCountProb_eq_prabhakar_shift`,
  `hasSum_frGenCountProb_series`, `hasSum_frGenDistProb_series`, `frGenCountProb_one_one_one_one`,
  `frGenCountMeasure_one_one_one_one`, `frGenCountProb_fracPoisson`,
  `hasSum_frGenCountProb_fracPoisson_series`, `hasSum_frGenDistProb_fracPoisson_series`,
  `frGenCountProb_one_one_one`, `frGenDistProb_one_one_one`, `frGenCountMeasure_one_one_one`,
  `stretchedPoissonRate`, `intervalIntegrable_stretchedPoissonRate`,
  `integral_stretchedPoissonRate`, `frGenCountProb_one_one_one_eq_integral`.
- **Generating functions**: `hasSum_pow_mul_frGenCountProb`, `integrable_pow_frGenCountMeasure`,
  `pgf_frGenCountMeasure`, `pgf_frGenDistMeasure`,
  `frGenCountProb_eq_inv_factorial_iteratedDeriv_pgf_zero`, `pgf_frGenCountMeasure_one_one_one`,
  `pgf_frGenCountMeasure_one_one_one_one`, `pgf_frGenCountMeasure_fracPoisson`,
  `hasSum_mittagLefflerOne`, `integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ`,
  `hasSum_exp_neg_mul_frGenCountProb`, `mgf_neg_natCast_frGenCountMeasure`,
  `mgf_neg_natCast_frGenDistMeasure`, `iteratedDeriv_mgf_neg_natCast_frGenCountMeasure_zero`.
- **Mean, Beta function, and variance**: `realBeta`, `realBeta_eq_re_betaIntegral`,
  `hasSum_natCast_mul_frGenCountProb`, `deriv_mgf_neg_natCast_frGenCountMeasure_zero`,
  `integral_natCast_frGenCountMeasure`, `integral_natCast_sq_frGenCountMeasure`,
  `integral_natCast_sq_frGenCountMeasure_eq_realBeta`, `variance_natCast_frGenCountMeasure`,
  `integral_natCast_frGenCountMeasure_one_one_one`,
  `integral_natCast_sq_frGenCountMeasure_one_one_one`,
  `variance_natCast_frGenCountMeasure_one_one_one`.
- **Non-degenerate witness**: `witness_isProbabilityMeasure`, `witness_frGenCountProb_pos`,
  `witness_integral_natCast`, `witness_variance_natCast`,
  `witness_frGenCountMeasure_ne_poissonMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2301.07100v2`):
  - Section 2 (`\label{eq1.1}`–`\label{eq1.15}`):
    - `\label{eq1.1}`: `frGenCountProb`, `frGenCountProb_def`, `frGenCountProb_zero`.
    - `\label{eq1.2}`, `\label{eq1.3}`: `hasSum_prabhakar_gamma_ratio`,
      `ascPochhammer_eval_eq_gamma_div`.
    - `\label{eq1.4}`: standing hypotheses `0 < μ`, `μ ≤ 1`, `0 < γ`, `μ * γ ≤ ν`.
    - `\label{eq1.5}`: `hasSum_frGenCountProb_one`, `isProbabilityMeasure_frGenCountMeasure`.
    - `\label{eq1.6}`: `Real.isCompletelyMonotone_prabhakar_neg`, `frGenCountProb_nonneg`,
      `frGenCountProb_pos`.
    - `\label{eq1.6a}`: `frGenDistProb`, `frGenDistProb_def`, `frGenDistProb_zero`,
      `frGenDistMeasure`.
    - `\label{eq1.7}`, `\label{eq1.7a}`: `frGenCountProb_one_one_one_one`,
      `frGenCountMeasure_one_one_one_one`, `frGenDistProb_one_one_one_one`,
      `frGenDistMeasure_one_one_one_one`.
    - `\label{eq1.8}`, `\label{eq1.10_1}`: `frGenCountProb_fracPoisson`,
      `hasSum_frGenCountProb_fracPoisson_series`, `hasSum_frGenDistProb_fracPoisson_series`.
    - `\label{eq1.10_a}`,
      `\label{eq.1.10e}`: `frGenCountProb_one_one_one`, `frGenDistProb_one_one_one`,
      `frGenCountMeasure_one_one_one`, `frGenDistMeasure_one_one_one`, `stretchedPoissonRate`,
      `intervalIntegrable_stretchedPoissonRate`, `integral_stretchedPoissonRate`,
      `frGenCountProb_one_one_one_eq_integral`.
    - `\label{eq1.11}`, `\label{eq1.12}`: `Real.hasDerivAt_prabhakar`,
      `Real.iteratedDeriv_prabhakar`.
    - `\label{eq1.13}`, `\label{eq1.15}`: `frGenCountProb_eq_prabhakar_shift`,
      `frGenDistProb_eq_prabhakar_shift`, `hasSum_frGenCountProb_series`,
      `hasSum_frGenDistProb_series`.
  - Section 3 (`\label{eq2.1}`–`\label{eq2.8b}`):
    - `\label{eq2.1}`, `\label{eq2.3a}`:
      `hasSum_pow_mul_frGenCountProb`, `hasSum_pow_mul_frGenDistProb`,
      `integrable_pow_frGenCountMeasure`, `pgf_frGenCountMeasure`, `pgf_frGenDistMeasure`,
      `frGenCountProb_eq_inv_factorial_iteratedDeriv_pgf_zero`.
    - `\label{eq2.4}`, `\label{eq2.5a}`:
      `pgf_frGenCountMeasure_one_one_one`, `pgf_frGenCountMeasure_one_one_one_one`,
      `pgf_frGenCountMeasure_fracPoisson`, `hasSum_mittagLefflerOne`.
    - `\label{eq2.6}`, `\label{eq2.7}`:
      `integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ`,
      `hasSum_exp_neg_mul_frGenCountProb`, `mgf_neg_natCast_frGenCountMeasure`,
      `mgf_neg_natCast_frGenDistMeasure`, `iteratedDeriv_mgf_neg_natCast_frGenCountMeasure_zero`,
      `mgf_neg_natCast_frGenCountMeasure_one_one_one`,
      `mgf_neg_natCast_frGenCountMeasure_one_one_one_one`,
      `mgf_neg_natCast_frGenCountMeasure_fracPoisson`.
  - Section 4 (`\label{eq2.10}`–`\label{eq2.61}`):
    - `\label{eq2.10}`, `\label{eq2.11}`: `hasSum_natCast_mul_frGenCountProb`,
      `deriv_mgf_neg_natCast_frGenCountMeasure_zero`, `integral_natCast_frGenCountMeasure`.
    - `\label{eq2.12}`, `\label{eq2.14}`: `realBeta`,
      `realBeta_eq_re_betaIntegral`, `iteratedDeriv_two_mgf_neg_natCast_frGenCountMeasure_zero`,
      `integral_natCast_sq_frGenCountMeasure`,
      `integral_natCast_sq_frGenCountMeasure_eq_realBeta`.
    - `\label{eq2.15}`: `variance_natCast_frGenCountMeasure`.
    - `\label{eq2.61}`: `integral_natCast_frGenCountMeasure_one_one_one`,
      `integral_natCast_sq_frGenCountMeasure_one_one_one`,
      `variance_natCast_frGenCountMeasure_one_one_one`.

## Formalization Notes

- In `arXiv:2301.07100v2`, `\label{eq1.13}` prints the intermediate evaluation point as
  `z = -\lambda_\mu t^\mu` before writing `-\lambda_\sigma t^\sigma` in the following display;
  `frGenCountProb_eq_prabhakar_shift` formalizes the corrected `-\lambda_\sigma t^\sigma`
  identity.
- In `arXiv:2301.07100v2`, the unnumbered displays for `<(n_\sigma)^2>` and `Var_\sigma`
  following `\label{eq2.61}` write `<(n_{\mu,\nu}^{\gamma,\sigma})^2>` and
  `<n_{\mu,\nu}^{\gamma,\sigma}>` in place of `<(n_{1,1}^{1,\sigma})^2>` and
  `<n_{1,1}^{1,\sigma}>`.
- In `arXiv:2301.07100v2`, and `\label{eq1.15}` omit the count index `n` from the left-hand side
  notation `P_{\mu,\nu}^{\gamma,\sigma}(x)`; `frGenDistProb` takes `n : ℕ` explicitly.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07100

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat NNReal Real Topology

/-! ### Section 2: Fractional Generalized Counting Weights, PMF, and Measure -/

/-- Probability weight at count `n` of the fractional generalized counting process
`P_{\mu,\nu}^{\gamma,\sigma}(n, t) = \Gamma(\nu) \frac{(-z)^n}{n!} \frac{d^n}{dz^n}
E_{\mu,\nu}^\gamma(z)|_{z = -\lambda t^\sigma}`. -/
def frGenCountProb (μ ν γ σ lam t : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ν * ((-(-(lam * t ^ σ))) ^ n / (n.factorial : ℝ) *
    iteratedDeriv n (Real.prabhakar μ ν γ) (-(lam * t ^ σ)))

/-- Definitional unfolding of `frGenCountProb`. -/
lemma frGenCountProb_def (μ ν γ σ lam t : ℝ) (n : ℕ) :
    frGenCountProb μ ν γ σ lam t n =
      Real.Gamma ν * ((-(-(lam * t ^ σ))) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (Real.prabhakar μ ν γ) (-(lam * t ^ σ))) := rfl

/-- Zero-count probability `P_{\mu,\nu}^{\gamma,\sigma}(0, t) = \Gamma(\nu)
E_{\mu,\nu}^\gamma(-\lambda t^\sigma)`. -/
@[simp]
theorem frGenCountProb_zero (μ ν γ σ lam t : ℝ) :
    frGenCountProb μ ν γ σ lam t 0 = Real.Gamma ν * Real.prabhakar μ ν γ (-(lam * t ^ σ)) := by
  simp [frGenCountProb_def]

/-- Probability weight at count `n` of the fractional generalized probability distribution
`P_{\mu,\nu}^{\gamma,\sigma}(x)`, obtained from `frGenCountProb` by setting `lam = 1`. -/
def frGenDistProb (μ ν γ σ x : ℝ) (n : ℕ) : ℝ :=
  frGenCountProb μ ν γ σ 1 x n

/-- Definitional unfolding of `frGenDistProb`. -/
lemma frGenDistProb_def (μ ν γ σ x : ℝ) (n : ℕ) :
    frGenDistProb μ ν γ σ x n = frGenCountProb μ ν γ σ 1 x n := rfl

/-- Zero-count probability `P_{\mu,\nu}^{\gamma,\sigma}(0, x)` for `frGenDistProb`. -/
@[simp]
theorem frGenDistProb_zero (μ ν γ σ x : ℝ) :
    frGenDistProb μ ν γ σ x 0 = Real.Gamma ν * Real.prabhakar μ ν γ (-(x ^ σ)) := by
  simp [frGenDistProb_def]

/-- Gamma-ratio formula for the rising factorial `(\gamma)_m = \Gamma(\gamma + m) / \Gamma(\gamma)`
when `0 < \gamma`. -/
theorem ascPochhammer_eval_eq_gamma_div {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    (ascPochhammer ℝ m).eval γ = Real.Gamma (γ + m) / Real.Gamma γ :=
  (Real.Gamma_add_nat_div_Gamma_eq γ fun k hk ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).symm

/-- Gamma-ratio power series for the three-parameter Prabhakar function `Real.prabhakar` when
`0 < \mu` and `0 < \gamma`. -/
theorem hasSum_prabhakar_gamma_ratio {μ : ℝ} (hμ0 : 0 < μ) (ν : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (z : ℝ) :
    HasSum (fun m : ℕ ↦
      (Real.Gamma (γ + m) / Real.Gamma γ) / ((m.factorial : ℝ) * Real.Gamma (μ * m + ν)) *
        z ^ m)
      (Real.prabhakar μ ν γ z) := by
  refine (Real.hasSum_prabhakar hμ0 ν γ z).congr_fun fun m ↦ ?_
  rw [ascPochhammer_eval_eq_gamma_div hγ m]

/-- Normalization of the fractional generalized counting weights: `HasSum (frGenCountProb ...) 1`
whenever `0 < \mu` and `0 < \nu`. -/
theorem hasSum_frGenCountProb_one {μ ν : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (γ σ lam t : ℝ) :
    HasSum (frGenCountProb μ ν γ σ lam t) 1 := by
  have h := (Real.hasSum_neg_sub_taylor_prabhakar hμ0 ν γ (-(lam * t ^ σ))).mul_left
    (Real.Gamma ν)
  rw [mul_inv_cancel₀ (Real.Gamma_pos_of_pos hν0).ne'] at h
  exact h.congr_fun fun n ↦ (frGenCountProb_def μ ν γ σ lam t n).symm

/-- Normalization of `frGenDistProb` whenever `0 < \mu` and `0 < \nu`. -/
theorem hasSum_frGenDistProb_one {μ ν : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (γ σ x : ℝ) :
    HasSum (frGenDistProb μ ν γ σ x) 1 :=
  hasSum_frGenCountProb_one hμ0 hν0 γ σ 1 x

/-- Shifted Prabhakar representation of `frGenCountProb`:
`P_{\mu,\nu}^{\gamma,\sigma}(n, t) = \Gamma(\nu) \frac{(\lambda t^\sigma)^n}{n!} (\gamma)_n
E_{\mu, \nu + n\mu}^{\gamma + n}(-\lambda t^\sigma)` for `0 < \mu`. -/
theorem frGenCountProb_eq_prabhakar_shift {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ lam t : ℝ) (n : ℕ) :
    frGenCountProb μ ν γ σ lam t n =
      Real.Gamma ν * ((lam * t ^ σ) ^ n / (n.factorial : ℝ)) * (ascPochhammer ℝ n).eval γ *
        Real.prabhakar μ (ν + n * μ) (γ + n) (-(lam * t ^ σ)) := by
  rw [frGenCountProb_def, neg_neg, Real.iteratedDeriv_prabhakar hμ0 ν γ n (-(lam * t ^ σ))]
  ring

/-- Shifted Prabhakar representation of `frGenDistProb` for `0 < \mu`. -/
theorem frGenDistProb_eq_prabhakar_shift {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ x : ℝ) (n : ℕ) :
    frGenDistProb μ ν γ σ x n =
      Real.Gamma ν * ((x ^ σ) ^ n / (n.factorial : ℝ)) * (ascPochhammer ℝ n).eval γ *
        Real.prabhakar μ (ν + n * μ) (γ + n) (-(x ^ σ)) := by
  simpa only [frGenDistProb_def, one_mul] using
    frGenCountProb_eq_prabhakar_shift hμ0 ν γ σ 1 x n

/-- Nonnegativity of `frGenCountProb` under `0 < \mu \le 1`, `0 < \gamma`, `\mu \gamma \le \nu`,
`0 \le \lambda`, and `0 \le t`. -/
theorem frGenCountProb_nonneg {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (n : ℕ) :
    0 ≤ frGenCountProb μ ν γ σ lam t n := by
  rw [frGenCountProb_eq_prabhakar_shift hμ0]
  have hν0 : 0 < ν := by nlinarith
  have harg : 0 ≤ lam * t ^ σ := mul_nonneg hlam (Real.rpow_nonneg ht σ)
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hν0).le
      (div_nonneg (pow_nonneg harg n) (Nat.cast_nonneg _))) (ascPochhammer_pos n γ hγ).le)
    (Real.prabhakar_neg_nonneg hμ0 hμ1 (by positivity) (by nlinarith) harg)

/-- Nonnegativity of `frGenDistProb` under `0 < \mu \le 1`, `0 < \gamma`, `\mu \gamma \le \nu`, and
`0 \le x`. -/
theorem frGenDistProb_nonneg {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) (n : ℕ) :
    0 ≤ frGenDistProb μ ν γ σ x n :=
  frGenCountProb_nonneg hμ0 hμ1 hγ hν zero_le_one hx σ n

/-- Strict positivity of `frGenCountProb` when `0 < \mu \le 1`, `0 < \gamma`, `\mu \gamma \le \nu`,
`0 < \lambda`, and `0 < t`. -/
theorem frGenCountProb_pos {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 < lam) (ht : 0 < t) (σ : ℝ) (n : ℕ) :
    0 < frGenCountProb μ ν γ σ lam t n := by
  rw [frGenCountProb_eq_prabhakar_shift hμ0]
  have hν0 : 0 < ν := by nlinarith
  have harg : 0 < lam * t ^ σ := mul_pos hlam (Real.rpow_pos_of_pos ht σ)
  exact mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos hν0)
      (div_pos (pow_pos harg n) (Nat.cast_pos.mpr n.factorial_pos))) (ascPochhammer_pos n γ hγ))
    (Real.prabhakar_neg_pos hμ0 hμ1 (by positivity) (by nlinarith) harg.le)

/-- Strict positivity of `frGenDistProb` when `0 < \mu \le 1`, `0 < \gamma`, `\mu \gamma \le \nu`,
and `0 < x`. -/
theorem frGenDistProb_pos {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 < x) (σ : ℝ) (n : ℕ) :
    0 < frGenDistProb μ ν γ σ x n :=
  frGenCountProb_pos hμ0 hμ1 hγ hν zero_lt_one hx σ n

/-- Bundled `PMF ℕ` for the fractional generalized counting distribution under `0 < \mu \le 1`,
`0 < \gamma`, `\mu \gamma \le \nu`, `0 \le \lambda`, and `0 \le t`. -/
def frGenCountPMF {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n), by
    refine ENNReal.hasSum_coe.mpr ?_
    simpa using (hasSum_frGenCountProb_one hμ0 (by nlinarith) γ σ lam t).toNNReal
      (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ)⟩

/-- Evaluation of `frGenCountPMF` at `n`. -/
@[simp]
theorem frGenCountPMF_apply {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (n : ℕ) :
    frGenCountPMF hμ0 hμ1 hγ hν hlam ht σ n = ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n) :=
  rfl

/-- Bundled `PMF ℕ` for the fractional generalized distribution `frGenDistProb`. -/
def frGenDistPMF {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) : PMF ℕ :=
  frGenCountPMF hμ0 hμ1 hγ hν zero_le_one hx σ

/-- Evaluation of `frGenDistPMF` at `n`. -/
@[simp]
theorem frGenDistPMF_apply {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) (n : ℕ) :
    frGenDistPMF hμ0 hμ1 hγ hν hx σ n = ENNReal.ofReal (frGenDistProb μ ν γ σ x n) :=
  rfl

/-- Measure on `ℕ` associated with the fractional generalized counting distribution. -/
def frGenCountMeasure (μ ν γ σ lam t : ℝ) : Measure ℕ :=
  Measure.sum (fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n) • Measure.dirac n)

/-- Definitional unfolding of `frGenCountMeasure`. -/
lemma frGenCountMeasure_def (μ ν γ σ lam t : ℝ) :
    frGenCountMeasure μ ν γ σ lam t =
      Measure.sum (fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n) • Measure.dirac n) :=
  rfl

/-- Singleton measure of `frGenCountMeasure` in `ℝ≥0∞`. -/
@[simp]
theorem frGenCountMeasure_singleton (μ ν γ σ lam t : ℝ) (n : ℕ) :
    frGenCountMeasure μ ν γ σ lam t {n} = ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n) := by
  rw [frGenCountMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real singleton mass of `frGenCountMeasure` under valid standing parameters. -/
theorem frGenCountMeasure_real_singleton {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (n : ℕ) :
    (frGenCountMeasure μ ν γ σ lam t).real {n} = frGenCountProb μ ν γ σ lam t n := by
  rw [measureReal_def, frGenCountMeasure_singleton,
    ENNReal.toReal_ofReal (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n)]

/-- `frGenCountMeasure` is a probability measure under `0 < \mu \le 1`, `0 < \gamma`,
`\mu \gamma \le \nu`, `0 \le \lambda`, and `0 \le t`. -/
theorem isProbabilityMeasure_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    IsProbabilityMeasure (frGenCountMeasure μ ν γ σ lam t) := by
  rw [frGenCountMeasure_def]
  exact (hasSum_frGenCountProb_one hμ0 (by nlinarith) γ σ lam t).isProbabilityMeasure_sum_dirac
    (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ)

/-- The measure induced by `frGenCountPMF` equals `frGenCountMeasure`. -/
theorem frGenCountPMF_toMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    (frGenCountPMF hμ0 hμ1 hγ hν hlam ht σ).toMeasure = frGenCountMeasure μ ν γ σ lam t := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), frGenCountPMF_apply,
    frGenCountMeasure_singleton]

/-- Measure on `ℕ` associated with the fractional generalized probability distribution
`frGenDistProb`. -/
def frGenDistMeasure (μ ν γ σ x : ℝ) : Measure ℕ :=
  frGenCountMeasure μ ν γ σ 1 x

/-- Definitional unfolding of `frGenDistMeasure`. -/
lemma frGenDistMeasure_def (μ ν γ σ x : ℝ) :
    frGenDistMeasure μ ν γ σ x = frGenCountMeasure μ ν γ σ 1 x := rfl

/-- Singleton measure of `frGenDistMeasure` in `ℝ≥0∞`. -/
@[simp]
theorem frGenDistMeasure_singleton (μ ν γ σ x : ℝ) (n : ℕ) :
    frGenDistMeasure μ ν γ σ x {n} = ENNReal.ofReal (frGenDistProb μ ν γ σ x n) := by
  rw [frGenDistMeasure_def, frGenCountMeasure_singleton, frGenDistProb_def]

/-- Real singleton mass of `frGenDistMeasure` under valid standing parameters. -/
theorem frGenDistMeasure_real_singleton {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) (n : ℕ) :
    (frGenDistMeasure μ ν γ σ x).real {n} = frGenDistProb μ ν γ σ x n :=
  frGenCountMeasure_real_singleton hμ0 hμ1 hγ hν zero_le_one hx σ n

/-- `frGenDistMeasure` is a probability measure under `0 < \mu \le 1`, `0 < \gamma`,
`\mu \gamma \le \nu`, and `0 \le x`. -/
theorem isProbabilityMeasure_frGenDistMeasure {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) :
    IsProbabilityMeasure (frGenDistMeasure μ ν γ σ x) :=
  isProbabilityMeasure_frGenCountMeasure hμ0 hμ1 hγ hν zero_le_one hx σ

/-- The measure induced by `frGenDistPMF` equals `frGenDistMeasure`. -/
theorem frGenDistPMF_toMeasure {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ : ℝ) :
    (frGenDistPMF hμ0 hμ1 hγ hν hx σ).toMeasure = frGenDistMeasure μ ν γ σ x :=
  frGenCountPMF_toMeasure hμ0 hμ1 hγ hν zero_le_one hx σ

/-! ### Power Series Representations and Specializations -/

/-- Explicit power series representation of `frGenCountProb` for `0 < \mu`. -/
theorem hasSum_frGenCountProb_series {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ lam t : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      (ascPochhammer ℝ n).eval γ * Real.Gamma ν * ((lam * t ^ σ) ^ n / (n.factorial : ℝ)) *
        ((ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * ((n + k : ℕ) : ℝ) + ν)) *
          (-lam * t ^ σ) ^ k))
      (frGenCountProb μ ν γ σ lam t n) := by
  have h := (Real.hasSum_prabhakar hμ0 (ν + n * μ) (γ + n) (-(lam * t ^ σ))).mul_left
    ((ascPochhammer ℝ n).eval γ * Real.Gamma ν * ((lam * t ^ σ) ^ n / (n.factorial : ℝ)))
  rw [show (ascPochhammer ℝ n).eval γ * Real.Gamma ν * ((lam * t ^ σ) ^ n / (n.factorial : ℝ)) *
      Real.prabhakar μ (ν + n * μ) (γ + n) (-(lam * t ^ σ)) =
      frGenCountProb μ ν γ σ lam t n by
    rw [frGenCountProb_eq_prabhakar_shift hμ0]
    ring] at h
  refine h.congr_fun fun k ↦ ?_
  have harg : μ * (k : ℝ) + (ν + (n : ℝ) * μ) = μ * ((n + k : ℕ) : ℝ) + ν := by
    push_cast
    ring
  rw [harg, neg_mul]

/-- Explicit power series representation of `frGenDistProb` for `0 < \mu`. -/
theorem hasSum_frGenDistProb_series {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      (ascPochhammer ℝ n).eval γ * Real.Gamma ν * ((x ^ σ) ^ n / (n.factorial : ℝ)) *
        ((ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * ((n + k : ℕ) : ℝ) + ν)) *
          (-(x ^ σ)) ^ k))
      (frGenDistProb μ ν γ σ x n) := by
  simpa only [frGenDistProb_def, one_mul, neg_mul] using
    hasSum_frGenCountProb_series hμ0 ν γ σ 1 x n

private lemma iteratedDeriv_exp_eq (n : ℕ) (z : ℝ) :
    iteratedDeriv n Real.exp z = Real.exp z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Real.deriv_exp, ih]

/-- Stretched Poisson specialization `\mu = \nu = \gamma = 1` of `frGenCountProb`:
`P_{1,1}^{1,\sigma}(n, t) = \frac{(\lambda t^\sigma)^n}{n!} \exp(-\lambda t^\sigma)`. -/
theorem frGenCountProb_one_one_one (σ lam t : ℝ) (n : ℕ) :
    frGenCountProb 1 1 1 σ lam t n =
      (lam * t ^ σ) ^ n / (n.factorial : ℝ) * Real.exp (-(lam * t ^ σ)) := by
  have hfn : Real.prabhakar 1 1 1 = Real.exp := by
    ext z
    rw [Real.prabhakar_one_gamma, Real.mittagLeffler_one_one]
  rw [frGenCountProb_def, Real.Gamma_one, one_mul, neg_neg, hfn, iteratedDeriv_exp_eq]

/-- Stretched Poisson specialization `\mu = \nu = \gamma = 1` of `frGenDistProb` for `0 \le x`:
`P_{1,1}^{1,\sigma}(x) = \frac{x^{\sigma n}}{n!} \exp(-x^\sigma)`. -/
theorem frGenDistProb_one_one_one (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    frGenDistProb 1 1 1 σ x n =
      x ^ (σ * (n : ℝ)) / (n.factorial : ℝ) * Real.exp (-(x ^ σ)) := by
  rw [frGenDistProb_def, frGenCountProb_one_one_one, one_mul, ← Real.rpow_natCast (x ^ σ),
    ← Real.rpow_mul hx]

/-- Stretched Poisson measure identity: for `0 \le \lambda` and `0 \le t`,
`frGenCountMeasure 1 1 1 \sigma \lambda t = poissonMeasure (\lambda t^\sigma).toNNReal`. -/
theorem frGenCountMeasure_one_one_one (σ : ℝ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    frGenCountMeasure 1 1 1 σ lam t = poissonMeasure (lam * t ^ σ).toNNReal := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  have hnonneg : 0 ≤ lam * t ^ σ := mul_nonneg hlam (Real.rpow_nonneg ht σ)
  rw [frGenCountMeasure_singleton, frGenCountProb_one_one_one, poissonMeasure_singleton,
    Real.coe_toNNReal _ hnonneg]
  congr 1
  ring

/-- Stretched Poisson distribution measure identity for `0 \le x`. -/
theorem frGenDistMeasure_one_one_one (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    frGenDistMeasure 1 1 1 σ x = poissonMeasure (x ^ σ).toNNReal := by
  simpa only [frGenDistMeasure_def, one_mul] using
    frGenCountMeasure_one_one_one σ zero_le_one hx

/-- Poisson specialization `\mu = \nu = \gamma = \sigma = 1` of `frGenCountProb`. -/
theorem frGenCountProb_one_one_one_one (lam t : ℝ) (n : ℕ) :
    frGenCountProb 1 1 1 1 lam t n =
      (lam * t) ^ n / (n.factorial : ℝ) * Real.exp (-(lam * t)) := by
  rw [frGenCountProb_one_one_one, Real.rpow_one]

/-- Poisson specialization `\mu = \nu = \gamma = \sigma = 1` of `frGenDistProb`. -/
theorem frGenDistProb_one_one_one_one (x : ℝ) (n : ℕ) :
    frGenDistProb 1 1 1 1 x n = x ^ n / (n.factorial : ℝ) * Real.exp (-x) := by
  rw [frGenDistProb_def, frGenCountProb_one_one_one_one, one_mul]

/-- Poisson measure specialization: for `0 \le \lambda t`,
`frGenCountMeasure 1 1 1 1 \lambda t = poissonMeasure (\lambda t).toNNReal`. -/
theorem frGenCountMeasure_one_one_one_one {lam t : ℝ} (hlt : 0 ≤ lam * t) :
    frGenCountMeasure 1 1 1 1 lam t = poissonMeasure (lam * t).toNNReal := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [frGenCountMeasure_singleton, frGenCountProb_one_one_one_one, poissonMeasure_singleton,
    Real.coe_toNNReal _ hlt]
  congr 1
  ring

/-- Poisson measure specialization of `frGenDistMeasure` for `0 \le x`. -/
theorem frGenDistMeasure_one_one_one_one {x : ℝ} (hx : 0 ≤ x) :
    frGenDistMeasure 1 1 1 1 x = poissonMeasure x.toNNReal := by
  simpa only [frGenDistMeasure_def, one_mul] using
    frGenCountMeasure_one_one_one_one (mul_nonneg zero_le_one hx)

/-- Fractional Poisson specialization `\nu = \gamma = 1`, `\sigma = \mu` of `frGenCountProb`. -/
theorem frGenCountProb_fracPoisson (μ lam t : ℝ) (n : ℕ) :
    frGenCountProb μ 1 1 μ lam t n =
      (lam * t ^ μ) ^ n / (n.factorial : ℝ) *
        iteratedDeriv n (Real.mittagLefflerOne μ) (-(lam * t ^ μ)) := by
  have hfn : Real.prabhakar μ 1 1 = Real.mittagLefflerOne μ := by
    ext z
    rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
  rw [frGenCountProb_def, Real.Gamma_one, one_mul, neg_neg, hfn]

/-- Power series representation of the fractional Poisson probability `frGenCountProb \mu 1 1 \mu`
for `0 < \mu`. -/
theorem hasSum_frGenCountProb_fracPoisson_series {μ : ℝ} (hμ0 : 0 < μ) (lam t : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      (lam * t ^ μ) ^ n / (n.factorial : ℝ) *
        (((k + n).factorial : ℝ) / (k.factorial : ℝ) *
          ((-lam * t ^ μ) ^ k / Real.Gamma (μ * ((k + n : ℕ) : ℝ) + 1))))
      (frGenCountProb μ 1 1 μ lam t n) := by
  refine (hasSum_frGenCountProb_series hμ0 1 1 μ lam t n).congr_fun fun k ↦ ?_
  have hpoch1 : (ascPochhammer ℝ n).eval (1 : ℝ) = (n.factorial : ℝ) := by
    simp
  have hpoch2 : (ascPochhammer ℝ k).eval (1 + (n : ℝ)) =
      ((k + n).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [ascPochhammer_eval_eq_gamma_div (by positivity),
      show (1 + (n : ℝ)) + (k : ℝ) = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring,
      show 1 + (n : ℝ) = ((n : ℕ) : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hpoch1, hpoch2, Real.Gamma_one, mul_one, add_comm n k]
  field_simp [hfac]

/-- Power series representation of the fractional Poisson distribution `frGenDistProb \mu 1 1 \mu`
for `0 < \mu`. -/
theorem hasSum_frGenDistProb_fracPoisson_series {μ : ℝ} (hμ0 : 0 < μ) (x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦
      (x ^ μ) ^ n / (n.factorial : ℝ) *
        (((k + n).factorial : ℝ) / (k.factorial : ℝ) *
          (-(x ^ μ)) ^ k / Real.Gamma (μ * ((k + n : ℕ) : ℝ) + 1)))
      (frGenDistProb μ 1 1 μ x n) := by
  rw [frGenDistProb_def]
  refine (hasSum_frGenCountProb_fracPoisson_series hμ0 1 x n).congr_fun fun k ↦ ?_
  simp only [one_mul, neg_mul]
  ring

/-- Time-dependent rate `r(t) = \sigma \lambda t^{\sigma - 1}` of the non-homogeneous stretched
Poisson process. -/
def stretchedPoissonRate (σ lam t : ℝ) : ℝ :=
  σ * lam * t ^ (σ - 1)

/-- Definitional unfolding of `stretchedPoissonRate`. -/
lemma stretchedPoissonRate_def (σ lam t : ℝ) :
    stretchedPoissonRate σ lam t = σ * lam * t ^ (σ - 1) := rfl

/-- Interval integrability of the stretched Poisson rate `r(\tau)` on `[0, t]` for `0 < \sigma`. -/
theorem intervalIntegrable_stretchedPoissonRate {σ : ℝ} (hσ0 : 0 < σ) (lam t : ℝ) :
    IntervalIntegrable (stretchedPoissonRate σ lam) volume 0 t := by
  change IntervalIntegrable (fun τ : ℝ ↦ σ * lam * τ ^ (σ - 1)) volume 0 t
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 1)).const_mul _

/-- Cumulative rate `\Lambda_\sigma(t) = \int_0^t r(\tau)\, d\tau = \lambda t^\sigma` for
`0 < \sigma`. -/
theorem integral_stretchedPoissonRate {σ : ℝ} (hσ0 : 0 < σ) (lam t : ℝ) :
    ∫ τ in 0..t, stretchedPoissonRate σ lam τ = lam * t ^ σ := by
  change ∫ τ in 0..t, σ * lam * τ ^ (σ - 1) = lam * t ^ σ
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < σ - 1)), sub_add_cancel,
    Real.zero_rpow hσ0.ne', sub_zero]
  field_simp [hσ0.ne']

/-- Non-homogeneous Poisson representation of the stretched Poisson weights via the cumulative
rate integral `\Lambda_\sigma(t) = \int_0^t r(\tau)\, d\tau` for `0 < \sigma`. -/
theorem frGenCountProb_one_one_one_eq_integral {σ : ℝ} (hσ0 : 0 < σ) (lam t : ℝ) (n : ℕ) :
    frGenCountProb 1 1 1 σ lam t n =
      (∫ τ in 0..t, stretchedPoissonRate σ lam τ) ^ n / (n.factorial : ℝ) *
        Real.exp (-(∫ τ in 0..t, stretchedPoissonRate σ lam τ)) := by
  rw [integral_stretchedPoissonRate hσ0 lam t, frGenCountProb_one_one_one]

/-! ### Section 3: Probability Generating Function and Moment Generating Function -/

/-- Global probability-generating series for `frGenCountProb`: for `0 < \mu` and every `s : ℝ`,
`\sum_{n=0}^\infty s^n P_{\mu,\nu}^{\gamma,\sigma}(n, t) =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\lambda t^\sigma (s - 1))`. -/
theorem hasSum_pow_mul_frGenCountProb {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ lam t s : ℝ) :
    HasSum (fun n : ℕ ↦ s ^ n * frGenCountProb μ ν γ σ lam t n)
      (Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (s - 1))) := by
  have h := (Real.hasSum_taylor_prabhakar hμ0 ν γ (-(lam * t ^ σ))
    (lam * t ^ σ * (s - 1))).mul_left (Real.Gamma ν)
  refine h.congr_fun fun n ↦ ?_
  rw [frGenCountProb_def]
  have hsub : lam * t ^ σ * (s - 1) - (-(lam * t ^ σ)) = s * (-(-(lam * t ^ σ))) := by ring
  rw [hsub, mul_pow]
  ring

/-- Global probability-generating series for `frGenDistProb` for `0 < \mu` and every `s : ℝ`. -/
theorem hasSum_pow_mul_frGenDistProb {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ x s : ℝ) :
    HasSum (fun n : ℕ ↦ s ^ n * frGenDistProb μ ν γ σ x n)
      (Real.Gamma ν * Real.prabhakar μ ν γ (x ^ σ * (s - 1))) := by
  simpa only [frGenDistProb_def, one_mul] using hasSum_pow_mul_frGenCountProb hμ0 ν γ σ 1 x s

/-- Integrability of `n \mapsto s^n` against `frGenCountMeasure` for every `s : ℝ`. -/
theorem integrable_pow_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ s : ℝ) :
    Integrable (fun n : ℕ ↦ s ^ n) (frGenCountMeasure μ ν γ σ lam t) := by
  rw [frGenCountMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  refine (hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t |s|).summable.congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n),
    Real.norm_eq_abs, abs_pow, mul_comm]

/-- Closed-form probability generating function of `frGenCountMeasure`:
`pgf id (frGenCountMeasure \mu \nu \gamma \sigma \lambda t) s =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\lambda t^\sigma (s - 1))` for every `s : ℝ`. -/
theorem pgf_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ s : ℝ) :
    TauCeti.Probability.pgf id (frGenCountMeasure μ ν γ σ lam t) s =
      Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (s - 1)) := by
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [frGenCountMeasure_def]
  have hs := hasSum_integral_sum_dirac (ι := ℕ) (X := ℕ)
    (x := id) (c := fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n))
    (f := fun n : ℕ ↦ s ^ n) (fun _ ↦ ENNReal.ofReal_ne_top) ?_
  · have hs' : HasSum (fun n : ℕ ↦ s ^ n * frGenCountProb μ ν γ σ lam t n)
        (∫ n : ℕ, s ^ n ∂Measure.sum
          (fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n) • Measure.dirac n)) := by
      refine hs.congr_fun fun n ↦ ?_
      rw [ENNReal.toReal_ofReal (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n),
        smul_eq_mul, id_eq, mul_comm]
    exact (hs'.unique (hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t s))
  · refine (hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t |s|).summable.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofReal (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n),
      id_eq, Real.norm_eq_abs, abs_pow, mul_comm]

/-- Closed-form probability generating function of `frGenDistMeasure` for every `s : ℝ`. -/
theorem pgf_frGenDistMeasure {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ)
    (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ s : ℝ) :
    TauCeti.Probability.pgf id (frGenDistMeasure μ ν γ σ x) s =
      Real.Gamma ν * Real.prabhakar μ ν γ (x ^ σ * (s - 1)) := by
  simpa only [frGenDistMeasure_def, one_mul] using
    pgf_frGenCountMeasure hμ0 hμ1 hγ hν zero_le_one hx σ s

/-- Recovery of the probability weights `frGenCountProb` from Taylor derivatives of the
probability generating function at `s = 0`. -/
theorem frGenCountProb_eq_inv_factorial_iteratedDeriv_pgf_zero {μ ν γ lam t : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ : ℝ) (n : ℕ) :
    frGenCountProb μ ν γ σ lam t n =
      (n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (TauCeti.Probability.pgf id (frGenCountMeasure μ ν γ σ lam t)) 0 := by
  have hprob := isProbabilityMeasure_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ
  rw [TauCeti.Probability.iteratedDeriv_pgf_zero,
    frGenCountMeasure_real_singleton hμ0 hμ1 hγ hν hlam ht σ n]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfac]

/-- Probability generating function of the stretched Poisson specialization
(`\mu = \nu = \gamma = 1`). -/
theorem pgf_frGenCountMeasure_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ s : ℝ) :
    TauCeti.Probability.pgf id (frGenCountMeasure 1 1 1 σ lam t) s =
      Real.exp (lam * t ^ σ * (s - 1)) := by
  rw [pgf_frGenCountMeasure zero_lt_one le_rfl zero_lt_one (by norm_num) hlam ht σ s,
    Real.Gamma_one, one_mul, Real.prabhakar_one_gamma, Real.mittagLeffler_one_one]

/-- Probability generating function of the Poisson specialization
(`\mu = \nu = \gamma = \sigma = 1`). -/
theorem pgf_frGenCountMeasure_one_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (s : ℝ) :
    TauCeti.Probability.pgf id (frGenCountMeasure 1 1 1 1 lam t) s =
      Real.exp (lam * t * (s - 1)) := by
  rw [pgf_frGenCountMeasure_one_one_one hlam ht 1 s, Real.rpow_one]

/-- Probability generating function of the fractional Poisson specialization (`\nu = \gamma = 1`,
`\sigma = \mu`). -/
theorem pgf_frGenCountMeasure_fracPoisson {μ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (s : ℝ) :
    TauCeti.Probability.pgf id (frGenCountMeasure μ 1 1 μ lam t) s =
      Real.mittagLefflerOne μ (lam * t ^ μ * (s - 1)) := by
  rw [pgf_frGenCountMeasure hμ0 hμ1 zero_lt_one (by linarith) hlam ht μ s,
    Real.Gamma_one, one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Power series expansion of the one-parameter Mittag-Leffler function `Real.mittagLefflerOne`. -/
theorem hasSum_mittagLefflerOne {μ : ℝ} (hμ0 : 0 < μ) (z : ℝ) :
    HasSum (fun m : ℕ ↦ z ^ m / Real.Gamma (μ * m + 1)) (Real.mittagLefflerOne μ z) := by
  simpa only [Real.mittagLefflerOne_def] using Real.hasSum_mittagLeffler hμ0 1 z

/-- Exponential-integrability domain of `n \mapsto -(n : ℝ)` under `frGenCountMeasure` is
`Set.univ`. -/
theorem integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ {μ ν γ lam t : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ : ℝ) :
    integrableExpSet (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t) = Set.univ := by
  ext s
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hint := integrable_pow_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ (Real.exp (-s))
  refine hint.congr (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Series identity for the moment generating function `M_{\mu,\nu}^{\gamma,\sigma}(s, t)`:
`\sum_{n=0}^\infty e^{-sn} P_{\mu,\nu}^{\gamma,\sigma}(n, t) =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\lambda t^\sigma (e^{-s} - 1))` for `0 < \mu` and all `s : ℝ`. -/
theorem hasSum_exp_neg_mul_frGenCountProb {μ : ℝ} (hμ0 : 0 < μ) (ν γ σ lam t s : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-s * (n : ℝ)) * frGenCountProb μ ν γ σ lam t n)
      (Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (Real.exp (-s) - 1))) := by
  refine (hasSum_pow_mul_frGenCountProb hμ0 ν γ σ lam t (Real.exp (-s))).congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- Moment generating function of `n \mapsto -(n : ℝ)` under `frGenCountMeasure`:
`mgf (fun n ↦ -(n : ℝ)) (frGenCountMeasure ...) s =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\lambda t^\sigma (e^{-s} - 1))`. -/
theorem mgf_neg_natCast_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ s : ℝ) :
    mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t) s =
      Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (Real.exp (-s) - 1)) := by
  rw [← pgf_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ (Real.exp (-s)),
    TauCeti.Probability.pgf_exp]
  change mgf (-(fun n : ℕ ↦ (n : ℝ))) (frGenCountMeasure μ ν γ σ lam t) s = _
  rw [mgf_neg]
  rfl

/-- Moment generating function of `n \mapsto -(n : ℝ)` under `frGenDistMeasure`. -/
theorem mgf_neg_natCast_frGenDistMeasure {μ ν γ x : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hx : 0 ≤ x) (σ s : ℝ) :
    mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenDistMeasure μ ν γ σ x) s =
      Real.Gamma ν * Real.prabhakar μ ν γ (x ^ σ * (Real.exp (-s) - 1)) := by
  simpa only [frGenDistMeasure_def, one_mul] using
    mgf_neg_natCast_frGenCountMeasure hμ0 hμ1 hγ hν zero_le_one hx σ s

/-- Moment generating function of the stretched Poisson specialization
(`\mu = \nu = \gamma = 1`). -/
theorem mgf_neg_natCast_frGenCountMeasure_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ s : ℝ) :
    mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure 1 1 1 σ lam t) s =
      Real.exp (lam * t ^ σ * (Real.exp (-s) - 1)) := by
  rw [mgf_neg_natCast_frGenCountMeasure zero_lt_one le_rfl zero_lt_one (by norm_num) hlam ht σ s,
    Real.Gamma_one, one_mul, Real.prabhakar_one_gamma, Real.mittagLeffler_one_one]

/-- Moment generating function of the Poisson specialization (`\mu = \nu = \gamma = \sigma = 1`).
-/
theorem mgf_neg_natCast_frGenCountMeasure_one_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (s : ℝ) :
    mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure 1 1 1 1 lam t) s =
      Real.exp (lam * t * (Real.exp (-s) - 1)) := by
  rw [mgf_neg_natCast_frGenCountMeasure_one_one_one hlam ht 1 s, Real.rpow_one]

/-- Moment generating function of the fractional Poisson specialization (`\nu = \gamma = 1`,
`\sigma = \mu`). -/
theorem mgf_neg_natCast_frGenCountMeasure_fracPoisson {μ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (s : ℝ) :
    mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ 1 1 μ lam t) s =
      Real.mittagLefflerOne μ (lam * t ^ μ * (Real.exp (-s) - 1)) := by
  rw [mgf_neg_natCast_frGenCountMeasure hμ0 hμ1 zero_lt_one (by linarith) hlam ht μ s,
    Real.Gamma_one, one_mul, Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Finite moments of every integer order for `frGenCountMeasure`. -/
theorem integrable_natCast_pow_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (frGenCountMeasure μ ν γ σ lam t) := by
  have hzero : 0 ∈ interior
      (integrableExpSet (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) := by
    rw [integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ hμ0 hμ1 hγ hν hlam ht σ]
    simp
  have hpow := integrable_pow_abs_of_mem_interior_integrableExpSet hzero k
  refine hpow.congr (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Finite `L^p` membership of `(n : ℝ)` for every `p : ℝ≥0` under `frGenCountMeasure`. -/
theorem memLp_natCast_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (p : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) p (frGenCountMeasure μ ν γ σ lam t) := by
  have hzero : 0 ∈ interior
      (integrableExpSet (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) := by
    rw [integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ hμ0 hμ1 hγ hν hlam ht σ]
    simp
  have hmem := (memLp_of_mem_interior_integrableExpSet hzero p).neg
  refine hmem.ae_eq (Filter.Eventually.of_forall fun n ↦ ?_)
  simp

/-- Moment recovery from the moment generating function:
`(-1)^k \frac{d^k}{ds^k} M_{\mu,\nu}^{\gamma,\sigma}(s, t)|_{s=0} =
\int n^k\, d(frGenCountMeasure ...)`. -/
theorem iteratedDeriv_mgf_neg_natCast_frGenCountMeasure_zero {μ ν γ lam t : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ)
    (k : ℕ) :
    (-1 : ℝ) ^ k *
        iteratedDeriv k (mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) 0 =
      ∫ n : ℕ, (n : ℝ) ^ k ∂frGenCountMeasure μ ν γ σ lam t := by
  have hzero : 0 ∈ interior
      (integrableExpSet (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) := by
    rw [integrableExpSet_neg_natCast_frGenCountMeasure_eq_univ hμ0 hμ1 hγ hν hlam ht σ]
    simp
  rw [iteratedDeriv_mgf_zero hzero k, Pi.pow_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← mul_pow]
  simp

/-- Weighted series form of the `k`-th raw moment under `frGenCountMeasure`. -/
theorem hasSum_natCast_pow_mul_frGenCountProb {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ k * frGenCountProb μ ν γ σ lam t n)
      (∫ n : ℕ, (n : ℝ) ^ k ∂frGenCountMeasure μ ν γ σ lam t) := by
  have hint := integrable_natCast_pow_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ k
  rw [frGenCountMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)] at hint
  have hs := hasSum_integral_sum_dirac (ι := ℕ) (X := ℕ) (x := id)
    (c := fun n ↦ ENNReal.ofReal (frGenCountProb μ ν γ σ lam t n))
    (f := fun n : ℕ ↦ (n : ℝ) ^ k) (fun _ ↦ ENNReal.ofReal_ne_top) hint
  refine hs.congr_fun fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam ht σ n),
    smul_eq_mul, id_eq, mul_comm]

/-! ### Section 4: Mean, Second Moment, Beta Function, and Variance -/

/-- Euler's Beta function defined in terms of `Real.Gamma`:
`B(a, b) = \Gamma(a)\Gamma(b) / \Gamma(a + b)`. -/
def realBeta (a b : ℝ) : ℝ :=
  Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

/-- Definitional unfolding of `realBeta`. -/
lemma realBeta_def (a b : ℝ) :
    realBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := rfl

/-- Positivity of `realBeta a b` for `0 < a` and `0 < b`. -/
theorem realBeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < realBeta a b := by
  rw [realBeta_def]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

/-- Bridge identifying `realBeta a b` with the real part of Mathlib's `Complex.betaIntegral` for
positive real parameters `0 < a` and `0 < b`. -/
theorem realBeta_eq_re_betaIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBeta a b = (Complex.betaIntegral a b).re := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha)
    (by simpa using hb), Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, realBeta_def]

/-- Direct series evaluation of the first moment for `0 < \mu` and `0 < \nu`:
`\sum_{n=0}^\infty n P_{\mu,\nu}^{\gamma,\sigma}(n, t) =
\gamma \Gamma(\nu) \frac{\lambda t^\sigma}{\Gamma(\mu + \nu)}`. -/
theorem hasSum_natCast_mul_frGenCountProb {μ ν : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν)
    (γ σ lam t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * frGenCountProb μ ν γ σ lam t n)
      (γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hbase := (hasSum_frGenCountProb_one hμ0 (add_pos hμ0 hν0) (γ + 1) σ lam t).mul_left
    (γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν))
  rw [mul_one] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hderiv : deriv (Real.prabhakar μ ν γ) =
      fun z ↦ γ * Real.prabhakar μ (μ + ν) (γ + 1) z :=
    funext fun z ↦ (Real.hasDerivAt_prabhakar hμ0 ν γ z).deriv
  have hGne : Real.Gamma (μ + ν) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hμ0 hν0)).ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [frGenCountProb_def, frGenCountProb_def, iteratedDeriv_succ', hderiv,
    iteratedDeriv_const_mul_field, neg_neg, pow_succ', Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hGne, hm1, hfac]

private lemma hasDerivAt_mgf_formula {μ : ℝ} (hμ0 : 0 < μ) (ν γ lam t σ s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (Real.exp (-u) - 1)))
      (-(Real.Gamma ν * γ * (lam * t ^ σ)) * Real.exp (-s) *
        Real.prabhakar μ (μ + ν) (γ + 1) (lam * t ^ σ * (Real.exp (-s) - 1))) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
    simpa using (_root_.hasDerivAt_neg s).exp
  have harg : HasDerivAt (fun u : ℝ ↦ lam * t ^ σ * (Real.exp (-u) - 1))
      (lam * t ^ σ * (-Real.exp (-s))) s :=
    (hexp.sub_const 1).const_mul (lam * t ^ σ)
  have hprab := (Real.hasDerivAt_prabhakar hμ0 ν γ (lam * t ^ σ * (Real.exp (-s) - 1))).comp s harg
  refine (hprab.const_mul (Real.Gamma ν)).congr_deriv ?_
  ring

/-- First derivative of the moment generating function at `0`:
`-deriv (mgf (fun n ↦ -(n : ℝ)) (frGenCountMeasure ...)) 0 =
\gamma \Gamma(\nu) \frac{\lambda t^\sigma}{\Gamma(\mu + \nu)}`. -/
theorem deriv_mgf_neg_natCast_frGenCountMeasure_zero {μ ν γ lam t : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    -deriv (mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) 0 =
      γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν) := by
  have hmgf : mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t) =
      fun u : ℝ ↦ Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (Real.exp (-u) - 1)) :=
    funext fun u ↦ mgf_neg_natCast_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ u
  rw [hmgf, (hasDerivAt_mgf_formula hμ0 ν γ lam t σ 0).deriv]
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, mul_one, Real.prabhakar_zero]
  ring

/-- Mean of `frGenCountMeasure`:
`\int n\, d(frGenCountMeasure \mu \nu \gamma \sigma \lambda t) =
\gamma \Gamma(\nu) \frac{\lambda t^\sigma}{\Gamma(\mu + \nu)}`. -/
theorem integral_natCast_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    ∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure μ ν γ σ lam t =
      γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν) := by
  have h := iteratedDeriv_mgf_neg_natCast_frGenCountMeasure_zero hμ0 hμ1 hγ hν hlam ht σ 1
  simp only [pow_one, iteratedDeriv_one, neg_one_mul] at h
  rw [← h, deriv_mgf_neg_natCast_frGenCountMeasure_zero hμ0 hμ1 hγ hν hlam ht σ]

/-- Second derivative at `0` of the moment generating function of `n \mapsto -(n : ℝ)` under
`frGenCountMeasure`. -/
theorem iteratedDeriv_two_mgf_neg_natCast_frGenCountMeasure_zero {μ ν γ lam t : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ : ℝ) :
    iteratedDeriv 2 (mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) 0 =
      γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν) +
        (ascPochhammer ℝ 2).eval γ * Real.Gamma ν * (lam * t ^ σ) ^ 2 /
          Real.Gamma (2 * μ + ν) := by
  have hderiv : deriv (mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t)) =
      fun s : ℝ ↦ -(Real.Gamma ν * γ * (lam * t ^ σ)) *
        (Real.exp (-s) * Real.prabhakar μ (μ + ν) (γ + 1) (lam * t ^ σ * (Real.exp (-s) - 1))) := by
    ext s
    have hmgf : mgf (fun n : ℕ ↦ -(n : ℝ)) (frGenCountMeasure μ ν γ σ lam t) =
        fun u : ℝ ↦ Real.Gamma ν * Real.prabhakar μ ν γ (lam * t ^ σ * (Real.exp (-u) - 1)) :=
      funext fun u ↦ mgf_neg_natCast_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ u
    rw [hmgf, (hasDerivAt_mgf_formula hμ0 ν γ lam t σ s).deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
    simpa using (_root_.hasDerivAt_neg (0 : ℝ)).exp
  have harg : HasDerivAt (fun s : ℝ ↦ lam * t ^ σ * (Real.exp (-s) - 1)) (-(lam * t ^ σ)) 0 := by
    simpa using ((hexp.sub_const 1).const_mul (lam * t ^ σ))
  have hprab : HasDerivAt
      (fun s : ℝ ↦ Real.prabhakar μ (μ + ν) (γ + 1) (lam * t ^ σ * (Real.exp (-s) - 1)))
      (((γ + 1) * Real.prabhakar μ (μ + (μ + ν)) (γ + 1 + 1)
        (lam * t ^ σ * (Real.exp (-0) - 1))) * (-(lam * t ^ σ))) 0 := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_prabhakar hμ0 (μ + ν) (γ + 1)
        (lam * t ^ σ * (Real.exp (-0) - 1))).comp 0 harg
  have hprod : HasDerivAt
      (fun s : ℝ ↦ -(Real.Gamma ν * γ * (lam * t ^ σ)) *
        (Real.exp (-s) * Real.prabhakar μ (μ + ν) (γ + 1)
          (lam * t ^ σ * (Real.exp (-s) - 1))))
      (-(Real.Gamma ν * γ * (lam * t ^ σ)) *
        ((-1) * Real.prabhakar μ (μ + ν) (γ + 1) (lam * t ^ σ * (Real.exp (-0) - 1)) +
          Real.exp (-0) * (((γ + 1) * Real.prabhakar μ (μ + (μ + ν)) (γ + 1 + 1)
            (lam * t ^ σ * (Real.exp (-0) - 1))) * (-(lam * t ^ σ))))) 0 :=
    (hexp.mul hprab).const_mul (-(Real.Gamma ν * γ * (lam * t ^ σ)))
  rw [hprod.deriv]
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, Real.prabhakar_zero]
  have hpoch : (ascPochhammer ℝ 2).eval γ = γ * (γ + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  rw [hpoch, show μ + (μ + ν) = 2 * μ + ν by ring]
  ring

/-- Second raw moment of `frGenCountMeasure` in Gamma form:
`\int n^2\, d(frGenCountMeasure ...) = \gamma \Gamma(\nu) \frac{\lambda t^\sigma}{\Gamma(\mu + \nu)}
+ (\gamma)_2 \Gamma(\nu) \frac{(\lambda t^\sigma)^2}{\Gamma(2\mu + \nu)}`. -/
theorem integral_natCast_sq_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂frGenCountMeasure μ ν γ σ lam t =
      γ * Real.Gamma ν * (lam * t ^ σ) / Real.Gamma (μ + ν) +
        (ascPochhammer ℝ 2).eval γ * Real.Gamma ν * (lam * t ^ σ) ^ 2 /
          Real.Gamma (2 * μ + ν) := by
  have h := iteratedDeriv_mgf_neg_natCast_frGenCountMeasure_zero hμ0 hμ1 hγ hν hlam ht σ 2
  rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul,
    iteratedDeriv_two_mgf_neg_natCast_frGenCountMeasure_zero hμ0 hμ1 hγ hν hlam ht σ] at h
  exact h.symm

/-- Second raw moment of `frGenCountMeasure` in Beta-function form:
`\langle n^2 \rangle = \langle n \rangle + \langle n \rangle^2 \left(1 + \frac{1}{\gamma}\right)
\frac{\mathrm{B}(\mu + \nu, \mu + \nu)}{\mathrm{B}(2\mu + \nu, \nu)}`. -/
theorem integral_natCast_sq_frGenCountMeasure_eq_realBeta {μ ν γ lam t : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂frGenCountMeasure μ ν γ σ lam t =
      (∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure μ ν γ σ lam t) +
        (∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure μ ν γ σ lam t) ^ 2 *
          ((1 + 1 / γ) * (realBeta (μ + ν) (μ + ν) / realBeta (2 * μ + ν) ν)) := by
  rw [integral_natCast_sq_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ,
    integral_natCast_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ,
    realBeta_def, realBeta_def]
  have hν0 : 0 < ν := by nlinarith
  have hGν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν0).ne'
  have hG1 : Real.Gamma (μ + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (2 * μ + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGsum : Real.Gamma ((μ + ν) + (μ + ν)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsum_eq : (2 * μ + ν) + ν = (μ + ν) + (μ + ν) := by ring
  have hpoch : (ascPochhammer ℝ 2).eval γ = γ * (γ + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  rw [hpoch, hsum_eq]
  field_simp [hγ.ne', hGν, hG1, hG2, hGsum]

/-- Variance of `frGenCountMeasure`:
`\mathrm{Var}(n) = \langle n \rangle + \langle n \rangle^2 \left\{\left(1 + \frac{1}{\gamma}\right)
\frac{\mathrm{B}(\mu + \nu, \mu + \nu)}{\mathrm{B}(2\mu + \nu, \nu)} - 1\right\}`. -/
theorem variance_natCast_frGenCountMeasure {μ ν γ lam t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (ht : 0 ≤ t) (σ : ℝ) :
    variance (fun n : ℕ ↦ (n : ℝ)) (frGenCountMeasure μ ν γ σ lam t) =
      (∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure μ ν γ σ lam t) +
        (∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure μ ν γ σ lam t) ^ 2 *
          ((1 + 1 / γ) * (realBeta (μ + ν) (μ + ν) / realBeta (2 * μ + ν) ν) - 1) := by
  have hprob := isProbabilityMeasure_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ
  have hmem := memLp_natCast_frGenCountMeasure hμ0 hμ1 hγ hν hlam ht σ 2
  rw [variance_eq_sub hmem, Pi.pow_def,
    integral_natCast_sq_frGenCountMeasure_eq_realBeta hμ0 hμ1 hγ hν hlam ht σ]
  ring

/-- Mean of the stretched Poisson specialization (`\mu = \nu = \gamma = 1`):
`\int n\, d(frGenCountMeasure 1 1 1 \sigma \lambda t) = \lambda t^\sigma`. -/
theorem integral_natCast_frGenCountMeasure_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (σ : ℝ) :
    ∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure 1 1 1 σ lam t = lam * t ^ σ := by
  rw [frGenCountMeasure_one_one_one σ hlam ht,
    TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hlam (Real.rpow_nonneg ht σ))]

/-- Second raw moment of the stretched Poisson specialization (`\mu = \nu = \gamma = 1`):
`\int n^2\, d(frGenCountMeasure 1 1 1 \sigma \lambda t) =
\lambda t^\sigma + (\lambda t^\sigma)^2`. -/
theorem integral_natCast_sq_frGenCountMeasure_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (σ : ℝ) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂frGenCountMeasure 1 1 1 σ lam t =
      lam * t ^ σ + (lam * t ^ σ) ^ 2 := by
  rw [integral_natCast_sq_frGenCountMeasure zero_lt_one le_rfl zero_lt_one (by norm_num)
    hlam ht σ]
  have hpoch : (ascPochhammer ℝ 2).eval (1 : ℝ) = 2 := by simp
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by norm_num
  have hG3 : Real.Gamma (2 * 1 + 1 : ℝ) = 2 := by
    rw [show (2 * 1 + 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hpoch, Real.Gamma_one, hG2, hG3]
  ring

/-- Variance of the stretched Poisson specialization (`\mu = \nu = \gamma = 1`):
`variance (fun n ↦ (n : ℝ)) (frGenCountMeasure 1 1 1 \sigma \lambda t) = \lambda t^\sigma`. -/
theorem variance_natCast_frGenCountMeasure_one_one_one {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (σ : ℝ) :
    variance (fun n : ℕ ↦ (n : ℝ)) (frGenCountMeasure 1 1 1 σ lam t) = lam * t ^ σ := by
  rw [frGenCountMeasure_one_one_one σ hlam ht,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hlam (Real.rpow_nonneg ht σ))]

/-! ### Non-Degenerate Intended-Domain Witness -/

private lemma witness_four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma witness_gamma_five_halves :
    Real.Gamma ((1 / 2 : ℝ) + 2) = 3 / 4 * √Real.pi := by
  rw [show (1 / 2 : ℝ) + 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half_eq_factorial 2]
  norm_num
  ring

/-- Non-degenerate probability-measure witness at non-Poisson parameters
`\mu = 1/2`, `\nu = 2`, `\gamma = 3`, `\sigma = 1/2`, `\lambda = 2`, `t = 4`. -/
theorem witness_isProbabilityMeasure :
    IsProbabilityMeasure (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) :=
  isProbabilityMeasure_frGenCountMeasure (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (1 / 2)

/-- Strict positivity of every count probability `n : ℕ` at the non-Poisson witness
`(1/2, 2, 3, 1/2, 2, 4)`. -/
theorem witness_frGenCountProb_pos (n : ℕ) :
    0 < frGenCountProb (1 / 2) 2 3 (1 / 2) 2 4 n :=
  frGenCountProb_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (1 / 2) n

/-- Exact mean `16 / \sqrt{\pi}` at the non-Poisson witness `(1/2, 2, 3, 1/2, 2, 4)`. -/
theorem witness_integral_natCast :
    ∫ n : ℕ, (n : ℝ) ∂frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4 = 16 / √Real.pi := by
  rw [integral_natCast_frGenCountMeasure (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (1 / 2),
    witness_four_rpow_half, witness_gamma_five_halves, Real.Gamma_two]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

/-- Exact variance `16 / \sqrt{\pi} + 96 - (16 / \sqrt{\pi})^2` at the non-Poisson witness
`(1/2, 2, 3, 1/2, 2, 4)`. -/
theorem witness_variance_natCast :
    variance (fun n : ℕ ↦ (n : ℝ)) (frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4) =
      16 / √Real.pi + 96 - (16 / √Real.pi) ^ 2 := by
  have hprob := witness_isProbabilityMeasure
  have hmem := memLp_natCast_frGenCountMeasure (μ := 1 / 2) (ν := 2) (γ := 3) (lam := 2)
    (t := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (1 / 2) 2
  rw [variance_eq_sub hmem, Pi.pow_def, witness_integral_natCast,
    integral_natCast_sq_frGenCountMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2)]
  have hpoch : (ascPochhammer ℝ 2).eval (3 : ℝ) = 12 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
    norm_num
  have hG3 : Real.Gamma (2 * (1 / 2 : ℝ) + 2) = 2 := by
    rw [show 2 * (1 / 2 : ℝ) + 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [witness_four_rpow_half, witness_gamma_five_halves, hpoch, Real.Gamma_two, hG3]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

/-- The non-Poisson witness `frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4` is strictly
overdispersed (`mean < variance`) and therefore distinct from every `poissonMeasure r`. -/
theorem witness_frGenCountMeasure_ne_poissonMeasure (r : ℝ≥0) :
    frGenCountMeasure (1 / 2) 2 3 (1 / 2) 2 4 ≠ poissonMeasure r := by
  intro heq
  have hmean := witness_integral_natCast
  have hvar := witness_variance_natCast
  rw [heq, TauCeti.Probability.integral_natCast_poissonMeasure] at hmean
  rw [heq, TauCeti.Probability.variance_natCast_poissonMeasure] at hvar
  have hsq : (16 / √Real.pi) ^ 2 = 256 / Real.pi := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
  have hpi3 : (3 : ℝ) < Real.pi := by
    have hlt := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at hlt
    linarith
  have hlt : (256 / Real.pi : ℝ) < 96 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  linarith

end Papers.arxiv_2301_07100
