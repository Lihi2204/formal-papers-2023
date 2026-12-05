/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Nick Laskin, "A New Family of Fractional Counting Probability Distributions",
   arXiv:2301.07100 (v1), https://arxiv.org/abs/2301.07100. Copyright (c) 2023 Nick Laskin
   (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_07100.Distribution

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Interarrival Time Distribution of the Fractional Generalized Counting Process

Formalizes Section 5 of Nick Laskin, *A New Family of Fractional Counting Probability
Distributions* (`arXiv:2301.07100v1`), constructing the survival (tail) function
`P_{\mu,\nu}^{\gamma,\sigma}(\tau)`, the interarrival probability density function
`\psi_{\mu,\nu}^{\gamma,\sigma}(\tau)`, and the canonical `MeasureTheory.Measure ℝ` carrier
`frGenInterarrivalMeasure`, together with specializations to the Poisson, fractional Poisson,
and stretched exponential (Weibull) interarrival distributions and the raw moments and variance
of the stretched exponential distribution (Subsection 5.1).

## Main declarations

- **Survival function**: `frGenInterarrivalTail`,
  `frGenInterarrivalTail_def`, `frGenInterarrivalTail_zero`,
  `frGenInterarrivalTail_eq_zero_count`, `frGenInterarrivalTail_eq_one_sub_tsum`,
  `frGenInterarrivalTail_nonneg`, `frGenInterarrivalTail_pos`,
  `antitoneOn_frGenInterarrivalTail`, `tendsto_frGenInterarrivalTail_atTop`.
- **Probability density and `Measure ℝ` carrier**:
  `frGenInterarrivalPDF`, `frGenInterarrivalPDF_def`, `hasDerivAt_frGenInterarrivalTail`,
  `frGenInterarrivalPDF_nonneg`, `frGenInterarrivalPDF_pos`, `frGenInterarrivalMeasure`,
  `frGenInterarrivalMeasure_def`, `integrableOn_frGenInterarrivalPDF_Ioi`,
  `integral_Ioi_frGenInterarrivalPDF_eq_one`, `isProbabilityMeasure_frGenInterarrivalMeasure`,
  `unrepaired_frGenInterarrivalPDF_integral_ne_one`.
- **Specializations (`\label{eq3.4}`–`\label{eq3.6}`)**: `frGenInterarrivalPDF_one_one_one_one`,
  `frGenInterarrivalPDF_fracPoisson`, `frGenInterarrivalPDF_one_one_one`.
- **Moments and variance of the stretched exponential distribution (Subsection 5.1,
  `\label{eq3.7}`–`\label{eq3.10}`)**: `integral_Ioi_pow_mul_stretchedExpPDF`,
  `integral_Ioi_mul_stretchedExpPDF`, `integral_Ioi_sq_mul_stretchedExpPDF`,
  `integral_id_stretchedExpMeasure`, `integral_sq_stretchedExpMeasure`,
  `variance_stretchedExpMeasure`, `variance_stretchedExpMeasure_eq_realBeta`,
  `variance_stretchedExpMeasure_ne_unrepaired_at_one`.
- **Non-degenerate intended-domain witness**:
  `witness_isProbabilityMeasure_frGenInterarrivalMeasure`,
  `witness_frGenInterarrivalTail_zero`, `witness_frGenInterarrivalPDF_pos`,
  `witness_stretchedExp_mean_and_variance`.

## Source correspondence

- `main.tex` (`arXiv:2301.07100v1`, Section 5):
  - `\label{eq3.2}`: `frGenInterarrivalTail`, `frGenInterarrivalTail_def`,
    `frGenInterarrivalTail_zero`, `frGenInterarrivalTail_eq_zero_count`,
    `frGenInterarrivalTail_eq_one_sub_tsum`, `frGenInterarrivalTail_nonneg`,
    `frGenInterarrivalTail_pos`, `antitoneOn_frGenInterarrivalTail`,
    `tendsto_frGenInterarrivalTail_atTop`.
  - `\label{eq3.1}`, `\label{eq3.3}`: `frGenInterarrivalPDF`, `frGenInterarrivalPDF_def`,
    `hasDerivAt_frGenInterarrivalTail`, `frGenInterarrivalPDF_nonneg`,
    `frGenInterarrivalPDF_pos`, `frGenInterarrivalMeasure`,
    `integrableOn_frGenInterarrivalPDF_Ioi`, `integral_Ioi_frGenInterarrivalPDF_eq_one`,
    `isProbabilityMeasure_frGenInterarrivalMeasure`.
  - `\label{eq3.4}`: `frGenInterarrivalPDF_one_one_one_one`.
  - `\label{eq3.5}`: `frGenInterarrivalPDF_fracPoisson`.
  - `\label{eq3.6}`: `frGenInterarrivalPDF_one_one_one`.
  - `\label{eq3.7}`: `integral_Ioi_mul_stretchedExpPDF`, `integral_id_stretchedExpMeasure`.
  - `\label{eq3.8}`: `integral_Ioi_sq_mul_stretchedExpPDF`, `integral_sq_stretchedExpMeasure`.
  - `\label{eq3.9}`: `variance_stretchedExpMeasure`.
  - `\label{eq3.10}`: `variance_stretchedExpMeasure_eq_realBeta`,
    `variance_stretchedExpMeasure_ne_unrepaired_at_one`.
  - Unnumbered `k`-th moment display (Subsection 5.1): `integral_Ioi_pow_mul_stretchedExpPDF`.

## Formalization Notes

- In `arXiv:2301.07100v1`, `\label{eq3.2}` prints the argument of `E_{\mu,\nu}^\gamma` as
  `-\lambda_\sigma^\sigma \tau^\sigma` instead of `-\lambda_\sigma \tau^\sigma` as in
  `\label{eq1.1}` and `\label{eq3.3}`; `frGenInterarrivalTail` uses `-(lam * τ ^ σ)`.
- In `arXiv:2301.07100v1`, `\label{eq3.3}` evaluates
  `-\Gamma(\nu) \frac{d}{d\tau} E_{\mu,\nu}^\gamma(-\lambda_\sigma \tau^\sigma)` as
  `\gamma \sigma \lambda_\sigma \tau^{\sigma - 1}`
  `E_{\mu,\nu+\mu}^{\gamma+1}(-\lambda_\sigma \tau^\sigma)`,
  omitting the factor `\Gamma(\nu)` on the right-hand side; without `\Gamma(\nu)` the integral
  over `(0, \infty)` equals `\Gamma(\nu)^{-1} \ne 1` whenever `\Gamma(\nu) \ne 1` (witnessed at
  `\mu = 1/2, \nu = 3, \gamma = 2, \sigma = 1, \lambda = 1` in
  `unrepaired_frGenInterarrivalPDF_integral_ne_one`). `frGenInterarrivalPDF` includes
  `Real.Gamma ν` so that `\label{eq3.1}` and normalization hold for all valid parameters.
- In `arXiv:2301.07100v1`, `\label{eq3.10}` prints `(2^{2/\sigma} \sigma)^2` in the numerator
  inside the braces instead of `2^{2/\sigma} \sigma`; `variance_stretchedExpMeasure_eq_realBeta`
  proves the repaired identity and `variance_stretchedExpMeasure_ne_unrepaired_at_one` shows
  that the printed expression gives `7 \ne 1` at `\sigma = 1, \lambda = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07100

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat NNReal Real Topology

/-! ### Survival Function and Interarrival Probability Density -/

/-- Interarrival survival (tail) probability `P_{\mu,\nu}^{\gamma,\sigma}(\tau) = \Gamma(\nu)
E_{\mu,\nu}^\gamma(-\lambda \tau^\sigma)` that an interarrival time is at least `\tau`. -/
def frGenInterarrivalTail (μ ν γ σ lam τ : ℝ) : ℝ :=
  Real.Gamma ν * Real.prabhakar μ ν γ (-(lam * τ ^ σ))

/-- Definitional unfolding of `frGenInterarrivalTail`. -/
lemma frGenInterarrivalTail_def (μ ν γ σ lam τ : ℝ) :
    frGenInterarrivalTail μ ν γ σ lam τ =
      Real.Gamma ν * Real.prabhakar μ ν γ (-(lam * τ ^ σ)) := rfl

/-- Initial survival probability `P_{\mu,\nu}^{\gamma,\sigma}(0) = 1` for `0 < \nu` and
`0 < \sigma`. -/
@[simp]
theorem frGenInterarrivalTail_zero {ν σ : ℝ} (hν0 : 0 < ν) (hσ0 : 0 < σ) (μ γ lam : ℝ) :
    frGenInterarrivalTail μ ν γ σ lam 0 = 1 := by
  rw [frGenInterarrivalTail_def, Real.zero_rpow hσ0.ne', mul_zero, neg_zero,
    Real.prabhakar_zero, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hν0).ne']

/-- Identification of the survival function `P_{\mu,\nu}^{\gamma,\sigma}(\tau)` with the
zero-count probability `P_{\mu,\nu}^{\gamma,\sigma}(0, \tau)`. -/
theorem frGenInterarrivalTail_eq_zero_count (μ ν γ σ lam τ : ℝ) :
    frGenInterarrivalTail μ ν γ σ lam τ = frGenCountProb μ ν γ σ lam τ 0 := by
  rw [frGenInterarrivalTail_def, frGenCountProb_zero]

/-- Complement-series representation
`P_{\mu,\nu}^{\gamma,\sigma}(\tau) = 1 - \sum_{n=0}^\infty P_{\mu,\nu}^{\gamma,\sigma}(n+1, \tau)`
for `0 < \mu` and `0 < \nu`. -/
theorem frGenInterarrivalTail_eq_one_sub_tsum {μ ν : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν)
    (γ σ lam τ : ℝ) :
    frGenInterarrivalTail μ ν γ σ lam τ =
      1 - ∑' n : ℕ, frGenCountProb μ ν γ σ lam τ (n + 1) := by
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_frGenCountProb_one hμ0 hν0 γ σ lam τ)
  rw [Finset.sum_range_one, ← frGenInterarrivalTail_eq_zero_count] at hsum
  linarith [hsum.tsum_eq]

/-- Nonnegativity of `frGenInterarrivalTail` on `[0, \infty)` under standing parameters. -/
theorem frGenInterarrivalTail_nonneg {μ ν γ lam τ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (σ : ℝ) :
    0 ≤ frGenInterarrivalTail μ ν γ σ lam τ := by
  rw [frGenInterarrivalTail_eq_zero_count]
  exact frGenCountProb_nonneg hμ0 hμ1 hγ hν hlam hτ σ 0

/-- Strict positivity of `frGenInterarrivalTail` on `[0, \infty)` under standing parameters. -/
theorem frGenInterarrivalTail_pos {μ ν γ lam τ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (σ : ℝ) :
    0 < frGenInterarrivalTail μ ν γ σ lam τ := by
  rw [frGenInterarrivalTail_def]
  have hν0 : 0 < ν := by nlinarith
  exact mul_pos (Real.Gamma_pos_of_pos hν0)
    (Real.prabhakar_neg_pos hμ0 hμ1 hγ hν (mul_nonneg hlam (Real.rpow_nonneg hτ σ)))

/-- Monotone decrease of `frGenInterarrivalTail` on `[0, \infty)` for `0 \le \lambda` and
`0 \le \sigma`. -/
theorem antitoneOn_frGenInterarrivalTail {μ ν γ lam σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    AntitoneOn (frGenInterarrivalTail μ ν γ σ lam) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  have hν0 : 0 < ν := by nlinarith
  have hpow : τ₁ ^ σ ≤ τ₂ ^ σ := Real.rpow_le_rpow hτ₁ hle hσ
  have harg : lam * τ₁ ^ σ ≤ lam * τ₂ ^ σ := mul_le_mul_of_nonneg_left hpow hlam
  have hant := Real.antitoneOn_prabhakar_neg hμ0 hμ1 hγ hν
    (mul_nonneg hlam (Real.rpow_nonneg hτ₁ σ)) (mul_nonneg hlam (Real.rpow_nonneg hτ₂ σ)) harg
  exact mul_le_mul_of_nonneg_left hant (Real.Gamma_pos_of_pos hν0).le

/-- Asymptotic vanishing `P_{\mu,\nu}^{\gamma,\sigma}(\tau) \to 0` as `\tau \to \infty` for
`0 < \lambda` and `0 < \sigma`. -/
theorem tendsto_frGenInterarrivalTail_atTop {μ ν γ lam σ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hlam : 0 < lam) (hσ : 0 < σ) :
    Tendsto (frGenInterarrivalTail μ ν γ σ lam) atTop (𝓝 0) := by
  have harg : Tendsto (fun τ : ℝ ↦ lam * τ ^ σ) atTop atTop :=
    Tendsto.const_mul_atTop hlam (tendsto_rpow_atTop hσ)
  have hlim := ((Real.tendsto_prabhakar_neg_atTop hμ0 hμ1 hγ hν).comp harg).const_mul
    (Real.Gamma ν)
  have hlim' : Tendsto (fun τ : ℝ ↦ frGenInterarrivalTail μ ν γ σ lam τ) atTop (𝓝 0) := by
    simpa only [frGenInterarrivalTail_def, Function.comp_def, mul_zero] using hlim
  exact hlim'

/-- Interarrival probability density function
`\psi_{\mu,\nu}^{\gamma,\sigma}(\tau) = \Gamma(\nu) \gamma \sigma \lambda \tau^{\sigma - 1}
E_{\mu,\nu+\mu}^{\gamma+1}(-\lambda \tau^\sigma)` for `\tau > 0`. -/
def frGenInterarrivalPDF (μ ν γ σ lam τ : ℝ) : ℝ :=
  Real.Gamma ν * γ * σ * lam * τ ^ (σ - 1) *
    Real.prabhakar μ (ν + μ) (γ + 1) (-(lam * τ ^ σ))

/-- Definitional unfolding of `frGenInterarrivalPDF`. -/
lemma frGenInterarrivalPDF_def (μ ν γ σ lam τ : ℝ) :
    frGenInterarrivalPDF μ ν γ σ lam τ =
      Real.Gamma ν * γ * σ * lam * τ ^ (σ - 1) *
        Real.prabhakar μ (ν + μ) (γ + 1) (-(lam * τ ^ σ)) := rfl

/-- Fundamental derivative relation
`\frac{d}{d\tau} P_{\mu,\nu}^{\gamma,\sigma}(\tau) = -\psi_{\mu,\nu}^{\gamma,\sigma}(\tau)`
for `0 < \mu` and `0 < \tau`. -/
theorem hasDerivAt_frGenInterarrivalTail {μ τ : ℝ} (hμ0 : 0 < μ) (ν γ σ lam : ℝ) (hτ : 0 < τ) :
    HasDerivAt (frGenInterarrivalTail μ ν γ σ lam)
      (-frGenInterarrivalPDF μ ν γ σ lam τ) τ := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ σ) (σ * τ ^ (σ - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl hτ.ne')
  have harg : HasDerivAt (fun t : ℝ ↦ -(lam * t ^ σ)) (-(lam * (σ * τ ^ (σ - 1)))) τ :=
    (hpow.const_mul lam).neg
  have hprab := (Real.hasDerivAt_prabhakar hμ0 ν γ (-(lam * τ ^ σ))).comp τ harg
  refine (hprab.const_mul (Real.Gamma ν)).congr_deriv ?_
  rw [frGenInterarrivalPDF_def, add_comm μ ν]
  ring

/-- Nonnegativity of `frGenInterarrivalPDF` on `[0, \infty)` under standing parameters. -/
theorem frGenInterarrivalPDF_nonneg {μ ν γ σ lam τ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    0 ≤ frGenInterarrivalPDF μ ν γ σ lam τ := by
  rw [frGenInterarrivalPDF_def]
  have hν0 : 0 < ν := by nlinarith
  have hprab : 0 ≤ Real.prabhakar μ (ν + μ) (γ + 1) (-(lam * τ ^ σ)) :=
    Real.prabhakar_neg_nonneg hμ0 hμ1 (by positivity) (by nlinarith)
      (mul_nonneg hlam (Real.rpow_nonneg hτ σ))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.Gamma_pos_of_pos hν0).le hγ.le) hσ) hlam) (Real.rpow_nonneg hτ (σ - 1))) hprab

/-- Strict positivity of `frGenInterarrivalPDF` on `(0, \infty)` under standing parameters. -/
theorem frGenInterarrivalPDF_pos {μ ν γ σ lam τ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (hlam : 0 < lam) (hτ : 0 < τ) :
    0 < frGenInterarrivalPDF μ ν γ σ lam τ := by
  rw [frGenInterarrivalPDF_def]
  have hν0 : 0 < ν := by nlinarith
  have hprab : 0 < Real.prabhakar μ (ν + μ) (γ + 1) (-(lam * τ ^ σ)) :=
    Real.prabhakar_neg_pos hμ0 hμ1 (by positivity) (by nlinarith)
      (mul_nonneg hlam.le (Real.rpow_nonneg hτ.le σ))
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (Real.Gamma_pos_of_pos hν0) hγ) hσ) hlam) (Real.rpow_pos_of_pos hτ (σ - 1))) hprab

private lemma continuous_frGenInterarrivalTail {μ : ℝ} (hμ0 : 0 < μ) (ν γ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (lam : ℝ) :
    Continuous (frGenInterarrivalTail μ ν γ σ lam) := by
  have hprab : Continuous (Real.prabhakar μ ν γ) :=
    continuous_iff_continuousAt.mpr fun z ↦ (Real.hasDerivAt_prabhakar hμ0 ν γ z).continuousAt
  exact continuous_const.mul
    (hprab.comp (continuous_const.mul (Real.continuous_rpow_const hσ.le)).neg)

/-- Canonical `MeasureTheory.Measure ℝ` carrier for the interarrival time distribution,
supported on `(0, \infty)` with density `frGenInterarrivalPDF`. -/
def frGenInterarrivalMeasure (μ ν γ σ lam : ℝ) : Measure ℝ :=
  volume.withDensity
    (fun τ ↦ ENNReal.ofReal (Set.indicator (Set.Ioi 0) (frGenInterarrivalPDF μ ν γ σ lam) τ))

/-- Definitional unfolding of `frGenInterarrivalMeasure`. -/
lemma frGenInterarrivalMeasure_def (μ ν γ σ lam : ℝ) :
    frGenInterarrivalMeasure μ ν γ σ lam =
      volume.withDensity
        (fun τ ↦ ENNReal.ofReal (Set.indicator (Set.Ioi 0) (frGenInterarrivalPDF μ ν γ σ lam) τ)) :=
  rfl

/-- Improper integrability of `frGenInterarrivalPDF` on `(0, \infty)` under standing parameters. -/
theorem integrableOn_frGenInterarrivalPDF_Ioi {μ ν γ σ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (hlam : 0 < lam) :
    IntegrableOn (frGenInterarrivalPDF μ ν γ σ lam) (Set.Ioi 0) := by
  have hcont : ContinuousWithinAt (fun τ : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam τ)
      (Set.Ici 0) 0 :=
    (continuous_frGenInterarrivalTail hμ0 ν γ hσ lam).neg.continuousWithinAt
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam t)
        (frGenInterarrivalPDF μ ν γ σ lam τ) τ := by
    intro τ hτ
    convert (hasDerivAt_frGenInterarrivalTail hμ0 ν γ σ lam hτ).neg using 1
    rw [neg_neg]
  have hnonneg : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ frGenInterarrivalPDF μ ν γ σ lam τ :=
    fun τ hτ ↦ frGenInterarrivalPDF_nonneg hμ0 hμ1 hγ hν hσ.le hlam.le (le_of_lt hτ)
  have htend : Tendsto (fun τ : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam τ) atTop (𝓝 (-0)) :=
    (tendsto_frGenInterarrivalTail_atTop hμ0 hμ1 hγ hν hlam hσ).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend

/-- Normalization `\int_{\tau \in (0, \infty)} \psi_{\mu,\nu}^{\gamma,\sigma}(\tau)\, d\tau = 1`
via the fundamental theorem of calculus on `(0, \infty)`. -/
theorem integral_Ioi_frGenInterarrivalPDF_eq_one {μ ν γ σ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ τ in Set.Ioi 0, frGenInterarrivalPDF μ ν γ σ lam τ = 1 := by
  have hν0 : 0 < ν := by nlinarith
  have hcont : ContinuousWithinAt (fun τ : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam τ)
      (Set.Ici 0) 0 :=
    (continuous_frGenInterarrivalTail hμ0 ν γ hσ lam).neg.continuousWithinAt
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam t)
        (frGenInterarrivalPDF μ ν γ σ lam τ) τ := by
    intro τ hτ
    convert (hasDerivAt_frGenInterarrivalTail hμ0 ν γ σ lam hτ).neg using 1
    rw [neg_neg]
  have hint := integrableOn_frGenInterarrivalPDF_Ioi hμ0 hμ1 hγ hν hσ hlam
  have htend : Tendsto (fun τ : ℝ ↦ -frGenInterarrivalTail μ ν γ σ lam τ) atTop (𝓝 (-0)) :=
    (tendsto_frGenInterarrivalTail_atTop hμ0 hμ1 hγ hν hlam hσ).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend,
    frGenInterarrivalTail_zero hν0 hσ μ γ lam]
  ring

/-- `frGenInterarrivalMeasure` is a probability measure on `ℝ` under standing parameters. -/
theorem isProbabilityMeasure_frGenInterarrivalMeasure {μ ν γ σ lam : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hν : μ * γ ≤ ν) (hσ : 0 < σ) (hlam : 0 < lam) :
    IsProbabilityMeasure (frGenInterarrivalMeasure μ ν γ σ lam) := by
  refine ⟨?_⟩
  rw [frGenInterarrivalMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h_eq : (fun τ : ℝ ↦ ENNReal.ofReal
      (Set.indicator (Set.Ioi 0) (frGenInterarrivalPDF μ ν γ σ lam) τ)) =
      Set.indicator (Set.Ioi 0)
        (fun τ : ℝ ↦ ENNReal.ofReal (frGenInterarrivalPDF μ ν γ σ lam τ)) := by
    ext τ
    by_cases hτ : τ ∈ Set.Ioi (0 : ℝ) <;> simp [hτ]
  rw [h_eq, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_frGenInterarrivalPDF_Ioi hμ0 hμ1 hγ hν hσ hlam)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ ↦
        frGenInterarrivalPDF_nonneg hμ0 hμ1 hγ hν hσ.le hlam.le (le_of_lt hτ))),
    integral_Ioi_frGenInterarrivalPDF_eq_one hμ0 hμ1 hγ hν hσ hlam, ENNReal.ofReal_one]

/-- Counterexample demonstrating why `\label{eq3.3}` requires the factor `\Gamma(\nu)`: at
`\mu = 1/2, \nu = 3, \gamma = 2, \sigma = 1, \lambda = 1`, omitting `\Gamma(\nu)` yields integral
`1/2 \ne 1`. -/
theorem unrepaired_frGenInterarrivalPDF_integral_ne_one :
    ∫ τ in Set.Ioi (0 : ℝ),
        (2 * 1 * 1 * τ ^ ((1 : ℝ) - 1) *
          Real.prabhakar (1 / 2) (3 + 1 / 2) (2 + 1) (-(1 * τ ^ (1 : ℝ)))) ≠ 1 := by
  have h1 := integral_Ioi_frGenInterarrivalPDF_eq_one (μ := 1 / 2) (ν := 3) (γ := 2) (σ := 1)
    (lam := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have h2 : ∫ τ in Set.Ioi (0 : ℝ), frGenInterarrivalPDF (1 / 2) 3 2 1 1 τ =
      2 * ∫ τ in Set.Ioi (0 : ℝ),
        (2 * 1 * 1 * τ ^ ((1 : ℝ) - 1) *
          Real.prabhakar (1 / 2) (3 + 1 / 2) (2 + 1) (-(1 * τ ^ (1 : ℝ)))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [frGenInterarrivalPDF_def, hG3]
    ring
  linarith

/-! ### Specializations of the Interarrival Density -/

/-- Exponential interarrival specialization `\mu = \nu = \gamma = \sigma = 1`:
`\psi_{1,1}^{1,1}(\tau) = \lambda e^{-\lambda \tau}`. -/
theorem frGenInterarrivalPDF_one_one_one_one (lam τ : ℝ) :
    frGenInterarrivalPDF 1 1 1 1 lam τ = lam * Real.exp (-(lam * τ)) := by
  rw [frGenInterarrivalPDF_def, Real.Gamma_one, sub_self, Real.rpow_zero, Real.rpow_one,
    show (1 : ℝ) + 1 = 2 by norm_num,
    show Real.prabhakar 1 2 2 (-(lam * τ)) = Real.exp (-(lam * τ)) by
      have h := Real.prabhakar_shift_eq_mittagLeffler zero_lt_one (-(lam * τ))
      rw [one_mul, Real.mittagLeffler_one_one, show (1 + 1 : ℝ) = 2 by norm_num] at h
      exact h]
  ring

/-- Fractional Poisson interarrival specialization `\nu = \gamma = 1`, `\sigma = \mu`:
`\psi_{\mu,1}^{1,\mu}(\tau) = \lambda \tau^{\mu - 1} E_{\mu,\mu}(-\lambda \tau^\mu)` for
`0 < \mu`. -/
theorem frGenInterarrivalPDF_fracPoisson {μ : ℝ} (hμ0 : 0 < μ) (lam τ : ℝ) :
    frGenInterarrivalPDF μ 1 1 μ lam τ =
      lam * τ ^ (μ - 1) * Real.mittagLeffler μ μ (-(lam * τ ^ μ)) := by
  rw [frGenInterarrivalPDF_def, Real.Gamma_one, add_comm 1 μ,
    show (1 : ℝ) + 1 = 2 by norm_num, ← Real.prabhakar_shift_eq_mittagLeffler hμ0]
  ring

/-- Stretched exponential (Weibull) interarrival specialization `\mu = \nu = \gamma = 1`:
`\psi_\sigma(\tau) = \psi_{1,1}^{1,\sigma}(\tau) = \sigma \lambda \tau^{\sigma - 1}
\exp(-\lambda \tau^\sigma)`. -/
theorem frGenInterarrivalPDF_one_one_one (σ lam τ : ℝ) :
    frGenInterarrivalPDF 1 1 1 σ lam τ =
      σ * lam * τ ^ (σ - 1) * Real.exp (-(lam * τ ^ σ)) := by
  rw [frGenInterarrivalPDF_def, Real.Gamma_one,
    show (1 : ℝ) + 1 = 2 by norm_num,
    show Real.prabhakar 1 2 2 (-(lam * τ ^ σ)) = Real.exp (-(lam * τ ^ σ)) by
      have h := Real.prabhakar_shift_eq_mittagLeffler zero_lt_one (-(lam * τ ^ σ))
      rw [one_mul, Real.mittagLeffler_one_one, show (1 + 1 : ℝ) = 2 by norm_num] at h
      exact h]
  ring

/-! ### Subsection 5.1: Moments and Variance of the Stretched Exponential Distribution -/

/-- `k`-th raw moment of the stretched exponential density `\psi_\sigma(\tau)` on `(0, \infty)`
for `0 < \sigma`, `0 < \lambda`, and `1 \le k`:
`\int_0^\infty \tau^k \psi_\sigma(\tau)\, d\tau = \frac{k}{\sigma}
\frac{\Gamma(k/\sigma)}{\lambda^{k/\sigma}}`. -/
theorem integral_Ioi_pow_mul_stretchedExpPDF {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ τ in Set.Ioi 0, τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ =
      (k : ℝ) / σ * (Real.Gamma ((k : ℝ) / σ) / lam ^ ((k : ℝ) / σ)) := by
  have h_eq : Set.EqOn
      (fun τ : ℝ ↦ τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ)
      (fun τ : ℝ ↦ (σ * τ ^ (σ - 1)) •
        (lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
          (Real.exp (-(lam * τ ^ σ)) * (lam * τ ^ σ) ^ (((k : ℝ) / σ + 1) - 1))))
      (Set.Ioi 0) := by
    intro τ hτ
    have hτpos : 0 < τ := hτ
    dsimp only
    rw [frGenInterarrivalPDF_one_one_one, smul_eq_mul, add_sub_cancel_right,
      Real.mul_rpow hlam.le (Real.rpow_nonneg hτpos.le σ),
      ← Real.rpow_mul hτpos.le,
      mul_div_cancel₀ _ hσ.ne', Real.rpow_natCast]
    have hlam_ne : lam ^ ((k : ℝ) / σ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp [hlam_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
    integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
        (Real.exp (-(lam * u)) * (lam * u) ^ (((k : ℝ) / σ + 1) - 1))) hσ,
    integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
        (Real.exp (-y) * y ^ (((k : ℝ) / σ + 1) - 1))) 0 hlam,
    mul_zero, smul_eq_mul, MeasureTheory.integral_const_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hspos : 0 < (k : ℝ) / σ + 1 := by positivity
  rw [← Real.Gamma_eq_integral hspos, Real.Gamma_add_one (div_ne_zero hkpos.ne' hσ.ne')]
  field_simp [hlam.ne']

/-- First raw moment (mean) of the stretched exponential density `\psi_\sigma(\tau)` on
`(0, \infty)`:
`\langle \tau_\sigma \rangle = \frac{1}{\sigma \lambda^{1/\sigma}} \Gamma(1/\sigma)`. -/
theorem integral_Ioi_mul_stretchedExpPDF {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ τ in Set.Ioi 0, τ * frGenInterarrivalPDF 1 1 1 σ lam τ =
      1 / (σ * lam ^ (1 / σ)) * Real.Gamma (1 / σ) := by
  have h := integral_Ioi_pow_mul_stretchedExpPDF hσ hlam (le_refl 1)
  simp only [pow_one, Nat.cast_one] at h
  rw [h]
  ring

/-- Second raw moment of the stretched exponential density `\psi_\sigma(\tau)` on `(0, \infty)`:
`\langle \tau_\sigma^2 \rangle = \frac{2}{\sigma \lambda^{2/\sigma}} \Gamma(2/\sigma)`. -/
theorem integral_Ioi_sq_mul_stretchedExpPDF {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ τ in Set.Ioi 0, τ ^ 2 * frGenInterarrivalPDF 1 1 1 σ lam τ =
      2 / (σ * lam ^ (2 / σ)) * Real.Gamma (2 / σ) := by
  have h := integral_Ioi_pow_mul_stretchedExpPDF hσ hlam (by norm_num : 1 ≤ 2)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  ring

private lemma measurable_stretchedExpDensity (σ lam : ℝ) :
    Measurable
      (fun τ ↦ ENNReal.ofReal
        (Set.indicator (Set.Ioi 0) (frGenInterarrivalPDF 1 1 1 σ lam) τ)) := by
  have hmeas_pdf : Measurable (frGenInterarrivalPDF 1 1 1 σ lam) := by
    have heq : frGenInterarrivalPDF 1 1 1 σ lam =
        fun τ : ℝ ↦ σ * lam * τ ^ (σ - 1) * Real.exp (-(lam * τ ^ σ)) :=
      funext (frGenInterarrivalPDF_one_one_one σ lam)
    rw [heq]
    exact (measurable_const.mul (measurable_id.pow_const (σ - 1))).mul
      (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.pow_const σ)).neg))
  exact (hmeas_pdf.indicator measurableSet_Ioi).ennreal_ofReal

private lemma integrableOn_pow_mul_stretchedExpPDF_Ioi {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ) (Set.Ioi 0) := by
  have hspos : 0 < (k : ℝ) / σ + 1 := by positivity
  have hgam : IntegrableOn
      (fun y : ℝ ↦ lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
        (Real.exp (-y) * y ^ (((k : ℝ) / σ + 1) - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent hspos).const_mul _
  have himg1 : (fun u : ℝ ↦ lam * u) '' (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mul_pos hlam hu
    · intro hy
      exact ⟨y / lam, div_pos hy hlam, mul_div_cancel₀ y hlam.ne'⟩
  have hstep1 : IntegrableOn
      (fun u : ℝ ↦ lam *
        (lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
          (Real.exp (-(lam * u)) * (lam * u) ^ (((k : ℝ) / σ + 1) - 1)))) (Set.Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id u).const_mul lam).hasDerivWithinAt)
      ((mul_right_injective₀ hlam.ne').injOn)
      (fun y : ℝ ↦ lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
        (Real.exp (-y) * y ^ (((k : ℝ) / σ + 1) - 1)))).mp (himg1.symm ▸ hgam)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    simp only [mul_one, abs_of_pos hlam, smul_eq_mul, id_eq]
  have himg2 : (fun τ : ℝ ↦ τ ^ σ) '' (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact Real.rpow_pos_of_pos hτ σ
    · intro hu
      exact ⟨u ^ (1 / σ), Real.rpow_pos_of_pos hu (1 / σ), by
        rw [← Real.rpow_mul hu.le, one_div_mul_cancel hσ.ne', Real.rpow_one]⟩
  have hstep2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun τ hτ ↦ (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hτ).ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hσ.ne').mono (Set.Ioi_subset_Ici le_rfl))
    (fun u : ℝ ↦ lam *
      (lam * (lam ^ ((k : ℝ) / σ))⁻¹ *
        (Real.exp (-(lam * u)) * (lam * u) ^ (((k : ℝ) / σ + 1) - 1))))).mp
    (himg2.symm ▸ hstep1)
  have hstep2' : IntegrableOn
      (fun τ : ℝ ↦ lam * (τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ)) (Set.Ioi 0) := by
    refine hstep2.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    have hτpos : 0 < τ := hτ
    dsimp only
    rw [abs_mul, abs_of_pos hσ, abs_of_pos (Real.rpow_pos_of_pos hτpos (σ - 1)), smul_eq_mul,
      frGenInterarrivalPDF_one_one_one, add_sub_cancel_right,
      Real.mul_rpow hlam.le (Real.rpow_nonneg hτpos.le σ),
      ← Real.rpow_mul hτpos.le, mul_div_cancel₀ _ hσ.ne', Real.rpow_natCast]
    have hlam_ne : lam ^ ((k : ℝ) / σ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp [hlam_ne]
  have hstep3 : IntegrableOn
      (fun τ : ℝ ↦ lam⁻¹ * (lam * (τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ))) (Set.Ioi 0) :=
    hstep2'.const_mul lam⁻¹
  refine hstep3.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [inv_mul_cancel_left₀ hlam.ne']

private lemma integrable_pow_stretchedExpMeasure {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (k : ℕ) :
    Integrable (fun τ : ℝ ↦ τ ^ k) (frGenInterarrivalMeasure 1 1 1 σ lam) := by
  rw [frGenInterarrivalMeasure_def,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_stretchedExpDensity σ lam).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint : Integrable
      (Set.indicator (Set.Ioi 0) (fun τ : ℝ ↦ τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ))
      volume :=
    (integrableOn_pow_mul_stretchedExpPDF_Ioi hσ hlam k).integrable_indicator measurableSet_Ioi
  refine hint.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
  · dsimp only
    rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ,
      ENNReal.toReal_ofReal (frGenInterarrivalPDF_nonneg zero_lt_one le_rfl zero_lt_one
        (by norm_num) hσ.le hlam.le (le_of_lt hτ)), smul_eq_mul, mul_comm]
  · simp [hτ]

private lemma integral_pow_stretchedExpMeasure {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (k : ℕ) :
    ∫ τ : ℝ, τ ^ k ∂frGenInterarrivalMeasure 1 1 1 σ lam =
      ∫ τ in Set.Ioi 0, τ ^ k * frGenInterarrivalPDF 1 1 1 σ lam τ := by
  rw [frGenInterarrivalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_stretchedExpDensity σ lam)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
  · dsimp only
    rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ,
      ENNReal.toReal_ofReal (frGenInterarrivalPDF_nonneg zero_lt_one le_rfl zero_lt_one
        (by norm_num) hσ.le hlam.le (le_of_lt hτ)), smul_eq_mul, mul_comm]
  · simp [hτ]

/-- Mean of the stretched exponential interarrival measure
`frGenInterarrivalMeasure 1 1 1 \sigma \lambda`:
`\int \tau\, d\mu_\sigma = \frac{1}{\sigma \lambda^{1/\sigma}} \Gamma(1/\sigma)`. -/
theorem integral_id_stretchedExpMeasure {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ τ : ℝ, τ ∂frGenInterarrivalMeasure 1 1 1 σ lam =
      1 / (σ * lam ^ (1 / σ)) * Real.Gamma (1 / σ) := by
  have h1 := integral_pow_stretchedExpMeasure hσ hlam 1
  simp only [pow_one] at h1
  rw [h1, integral_Ioi_mul_stretchedExpPDF hσ hlam]

/-- Second raw moment of the stretched exponential interarrival measure
`frGenInterarrivalMeasure 1 1 1 \sigma \lambda`:
`\int \tau^2\, d\mu_\sigma = \frac{2}{\sigma \lambda^{2/\sigma}} \Gamma(2/\sigma)`. -/
theorem integral_sq_stretchedExpMeasure {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫ τ : ℝ, τ ^ 2 ∂frGenInterarrivalMeasure 1 1 1 σ lam =
      2 / (σ * lam ^ (2 / σ)) * Real.Gamma (2 / σ) := by
  rw [integral_pow_stretchedExpMeasure hσ hlam 2, integral_Ioi_sq_mul_stretchedExpPDF hσ hlam]

/-- Variance of the stretched exponential interarrival measure
`frGenInterarrivalMeasure 1 1 1 \sigma \lambda`:
`\mathrm{Var}_\sigma = \frac{1}{\sigma \lambda^{2/\sigma}} \left(2\Gamma(2/\sigma) -
\frac{1}{\sigma} \Gamma^2(1/\sigma)\right)`. -/
theorem variance_stretchedExpMeasure {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    variance (fun τ : ℝ ↦ τ) (frGenInterarrivalMeasure 1 1 1 σ lam) =
      1 / (σ * lam ^ (2 / σ)) *
        (2 * Real.Gamma (2 / σ) - 1 / σ * Real.Gamma (1 / σ) ^ 2) := by
  have hprob := isProbabilityMeasure_frGenInterarrivalMeasure (μ := 1) (ν := 1) (γ := 1)
    zero_lt_one le_rfl zero_lt_one (by norm_num) hσ hlam
  have hmem : MemLp (fun τ : ℝ ↦ τ) 2 (frGenInterarrivalMeasure 1 1 1 σ lam) :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr
      (integrable_pow_stretchedExpMeasure hσ hlam 2)
  rw [variance_eq_sub hmem, Pi.pow_def, integral_sq_stretchedExpMeasure hσ hlam,
    integral_id_stretchedExpMeasure hσ hlam]
  have hlam2 : lam ^ (2 / σ) = (lam ^ (1 / σ)) ^ 2 := by
    rw [show (2 : ℝ) / σ = (1 / σ) * (2 : ℕ) by norm_num; ring, Real.rpow_mul_natCast hlam.le]
  have hlam1_ne : lam ^ (1 / σ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  rw [hlam2]
  field_simp [hσ.ne', hlam1_ne]

/-- Beta-function representation of the variance of the stretched exponential distribution
(`\label{eq3.10}`, repaired):
`\mathrm{Var}_\sigma = \frac{\Gamma^2(1/\sigma)}{\sigma^2 \lambda^{2/\sigma}}
\left(\frac{2^{2/\sigma} \sigma}{\mathrm{B}(1/\sigma, 1/2)} - 1\right)`. -/
theorem variance_stretchedExpMeasure_eq_realBeta {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    variance (fun τ : ℝ ↦ τ) (frGenInterarrivalMeasure 1 1 1 σ lam) =
      Real.Gamma (1 / σ) ^ 2 / (σ ^ 2 * lam ^ (2 / σ)) *
        ((2 : ℝ) ^ (2 / σ) * σ / realBeta (1 / σ) (1 / 2) - 1) := by
  rw [variance_stretchedExpMeasure hσ hlam, realBeta_def]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / σ)
  have htwo : 2 * (1 / σ) = 2 / σ := by ring
  rw [htwo] at hdup
  have hGhalf : Real.Gamma (1 / 2 : ℝ) = √Real.pi := by
    simpa using Real.Gamma_nat_add_half_eq_factorial 0
  have hG1_ne : Real.Gamma (1 / σ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGhalf_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGsum_ne : Real.Gamma (1 / σ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hlam_ne : lam ^ (2 / σ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hpow2 : (2 : ℝ) ^ (1 - 2 / σ) * (2 : ℝ) ^ (2 / σ) = 2 := by
    rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_one]
  have hG2 : Real.Gamma (2 / σ) =
      Real.Gamma (1 / σ) * Real.Gamma (1 / σ + 1 / 2) * (2 : ℝ) ^ (2 / σ) /
        (2 * Real.Gamma (1 / 2)) := by
    rw [hGhalf]
    calc Real.Gamma (2 / σ)
        = (Real.Gamma (2 / σ) * (2 : ℝ) ^ (1 - 2 / σ) * √Real.pi) * (2 : ℝ) ^ (2 / σ) /
            (2 * √Real.pi) := by
          have hpi : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
          calc Real.Gamma (2 / σ)
              = Real.Gamma (2 / σ) * ((2 : ℝ) ^ (1 - 2 / σ) * (2 : ℝ) ^ (2 / σ)) / 2 := by
                rw [hpow2]; ring
            _ = (Real.Gamma (2 / σ) * (2 : ℝ) ^ (1 - 2 / σ) * √Real.pi) * (2 : ℝ) ^ (2 / σ) /
                  (2 * √Real.pi) := by
                field_simp [hpi]
      _ = Real.Gamma (1 / σ) * Real.Gamma (1 / σ + 1 / 2) * (2 : ℝ) ^ (2 / σ) /
            (2 * √Real.pi) := by rw [← hdup]
  rw [hG2]
  field_simp [hσ.ne', hlam_ne, hG1_ne, hGhalf_ne, hGsum_ne]

/-- Counterexample at `\sigma = 1, \lambda = 1` disproving the squared numerator
`(2^{2/\sigma} \sigma)^2` printed in `\label{eq3.10}`: the true exponential variance is `1`,
whereas the printed formula evaluates to `7`. -/
theorem variance_stretchedExpMeasure_ne_unrepaired_at_one :
    variance (fun τ : ℝ ↦ τ) (frGenInterarrivalMeasure 1 1 1 1 1) ≠
      Real.Gamma (1 / 1) ^ 2 / ((1 : ℝ) ^ 2 * (1 : ℝ) ^ (2 / (1 : ℝ))) *
        (((2 : ℝ) ^ (2 / (1 : ℝ)) * 1) ^ 2 / realBeta (1 / 1) (1 / 2) - 1) := by
  rw [variance_stretchedExpMeasure_eq_realBeta zero_lt_one zero_lt_one]
  have hbeta : realBeta (1 / 1) (1 / 2) = 2 := by
    rw [realBeta_def, div_one, Real.Gamma_one, one_mul,
      show (1 : ℝ) + 1 / 2 = (1 : ℕ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half_eq_factorial 1,
      show (1 / 2 : ℝ) = ((0 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.Gamma_nat_add_half_eq_factorial 0]
    norm_num
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    ring
  rw [hbeta]
  norm_num

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate probability-measure witness at `\mu = 1/2, \nu = 2, \gamma = 3, \sigma = 1/2,
\lambda = 2`. -/
theorem witness_isProbabilityMeasure_frGenInterarrivalMeasure :
    IsProbabilityMeasure (frGenInterarrivalMeasure (1 / 2) 2 3 (1 / 2) 2) :=
  isProbabilityMeasure_frGenInterarrivalMeasure (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Initial survival probability equals `1` at the non-degenerate witness
`(1/2, 2, 3, 1/2, 2)`. -/
theorem witness_frGenInterarrivalTail_zero :
    frGenInterarrivalTail (1 / 2) 2 3 (1 / 2) 2 0 = 1 :=
  frGenInterarrivalTail_zero (by norm_num) (by norm_num) (1 / 2) 3 2

/-- Strict positivity of the interarrival density on `(0, \infty)` at the non-degenerate witness
`(1/2, 2, 3, 1/2, 2)`. -/
theorem witness_frGenInterarrivalPDF_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < frGenInterarrivalPDF (1 / 2) 2 3 (1 / 2) 2 τ :=
  frGenInterarrivalPDF_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hτ

/-- Exact mean `1/2` and variance `5/4` for the non-exponential stretched exponential
distribution (`\sigma = 1/2, \lambda = 2`). -/
theorem witness_stretchedExp_mean_and_variance :
    ∫ τ : ℝ, τ ∂frGenInterarrivalMeasure 1 1 1 (1 / 2) 2 = 1 / 2 ∧
      variance (fun τ : ℝ ↦ τ) (frGenInterarrivalMeasure 1 1 1 (1 / 2) 2) = 5 / 4 := by
  have h1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have h2 : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  constructor
  · rw [integral_id_stretchedExpMeasure (by norm_num) (by norm_num), h1, hG2]
    norm_num
  · rw [variance_stretchedExpMeasure (by norm_num) (by norm_num), h1, h2, hG2, hG4]
    norm_num

end Papers.arxiv_2301_07100
