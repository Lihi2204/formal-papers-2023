module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# A Gentleman's Bet under Unknown Probabilities

This module formalizes Section 2 (`\label{sec:2pers}`) of David J. Aldous and F. Thomas Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

Two agents `A` and `B` hold perceived probabilities `qA` and `qB` for an event whose unknown true
probability is `p`. They agree to trade at the midpoint price `r = (qA + qB) / 2`, with agent `A`
buying `κ * (qA - r)` contracts (or selling `κ * (r - qA)` contracts when `qA < qB`). Under the
unbiasedness assumption `E[qA] = E[qB] = p`, the expected mean gain to agent `A` equals
`(1 / 4) * κ * (Var[qB] - Var[qA])`, even when `qA` and `qB` are dependent.

## Main declarations

* `Papers.«arxiv-2312.10331».gentlemansBetPrice`: midpoint contract price
  `(qA + qB) / 2`.
* `Papers.«arxiv-2312.10331».gentlemansBetMeanGain`: mean gain to agent `A`,
  `κ * (qA - r) * (p - r)` where `r = gentlemansBetPrice qA qB`.
* `Papers.«arxiv-2312.10331».gentlemansBetMeanGain_eq_selling_form`: equivalence with
  the selling form `κ * (r - qA) * (r - p)`.
* `Papers.«arxiv-2312.10331».gentlemansBetMeanGain_add_swap`: zero-sum antisymmetry
  between agents `A` and `B`.
* `Papers.«arxiv-2312.10331».gentlemansBetMeanGain_eq_sub_sq`: algebraic identity
  `(1 / 4) * κ * ((qB - p) ^ 2 - (qA - p) ^ 2)`.
* `Papers.«arxiv-2312.10331».integral_gentlemansBetMeanGain_eq_mse`: expectation in
  terms of mean squared errors without requiring unbiasedness or independence.
* `Papers.«arxiv-2312.10331».integral_gentlemansBetMeanGain`: expected mean gain
  `(1 / 4) * κ * (Var[qB] - Var[qA])` for unbiased `L²` perceived probabilities (without
  independence).
* `Papers.«arxiv-2312.10331».integral_gentlemansBetMeanGain_dependentGaussian`:
  intended-domain witness on dependent Gaussian perceived probabilities.

## Source correspondence

* Section 2 (`\label{sec:2pers}`), equations `\label{format}` and `\label{eq:2-person}` of
  `paper_Nov.tex`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2312_10331

/-- The midpoint contract price `r = (qA + qB) / 2` agreed upon in a gentleman's bet between
agents `A` and `B` with perceived probabilities `qA` and `qB`. -/
def gentlemansBetPrice (qA qB : ℝ) : ℝ := (qA + qB) / 2

theorem gentlemansBetPrice_def (qA qB : ℝ) : gentlemansBetPrice qA qB = (qA + qB) / 2 := rfl

@[simp]
theorem gentlemansBetPrice_self (q : ℝ) : gentlemansBetPrice q q = q := by
  simp [gentlemansBetPrice]

theorem gentlemansBetPrice_comm (qA qB : ℝ) :
    gentlemansBetPrice qA qB = gentlemansBetPrice qB qA := by
  simp [gentlemansBetPrice, add_comm]

/-- Mean gain to agent `A` in a gentleman's bet with bet-size parameter `κ`, true event
probability `p`, and perceived probabilities `qA`, `qB`:
`κ * (qA - r) * (p - r)` where `r = (qA + qB) / 2`. -/
def gentlemansBetMeanGain (κ p qA qB : ℝ) : ℝ :=
  κ * (qA - gentlemansBetPrice qA qB) * (p - gentlemansBetPrice qA qB)

theorem gentlemansBetMeanGain_def (κ p qA qB : ℝ) :
    gentlemansBetMeanGain κ p qA qB =
      κ * (qA - gentlemansBetPrice qA qB) * (p - gentlemansBetPrice qA qB) := rfl

@[simp]
theorem gentlemansBetMeanGain_self (κ p q : ℝ) : gentlemansBetMeanGain κ p q q = 0 := by
  simp [gentlemansBetMeanGain]

@[simp]
theorem gentlemansBetMeanGain_zero_kappa (p qA qB : ℝ) :
    gentlemansBetMeanGain 0 p qA qB = 0 := by
  simp [gentlemansBetMeanGain]

/-- The buying formula `κ * (qA - r) * (p - r)` coincides with the selling formula
`κ * (r - qA) * (r - p)` applicable when `qA < qB`. -/
theorem gentlemansBetMeanGain_eq_selling_form (κ p qA qB : ℝ) :
    gentlemansBetMeanGain κ p qA qB =
      κ * (gentlemansBetPrice qA qB - qA) * (gentlemansBetPrice qA qB - p) := by
  rw [gentlemansBetMeanGain_def]
  ring

/-- The gentleman's bet is zero-sum: the mean gains to agents `A` and `B` sum to zero. -/
theorem gentlemansBetMeanGain_add_swap (κ p qA qB : ℝ) :
    gentlemansBetMeanGain κ p qA qB + gentlemansBetMeanGain κ p qB qA = 0 := by
  rw [gentlemansBetMeanGain_def, gentlemansBetMeanGain_def, gentlemansBetPrice_def,
    gentlemansBetPrice_def]
  ring

/-- Pointwise algebraic identity expressing the mean gain to agent `A` in terms of the difference
of squared estimation errors: `(1 / 4) * κ * ((qB - p) ^ 2 - (qA - p) ^ 2)`. -/
theorem gentlemansBetMeanGain_eq_sub_sq (κ p qA qB : ℝ) :
    gentlemansBetMeanGain κ p qA qB = (1 / 4) * κ * ((qB - p) ^ 2 - (qA - p) ^ 2) := by
  rw [gentlemansBetMeanGain_def, gentlemansBetPrice_def]
  ring

section Probabilistic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_sub_sq_of_memLp {q : Ω → ℝ} (hq : MemLp q 2 P) (p : ℝ) :
    Integrable (fun ω ↦ (q ω - p) ^ 2) P :=
  (hq.sub (memLp_const p)).integrable_sq

/-- Expected mean gain to agent `A` in terms of the mean squared errors of `qB` and `qA` around
the true probability `p`, requiring only square-integrability (neither unbiasedness nor
independence). -/
theorem integral_gentlemansBetMeanGain_eq_mse {qA qB : Ω → ℝ}
    (hqA : MemLp qA 2 P) (hqB : MemLp qB 2 P) (κ p : ℝ) :
    P[fun ω ↦ gentlemansBetMeanGain κ p (qA ω) (qB ω)] =
      (1 / 4) * κ * (P[fun ω ↦ (qB ω - p) ^ 2] - P[fun ω ↦ (qA ω - p) ^ 2]) := by
  have hpoint : (fun ω ↦ gentlemansBetMeanGain κ p (qA ω) (qB ω)) =
      fun ω ↦ ((1 / 4) * κ) * ((qB ω - p) ^ 2 - (qA ω - p) ^ 2) := by
    ext ω
    exact gentlemansBetMeanGain_eq_sub_sq κ p (qA ω) (qB ω)
  rw [hpoint, integral_const_mul,
    integral_sub (integrable_sub_sq_of_memLp hqB p) (integrable_sub_sq_of_memLp hqA p)]

/-- Expected mean gain to agent `A` under unbiased `L²` perceived probabilities `qA` and `qB`:
`E[mean gain to A] = (1 / 4) * κ * (Var[qB] - Var[qA])`, without assuming independence of `qA`
and `qB`. -/
theorem integral_gentlemansBetMeanGain {qA qB : Ω → ℝ}
    (hqA : MemLp qA 2 P) (hqB : MemLp qB 2 P) (κ p : ℝ)
    (hmeanA : P[qA] = p) (hmeanB : P[qB] = p) :
    P[fun ω ↦ gentlemansBetMeanGain κ p (qA ω) (qB ω)] =
      (1 / 4) * κ * (variance qB P - variance qA P) := by
  rw [integral_gentlemansBetMeanGain_eq_mse hqA hqB κ p,
    variance_eq_integral hqB.aemeasurable, variance_eq_integral hqA.aemeasurable,
    hmeanB, hmeanA]

end Probabilistic

/-- Concrete intended-domain witness for `integral_gentlemansBetMeanGain` with strictly dependent
(comonotonic) unbiased Gaussian perceived probabilities `qA x = p + σA * x` and
`qB x = p + σB * x` on `(ℝ, gaussianReal 0 1)`. -/
theorem integral_gentlemansBetMeanGain_dependentGaussian (κ p σA σB : ℝ) :
    (gaussianReal 0 1)[fun x ↦ gentlemansBetMeanGain κ p (p + σA * x) (p + σB * x)] =
      (1 / 4) * κ * (σB ^ 2 - σA ^ 2) := by
  have hId : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hqA : MemLp (fun x : ℝ ↦ p + σA * x) 2 (gaussianReal 0 1) :=
    (memLp_const p).add (hId.const_mul σA)
  have hqB : MemLp (fun x : ℝ ↦ p + σB * x) 2 (gaussianReal 0 1) :=
    (memLp_const p).add (hId.const_mul σB)
  have hIntId : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    hId.integrable one_le_two
  have hmeanA : (gaussianReal 0 1)[fun x : ℝ ↦ p + σA * x] = p := by
    rw [integral_add (integrable_const p) (hIntId.const_mul σA), integral_const,
      integral_const_mul, integral_id_gaussianReal]
    simp
  have hmeanB : (gaussianReal 0 1)[fun x : ℝ ↦ p + σB * x] = p := by
    rw [integral_add (integrable_const p) (hIntId.const_mul σB), integral_const,
      integral_const_mul, integral_id_gaussianReal]
    simp
  rw [integral_gentlemansBetMeanGain hqA hqB κ p hmeanA hmeanB,
    variance_const_add (hId.const_mul σB).aestronglyMeasurable p,
    variance_const_add (hId.const_mul σA).aestronglyMeasurable p,
    variance_const_mul σB (fun x : ℝ ↦ x) (gaussianReal 0 1),
    variance_const_mul σA (fun x : ℝ ↦ x) (gaussianReal 0 1),
    variance_fun_id_gaussianReal]
  simp

end Papers.arxiv_2312_10331
