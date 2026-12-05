module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Bookmaker's Dilemma under Unknown Probabilities

This module formalizes Section 3 (`\label{sec:book}`) of David J. Aldous and F. Thomas Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

A monopoly bookmaker announces a bid price `x₁` and an ask price `x₂ ≥ x₁`. Gamblers hold
perceived probabilities uniformly distributed over `[pGamb - L, pGamb + L]`, buying
`κ * (x - x₂)` contracts when `x > x₂` and selling `κ * (x₁ - x)` contracts when `x < x₁`.
The module derives the closed-form mean gain to the bookmaker from both interval integrals and
expectation against `TauCeti.Probability.uniformMeasure (pGamb - L) (pGamb + L)`, solves the
exact optimization problems for a known true probability `pTrue` and for a spread centered at
`pGamb`, analyzes the allowance principle when the bookmaker observes `pBook = pTrue + ξ` with
symmetric error `ξ` of variance `σ ^ 2`, and derives the biased-gamblers extension `h*(u, r)`.

## Main declarations

* `Papers.«arxiv-2312.10331».bookmakerMeanGain`: closed-form bookmaker mean gain
  `(κ / (4 * L)) * ((x₂ - pTrue) * (pGamb + L - x₂) ^ 2 + (pTrue - x₁) * (x₁ - pGamb + L) ^ 2)`.
* `Papers.«arxiv-2312.10331».bookmakerPayoff`: piecewise gambler-level payoff
  function of the perceived probability `x`.
* `Papers.«arxiv-2312.10331».bookmakerMeanGain_eq_intervalIntegral`: integral
  derivation matching equation `\label{Mbook1}`.
* `Papers.«arxiv-2312.10331».integral_bookmakerPayoff_uniformMeasure`: expectation
  of `bookmakerPayoff` under `TauCeti.Probability.uniformMeasure (pGamb - L) (pGamb + L)`.
* `Papers.«arxiv-2312.10331».bookmakerOptBid` and
  `Papers.«arxiv-2312.10331».bookmakerOptAsk`: optimal bid and ask prices when
  `pTrue` is known (`\label{Mbook0}`), with consistency (`\label{consist1}`), exact value
  (`\label{Mbook2}`), and global optimality on `[pGamb - L, pGamb + L]`.
* `Papers.«arxiv-2312.10331».bookmakerMeanGain_centered_max`: exact value and
  global optimality on `[0, L]` when the spread is centered at `pGamb` (`\label{Mbook3}`).
* `Papers.«arxiv-2312.10331».integral_perceivedSpreadTerm_eq` and
  `Papers.«arxiv-2312.10331».integral_bookmakerMeanGain_symmetric_error`: expected
  gain under a symmetric `L³` bookmaker error `ξ` (`\label{Mbook4}`).
* `Papers.«arxiv-2312.10331».bookmakerOptHalfWidth` and
  `Papers.«arxiv-2312.10331».bookmakerAllowanceFactor`: optimal spread half-width
  `y*` (`\label{Mbook6}`), allowance factor `h(u)` (`\label{Mbook5}`), exact value, optimality,
  and derivative `h'(0) = -1 / 2`.
* `Papers.«arxiv-2312.10331».bookmakerBiasedAllowanceFactor` and
  `Papers.«arxiv-2312.10331».integral_bookmakerMeanGain_biased_symmetric_error`:
  biased-gamblers extension `h*(u, r)` (`\label{Mbook7a}`) and strict monotonicity in `|r|`.
* `Papers.«arxiv-2312.10331».integral_bookmakerMeanGain_asymmetric_le_opt`,
  `Papers.«arxiv-2312.10331».integral_bookmakerMeanGain_gaussianError`, and
  `Papers.«arxiv-2312.10331».integral_bookmakerPayoff_uniformError_witness`:
  asymmetric-spread symmetry reduction, Gaussian witness, and bounded uniform-error witness
  satisfying `\label{consist1}` almost surely.

## Source correspondence

* Section 3 (`\label{sec:book}`), equations `\label{Mbook1}`, `\label{consist1}`,
  `\label{Mbook0}`, `\label{Mbook2}`, `\label{Mbook3}`, `\label{Mbook4}`, `\label{Mbook6}`,
  `\label{Mbook5}`, and `\label{Mbook7a}` of `paper_Nov.tex`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2312_10331

/-! ### Core definitions and integral representation -/

/-- Closed-form mean gain to a bookmaker quoting bid price `x₁` and ask price `x₂` when gamblers'
perceived probabilities are uniform on `[pGamb - L, pGamb + L]`, the true probability is `pTrue`,
and total gambler affluence is `κ`. -/
def bookmakerMeanGain (κ pTrue pGamb L x₁ x₂ : ℝ) : ℝ :=
  (κ / (4 * L)) * ((x₂ - pTrue) * (pGamb + L - x₂) ^ 2 + (pTrue - x₁) * (x₁ - pGamb + L) ^ 2)

theorem bookmakerMeanGain_def (κ pTrue pGamb L x₁ x₂ : ℝ) :
    bookmakerMeanGain κ pTrue pGamb L x₁ x₂ =
      (κ / (4 * L)) *
        ((x₂ - pTrue) * (pGamb + L - x₂) ^ 2 + (pTrue - x₁) * (x₁ - pGamb + L) ^ 2) := rfl

@[simp]
theorem bookmakerMeanGain_zero_kappa (pTrue pGamb L x₁ x₂ : ℝ) :
    bookmakerMeanGain 0 pTrue pGamb L x₁ x₂ = 0 := by
  simp [bookmakerMeanGain]

/-- Bookmaker's mean gain from a gambler whose perceived probability is `x`, given bid `x₁`,
ask `x₂`, true probability `pTrue`, and affluence `κ`. -/
def bookmakerPayoff (κ pTrue x₁ x₂ x : ℝ) : ℝ :=
  if x₂ < x then κ * (x₂ - pTrue) * (x - x₂)
  else if x < x₁ then κ * (pTrue - x₁) * (x₁ - x)
  else 0

theorem bookmakerPayoff_def (κ pTrue x₁ x₂ x : ℝ) :
    bookmakerPayoff κ pTrue x₁ x₂ x =
      if x₂ < x then κ * (x₂ - pTrue) * (x - x₂)
      else if x < x₁ then κ * (pTrue - x₁) * (x₁ - x)
      else 0 := rfl

@[simp]
theorem bookmakerPayoff_of_gt {κ pTrue x₁ x₂ x : ℝ} (hx : x₂ < x) :
    bookmakerPayoff κ pTrue x₁ x₂ x = κ * (x₂ - pTrue) * (x - x₂) := by
  simp [bookmakerPayoff, hx]

@[simp]
theorem bookmakerPayoff_of_lt {κ pTrue x₁ x₂ x : ℝ} (h12 : x₁ ≤ x₂) (hx : x < x₁) :
    bookmakerPayoff κ pTrue x₁ x₂ x = κ * (pTrue - x₁) * (x₁ - x) := by
  have hnot : ¬ x₂ < x := not_lt.mpr (hx.le.trans h12)
  simp [bookmakerPayoff, hnot, hx]

@[simp]
theorem bookmakerPayoff_of_mem_Icc {κ pTrue x₁ x₂ x : ℝ} (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) :
    bookmakerPayoff κ pTrue x₁ x₂ x = 0 := by
  simp [bookmakerPayoff, not_lt.mpr hx₂, not_lt.mpr hx₁]

private lemma intervalIntegral_sub_right (a b : ℝ) :
    ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t ↦ t) a, sub_self, integral_id]
  ring

private lemma intervalIntegral_sub_left (a b : ℝ) :
    ∫ x in a..b, (b - x) = (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t) b, sub_self, integral_id]
  ring

/-- Integral derivation of the bookmaker's mean gain: averaging the linear bet sizes over the
upper interval `[x₂, pGamb + L]` and lower interval `[pGamb - L, x₁]` yields
`bookmakerMeanGain`. -/
theorem bookmakerMeanGain_eq_intervalIntegral {κ pTrue pGamb L x₁ x₂ : ℝ} (hL : 0 < L) :
    κ * (x₂ - pTrue) * (1 / (2 * L)) * (∫ x in x₂..(pGamb + L), (x - x₂)) +
      κ * (pTrue - x₁) * (1 / (2 * L)) * (∫ x in (pGamb - L)..x₁, (x₁ - x)) =
      bookmakerMeanGain κ pTrue pGamb L x₁ x₂ := by
  rw [intervalIntegral_sub_right, intervalIntegral_sub_left, bookmakerMeanGain_def]
  have hL0 : L ≠ 0 := hL.ne'
  field_simp
  ring

private lemma intervalIntegrable_of_ae_eq {a b : ℝ} {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x) :
    IntervalIntegrable f volume a b := by
  refine hg.congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae] with x hx using hx.symm

/-- Expectation of the piecewise gambler payoff `bookmakerPayoff` against the uniform probability
measure `TauCeti.Probability.uniformMeasure (pGamb - L) (pGamb + L)` equals
`bookmakerMeanGain` whenever `[x₁, x₂] ⊆ [pGamb - L, pGamb + L]`. -/
theorem integral_bookmakerPayoff_uniformMeasure {κ pTrue pGamb L x₁ x₂ : ℝ}
    (hL : 0 < L) (hx₁ : pGamb - L ≤ x₁) (h12 : x₁ ≤ x₂) (hx₂ : x₂ ≤ pGamb + L) :
    ∫ x, bookmakerPayoff κ pTrue x₁ x₂ x ∂TauCeti.Probability.uniformMeasure (pGamb - L)
        (pGamb + L) =
      bookmakerMeanGain κ pTrue pGamb L x₁ x₂ := by
  have hab : pGamb - L ≤ pGamb + L := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure hab, smul_eq_mul]
  have hae1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (pGamb - L) x₁ →
      bookmakerPayoff κ pTrue x₁ x₂ x = κ * (pTrue - x₁) * (x₁ - x) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₁)] with x hx hmem
    rw [Set.uIoc_of_le hx₁] at hmem
    exact bookmakerPayoff_of_lt h12 (lt_of_le_of_ne hmem.2 hx)
  have hae2 : ∀ᵐ x ∂volume, x ∈ Set.uIoc x₁ x₂ →
      bookmakerPayoff κ pTrue x₁ x₂ x = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₂)] with x hx hmem
    rw [Set.uIoc_of_le h12] at hmem
    exact bookmakerPayoff_of_mem_Icc hmem.1.le (lt_of_le_of_ne hmem.2 hx).le
  have hae3 : ∀ᵐ x ∂volume, x ∈ Set.uIoc x₂ (pGamb + L) →
      bookmakerPayoff κ pTrue x₁ x₂ x = κ * (x₂ - pTrue) * (x - x₂) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (pGamb + L))] with x _ hmem
    rw [Set.uIoc_of_le hx₂] at hmem
    exact bookmakerPayoff_of_gt hmem.1
  have hg1 : Continuous (fun x : ℝ ↦ κ * (pTrue - x₁) * (x₁ - x)) := by fun_prop
  have hg3 : Continuous (fun x : ℝ ↦ κ * (x₂ - pTrue) * (x - x₂)) := by fun_prop
  have hint1 : IntervalIntegrable (bookmakerPayoff κ pTrue x₁ x₂) volume (pGamb - L) x₁ :=
    intervalIntegrable_of_ae_eq (hg1.intervalIntegrable (pGamb - L) x₁) hae1
  have hint2 : IntervalIntegrable (bookmakerPayoff κ pTrue x₁ x₂) volume x₁ x₂ :=
    intervalIntegrable_of_ae_eq (intervalIntegrable_const (c := (0 : ℝ))) hae2
  have hint3 : IntervalIntegrable (bookmakerPayoff κ pTrue x₁ x₂) volume x₂ (pGamb + L) :=
    intervalIntegrable_of_ae_eq (hg3.intervalIntegrable x₂ (pGamb + L)) hae3
  have hsplit : ∫ x in (pGamb - L)..(pGamb + L), bookmakerPayoff κ pTrue x₁ x₂ x =
      (∫ x in (pGamb - L)..x₁, bookmakerPayoff κ pTrue x₁ x₂ x) +
        (∫ x in x₁..x₂, bookmakerPayoff κ pTrue x₁ x₂ x) +
        (∫ x in x₂..(pGamb + L), bookmakerPayoff κ pTrue x₁ x₂ x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsplit, intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sub_left, intervalIntegral_sub_right, bookmakerMeanGain_def]
  have hL0 : L ≠ 0 := hL.ne'
  have h2L : pGamb + L - (pGamb - L) = 2 * L := by ring
  rw [h2L]
  field_simp
  ring

/-! ### Case 1: Known true probability -/

/-- Optimal bookmaker bid price when the true probability `pTrue` is known:
`(2 / 3) * pTrue + (1 / 3) * (pGamb - L)`. -/
def bookmakerOptBid (pTrue pGamb L : ℝ) : ℝ :=
  (2 / 3) * pTrue + (1 / 3) * (pGamb - L)

theorem bookmakerOptBid_def (pTrue pGamb L : ℝ) :
    bookmakerOptBid pTrue pGamb L = (2 / 3) * pTrue + (1 / 3) * (pGamb - L) := rfl

/-- Optimal bookmaker ask price when the true probability `pTrue` is known:
`(2 / 3) * pTrue + (1 / 3) * (pGamb + L)`. -/
def bookmakerOptAsk (pTrue pGamb L : ℝ) : ℝ :=
  (2 / 3) * pTrue + (1 / 3) * (pGamb + L)

theorem bookmakerOptAsk_def (pTrue pGamb L : ℝ) :
    bookmakerOptAsk pTrue pGamb L = (2 / 3) * pTrue + (1 / 3) * (pGamb + L) := rfl

/-- Consistency of the optimal spread interval `[bookmakerOptBid, bookmakerOptAsk]`:
when `0 < L` and `pTrue ∈ [pGamb - L, pGamb + L]`, the optimal spread lies inside
`[pGamb - L, pGamb + L]` with `bookmakerOptBid ≤ bookmakerOptAsk`. -/
theorem bookmakerOptBid_le_bookmakerOptAsk_and_mem_Icc {pTrue pGamb L : ℝ}
    (hL : 0 < L) (hp : pTrue ∈ Set.Icc (pGamb - L) (pGamb + L)) :
    pGamb - L ≤ bookmakerOptBid pTrue pGamb L ∧
      bookmakerOptBid pTrue pGamb L ≤ bookmakerOptAsk pTrue pGamb L ∧
      bookmakerOptAsk pTrue pGamb L ≤ pGamb + L := by
  rw [bookmakerOptBid_def, bookmakerOptAsk_def]
  rcases hp with ⟨hp1, hp2⟩
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact mean gain to the bookmaker under the known-`pTrue` optimal spread:
`(2 * κ / 27) * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2)`. -/
theorem bookmakerMeanGain_opt {κ pTrue pGamb L : ℝ} (hL : L ≠ 0) :
    bookmakerMeanGain κ pTrue pGamb L
      (bookmakerOptBid pTrue pGamb L) (bookmakerOptAsk pTrue pGamb L) =
      (2 * κ / 27) * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2) := by
  rw [bookmakerMeanGain_def, bookmakerOptBid_def, bookmakerOptAsk_def]
  field_simp
  ring

private lemma cubic_max_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (a - t) * t ^ 2 ≤ (4 / 27) * a ^ 3 := by
  have hident : 4 * a ^ 3 - 27 * ((a - t) * t ^ 2) = (a + 3 * t) * (2 * a - 3 * t) ^ 2 := by
    ring
  have hnn : 0 ≤ (a + 3 * t) * (2 * a - 3 * t) ^ 2 := by positivity
  linarith

/-- Global optimality of `(bookmakerOptBid, bookmakerOptAsk)` over all spread intervals
`[x₁, x₂] ⊆ [pGamb - L, pGamb + L]` when `0 ≤ κ`, `0 < L`, and
`pTrue ∈ [pGamb - L, pGamb + L]`. -/
theorem bookmakerMeanGain_le_opt {κ pTrue pGamb L x₁ x₂ : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 < L) (hp : pTrue ∈ Set.Icc (pGamb - L) (pGamb + L))
    (hx₁ : x₁ ∈ Set.Icc (pGamb - L) (pGamb + L))
    (hx₂ : x₂ ∈ Set.Icc (pGamb - L) (pGamb + L)) :
    bookmakerMeanGain κ pTrue pGamb L x₁ x₂ ≤
      bookmakerMeanGain κ pTrue pGamb L
        (bookmakerOptBid pTrue pGamb L) (bookmakerOptAsk pTrue pGamb L) := by
  rw [bookmakerMeanGain_opt hL.ne', bookmakerMeanGain_def]
  have ha2 : 0 ≤ pGamb + L - pTrue := by linarith [hp.2]
  have ht2 : 0 ≤ pGamb + L - x₂ := by linarith [hx₂.2]
  have ha1 : 0 ≤ pTrue - (pGamb - L) := by linarith [hp.1]
  have ht1 : 0 ≤ x₁ - pGamb + L := by linarith [hx₁.1]
  have h2 : (x₂ - pTrue) * (pGamb + L - x₂) ^ 2 ≤ (4 / 27) * (pGamb + L - pTrue) ^ 3 := by
    have hsub : x₂ - pTrue = (pGamb + L - pTrue) - (pGamb + L - x₂) := by ring
    rw [hsub]
    exact cubic_max_bound ha2 ht2
  have h1 : (pTrue - x₁) * (x₁ - pGamb + L) ^ 2 ≤ (4 / 27) * (pTrue - (pGamb - L)) ^ 3 := by
    have hsub : pTrue - x₁ = (pTrue - (pGamb - L)) - (x₁ - pGamb + L) := by ring
    rw [hsub]
    exact cubic_max_bound ha1 ht1
  have hsum : (x₂ - pTrue) * (pGamb + L - x₂) ^ 2 + (pTrue - x₁) * (x₁ - pGamb + L) ^ 2 ≤
      (8 / 27) * L * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2) := by
    have halg : (4 / 27) * (pGamb + L - pTrue) ^ 3 + (4 / 27) * (pTrue - (pGamb - L)) ^ 3 =
        (8 / 27) * L * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2) := by ring
    linarith
  have hpref : 0 ≤ κ / (4 * L) := by positivity
  calc
    κ / (4 * L) *
        ((x₂ - pTrue) * (pGamb + L - x₂) ^ 2 + (pTrue - x₁) * (x₁ - pGamb + L) ^ 2)
      ≤ κ / (4 * L) * ((8 / 27) * L * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hpref
    _ = 2 * κ / 27 * (L ^ 2 + 3 * (pGamb - pTrue) ^ 2) := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring

/-! ### Case 2: Spread centered at the gamblers' consensus `pGamb` -/

/-- When the bookmaker centers the spread symmetrically at `pGamb`, i.e.,
`[x₁, x₂] = [pGamb - x, pGamb + x]`, the mean gain simplifies to `(κ / (2 * L)) * x * (L - x) ^ 2`,
independent of `pTrue`. -/
theorem bookmakerMeanGain_centered {κ pTrue pGamb L x : ℝ} (hL : L ≠ 0) :
    bookmakerMeanGain κ pTrue pGamb L (pGamb - x) (pGamb + x) =
      (κ / (2 * L)) * x * (L - x) ^ 2 := by
  rw [bookmakerMeanGain_def]
  field_simp
  ring

/-- Value of the `pGamb`-centered bookmaker mean gain at the optimal half-width `x = L / 3`:
`(2 * κ / 27) * L ^ 2`. -/
theorem bookmakerMeanGain_centered_opt {κ pTrue pGamb L : ℝ} (hL : L ≠ 0) :
    bookmakerMeanGain κ pTrue pGamb L (pGamb - L / 3) (pGamb + L / 3) =
      (2 * κ / 27) * L ^ 2 := by
  rw [bookmakerMeanGain_centered hL]
  field_simp
  ring

/-- Global optimality of `x = L / 3` over `x ∈ [0, L]` for the spread centered at `pGamb`. -/
theorem bookmakerMeanGain_centered_max {κ pTrue pGamb L x : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 < L) (hx : x ∈ Set.Icc 0 L) :
    bookmakerMeanGain κ pTrue pGamb L (pGamb - x) (pGamb + x) ≤
      bookmakerMeanGain κ pTrue pGamb L (pGamb - L / 3) (pGamb + L / 3) := by
  rw [bookmakerMeanGain_centered hL.ne', bookmakerMeanGain_centered_opt hL.ne']
  have hcubic : x * (L - x) ^ 2 ≤ (4 / 27) * L ^ 3 := by
    have hsub : x = L - (L - x) := by ring
    have ht : 0 ≤ L - x := by linarith [hx.2]
    rw [hsub]
    simpa [sub_sub_cancel] using cubic_max_bound hL.le ht
  have hpref : 0 ≤ κ / (2 * L) := by positivity
  calc
    κ / (2 * L) * x * (L - x) ^ 2 = κ / (2 * L) * (x * (L - x) ^ 2) := by ring
    _ ≤ κ / (2 * L) * ((4 / 27) * L ^ 3) := mul_le_mul_of_nonneg_left hcubic hpref
    _ = 2 * κ / 27 * L ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
      ring

/-! ### Section 3.1: Bookmaker's perceived probability and the allowance principle -/

section SymmetricErrorMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A real random variable with a symmetric (negation-invariant) law has expectation `0`. -/
theorem integral_eq_zero_of_isNegInvariant {ξ : Ω → ℝ}
    (hξm : AEMeasurable ξ P) [(P.map ξ).IsNegInvariant] :
    P[ξ] = 0 := by
  have hmap : ∫ x, x ∂(P.map ξ) = P[ξ] :=
    integral_map hξm aestronglyMeasurable_id
  rw [← hmap]
  exact MeasureTheory.integral_eq_zero_of_odd (fun x ↦ rfl)

/-- A real random variable with a symmetric (negation-invariant) law has third moment `0`. -/
theorem integral_cube_eq_zero_of_isNegInvariant {ξ : Ω → ℝ}
    (hξm : AEMeasurable ξ P) [(P.map ξ).IsNegInvariant] :
    P[fun ω ↦ ξ ω ^ 3] = 0 := by
  have hmap : ∫ x, x ^ 3 ∂(P.map ξ) = P[fun ω ↦ ξ ω ^ 3] :=
    integral_map hξm (continuous_pow 3).aestronglyMeasurable
  rw [← hmap]
  exact MeasureTheory.integral_eq_zero_of_odd (fun x ↦ by ring)

private lemma integrable_pow_three_of_memLp {ξ : Ω → ℝ} (hξ : MemLp ξ 3 P) :
    Integrable (fun ω ↦ ξ ω ^ 3) P := by
  have hnorm : Integrable (fun ω ↦ ‖ξ ω‖ ^ 3) P := by
    simpa using hξ.integrable_norm_pow (by norm_num)
  refine hnorm.mono' (hξ.aestronglyMeasurable.pow 3) (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [norm_pow]

end SymmetricErrorMoments

section SymmetricError

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_of_memLp_three {ξ : Ω → ℝ} (hξ : MemLp ξ 3 P) : Integrable ξ P :=
  hξ.integrable (by norm_num)

private lemma integrable_sq_of_memLp_three {ξ : Ω → ℝ} (hξ : MemLp ξ 3 P) :
    Integrable (fun ω ↦ ξ ω ^ 2) P :=
  (hξ.mono_exponent (by norm_num)).integrable_sq

private lemma integral_cubic_poly_symmetric {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant] (c₀ c₁ c₂ c₃ : ℝ) :
    P[fun ω ↦ c₀ + c₁ * ξ ω + c₂ * ξ ω ^ 2 + c₃ * ξ ω ^ 3] =
      c₀ + c₂ * variance ξ P := by
  have h0 : Integrable (fun _ : Ω ↦ c₀) P := integrable_const c₀
  have h1 : Integrable (fun ω ↦ c₁ * ξ ω) P := (integrable_of_memLp_three hξ).const_mul c₁
  have h2 : Integrable (fun ω ↦ c₂ * ξ ω ^ 2) P := (integrable_sq_of_memLp_three hξ).const_mul c₂
  have h3 : Integrable (fun ω ↦ c₃ * ξ ω ^ 3) P := (integrable_pow_three_of_memLp hξ).const_mul c₃
  have hmean : P[ξ] = 0 := integral_eq_zero_of_isNegInvariant hξ.aemeasurable
  have hcube : P[fun ω ↦ ξ ω ^ 3] = 0 := integral_cube_eq_zero_of_isNegInvariant hξ.aemeasurable
  have hvar : P[fun ω ↦ ξ ω ^ 2] = variance ξ P :=
    (variance_of_integral_eq_zero hξ.aemeasurable hmean).symm
  have hadd1 : P[fun ω ↦ (c₀ + c₁ * ξ ω + c₂ * ξ ω ^ 2) + c₃ * ξ ω ^ 3] =
      P[fun ω ↦ c₀ + c₁ * ξ ω + c₂ * ξ ω ^ 2] + P[fun ω ↦ c₃ * ξ ω ^ 3] :=
    integral_add ((h0.add h1).add h2) h3
  have hadd2 : P[fun ω ↦ (c₀ + c₁ * ξ ω) + c₂ * ξ ω ^ 2] =
      P[fun ω ↦ c₀ + c₁ * ξ ω] + P[fun ω ↦ c₂ * ξ ω ^ 2] :=
    integral_add (h0.add h1) h2
  have hadd3 : P[fun ω ↦ c₀ + c₁ * ξ ω] = P[fun _ ↦ c₀] + P[fun ω ↦ c₁ * ξ ω] :=
    integral_add h0 h1
  rw [hadd1, hadd2, hadd3, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, hmean, hcube, hvar]
  simp

/-- Expected value of the upper spread cubic term `(y + ξ) * (L - y - ξ) ^ 2` for a symmetric
`L³` error `ξ`: `y * (L - y) ^ 2 + (3 * y - 2 * L) * Var[ξ]`. -/
theorem integral_perceivedSpreadTerm_eq {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant] (L y : ℝ) :
    P[fun ω ↦ (y + ξ ω) * (L - y - ξ ω) ^ 2] =
      y * (L - y) ^ 2 + (3 * y - 2 * L) * variance ξ P := by
  have hexp : (fun ω ↦ (y + ξ ω) * (L - y - ξ ω) ^ 2) =
      fun ω ↦ y * (L - y) ^ 2 + ((L - y) ^ 2 - 2 * y * (L - y)) * ξ ω +
        (3 * y - 2 * L) * ξ ω ^ 2 + 1 * ξ ω ^ 3 := by
    ext ω
    ring
  rw [hexp]
  exact integral_cubic_poly_symmetric hξ _ _ _ _

/-- Symmetric counterpart of `integral_perceivedSpreadTerm_eq` for the lower spread cubic term
`(y - ξ) * (L - y + ξ) ^ 2`. -/
theorem integral_perceivedSpreadTerm_neg_eq {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant] (L y : ℝ) :
    P[fun ω ↦ (y - ξ ω) * (L - y + ξ ω) ^ 2] =
      y * (L - y) ^ 2 + (3 * y - 2 * L) * variance ξ P := by
  have hexp : (fun ω ↦ (y - ξ ω) * (L - y + ξ ω) ^ 2) =
      fun ω ↦ y * (L - y) ^ 2 + (2 * y * (L - y) - (L - y) ^ 2) * ξ ω +
        (3 * y - 2 * L) * ξ ω ^ 2 + (-1) * ξ ω ^ 3 := by
    ext ω
    ring
  rw [hexp]
  exact integral_cubic_poly_symmetric hξ _ _ _ _

/-- Expected bookmaker mean gain when `pGamb = pTrue` and the bookmaker sets the symmetric spread
`[pBook - y, pBook + y]` around `pBook = pTrue + ξ` with symmetric `L³` error `ξ`. -/
theorem integral_bookmakerMeanGain_symmetric_error {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant] {κ pTrue L : ℝ} (hL : L ≠ 0) (y : ℝ) :
    P[fun ω ↦ bookmakerMeanGain κ pTrue pTrue L (pTrue + ξ ω - y) (pTrue + ξ ω + y)] =
      (κ / (2 * L)) * (y * (L - y) ^ 2 + (3 * y - 2 * L) * variance ξ P) := by
  have hpoint : (fun ω ↦ bookmakerMeanGain κ pTrue pTrue L (pTrue + ξ ω - y) (pTrue + ξ ω + y)) =
      fun ω ↦ (κ / (2 * L)) *
        (y * (L - y) ^ 2 + 0 * ξ ω + (3 * y - 2 * L) * ξ ω ^ 2 + 0 * ξ ω ^ 3) := by
    ext ω
    rw [bookmakerMeanGain_def]
    field_simp
    ring
  rw [hpoint, integral_const_mul, integral_cubic_poly_symmetric hξ]

end SymmetricError

/-! ### Optimal allowance half-width `y*` and allowance factor `h(u)` -/

/-- Optimal spread half-width `y* = (1 / 3) * (2 - sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L` for a
bookmaker with error standard deviation `σ ≤ L / 3` against unbiased gamblers on
`[pTrue - L, pTrue + L]`. -/
def bookmakerOptHalfWidth (L σ : ℝ) : ℝ :=
  (1 / 3) * (2 - Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L

theorem bookmakerOptHalfWidth_def (L σ : ℝ) :
    bookmakerOptHalfWidth L σ = (1 / 3) * (2 - Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L := rfl

/-- Upper stationary root `y_+ = (1 / 3) * (2 + sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L` of the
allowance-principle cubic objective `y ↦ y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2`. -/
def bookmakerUpperCriticalHalfWidth (L σ : ℝ) : ℝ :=
  (1 / 3) * (2 + Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L

theorem bookmakerUpperCriticalHalfWidth_def (L σ : ℝ) :
    bookmakerUpperCriticalHalfWidth L σ =
      (1 / 3) * (2 + Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L := rfl

/-- Dimensionless allowance factor `h(u) = (1 / 27) * (1 + (1 - 9 * u) ^ (3 / 2))` scaling the
bookmaker's optimal expected gain as `κ * h(σ ^ 2 / L ^ 2) * L ^ 2`. -/
def bookmakerAllowanceFactor (u : ℝ) : ℝ :=
  (1 / 27) * (1 + (1 - 9 * u) ^ ((3 : ℝ) / 2))

theorem bookmakerAllowanceFactor_def (u : ℝ) :
    bookmakerAllowanceFactor u = (1 / 27) * (1 + (1 - 9 * u) ^ ((3 : ℝ) / 2)) := rfl

@[simp]
theorem bookmakerAllowanceFactor_zero : bookmakerAllowanceFactor 0 = 2 / 27 := by
  rw [bookmakerAllowanceFactor_def]
  norm_num

@[simp]
theorem bookmakerOptHalfWidth_zero (L : ℝ) : bookmakerOptHalfWidth L 0 = L / 3 := by
  rw [bookmakerOptHalfWidth_def]
  norm_num
  ring

private lemma discr_nonneg {L σ : ℝ} (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) :
    0 ≤ 1 - 9 * σ ^ 2 / L ^ 2 := by
  have hsq : 9 * σ ^ 2 ≤ L ^ 2 := by nlinarith
  have hdiv : 9 * σ ^ 2 / L ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hL)).mpr hsq
  linarith

private lemma discr_le_one {L σ : ℝ} : 1 - 9 * σ ^ 2 / L ^ 2 ≤ 1 := by
  have hnn : 0 ≤ 9 * σ ^ 2 / L ^ 2 := by positivity
  linarith

private lemma rpow_three_halves_eq_mul_sqrt {d : ℝ} (hd : 0 ≤ d) :
    d ^ ((3 : ℝ) / 2) = d * Real.sqrt d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hd (by norm_num)]
  norm_num

/-- Under `0 < L` and `0 ≤ σ ≤ L / 3`, the optimal half-width `y*` lies in `[L / 3, 2 * L / 3]`. -/
theorem bookmakerOptHalfWidth_mem_Icc {L σ : ℝ} (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) :
    bookmakerOptHalfWidth L σ ∈ Set.Icc (L / 3) (2 * L / 3) := by
  rw [bookmakerOptHalfWidth_def]
  have hd0 : 0 ≤ 1 - 9 * σ ^ 2 / L ^ 2 := discr_nonneg hL hσ0 hσ
  have hsqrt0 : 0 ≤ Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact discr_le_one
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `0 < L`, the optimal half-width `y*` is at most `2 * L / 3` and the upper stationary root
`y_+` is at least `2 * L / 3`. -/
theorem bookmakerOptHalfWidth_le_upperCritical {L σ : ℝ} (hL : 0 < L) :
    bookmakerOptHalfWidth L σ ≤ 2 * L / 3 ∧
      2 * L / 3 ≤ bookmakerUpperCriticalHalfWidth L σ := by
  rw [bookmakerOptHalfWidth_def, bookmakerUpperCriticalHalfWidth_def]
  have hsqrt0 : 0 ≤ Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact value of the allowance-principle cubic objective
`y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2` at `y = bookmakerOptHalfWidth L σ`. -/
theorem perceivedSpreadObjective_opt {L σ : ℝ} (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) :
    bookmakerOptHalfWidth L σ * (L - bookmakerOptHalfWidth L σ) ^ 2 +
        (3 * bookmakerOptHalfWidth L σ - 2 * L) * σ ^ 2 =
      (2 / 27) * (1 + (1 - 9 * σ ^ 2 / L ^ 2) ^ ((3 : ℝ) / 2)) * L ^ 3 := by
  set d : ℝ := 1 - 9 * σ ^ 2 / L ^ 2
  set s : ℝ := Real.sqrt d
  have hd : 0 ≤ d := discr_nonneg hL hσ0 hσ
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd
  have hσ2 : σ ^ 2 = (1 - d) * L ^ 2 / 9 := by
    have hL0 : L ≠ 0 := hL.ne'
    dsimp only [d]
    field_simp
    ring
  rw [bookmakerOptHalfWidth_def, rpow_three_halves_eq_mul_sqrt hd]
  change ((1 / 3) * (2 - s) * L) * (L - (1 / 3) * (2 - s) * L) ^ 2 +
      (3 * ((1 / 3) * (2 - s) * L) - 2 * L) * σ ^ 2 =
    (2 / 27) * (1 + d * s) * L ^ 3
  rw [hσ2]
  have hdiff : ((1 / 3) * (2 - s) * L) * (L - (1 / 3) * (2 - s) * L) ^ 2 +
        (3 * ((1 / 3) * (2 - s) * L) - 2 * L) * ((1 - d) * L ^ 2 / 9) -
        (2 / 27) * (1 + d * s) * L ^ 3 =
      (1 / 27) * L ^ 3 * s * (d - s ^ 2) := by
    ring
  rw [hs2, sub_self, mul_zero] at hdiff
  linarith

/-- Derivative of the allowance-principle cubic objective
`y ↦ y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2` factored in terms of `y*` and `y_+`:
`3 * (y - y*) * (y - y_+)`. -/
theorem hasDerivAt_perceivedSpreadObjective {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) (y : ℝ) :
    HasDerivAt (fun t ↦ t * (L - t) ^ 2 + (3 * t - 2 * L) * σ ^ 2)
      (3 * (y - bookmakerOptHalfWidth L σ) * (y - bookmakerUpperCriticalHalfWidth L σ)) y := by
  have hd : 0 ≤ 1 - 9 * σ ^ 2 / L ^ 2 := discr_nonneg hL hσ0 hσ
  have h1 : HasDerivAt (fun t ↦ L - t) (0 - 1) y := (hasDerivAt_const y L).sub (hasDerivAt_id y)
  have h2 : HasDerivAt (fun t ↦ (L - t) ^ 2) (2 * (L - y) ^ (2 - 1) * (0 - 1)) y :=
    h1.pow 2
  have h3 : HasDerivAt (fun t ↦ t * (L - t) ^ 2)
      (1 * (L - y) ^ 2 + y * (2 * (L - y) ^ (2 - 1) * (0 - 1))) y :=
    (hasDerivAt_id y).mul h2
  have h4 : HasDerivAt (fun t ↦ (3 * t - 2 * L) * σ ^ 2) ((3 * 1 - 0) * σ ^ 2) y :=
    (((hasDerivAt_id y).const_mul 3).sub (hasDerivAt_const y (2 * L))).mul_const (σ ^ 2)
  refine (h3.add h4).congr_deriv ?_
  rw [bookmakerOptHalfWidth_def, bookmakerUpperCriticalHalfWidth_def]
  have hs2 : Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) ^ 2 = 1 - 9 * σ ^ 2 / L ^ 2 := Real.sq_sqrt hd
  have hL0 : L ≠ 0 := hL.ne'
  have hfactor : 3 * (y - 1 / 3 * (2 - Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L) *
      (y - 1 / 3 * (2 + Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2)) * L) =
      3 * y ^ 2 - 4 * L * y + (4 / 3 - 1 / 3 * Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) ^ 2) * L ^ 2 := by
    ring
  rw [hfactor, hs2]
  field_simp
  ring

/-- The critical points of `t ↦ t * (L - t) ^ 2 + (3 * t - 2 * L) * σ ^ 2` are precisely `y*` and
`y_+`; in particular, `y*` is the unique critical point in `[0, y_+)` when `σ < L / 3` (and in
`[0, 2 * L / 3]` for all `0 ≤ σ ≤ L / 3`). -/
theorem perceivedSpreadObjective_deriv_eq_zero_iff {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) (y : ℝ) :
    deriv (fun t ↦ t * (L - t) ^ 2 + (3 * t - 2 * L) * σ ^ 2) y = 0 ↔
      y = bookmakerOptHalfWidth L σ ∨ y = bookmakerUpperCriticalHalfWidth L σ := by
  rw [(hasDerivAt_perceivedSpreadObjective hL hσ0 hσ y).deriv]
  simp [sub_eq_zero]

private lemma perceivedSpreadObjective_sub_opt_eq {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) (y : ℝ) :
    (bookmakerOptHalfWidth L σ * (L - bookmakerOptHalfWidth L σ) ^ 2 +
        (3 * bookmakerOptHalfWidth L σ - 2 * L) * σ ^ 2) -
      (y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2) =
      (y - bookmakerOptHalfWidth L σ) ^ 2 *
        (bookmakerUpperCriticalHalfWidth L σ - y +
          (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2) := by
  set d : ℝ := 1 - 9 * σ ^ 2 / L ^ 2
  set s : ℝ := Real.sqrt d
  have hd : 0 ≤ d := discr_nonneg hL hσ0 hσ
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd
  have hσ2 : σ ^ 2 = (1 - d) * L ^ 2 / 9 := by
    have hL0 : L ≠ 0 := hL.ne'
    dsimp only [d]
    field_simp
    ring
  rw [bookmakerOptHalfWidth_def, bookmakerUpperCriticalHalfWidth_def]
  change ((1 / 3) * (2 - s) * L * (L - (1 / 3) * (2 - s) * L) ^ 2 +
      (3 * ((1 / 3) * (2 - s) * L) - 2 * L) * σ ^ 2) -
      (y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2) =
    (y - (1 / 3) * (2 - s) * L) ^ 2 *
      ((1 / 3) * (2 + s) * L - y +
        ((1 / 3) * (2 + s) * L - (1 / 3) * (2 - s) * L) / 2)
  rw [hσ2]
  have hdiff :
      (((1 / 3) * (2 - s) * L * (L - (1 / 3) * (2 - s) * L) ^ 2 +
        (3 * ((1 / 3) * (2 - s) * L) - 2 * L) * ((1 - d) * L ^ 2 / 9)) -
        (y * (L - y) ^ 2 + (3 * y - 2 * L) * ((1 - d) * L ^ 2 / 9))) -
      (y - (1 / 3) * (2 - s) * L) ^ 2 *
        ((1 / 3) * (2 + s) * L - y +
          ((1 / 3) * (2 + s) * L - (1 / 3) * (2 - s) * L) / 2) =
      (1 / 9) * L ^ 2 * (3 * y - (2 - s) * L) * (d - s ^ 2) := by
    ring
  rw [hs2, sub_self, mul_zero] at hdiff
  linarith

/-- On `[0, y_+]`, `y* = bookmakerOptHalfWidth L σ` maximizes the allowance-principle cubic
objective `y ↦ y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2`. -/
theorem perceivedSpreadObjective_le_opt {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (bookmakerUpperCriticalHalfWidth L σ)) :
    y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2 ≤
      bookmakerOptHalfWidth L σ * (L - bookmakerOptHalfWidth L σ) ^ 2 +
        (3 * bookmakerOptHalfWidth L σ - 2 * L) * σ ^ 2 := by
  have hsub := perceivedSpreadObjective_sub_opt_eq hL hσ0 hσ y
  have hord := bookmakerOptHalfWidth_le_upperCritical (σ := σ) hL
  have hnn : 0 ≤ (y - bookmakerOptHalfWidth L σ) ^ 2 *
      (bookmakerUpperCriticalHalfWidth L σ - y +
        (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2) := by
    have h1 : 0 ≤ (y - bookmakerOptHalfWidth L σ) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ bookmakerUpperCriticalHalfWidth L σ - y := sub_nonneg.mpr hy.2
    have h3 : 0 ≤ (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2 := by
      linarith [hord.1, hord.2]
    nlinarith
  linarith

/-- When `σ < L / 3`, `y*` is a strict maximizer on `[0, y_+]`: any `y ∈ [0, y_+]` with `y ≠ y*`
achieves a strictly smaller value. -/
theorem perceivedSpreadObjective_lt_opt {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ < L / 3)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (bookmakerUpperCriticalHalfWidth L σ))
    (hne : y ≠ bookmakerOptHalfWidth L σ) :
    y * (L - y) ^ 2 + (3 * y - 2 * L) * σ ^ 2 <
      bookmakerOptHalfWidth L σ * (L - bookmakerOptHalfWidth L σ) ^ 2 +
        (3 * bookmakerOptHalfWidth L σ - 2 * L) * σ ^ 2 := by
  have hsub := perceivedSpreadObjective_sub_opt_eq hL hσ0 hσ.le y
  have hdpos : 0 < 1 - 9 * σ ^ 2 / L ^ 2 := by
    have hsq : 9 * σ ^ 2 < L ^ 2 := by nlinarith
    have hdiv : 9 * σ ^ 2 / L ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hL)).mpr hsq
    linarith
  have hspos : 0 < Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) := Real.sqrt_pos.mpr hdpos
  have hgap : 0 < (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2 := by
    rw [bookmakerUpperCriticalHalfWidth_def, bookmakerOptHalfWidth_def]
    nlinarith
  have h1 : 0 < (y - bookmakerOptHalfWidth L σ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h2 : 0 < bookmakerUpperCriticalHalfWidth L σ - y +
      (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2 := by
    linarith [hy.2, hgap]
  have hpos : 0 < (y - bookmakerOptHalfWidth L σ) ^ 2 *
      (bookmakerUpperCriticalHalfWidth L σ - y +
        (bookmakerUpperCriticalHalfWidth L σ - bookmakerOptHalfWidth L σ) / 2) :=
    mul_pos h1 h2
  linarith

/-- When `σ < L / 3`, `y*` is a local maximizer of the allowance-principle cubic objective
(`IsLocalMax`). -/
theorem isLocalMax_perceivedSpreadObjective_opt {L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ < L / 3) :
    IsLocalMax (fun t ↦ t * (L - t) ^ 2 + (3 * t - 2 * L) * σ ^ 2)
      (bookmakerOptHalfWidth L σ) := by
  have hmem := bookmakerOptHalfWidth_mem_Icc hL hσ0 hσ.le
  have hdpos : 0 < 1 - 9 * σ ^ 2 / L ^ 2 := by
    have hsq : 9 * σ ^ 2 < L ^ 2 := by nlinarith
    have hdiv : 9 * σ ^ 2 / L ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hL)).mpr hsq
    linarith
  have hspos : 0 < Real.sqrt (1 - 9 * σ ^ 2 / L ^ 2) := Real.sqrt_pos.mpr hdpos
  have hy_pos : 0 < bookmakerOptHalfWidth L σ := by linarith [hmem.1]
  have hy_lt : bookmakerOptHalfWidth L σ < bookmakerUpperCriticalHalfWidth L σ := by
    rw [bookmakerOptHalfWidth_def, bookmakerUpperCriticalHalfWidth_def]
    nlinarith
  have hnhds : Set.Ioo 0 (bookmakerUpperCriticalHalfWidth L σ) ∈
      nhds (bookmakerOptHalfWidth L σ) :=
    Ioo_mem_nhds hy_pos hy_lt
  refine Filter.mem_of_superset hnhds fun y hy ↦ ?_
  exact perceivedSpreadObjective_le_opt hL hσ0 hσ.le ⟨hy.1.le, hy.2.le⟩

/-- Expected bookmaker mean gain at the optimal allowance half-width `y*` under symmetric `L³`
error `ξ` with variance `σ ^ 2`: `κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2`. -/
theorem integral_bookmakerMeanGain_opt_allowance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant]
    {κ pTrue L σ : ℝ} (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3)
    (hvar : variance ξ P = σ ^ 2) :
    P[fun ω ↦ bookmakerMeanGain κ pTrue pTrue L
        (pTrue + ξ ω - bookmakerOptHalfWidth L σ)
        (pTrue + ξ ω + bookmakerOptHalfWidth L σ)] =
      κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2 := by
  rw [integral_bookmakerMeanGain_symmetric_error hξ hL.ne', hvar,
    perceivedSpreadObjective_opt hL hσ0 hσ, bookmakerAllowanceFactor_def]
  have hL0 : L ≠ 0 := hL.ne'
  field_simp

/-- Derivative of the allowance factor `h(u)` at `u = 0` is `-1 / 2` (in particular strictly
negative, reflecting the `O(σ ^ 2)` error-squared penalty for small `σ`). -/
theorem hasDerivAt_bookmakerAllowanceFactor_zero :
    HasDerivAt bookmakerAllowanceFactor (-1 / 2) 0 := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - 9 * u) (0 - 9 * 1) 0 :=
    (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 9)
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - 9 * u) ^ ((3 : ℝ) / 2))
      ((0 - 9 * 1) * ((3 : ℝ) / 2) * (1 - 9 * (0 : ℝ)) ^ (((3 : ℝ) / 2) - 1)) 0 :=
    h1.rpow_const (p := (3 : ℝ) / 2) (Or.inl (by norm_num))
  have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 27 : ℝ) * (1 + (1 - 9 * u) ^ ((3 : ℝ) / 2)))
      ((1 / 27 : ℝ) * (0 + (0 - 9 * 1) * ((3 : ℝ) / 2) *
        (1 - 9 * (0 : ℝ)) ^ (((3 : ℝ) / 2) - 1))) 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).add h2).const_mul (1 / 27 : ℝ)
  refine h3.congr_deriv ?_
  norm_num

/-! ### Section 3.2: Further variations (biased gamblers, `Δ = pGamb - pTrue ≠ 0`) -/

/-- Biased-gamblers allowance factor
`h*(u, r) = h(u) + (1 / 6) * (2 - sqrt (1 - 9 * u)) * r ^ 2`, giving the expected bookmaker
mean gain `κ * h*(σ ^ 2 / L ^ 2, Δ / L) * L ^ 2` when the `Δ = 0` spread interval
`[pBook - y*, pBook + y*]` is applied with gambler bias `Δ = pGamb - pTrue`. -/
def bookmakerBiasedAllowanceFactor (u r : ℝ) : ℝ :=
  bookmakerAllowanceFactor u + (1 / 6) * (2 - Real.sqrt (1 - 9 * u)) * r ^ 2

theorem bookmakerBiasedAllowanceFactor_def (u r : ℝ) :
    bookmakerBiasedAllowanceFactor u r =
      bookmakerAllowanceFactor u + (1 / 6) * (2 - Real.sqrt (1 - 9 * u)) * r ^ 2 := rfl

@[simp]
theorem bookmakerBiasedAllowanceFactor_zero_right (u : ℝ) :
    bookmakerBiasedAllowanceFactor u 0 = bookmakerAllowanceFactor u := by
  simp [bookmakerBiasedAllowanceFactor]

/-- Expected bookmaker mean gain for arbitrary gambler consensus `pGamb` when using a symmetric
spread `[pBook - y, pBook + y]` around `pBook = pTrue + ξ` with symmetric `L³` error `ξ`:
`(κ / (2 * L)) * (y * (L - y) ^ 2 + (3 * y - 2 * L) * Var[ξ] + y * (pGamb - pTrue) ^ 2)`. -/
theorem integral_bookmakerMeanGain_biased_symmetric_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant] {κ pTrue pGamb L : ℝ} (hL : L ≠ 0) (y : ℝ) :
    P[fun ω ↦ bookmakerMeanGain κ pTrue pGamb L (pTrue + ξ ω - y) (pTrue + ξ ω + y)] =
      (κ / (2 * L)) *
        (y * (L - y) ^ 2 + (3 * y - 2 * L) * variance ξ P + y * (pGamb - pTrue) ^ 2) := by
  have hpoint :
      (fun ω ↦ bookmakerMeanGain κ pTrue pGamb L (pTrue + ξ ω - y) (pTrue + ξ ω + y)) =
        fun ω ↦ (κ / (2 * L)) *
          ((y * (L - y) ^ 2 + y * (pGamb - pTrue) ^ 2) +
            (2 * (L - 2 * y) * (pGamb - pTrue)) * ξ ω +
            (3 * y - 2 * L) * ξ ω ^ 2 + 0 * ξ ω ^ 3) := by
    ext ω
    rw [bookmakerMeanGain_def]
    field_simp
    ring
  rw [hpoint, integral_const_mul, integral_cubic_poly_symmetric hξ]
  ring

/-- Expected bookmaker mean gain when the `Δ = 0` optimal half-width `y*` is used against biased
gamblers (`Δ = pGamb - pTrue`):
`κ * bookmakerBiasedAllowanceFactor (σ ^ 2 / L ^ 2) ((pGamb - pTrue) / L) * L ^ 2`. -/
theorem integral_bookmakerMeanGain_biased_opt_allowance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant]
    {κ pTrue pGamb L σ : ℝ} (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3)
    (hvar : variance ξ P = σ ^ 2) :
    P[fun ω ↦ bookmakerMeanGain κ pTrue pGamb L
        (pTrue + ξ ω - bookmakerOptHalfWidth L σ)
        (pTrue + ξ ω + bookmakerOptHalfWidth L σ)] =
      κ * bookmakerBiasedAllowanceFactor (σ ^ 2 / L ^ 2) ((pGamb - pTrue) / L) * L ^ 2 := by
  rw [integral_bookmakerMeanGain_biased_symmetric_error hξ hL.ne', hvar,
    perceivedSpreadObjective_opt hL hσ0 hσ, bookmakerBiasedAllowanceFactor_def,
    bookmakerAllowanceFactor_def, bookmakerOptHalfWidth_def]
  have hL0 : L ≠ 0 := hL.ne'
  field_simp
  ring

/-- Strict monotonicity of `r ↦ bookmakerBiasedAllowanceFactor u r` in `|r|` whenever `0 ≤ u`:
increasing the gamblers' consensus bias strictly increases the bookmaker's expected gain. -/
theorem bookmakerBiasedAllowanceFactor_strictMono_abs {u r₁ r₂ : ℝ}
    (hu0 : 0 ≤ u) (hr : |r₁| < |r₂|) :
    bookmakerBiasedAllowanceFactor u r₁ < bookmakerBiasedAllowanceFactor u r₂ := by
  rw [bookmakerBiasedAllowanceFactor_def, bookmakerBiasedAllowanceFactor_def]
  have hsqrt : Real.sqrt (1 - 9 * u) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have hcoeff : 0 < (1 / 6 : ℝ) * (2 - Real.sqrt (1 - 9 * u)) := by linarith
  have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr hr
  have hmul : (1 / 6 : ℝ) * (2 - Real.sqrt (1 - 9 * u)) * r₁ ^ 2 <
      (1 / 6 : ℝ) * (2 - Real.sqrt (1 - 9 * u)) * r₂ ^ 2 :=
    mul_lt_mul_of_pos_left hsq hcoeff
  linarith

/-! ### Intended-domain non-vacuity witnesses and symmetry reduction -/

/-- Symmetry reduction (Section 3.1): when `pGamb = pTrue` and `ξ` is a symmetric `L³` error with
variance `σ ^ 2` (`0 ≤ σ ≤ L / 3`), any asymmetric spread `[pBook - y₁, pBook + y₂]` with
`y₁, y₂ ∈ [0, y_+]` achieves expected mean gain at most the symmetric optimum at
`y₁ = y₂ = bookmakerOptHalfWidth L σ`. -/
theorem integral_bookmakerMeanGain_asymmetric_le_opt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : MemLp ξ 3 P) [(P.map ξ).IsNegInvariant]
    {κ pTrue L σ y₁ y₂ : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3)
    (hvar : variance ξ P = σ ^ 2)
    (hy₁ : y₁ ∈ Set.Icc 0 (bookmakerUpperCriticalHalfWidth L σ))
    (hy₂ : y₂ ∈ Set.Icc 0 (bookmakerUpperCriticalHalfWidth L σ)) :
    P[fun ω ↦ bookmakerMeanGain κ pTrue pTrue L (pTrue + ξ ω - y₁) (pTrue + ξ ω + y₂)] ≤
      κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2 := by
  have hpoint :
      (fun ω ↦ bookmakerMeanGain κ pTrue pTrue L (pTrue + ξ ω - y₁) (pTrue + ξ ω + y₂)) =
        fun ω ↦ (κ / (4 * L)) *
          ((y₂ + ξ ω) * (L - y₂ - ξ ω) ^ 2 + (y₁ - ξ ω) * (L - y₁ + ξ ω) ^ 2) := by
    ext ω
    rw [bookmakerMeanGain_def]
    ring_nf
  have hint_pos : Integrable (fun ω ↦ (y₂ + ξ ω) * (L - y₂ - ξ ω) ^ 2) P := by
    have heq : (fun ω ↦ (y₂ + ξ ω) * (L - y₂ - ξ ω) ^ 2) =
        fun ω ↦ y₂ * (L - y₂) ^ 2 + ((L - y₂) ^ 2 - 2 * y₂ * (L - y₂)) * ξ ω +
          (3 * y₂ - 2 * L) * ξ ω ^ 2 + 1 * ξ ω ^ 3 := by
      ext ω; ring
    rw [heq]
    exact (((integrable_const _).add ((integrable_of_memLp_three hξ).const_mul _)).add
      ((integrable_sq_of_memLp_three hξ).const_mul _)).add
      ((integrable_pow_three_of_memLp hξ).const_mul _)
  have hint_neg : Integrable (fun ω ↦ (y₁ - ξ ω) * (L - y₁ + ξ ω) ^ 2) P := by
    have heq : (fun ω ↦ (y₁ - ξ ω) * (L - y₁ + ξ ω) ^ 2) =
        fun ω ↦ y₁ * (L - y₁) ^ 2 + (2 * y₁ * (L - y₁) - (L - y₁) ^ 2) * ξ ω +
          (3 * y₁ - 2 * L) * ξ ω ^ 2 + (-1) * ξ ω ^ 3 := by
      ext ω; ring
    rw [heq]
    exact (((integrable_const _).add ((integrable_of_memLp_three hξ).const_mul _)).add
      ((integrable_sq_of_memLp_three hξ).const_mul _)).add
      ((integrable_pow_three_of_memLp hξ).const_mul _)
  rw [hpoint, integral_const_mul, integral_add hint_pos hint_neg,
    integral_perceivedSpreadTerm_eq hξ L y₂, integral_perceivedSpreadTerm_neg_eq hξ L y₁, hvar]
  have hopt1 := perceivedSpreadObjective_le_opt hL hσ0 hσ hy₁
  have hopt2 := perceivedSpreadObjective_le_opt hL hσ0 hσ hy₂
  have hval := perceivedSpreadObjective_opt hL hσ0 hσ
  have hpref : 0 ≤ κ / (4 * L) := by positivity
  calc
    κ / (4 * L) *
        ((y₂ * (L - y₂) ^ 2 + (3 * y₂ - 2 * L) * σ ^ 2) +
          (y₁ * (L - y₁) ^ 2 + (3 * y₁ - 2 * L) * σ ^ 2))
      ≤ κ / (4 * L) *
          (((2 / 27) * (1 + (1 - 9 * σ ^ 2 / L ^ 2) ^ ((3 : ℝ) / 2)) * L ^ 3) +
            ((2 / 27) * (1 + (1 - 9 * σ ^ 2 / L ^ 2) ^ ((3 : ℝ) / 2)) * L ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpref
        linarith
    _ = κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2 := by
        rw [bookmakerAllowanceFactor_def]
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring

/-- Concrete intended-domain witness instantiating the allowance-principle formulas on a centered
Gaussian bookmaker error `ξ ~ N(0, σ ^ 2)` (`gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`). -/
theorem integral_bookmakerMeanGain_gaussianError {κ pTrue pGamb L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ L / 3) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)[fun ξ ↦
        bookmakerMeanGain κ pTrue pGamb L
          (pTrue + ξ - bookmakerOptHalfWidth L σ)
          (pTrue + ξ + bookmakerOptHalfWidth L σ)] =
      κ * bookmakerBiasedAllowanceFactor (σ ^ 2 / L ^ 2) ((pGamb - pTrue) / L) * L ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let P : Measure ℝ := gaussianReal 0 v
  have hξ : MemLp (fun x : ℝ ↦ x) 3 P := memLp_id_gaussianReal (μ := 0) (v := v) 3
  have hneg : (P.map (fun x : ℝ ↦ x)).IsNegInvariant := by
    rw [Measure.map_id']
    exact ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)⟩
  have hvar : variance (fun x : ℝ ↦ x) P = σ ^ 2 := by
    rw [variance_fun_id_gaussianReal]
    rfl
  exact integral_bookmakerMeanGain_biased_opt_allowance (P := P) (ξ := fun x ↦ x)
    hξ hL hσ0 hσ hvar

/-- Bounded symmetric-error witness connecting the piecewise `bookmakerPayoff` directly to the
allowance-principle optimum `κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2`: for
`ξ ~ uniformMeasure (-a) a` with `a = σ * √3` and `0 < σ ≤ L / 6`, the spread interval
`[pTrue + ξ - y*, pTrue + ξ + y*]` lies inside `[pTrue - L, pTrue + L]` almost surely (satisfying
`\label{consist1}`), and the nested expectation equals the closed-form allowance optimum. -/
theorem integral_bookmakerPayoff_uniformError_witness {κ pTrue L σ : ℝ}
    (hL : 0 < L) (hσ0 : 0 < σ) (hσ : σ ≤ L / 6) :
    let a : ℝ := σ * Real.sqrt 3
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure (-a) a
    let yStar : ℝ := bookmakerOptHalfWidth L σ
    (∀ᵐ ξ ∂P, pTrue - L ≤ pTrue + ξ - yStar ∧ pTrue + ξ - yStar ≤ pTrue + ξ + yStar ∧
        pTrue + ξ + yStar ≤ pTrue + L) ∧
      P[fun ξ ↦ ∫ x, bookmakerPayoff κ pTrue (pTrue + ξ - yStar) (pTrue + ξ + yStar) x
          ∂TauCeti.Probability.uniformMeasure (pTrue - L) (pTrue + L)] =
        κ * bookmakerAllowanceFactor (σ ^ 2 / L ^ 2) * L ^ 2 := by
  intro a P yStar
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have ha_pos : 0 < a := mul_pos hσ0 hsqrt3
  have hab : -a < a := by linarith
  have hP : IsProbabilityMeasure P := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hσ_le : σ ≤ L / 3 := by linarith
  have hy_mem : yStar ∈ Set.Icc (L / 3) (2 * L / 3) :=
    bookmakerOptHalfWidth_mem_Icc hL hσ0.le hσ_le
  have ha_lt : a < L / 3 := by
    dsimp only [a]
    nlinarith
  have hae_consist :
      ∀ᵐ ξ ∂P, pTrue - L ≤ pTrue + ξ - yStar ∧ pTrue + ξ - yStar ≤ pTrue + ξ + yStar ∧
        pTrue + ξ + yStar ≤ pTrue + L := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -a) (b := a)] with ξ hξ
    refine ⟨by linarith [hξ.1, hy_mem.2, ha_lt], by linarith [hy_mem.1],
      by linarith [hξ.2, hy_mem.2, ha_lt]⟩
  refine ⟨hae_consist, ?_⟩
  have hcongr :
      (fun ξ ↦ ∫ x, bookmakerPayoff κ pTrue (pTrue + ξ - yStar) (pTrue + ξ + yStar) x
        ∂TauCeti.Probability.uniformMeasure (pTrue - L) (pTrue + L)) =ᵐ[P]
        fun ξ ↦ bookmakerMeanGain κ pTrue pTrue L (pTrue + ξ - yStar) (pTrue + ξ + yStar) := by
    filter_upwards [hae_consist] with ξ ⟨h1, h2, h3⟩
    exact integral_bookmakerPayoff_uniformMeasure hL h1 h2 h3
  rw [integral_congr_ae hcongr]
  have hξ_memLp : MemLp (fun x : ℝ ↦ x) 3 P := by
    refine MemLp.of_bound aestronglyMeasurable_id a ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -a) (b := a)] with x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  have hneg : (P.map (fun x : ℝ ↦ x)).IsNegInvariant := by
    rw [Measure.map_id']
    refine ⟨?_⟩
    ext s hs
    rw [Measure.neg_def, Measure.map_apply measurable_neg hs,
      TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
    congr 1
    have hpre : Neg.neg ⁻¹' (s ∩ Set.Ioo (-a) a) = (Neg.neg ⁻¹' s) ∩ Set.Ioo (-a) a := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    have hvol1 : volume ((Neg.neg ⁻¹' s) ∩ Set.Ioc (-a) a) =
        volume ((Neg.neg ⁻¹' s) ∩ Set.Ioo (-a) a) := by
      refine measure_congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with x hx
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, lt_of_le_of_ne h3 hx⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.le⟩⟩
    have hvol2 : volume (s ∩ Set.Ioc (-a) a) = volume (s ∩ Set.Ioo (-a) a) := by
      refine measure_congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with x hx
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, lt_of_le_of_ne h3 hx⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.le⟩⟩
    rw [hvol1, hvol2, ← hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Ioo)]
    change volume.neg (s ∩ Set.Ioo (-a) a) = volume (s ∩ Set.Ioo (-a) a)
    rw [Measure.IsNegInvariant.neg_eq_self]
  have hvar : variance (fun x : ℝ ↦ x) P = σ ^ 2 := by
    change variance id (TauCeti.Probability.uniformMeasure (-a) a) = σ ^ 2
    rw [TauCeti.Probability.variance_id_uniformMeasure hab]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [a]
    nlinarith
  exact integral_bookmakerMeanGain_opt_allowance (P := P) (ξ := fun x ↦ x)
    hξ_memLp hL hσ0.le hσ_le hvar

end Papers.arxiv_2312_10331
