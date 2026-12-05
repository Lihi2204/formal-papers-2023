module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Notation
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Prediction Tournaments, Calibration vs. Unbiasedness, and Bets Against Nature

Formalization of Section 8 (`\label{sec:discuss}`) of David J. Aldous and F. Thomas Bruss,
*"Gambling under unknown probabilities as a proxy for real world decisions under uncertainty"*
(`arXiv:2312.10331`):

1. **Prediction tournaments (`\label{sec:rPT}`, `\label{PT1}`)**: expected Brier score in an
   `n`-question binary prediction tournament, bridged to `Statistics.expectedBinaryBrier`,
   `Statistics.weightedExpectedBrier`, and `Statistics.brierScore`; Murphy uncertainty--calibration
   decomposition; root-mean-square probability error `rmsError`; the repaired scaling identity
   `inv_mul_tournamentExpectedScore_sub_eq` (with normalization $n^{-1}$); a genuine interior
   probability counterexample to the printed $n^{-1/2}$ normalization in `\label{PT1}`; and the
   expectation identity for binary event indicators on a probability space.
2. **Calibrated vs. unbiased estimates (`\label{sec:calibrate}`)**: conditional-expectation
   definitions `IsCalibrated` and `IsUnbiased` via `MeasureTheory.condExp`, second-moment and
   mean-squared-error decompositions under finite-variance (`MemLp · 2`) assumptions, logical
   distinctness (`ae_eq_of_isCalibrated_of_isUnbiased`: simultaneous calibration and unbiasedness
   forces a.s. equality), and concrete non-degenerate witnesses on $(0, 1)^2$ separating the two
   properties.
3. **Error-squared principle in bets against nature (`\label{sec:nature}`)**: second-order
   asymptotic quadratic scaling of `natureActionCost` under both twice-differentiable (`HasDerivAt`)
   and `C^2` (`ContDiffAt ℝ 2`) smooth gain functions; exact analysis of the wedding-venue binary
   utility choice problem (`weddingUtilA`, `weddingUtilB`, `weddingScale`, `weddingCritProb`,
   `weddingCost`, `weddingThresholdCost`); exact quadratic expectation under
   `TauCeti.Probability.uniformMeasure`; and general two-sided quadratic bounds against bounded
   densities.

## Main declarations

- `Papers.«arxiv-2312.10331».tournamentExpectedScore`,
  `Papers.«arxiv-2312.10331».tournamentExpectedScore_eq_sum_formula`,
  `Papers.«arxiv-2312.10331».tournamentExpectedScore_eq_weightedExpectedBrier`,
  `Papers.«arxiv-2312.10331».tournamentExpectedScore_eq_uncertainty_add_sq`,
  `Papers.«arxiv-2312.10331».tournamentExpectedScore_self_le`,
  `Papers.«arxiv-2312.10331».rmsError`,
  `Papers.«arxiv-2312.10331».rmsError_sq`,
  `Papers.«arxiv-2312.10331».rmsError_sq_eq_brierScore`,
  `Papers.«arxiv-2312.10331».tournamentExpectedScore_sub_eq`,
  `Papers.«arxiv-2312.10331».inv_mul_tournamentExpectedScore_sub_eq`,
  `Papers.«arxiv-2312.10331».exists_tournament_inv_sqrt_counterexample`,
  `Papers.«arxiv-2312.10331».integral_finset_sum_binary_sq_eq_tournamentExpectedScore`,
  `Papers.«arxiv-2312.10331».integral_sum_binary_sq_eq_tournamentExpectedScore`.
- `Papers.«arxiv-2312.10331».IsCalibrated`,
  `Papers.«arxiv-2312.10331».IsUnbiased`,
  `Papers.«arxiv-2312.10331».isUnbiased_iff_isCalibrated_swap`,
  `Papers.«arxiv-2312.10331».integral_eq_of_isCalibrated`,
  `Papers.«arxiv-2312.10331».integral_eq_of_isUnbiased`,
  `Papers.«arxiv-2312.10331».integral_mul_eq_sq_of_isCalibrated`,
  `Papers.«arxiv-2312.10331».integral_sq_sub_eq_of_isCalibrated`,
  `Papers.«arxiv-2312.10331».integral_mul_eq_sq_of_isUnbiased`,
  `Papers.«arxiv-2312.10331».integral_sq_sub_eq_of_isUnbiased`,
  `Papers.«arxiv-2312.10331».ae_eq_of_isCalibrated_of_isUnbiased`,
  `Papers.«arxiv-2312.10331».exists_isCalibrated_not_isUnbiased_on_Ioo`,
  `Papers.«arxiv-2312.10331».exists_isUnbiased_not_isCalibrated_on_Ioo`.
- `Papers.«arxiv-2312.10331».natureActionCost`,
  `Papers.«arxiv-2312.10331».natureActionCost_tendsto_of_hasDerivAt`,
  `Papers.«arxiv-2312.10331».natureActionCost_isBigO_of_hasDerivAt`,
  `Papers.«arxiv-2312.10331».natureActionCost_tendsto_of_contDiffAt`,
  `Papers.«arxiv-2312.10331».natureActionCost_isBigO_of_contDiffAt`,
  `Papers.«arxiv-2312.10331».natureActionCost_tendsto_of_isLocalMax`,
  `Papers.«arxiv-2312.10331».natureActionCost_quadratic_example`.
- `Papers.«arxiv-2312.10331».weddingUtilA`,
  `Papers.«arxiv-2312.10331».weddingUtilB`,
  `Papers.«arxiv-2312.10331».weddingScale`,
  `Papers.«arxiv-2312.10331».weddingCritProb`,
  `Papers.«arxiv-2312.10331».weddingCritProb_mem_Ioo`,
  `Papers.«arxiv-2312.10331».weddingCritProb_odds`,
  `Papers.«arxiv-2312.10331».weddingUtilA_gt_weddingUtilB_iff`,
  `Papers.«arxiv-2312.10331».weddingUtilB_gt_weddingUtilA_iff`,
  `Papers.«arxiv-2312.10331».weddingCost`,
  `Papers.«arxiv-2312.10331».weddingThresholdCost`,
  `Papers.«arxiv-2312.10331».weddingCost_eq_weddingThresholdCost`,
  `Papers.«arxiv-2312.10331».integral_weddingThresholdCost_eq`,
  `Papers.«arxiv-2312.10331».integral_weddingThresholdCost_uniformMeasure`,
  `Papers.«arxiv-2312.10331».integral_weddingThresholdCost_mul_density_bounds`.

## Source correspondence

Anchored to `paper_Nov.tex`:
- Section 8.1 (`\label{sec:rPT}`, `\label{PT1}`): `tournamentExpectedScore`, `rmsError`,
  `tournamentExpectedScore_eq_uncertainty_add_sq`, `inv_mul_tournamentExpectedScore_sub_eq`,
  `exists_tournament_inv_sqrt_counterexample`,
  `integral_sum_binary_sq_eq_tournamentExpectedScore`.
- Section 8.2 (`\label{sec:calibrate}`): `IsCalibrated`, `IsUnbiased`,
  `ae_eq_of_isCalibrated_of_isUnbiased`, `exists_isCalibrated_not_isUnbiased_on_Ioo`,
  `exists_isUnbiased_not_isCalibrated_on_Ioo`.
- Section 8.3 (`\label{sec:nature}`): `natureActionCost`, smooth optimization quadratic scaling,
  and the wedding-venue binary decision example (`weddingUtilA`, `weddingUtilB`, `weddingCritProb`,
  `weddingCost`, `weddingThresholdCost`, uniform and bounded-density integrals).

## Formalization notes

- Statement discrepancy in `\label{PT1}`: the printed formula gives
  $n^{-1/2}(\mathbb{E} S - \mathbb{E}\hat{S}) = \sigma^2 - \hat{\sigma}^2$, whereas the
  unnormalized difference equals $\sum_{i=1}^n (q_i - p_i)^2 - \sum_{i=1}^n (\hat{q}_i - p_i)^2 =
  n(\sigma^2 - \hat{\sigma}^2)$, so the exact normalization factor is $n^{-1}$ rather than
  $n^{-1/2}$. The repaired identity is `inv_mul_tournamentExpectedScore_sub_eq` and the
  counterexample to the printed $n^{-1/2}$ factor is `exists_tournament_inv_sqrt_counterexample`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2312_10331

/-! ### Part 1: Prediction tournaments (`\label{sec:rPT}`, `\label{PT1}`) -/

section PredictionTournament

variable {ι : Type*}

/-- Expected tournament quadratic score $\sum_{i \in s} \bigl(p_i(1-q_i)^2 + (1-p_i)q_i^2\bigr)$
for predicted probabilities `q` against true event probabilities `p` over a finite question set
`s`, defined directly via `Statistics.expectedBinaryBrier`. -/
noncomputable def tournamentExpectedScore (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, Statistics.expectedBinaryBrier (p i) (q i)

lemma tournamentExpectedScore_def (s : Finset ι) (p q : ι → ℝ) :
    tournamentExpectedScore s p q = ∑ i ∈ s, Statistics.expectedBinaryBrier (p i) (q i) := rfl

@[simp, grind =]
lemma tournamentExpectedScore_empty (p q : ι → ℝ) :
    tournamentExpectedScore (∅ : Finset ι) p q = 0 := by
  simp [tournamentExpectedScore_def]

/-- Explicit Bernoulli-weighted formula for `tournamentExpectedScore`. -/
theorem tournamentExpectedScore_eq_sum_formula (s : Finset ι) (p q : ι → ℝ) :
    tournamentExpectedScore s p q = ∑ i ∈ s, (p i * (1 - q i) ^ 2 + (1 - p i) * q i ^ 2) := by
  rw [tournamentExpectedScore_def]
  exact Finset.sum_congr rfl fun i _ ↦ Statistics.expectedBinaryBrier_def (p i) (q i)

/-- Bridge from `tournamentExpectedScore` to `Statistics.weightedExpectedBrier` with unit question
weights. -/
theorem tournamentExpectedScore_eq_weightedExpectedBrier (s : Finset ι) (p q : ι → ℝ) :
    tournamentExpectedScore s p q = Statistics.weightedExpectedBrier s (fun _ ↦ 1) p q := by
  rw [tournamentExpectedScore_def, Statistics.weightedExpectedBrier_def]
  exact Finset.sum_congr rfl fun i _ ↦ (one_mul _).symm

/-- Nonnegativity of `tournamentExpectedScore` when true probabilities lie in $[0, 1]$. -/
lemma tournamentExpectedScore_nonneg {s : Finset ι} {p : ι → ℝ} (q : ι → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ tournamentExpectedScore s p q := by
  rw [tournamentExpectedScore_def]
  exact Finset.sum_nonneg fun i hi ↦ Statistics.expectedBinaryBrier_nonneg (hp i hi) (q i)

/-- Algebraic uncertainty--calibration decomposition of the expected prediction tournament score:
$\sum_{i \in s} \bigl(p_i(1-q_i)^2 + (1-p_i)q_i^2\bigr) =
\sum_{i \in s} p_i(1-p_i) + \sum_{i \in s} (q_i - p_i)^2$. -/
theorem tournamentExpectedScore_eq_uncertainty_add_sq (s : Finset ι) (p q : ι → ℝ) :
    tournamentExpectedScore s p q = ∑ i ∈ s, p i * (1 - p i) + ∑ i ∈ s, (q i - p i) ^ 2 := by
  rw [tournamentExpectedScore_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Statistics.expectedBinaryBrier_eq_add_sq (p i) (q i)

/-- Properness of the expected tournament score: reporting true probabilities minimizes expected
tournament score. -/
theorem tournamentExpectedScore_self_le (s : Finset ι) (p q : ι → ℝ) :
    tournamentExpectedScore s p p ≤ tournamentExpectedScore s p q := by
  rw [tournamentExpectedScore_def, tournamentExpectedScore_def]
  exact Finset.sum_le_sum fun i _ ↦ Statistics.expectedBinaryBrier_self_le (p i) (q i)

/-- Root-mean-square error $\sigma = \sqrt{n^{-1} \sum_{i=1}^n (q_i - p_i)^2}$ of probability
forecasts `q` against true probabilities `p` across an `n`-question tournament. -/
noncomputable def rmsError {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (q i - p i) ^ 2)

lemma rmsError_def {n : ℕ} (p q : Fin n → ℝ) :
    rmsError p q = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (q i - p i) ^ 2) := rfl

/-- Nonnegativity of `rmsError`. -/
lemma rmsError_nonneg {n : ℕ} (p q : Fin n → ℝ) : 0 ≤ rmsError p q :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma rmsError_self {n : ℕ} (p : Fin n → ℝ) : rmsError p p = 0 := by
  simp [rmsError_def]

/-- Squared RMS error identity $\sigma^2 = n^{-1} \sum_{i=1}^n (q_i - p_i)^2$ (valid for all `n`
including $n = 0$ by totalized inversion). -/
theorem rmsError_sq {n : ℕ} (p q : Fin n → ℝ) :
    rmsError p q ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (q i - p i) ^ 2 := by
  rw [rmsError_def]
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact bridge between squared RMS error and `Statistics.brierScore`. -/
theorem rmsError_sq_eq_brierScore {n : ℕ} (p q : Fin n → ℝ) :
    rmsError p q ^ 2 = Statistics.brierScore Finset.univ p q := by
  rw [rmsError_sq, Statistics.brierScore_def, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unnormalized tournament score difference identity:
$\mathbb{E} S - \mathbb{E}\hat{S} = n (\sigma^2 - \hat{\sigma}^2)$. -/
theorem tournamentExpectedScore_sub_eq {n : ℕ} (p q qHat : Fin n → ℝ) :
    tournamentExpectedScore Finset.univ p q - tournamentExpectedScore Finset.univ p qHat =
      (n : ℝ) * (rmsError p q ^ 2 - rmsError p qHat ^ 2) := by
  rw [tournamentExpectedScore_eq_uncertainty_add_sq, tournamentExpectedScore_eq_uncertainty_add_sq,
    rmsError_sq, rmsError_sq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [add_sub_add_left_eq_sub, mul_sub, mul_inv_cancel_left₀ hn', mul_inv_cancel_left₀ hn']

/-- Repaired relative tournament accuracy identity for `n ≠ 0`:
$n^{-1} (\mathbb{E} S - \mathbb{E}\hat{S}) = \sigma^2 - \hat{\sigma}^2$. -/
theorem inv_mul_tournamentExpectedScore_sub_eq {n : ℕ} (hn : n ≠ 0) (p q qHat : Fin n → ℝ) :
    (n : ℝ)⁻¹ * (tournamentExpectedScore Finset.univ p q -
      tournamentExpectedScore Finset.univ p qHat) =
      rmsError p q ^ 2 - rmsError p qHat ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [tournamentExpectedScore_sub_eq, inv_mul_cancel_left₀ hn']

/-- Counterexample on genuine interior probabilities $p, q, \hat{q} \in (0, 1)^4$ refuting the
printed $n^{-1/2}$ normalization in `\label{PT1}`. -/
theorem exists_tournament_inv_sqrt_counterexample :
    ∃ p q qHat : Fin 4 → ℝ,
      (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ q i ∈ Set.Ioo (0 : ℝ) 1 ∧
        qHat i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((4 : ℝ) ^ (-(1 / 2 : ℝ))) *
        (tournamentExpectedScore Finset.univ p q -
          tournamentExpectedScore Finset.univ p qHat) ≠
        rmsError p q ^ 2 - rmsError p qHat ^ 2 := by
  let p : Fin 4 → ℝ := fun _ ↦ 1 / 2
  let q : Fin 4 → ℝ := fun _ ↦ 3 / 4
  let qHat : Fin 4 → ℝ := fun _ ↦ 1 / 2
  refine ⟨p, q, qHat, fun _ ↦ ⟨by norm_num [p], by norm_num [q], by norm_num [qHat]⟩, ?_⟩
  have hrpow : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hdiff : tournamentExpectedScore Finset.univ p q -
      tournamentExpectedScore Finset.univ p qHat = 1 / 4 := by
    rw [tournamentExpectedScore_eq_uncertainty_add_sq,
      tournamentExpectedScore_eq_uncertainty_add_sq]
    simp [p, q, qHat]
    norm_num
  have hrms1 : rmsError p q ^ 2 = 1 / 16 := by
    rw [rmsError_sq]
    simp [p, q]
    norm_num
  have hrms2 : rmsError p qHat ^ 2 = 0 := by
    simp [qHat, p]
  rw [hrpow, hdiff, hrms1, hrms2]
  norm_num

/-- Probabilistic expectation identity over any finite set `s` of binary event indicators
$X_i \in \{0, 1\}$ with means $\mathbb{E}[X_i] = p_i$:
$\mathbb{E}\bigl[\sum_{i \in s} (X_i - q_i)^2\bigr] = \mathrm{tournamentExpectedScore}\,s\,p\,q$.
-/
theorem integral_finset_sum_binary_sq_eq_tournamentExpectedScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ) (p q : ι → ℝ)
    (hX_bin : ∀ i ∈ s, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hX_int : ∀ i ∈ s, Integrable (X i) P)
    (hp : ∀ i ∈ s, P[X i] = p i) :
    P[fun ω ↦ ∑ i ∈ s, (X i ω - q i) ^ 2] = tournamentExpectedScore s p q := by
  have h_term : ∀ i ∈ s, Integrable (fun ω ↦ (X i ω - q i) ^ 2) P ∧
      P[fun ω ↦ (X i ω - q i) ^ 2] = Statistics.expectedBinaryBrier (p i) (q i) := by
    intro i hi
    have heq : (fun ω ↦ (X i ω - q i) ^ 2) =
        fun ω ↦ ((1 - q i) ^ 2 - q i ^ 2) * X i ω + q i ^ 2 := by
      ext ω
      rcases hX_bin i hi ω with h0 | h0 <;> rw [h0] <;> ring
    rw [heq]
    have hint : Integrable (fun ω ↦ ((1 - q i) ^ 2 - q i ^ 2) * X i ω + q i ^ 2) P :=
      ((hX_int i hi).const_mul _).add (integrable_const _)
    refine ⟨hint, ?_⟩
    rw [integral_add ((hX_int i hi).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul, hp i hi,
      Statistics.expectedBinaryBrier_def]
    ring
  have h_sum_int : ∀ i ∈ s, Integrable (fun ω ↦ (X i ω - q i) ^ 2) P :=
    fun i hi ↦ (h_term i hi).1
  rw [integral_finsetSum s h_sum_int, tournamentExpectedScore_def]
  exact Finset.sum_congr rfl fun i hi ↦ (h_term i hi).2

/-- Probabilistic expectation identity for an `n`-question tournament with binary event indicators
$X_i \in \{0, 1\}$ and means $\mathbb{E}[X_i] = p_i$. -/
theorem integral_sum_binary_sq_eq_tournamentExpectedScore {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (p q : Fin n → ℝ)
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hX_int : ∀ i, Integrable (X i) P)
    (hp : ∀ i, P[X i] = p i) :
    P[fun ω ↦ ∑ i : Fin n, (X i ω - q i) ^ 2] = tournamentExpectedScore Finset.univ p q :=
  integral_finset_sum_binary_sq_eq_tournamentExpectedScore Finset.univ X p q
    (fun i _ ω ↦ hX_bin i ω) (fun i _ ↦ hX_int i) (fun i _ ↦ hp i)

end PredictionTournament

/-! ### Part 2: Calibrated vs. Unbiased estimates (`\label{sec:calibrate}`) -/

section CalibrationVsUnbiased

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Calibration property of perceived probabilities `pPerc` with respect to true probabilities
`pTrue` under measure `P`: $\mathbb{E}[p_{\mathrm{true}} \mid p_{\mathrm{perc}}] =
p_{\mathrm{perc}}$ almost surely. -/
noncomputable def IsCalibrated (P : Measure Ω) (pTrue pPerc : Ω → ℝ) : Prop :=
  P[pTrue | MeasurableSpace.comap pPerc inferInstance] =ᵐ[P] pPerc

lemma isCalibrated_def (P : Measure Ω) (pTrue pPerc : Ω → ℝ) :
    IsCalibrated P pTrue pPerc ↔
      P[pTrue | MeasurableSpace.comap pPerc inferInstance] =ᵐ[P] pPerc := Iff.rfl

/-- Unbiasedness property of perceived probabilities `pPerc` given true probabilities `pTrue`
under measure `P`: $\mathbb{E}[p_{\mathrm{perc}} \mid p_{\mathrm{true}}] = p_{\mathrm{true}}$
almost surely (equivalently, the perception error $\xi = p_{\mathrm{perc}} - p_{\mathrm{true}}$
has conditional mean zero given $p_{\mathrm{true}}$). -/
noncomputable def IsUnbiased (P : Measure Ω) (pTrue pPerc : Ω → ℝ) : Prop :=
  P[pPerc | MeasurableSpace.comap pTrue inferInstance] =ᵐ[P] pTrue

lemma isUnbiased_def (P : Measure Ω) (pTrue pPerc : Ω → ℝ) :
    IsUnbiased P pTrue pPerc ↔
      P[pPerc | MeasurableSpace.comap pTrue inferInstance] =ᵐ[P] pTrue := Iff.rfl

/-- Unbiasedness of `(pTrue, pPerc)` is the exact symmetry counterpart of calibration of
`(pPerc, pTrue)`. -/
theorem isUnbiased_iff_isCalibrated_swap (P : Measure Ω) (pTrue pPerc : Ω → ℝ) :
    IsUnbiased P pTrue pPerc ↔ IsCalibrated P pPerc pTrue := Iff.rfl

/-- Calibration implies equality of unconditional expectations $\mathbb{E}[p_{\mathrm{true}}] =
\mathbb{E}[p_{\mathrm{perc}}]$ for measurable `pPerc` on a finite measure space. -/
theorem integral_eq_of_isCalibrated {P : Measure Ω} [IsFiniteMeasure P] {pTrue pPerc : Ω → ℝ}
    (hperc_meas : Measurable pPerc) (hcal : IsCalibrated P pTrue pPerc) :
    P[pTrue] = P[pPerc] := by
  rw [isCalibrated_def] at hcal
  rw [← integral_condExp (hperc_meas.comap_le)]
  exact integral_congr_ae hcal

/-- Unbiasedness implies equality of unconditional expectations $\mathbb{E}[p_{\mathrm{perc}}] =
\mathbb{E}[p_{\mathrm{true}}]$ for measurable `pTrue` on a finite measure space. -/
theorem integral_eq_of_isUnbiased {P : Measure Ω} [IsFiniteMeasure P] {pTrue pPerc : Ω → ℝ}
    (htrue_meas : Measurable pTrue) (hunb : IsUnbiased P pTrue pPerc) :
    P[pPerc] = P[pTrue] :=
  integral_eq_of_isCalibrated htrue_meas hunb

/-- Calibration orthogonality / second-moment identity: under finite second moments, calibration
implies $\mathbb{E}[p_{\mathrm{true}} \, p_{\mathrm{perc}}] = \mathbb{E}[p_{\mathrm{perc}}^2]$.
-/
theorem integral_mul_eq_sq_of_isCalibrated {P : Measure Ω} [IsFiniteMeasure P]
    {pTrue pPerc : Ω → ℝ} (hperc_meas : Measurable pPerc)
    (htrue_L2 : MemLp pTrue 2 P) (hperc_L2 : MemLp pPerc 2 P)
    (hcal : IsCalibrated P pTrue pPerc) :
    P[fun ω ↦ pTrue ω * pPerc ω] = P[fun ω ↦ pPerc ω ^ 2] := by
  rw [isCalibrated_def] at hcal
  have hm : MeasurableSpace.comap pPerc inferInstance ≤ ‹MeasurableSpace Ω› :=
    hperc_meas.comap_le
  have htrue_int : Integrable pTrue P := htrue_L2.integrable one_le_two
  have hmul_int : Integrable (pTrue * pPerc) P := htrue_L2.integrable_mul hperc_L2
  have hperc_sm : StronglyMeasurable[MeasurableSpace.comap pPerc inferInstance] pPerc :=
    Measurable.stronglyMeasurable (Measurable.of_comap_le le_rfl)
  have hpull : P[pTrue * pPerc | MeasurableSpace.comap pPerc inferInstance] =ᵐ[P]
      P[pTrue | MeasurableSpace.comap pPerc inferInstance] * pPerc :=
    condExp_mul_of_stronglyMeasurable_right hperc_sm hmul_int htrue_int
  have h1 : P[fun ω ↦ pTrue ω * pPerc ω] =
      P[P[pTrue * pPerc | MeasurableSpace.comap pPerc inferInstance]] :=
    (integral_condExp hm).symm
  have h2 : P[P[pTrue * pPerc | MeasurableSpace.comap pPerc inferInstance]] =
      P[P[pTrue | MeasurableSpace.comap pPerc inferInstance] * pPerc] :=
    integral_congr_ae hpull
  have h3 : P[P[pTrue | MeasurableSpace.comap pPerc inferInstance] * pPerc] =
      P[fun ω ↦ pPerc ω ^ 2] := by
    refine integral_congr_ae ?_
    filter_upwards [hcal] with ω hω
    change P[pTrue | MeasurableSpace.comap pPerc inferInstance] ω * pPerc ω = pPerc ω ^ 2
    rw [hω, sq]
  exact h1.trans (h2.trans h3)

/-- Under calibration and finite second moments, the mean squared error decomposes as
$\mathbb{E}[(p_{\mathrm{perc}} - p_{\mathrm{true}})^2] =
\mathbb{E}[p_{\mathrm{true}}^2] - \mathbb{E}[p_{\mathrm{perc}}^2]$. -/
theorem integral_sq_sub_eq_of_isCalibrated {P : Measure Ω} [IsFiniteMeasure P]
    {pTrue pPerc : Ω → ℝ} (hperc_meas : Measurable pPerc)
    (htrue_L2 : MemLp pTrue 2 P) (hperc_L2 : MemLp pPerc 2 P)
    (hcal : IsCalibrated P pTrue pPerc) :
    P[fun ω ↦ (pPerc ω - pTrue ω) ^ 2] =
      P[fun ω ↦ pTrue ω ^ 2] - P[fun ω ↦ pPerc ω ^ 2] := by
  have htrue_sq : Integrable (fun ω ↦ pTrue ω ^ 2) P :=
    (htrue_L2.integrable_mul htrue_L2).congr (Eventually.of_forall fun ω ↦ (sq (pTrue ω)).symm)
  have hperc_sq : Integrable (fun ω ↦ pPerc ω ^ 2) P :=
    (hperc_L2.integrable_mul hperc_L2).congr (Eventually.of_forall fun ω ↦ (sq (pPerc ω)).symm)
  have hcross : Integrable (fun ω ↦ pTrue ω * pPerc ω) P := htrue_L2.integrable_mul hperc_L2
  have hsub : Integrable (fun ω ↦ pTrue ω ^ 2 - 2 * (pTrue ω * pPerc ω)) P :=
    htrue_sq.sub (hcross.const_mul 2)
  have h_id : (fun ω ↦ (pPerc ω - pTrue ω) ^ 2) =
      fun ω ↦ (pTrue ω ^ 2 - 2 * (pTrue ω * pPerc ω)) + pPerc ω ^ 2 := by
    ext ω; ring
  rw [h_id, integral_add hsub hperc_sq, integral_sub htrue_sq (hcross.const_mul 2),
    integral_const_mul, integral_mul_eq_sq_of_isCalibrated hperc_meas htrue_L2 hperc_L2 hcal]
  ring

/-- Unbiasedness orthogonality / second-moment identity: under finite second moments,
unbiasedness implies $\mathbb{E}[p_{\mathrm{perc}} \, p_{\mathrm{true}}] =
\mathbb{E}[p_{\mathrm{true}}^2]$. -/
theorem integral_mul_eq_sq_of_isUnbiased {P : Measure Ω} [IsFiniteMeasure P]
    {pTrue pPerc : Ω → ℝ} (htrue_meas : Measurable pTrue)
    (htrue_L2 : MemLp pTrue 2 P) (hperc_L2 : MemLp pPerc 2 P)
    (hunb : IsUnbiased P pTrue pPerc) :
    P[fun ω ↦ pPerc ω * pTrue ω] = P[fun ω ↦ pTrue ω ^ 2] :=
  integral_mul_eq_sq_of_isCalibrated htrue_meas hperc_L2 htrue_L2 hunb

/-- Under unbiasedness and finite second moments, the mean squared error decomposes as
$\mathbb{E}[(p_{\mathrm{perc}} - p_{\mathrm{true}})^2] =
\mathbb{E}[p_{\mathrm{perc}}^2] - \mathbb{E}[p_{\mathrm{true}}^2]$. -/
theorem integral_sq_sub_eq_of_isUnbiased {P : Measure Ω} [IsFiniteMeasure P]
    {pTrue pPerc : Ω → ℝ} (htrue_meas : Measurable pTrue)
    (htrue_L2 : MemLp pTrue 2 P) (hperc_L2 : MemLp pPerc 2 P)
    (hunb : IsUnbiased P pTrue pPerc) :
    P[fun ω ↦ (pPerc ω - pTrue ω) ^ 2] =
      P[fun ω ↦ pPerc ω ^ 2] - P[fun ω ↦ pTrue ω ^ 2] := by
  have hswap : (fun ω ↦ (pPerc ω - pTrue ω) ^ 2) = fun ω ↦ (pTrue ω - pPerc ω) ^ 2 := by
    ext ω; ring
  rw [hswap]
  exact integral_sq_sub_eq_of_isCalibrated htrue_meas hperc_L2 htrue_L2 hunb

/-- Logical distinctness of calibration and unbiasedness: if a square-integrable pair
`(pTrue, pPerc)` is simultaneously calibrated and unbiased, then `pPerc =ᵐ[P] pTrue`. -/
theorem ae_eq_of_isCalibrated_of_isUnbiased {P : Measure Ω} [IsFiniteMeasure P]
    {pTrue pPerc : Ω → ℝ} (htrue_meas : Measurable pTrue) (hperc_meas : Measurable pPerc)
    (htrue_L2 : MemLp pTrue 2 P) (hperc_L2 : MemLp pPerc 2 P)
    (hcal : IsCalibrated P pTrue pPerc) (hunb : IsUnbiased P pTrue pPerc) :
    pPerc =ᵐ[P] pTrue := by
  have h1 := integral_sq_sub_eq_of_isCalibrated hperc_meas htrue_L2 hperc_L2 hcal
  have h2 := integral_sq_sub_eq_of_isUnbiased htrue_meas htrue_L2 hperc_L2 hunb
  have hzero : P[fun ω ↦ (pPerc ω - pTrue ω) ^ 2] = 0 := by linarith
  have hdiff_L2 : MemLp (fun ω ↦ pPerc ω - pTrue ω) 2 P := hperc_L2.sub htrue_L2
  have hint : Integrable (fun ω ↦ (pPerc ω - pTrue ω) ^ 2) P :=
    (hdiff_L2.integrable_mul hdiff_L2).congr
      (Eventually.of_forall fun ω ↦ (sq (pPerc ω - pTrue ω)).symm)
  have hae : (fun ω ↦ (pPerc ω - pTrue ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private noncomputable def fourPointWeights : Fin 4 → ℝ≥0∞
  | 0 => (5 : ℝ≥0∞) / 12
  | 1 => (1 : ℝ≥0∞) / 12
  | 2 => (1 : ℝ≥0∞) / 12
  | 3 => (5 : ℝ≥0∞) / 12

private lemma fourPointWeights_ne_top (i : Fin 4) : fourPointWeights i ≠ ∞ := by
  fin_cases i <;> exact ENNReal.div_ne_top (by norm_num) (by norm_num)

private lemma fourPointWeights_toReal (i : Fin 4) :
    (fourPointWeights i).toReal =
      match i with
      | 0 => (5 : ℝ) / 12
      | 1 => (1 : ℝ) / 12
      | 2 => (1 : ℝ) / 12
      | 3 => (5 : ℝ) / 12 := by
  fin_cases i <;> simp [fourPointWeights]

private noncomputable def fourPointMeasure (pts : Fin 4 → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun i : Fin 4 ↦ fourPointWeights i • Measure.dirac (pts i)

private lemma isProbabilityMeasure_fourPointMeasure (pts : Fin 4 → ℝ × ℝ) :
    IsProbabilityMeasure (fourPointMeasure pts) := by
  refine ⟨?_⟩
  rw [fourPointMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, tsum_fintype, Fin.sum_univ_four]
  simp only [fourPointWeights]
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma ae_mem_fourPointMeasure {pts : Fin 4 → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hpts : ∀ i, pts i ∈ S) :
    ∀ᵐ ω ∂(fourPointMeasure pts), ω ∈ S := by
  rw [ae_iff]
  change (fourPointMeasure pts) Sᶜ = 0
  rw [fourPointMeasure, Measure.sum_apply _ hS.compl]
  have hzero : ∀ i : Fin 4,
      (fourPointWeights i • Measure.dirac (pts i)) Sᶜ = 0 := by
    intro i
    simp [Measure.dirac_apply' _ hS.compl, hpts i]
  simp [hzero]

private lemma setIntegral_fourPointMeasure (pts : Fin 4 → ℝ × ℝ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ) :
    ∫ x in s, g x ∂(fourPointMeasure pts) =
      ∑ i : Fin 4, (fourPointWeights i).toReal * s.indicator g (pts i) := by
  rw [← integral_indicator hs, fourPointMeasure, integral_sum_dirac fourPointWeights_ne_top,
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul]

private lemma integrable_fourPointMeasure (pts : Fin 4 → ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    Integrable g (fourPointMeasure pts) := by
  rw [fourPointMeasure, integrable_sum_dirac_iff fourPointWeights_ne_top]
  exact (hasSum_fintype _).summable

private lemma fourPointMeasure_singleton_ne_zero (pts : Fin 4 → ℝ × ℝ) (i : Fin 4) :
    fourPointMeasure pts {pts i} ≠ 0 := by
  intro hzero
  have hle : fourPointWeights i ≤ fourPointMeasure pts {pts i} := by
    rw [fourPointMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
    calc fourPointWeights i
        = (fourPointWeights i • Measure.dirac (pts i)) {pts i} := by simp
      _ ≤ ∑' j : Fin 4, (fourPointWeights j • Measure.dirac (pts j)) {pts i} :=
          le_tsum (fun j ↦ (fourPointWeights j • Measure.dirac (pts j)) {pts i}) i
  rw [hzero, nonpos_iff_eq_zero] at hle
  fin_cases i <;> simp [fourPointWeights] at hle

private lemma eq_const_of_ae_eq_of_singleton_ne_zero {α β : Type*} [MeasurableSpace α]
    {P : Measure α} {f : α → β} {x : α} {c : β}
    (hf : f =ᵐ[P] fun _ ↦ c) (hx : P {x} ≠ 0) : f x = c := by
  by_contra hne
  apply hx
  rw [← nonpos_iff_eq_zero]
  calc P {x} ≤ P {a | f a ≠ c} := measure_mono fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy
        rwa [Set.mem_ofPred_eq, hy]
    _ = 0 := ae_iff.mp hf

private lemma fourPointMeasure_nonconstant {pts : Fin 4 → ℝ × ℝ} {i₁ j₁ i₂ j₂ : Fin 4}
    (hfst : (pts i₁).1 ≠ (pts j₁).1) (hsnd : (pts i₂).2 ≠ (pts j₂).2) :
    (∀ c : ℝ, ¬ (Prod.fst =ᵐ[fourPointMeasure pts] fun _ ↦ c)) ∧
      (∀ c : ℝ, ¬ (Prod.snd =ᵐ[fourPointMeasure pts] fun _ ↦ c)) := by
  refine ⟨fun c hc ↦ hfst ?_, fun c hc ↦ hsnd ?_⟩
  · exact (eq_const_of_ae_eq_of_singleton_ne_zero hc
      (fourPointMeasure_singleton_ne_zero pts i₁)).trans
      (eq_const_of_ae_eq_of_singleton_ne_zero hc
        (fourPointMeasure_singleton_ne_zero pts j₁)).symm
  · exact (eq_const_of_ae_eq_of_singleton_ne_zero hc
      (fourPointMeasure_singleton_ne_zero pts i₂)).trans
      (eq_const_of_ae_eq_of_singleton_ne_zero hc
        (fourPointMeasure_singleton_ne_zero pts j₂)).symm

private noncomputable def calibratedNotUnbiasedPts : Fin 4 → ℝ × ℝ
  | 0 => (1 / 4, 1 / 3)
  | 1 => (3 / 4, 1 / 3)
  | 2 => (1 / 4, 2 / 3)
  | 3 => (3 / 4, 2 / 3)

private lemma fourPointMeasure_calibratedNotUnbiased_isCalibrated :
    IsCalibrated (fourPointMeasure calibratedNotUnbiasedPts) Prod.fst Prod.snd := by
  classical
  let P := fourPointMeasure calibratedNotUnbiasedPts
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_fourPointMeasure calibratedNotUnbiasedPts
  rw [isCalibrated_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_snd.comap_le
    (integrable_fourPointMeasure calibratedNotUnbiasedPts Prod.fst)
    (fun s _ _ ↦ (integrable_fourPointMeasure calibratedNotUnbiasedPts Prod.snd).integrableOn)
    ?_ (Measurable.of_comap_le le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  rintro s ⟨t, ht, rfl⟩ _
  have hs : MeasurableSet ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' t) := measurable_snd ht
  rw [setIntegral_fourPointMeasure _ hs, setIntegral_fourPointMeasure _ hs,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [fourPointWeights_toReal, calibratedNotUnbiasedPts, Set.indicator_apply,
    Set.mem_preimage]
  split_ifs <;> ring

private lemma fourPointMeasure_calibratedNotUnbiased_not_isUnbiased :
    ¬ IsUnbiased (fourPointMeasure calibratedNotUnbiasedPts) Prod.fst Prod.snd := by
  classical
  let P := fourPointMeasure calibratedNotUnbiasedPts
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_fourPointMeasure calibratedNotUnbiasedPts
  intro hunb
  rw [isUnbiased_def] at hunb
  let s : Set (ℝ × ℝ) := Prod.fst ⁻¹' {(1 / 4 : ℝ)}
  have hms : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] s :=
    ⟨{1 / 4}, measurableSet_singleton _, rfl⟩
  have hs : MeasurableSet s := measurable_fst.comap_le s hms
  have h1 : ∫ x in s, P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] x ∂P =
      ∫ x in s, x.2 ∂P :=
    setIntegral_condExp measurable_fst.comap_le
      (integrable_fourPointMeasure calibratedNotUnbiasedPts Prod.snd) hms
  have h2 : ∫ x in s, P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] x ∂P =
      ∫ x in s, x.1 ∂P :=
    setIntegral_congr_ae hs (hunb.mono fun _ hx _ ↦ hx)
  have h_eq : ∫ x in s, x.2 ∂P = ∫ x in s, x.1 ∂P := h1.symm.trans h2
  rw [setIntegral_fourPointMeasure _ hs, setIntegral_fourPointMeasure _ hs,
    Fin.sum_univ_four, Fin.sum_univ_four] at h_eq
  simp only [fourPointWeights_toReal, calibratedNotUnbiasedPts, s, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff] at h_eq
  norm_num at h_eq

/-- Non-degenerate interior witness on $(0, 1)^2$ showing that a pair `(pTrue, pPerc)` with
non-constant components can be calibrated without being unbiased. -/
theorem exists_isCalibrated_not_isUnbiased_on_Ioo :
    ∃ P : Measure (ℝ × ℝ),
      IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ω.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ c : ℝ, ¬ (Prod.fst =ᵐ[P] fun _ ↦ c)) ∧
      (∀ c : ℝ, ¬ (Prod.snd =ᵐ[P] fun _ ↦ c)) ∧
      IsCalibrated P Prod.fst Prod.snd ∧ ¬ IsUnbiased P Prod.fst Prod.snd := by
  have hnc := fourPointMeasure_nonconstant (pts := calibratedNotUnbiasedPts)
    (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 2)
    (by norm_num [calibratedNotUnbiasedPts]) (by norm_num [calibratedNotUnbiasedPts])
  refine ⟨fourPointMeasure calibratedNotUnbiasedPts,
    isProbabilityMeasure_fourPointMeasure _, ?_, hnc.1, hnc.2,
    fourPointMeasure_calibratedNotUnbiased_isCalibrated,
    fourPointMeasure_calibratedNotUnbiased_not_isUnbiased⟩
  refine ae_mem_fourPointMeasure (measurableSet_Ioo.prod measurableSet_Ioo) fun i ↦ ?_
  fin_cases i <;> simp [calibratedNotUnbiasedPts] <;> norm_num

private noncomputable def unbiasedNotCalibratedPts : Fin 4 → ℝ × ℝ
  | 0 => (1 / 3, 1 / 4)
  | 1 => (1 / 3, 3 / 4)
  | 2 => (2 / 3, 1 / 4)
  | 3 => (2 / 3, 3 / 4)

/-- Non-degenerate interior witness on $(0, 1)^2$ showing that a pair `(pTrue, pPerc)` with
non-constant components can be unbiased without being calibrated. -/
theorem exists_isUnbiased_not_isCalibrated_on_Ioo :
    ∃ P : Measure (ℝ × ℝ),
      IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ω.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ c : ℝ, ¬ (Prod.fst =ᵐ[P] fun _ ↦ c)) ∧
      (∀ c : ℝ, ¬ (Prod.snd =ᵐ[P] fun _ ↦ c)) ∧
      IsUnbiased P Prod.fst Prod.snd ∧ ¬ IsCalibrated P Prod.fst Prod.snd := by
  classical
  let P := fourPointMeasure unbiasedNotCalibratedPts
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_fourPointMeasure _
  have hae_Ioo : ∀ᵐ ω ∂P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ω.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_mem_fourPointMeasure (measurableSet_Ioo.prod measurableSet_Ioo) fun i ↦ ?_
    fin_cases i <;> simp [unbiasedNotCalibratedPts] <;> norm_num
  have hnc := fourPointMeasure_nonconstant (pts := unbiasedNotCalibratedPts)
    (i₁ := 0) (j₁ := 2) (i₂ := 0) (j₂ := 1)
    (by norm_num [unbiasedNotCalibratedPts]) (by norm_num [unbiasedNotCalibratedPts])
  have hunb : IsUnbiased P Prod.fst Prod.snd := by
    rw [isUnbiased_def]
    refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
      (integrable_fourPointMeasure unbiasedNotCalibratedPts Prod.snd)
      (fun s _ _ ↦ (integrable_fourPointMeasure unbiasedNotCalibratedPts Prod.fst).integrableOn)
      ?_ (Measurable.of_comap_le le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
    rintro s ⟨t, ht, rfl⟩ _
    have hs : MeasurableSet ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' t) := measurable_fst ht
    rw [setIntegral_fourPointMeasure _ hs, setIntegral_fourPointMeasure _ hs,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [fourPointWeights_toReal, unbiasedNotCalibratedPts, Set.indicator_apply,
      Set.mem_preimage]
    split_ifs <;> ring
  have hncal : ¬ IsCalibrated P Prod.fst Prod.snd := by
    intro hcal
    rw [isCalibrated_def] at hcal
    let s : Set (ℝ × ℝ) := Prod.snd ⁻¹' {(1 / 4 : ℝ)}
    have hms : MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance] s :=
      ⟨{1 / 4}, measurableSet_singleton _, rfl⟩
    have hs : MeasurableSet s := measurable_snd.comap_le s hms
    have h1 : ∫ x in s, P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] x ∂P =
        ∫ x in s, x.1 ∂P :=
      setIntegral_condExp measurable_snd.comap_le
        (integrable_fourPointMeasure unbiasedNotCalibratedPts Prod.fst) hms
    have h2 : ∫ x in s, P[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] x ∂P =
        ∫ x in s, x.2 ∂P :=
      setIntegral_congr_ae hs (hcal.mono fun _ hx _ ↦ hx)
    have h_eq : ∫ x in s, x.1 ∂P = ∫ x in s, x.2 ∂P := h1.symm.trans h2
    rw [setIntegral_fourPointMeasure _ hs, setIntegral_fourPointMeasure _ hs,
      Fin.sum_univ_four, Fin.sum_univ_four] at h_eq
    simp only [fourPointWeights_toReal, unbiasedNotCalibratedPts, s, Set.indicator_apply,
      Set.mem_preimage, Set.mem_singleton_iff] at h_eq
    norm_num at h_eq
  exact ⟨P, inferInstance, hae_Ioo, hnc.1, hnc.2, hunb, hncal⟩

end CalibrationVsUnbiased

/-! ### Part 3: Error-squared principle in bets against nature (`\label{sec:nature}`) -/

section SmoothNatureBets

/-- Opportunity cost of acting on perceived probability `pPerc` instead of true probability
`pTrue`, where `gain x p` is the expected utility of action `x` at probability `p` and `xOpt p`
is the chosen action at probability `p`:
$\mathbf{cost}(p_{\mathrm{perc}}) =
\mathbf{gain}(x_{\mathrm{opt}}(p_{\mathrm{true}}), p_{\mathrm{true}}) -
\mathbf{gain}(x_{\mathrm{opt}}(p_{\mathrm{perc}}), p_{\mathrm{true}})$. -/
noncomputable def natureActionCost (gain : ℝ → ℝ → ℝ) (xOpt : ℝ → ℝ) (pTrue pPerc : ℝ) : ℝ :=
  gain (xOpt pTrue) pTrue - gain (xOpt pPerc) pTrue

lemma natureActionCost_def (gain : ℝ → ℝ → ℝ) (xOpt : ℝ → ℝ) (pTrue pPerc : ℝ) :
    natureActionCost gain xOpt pTrue pPerc =
      gain (xOpt pTrue) pTrue - gain (xOpt pPerc) pTrue := rfl

@[simp, grind =]
lemma natureActionCost_self (gain : ℝ → ℝ → ℝ) (xOpt : ℝ → ℝ) (pTrue : ℝ) :
    natureActionCost gain xOpt pTrue pTrue = 0 := by
  simp [natureActionCost_def]

private lemma peano_taylor_second_zero {g g' : ℝ → ℝ} {x₀ g'' : ℝ}
    (hg : ∀ᶠ x in 𝓝 x₀, HasDerivAt g (g' x) x) (hg0 : g' x₀ = 0)
    (hg' : HasDerivAt g' g'' x₀) :
    (fun x ↦ g x - g x₀ - (1 / 2) * g'' * (x - x₀) ^ 2) =o[𝓝 x₀] (fun x ↦ (x - x₀) ^ 2) := by
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hg
  let R : ℝ → ℝ := fun x ↦ g x - g x₀ - (1 / 2) * g'' * (x - x₀) ^ 2
  let R' : ℝ → ℝ := fun x ↦ g' x - g'' * (x - x₀)
  have hR_deriv : ∀ x ∈ Metric.ball x₀ r, HasDerivWithinAt R (R' x) (Metric.ball x₀ r) x := by
    intro x hx
    have hx_sub : HasDerivAt (fun t ↦ (1 / 2) * g'' * (t - x₀) ^ 2) (g'' * (x - x₀)) x := by
      have hpow : HasDerivAt (fun t ↦ (t - x₀) ^ 2) (2 * (x - x₀)) x := by
        simpa using ((hasDerivAt_id x).sub_const x₀).fun_pow 2
      convert hpow.const_mul ((1 / 2) * g'') using 1
      ring
    exact (((hball hx).sub_const (g x₀)).sub hx_sub).hasDerivWithinAt
  have hR'_o : R' =o[𝓝[Metric.ball x₀ r] x₀] fun x ↦ (x - x₀) ^ 1 := by
    have ho : (fun x ↦ g' x - g' x₀ - g'' * (x - x₀)) =o[𝓝 x₀] fun x ↦ x - x₀ := by
      simpa only [smul_eq_mul, mul_comm] using hg'.isLittleO
    simpa only [R', hg0, sub_zero, pow_one] using ho.mono nhdsWithin_le_nhds
  have hR_o := (convex_ball x₀ r).isLittleO_pow_succ_real (Metric.mem_ball_self hr0)
    hR_deriv hR'_o
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))] at hR_o
  simpa only [R, sub_self, mul_zero, zero_pow two_ne_zero, sub_zero] using hR_o

private lemma natureActionCost_asymptotics_of_remainder {gain : ℝ → ℝ → ℝ} {xOpt : ℝ → ℝ}
    {pTrue d g'' : ℝ} (hxOpt : HasDerivAt xOpt d pTrue)
    (hrem : (fun x ↦ gain x pTrue - gain (xOpt pTrue) pTrue -
        (1 / 2) * g'' * (x - xOpt pTrue) ^ 2) =o[𝓝 (xOpt pTrue)]
      fun x ↦ (x - xOpt pTrue) ^ 2) :
    Tendsto (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc / (pPerc - pTrue) ^ 2)
      (𝓝[≠] pTrue) (𝓝 (-(1 / 2) * g'' * d ^ 2)) ∧
      (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc) =O[𝓝 pTrue]
        fun pPerc ↦ (pPerc - pTrue) ^ 2 := by
  have hx_cont : Tendsto xOpt (𝓝 pTrue) (𝓝 (xOpt pTrue)) := hxOpt.continuousAt.tendsto
  have hx_bigO : (fun p ↦ xOpt p - xOpt pTrue) =O[𝓝 pTrue] fun p ↦ p - pTrue :=
    hxOpt.isBigO_sub
  have hx_sq_bigO : (fun p ↦ (xOpt p - xOpt pTrue) ^ 2) =O[𝓝 pTrue] fun p ↦ (p - pTrue) ^ 2 := by
    simpa only [sq] using hx_bigO.mul hx_bigO
  have hcomp_o : (fun p ↦ gain (xOpt p) pTrue - gain (xOpt pTrue) pTrue -
      (1 / 2) * g'' * (xOpt p - xOpt pTrue) ^ 2) =o[𝓝 pTrue]
      fun p ↦ (p - pTrue) ^ 2 :=
    (hrem.comp_tendsto hx_cont).trans_isBigO hx_sq_bigO
  have hcost_eq : ∀ p, natureActionCost gain xOpt pTrue p =
      -(1 / 2) * g'' * (xOpt p - xOpt pTrue) ^ 2 -
        (gain (xOpt p) pTrue - gain (xOpt pTrue) pTrue -
          (1 / 2) * g'' * (xOpt p - xOpt pTrue) ^ 2) := by
    intro p
    rw [natureActionCost_def]
    ring
  refine ⟨?_, ?_⟩
  · have hslope : Tendsto (fun p ↦ (xOpt p - xOpt pTrue) / (p - pTrue)) (𝓝[≠] pTrue) (𝓝 d) := by
      simpa only [← slope_def_field] using hxOpt.tendsto_slope
    have hmain : Tendsto (fun p ↦ -(1 / 2) * g'' * ((xOpt p - xOpt pTrue) / (p - pTrue)) ^ 2)
        (𝓝[≠] pTrue) (𝓝 (-(1 / 2) * g'' * d ^ 2)) :=
      tendsto_const_nhds.mul (hslope.pow 2)
    have hrem_div : Tendsto
        (fun p ↦ (gain (xOpt p) pTrue - gain (xOpt pTrue) pTrue -
          (1 / 2) * g'' * (xOpt p - xOpt pTrue) ^ 2) / (p - pTrue) ^ 2)
        (𝓝[≠] pTrue) (𝓝 0) :=
      (hcomp_o.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
    have hsub := hmain.sub hrem_div
    rw [sub_zero] at hsub
    refine hsub.congr' (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [hcost_eq p, div_pow, mul_div_assoc', ← sub_div]
  · have hquad_bigO : (fun p ↦ -(1 / 2) * g'' * (xOpt p - xOpt pTrue) ^ 2) =O[𝓝 pTrue]
        fun p ↦ (p - pTrue) ^ 2 :=
      hx_sq_bigO.const_mul_left _
    simpa only [← hcost_eq] using hquad_bigO.sub hcomp_o.isBigO

/-- Error-squared quadratic asymptotic for smooth optimization against nature (first- and
second-derivative formulation): if `xOpt` has derivative `d` at `pTrue` and
$x \mapsto \mathbf{gain}(x, p_{\mathrm{true}})$ is differentiable near `xOpt pTrue` with
vanishing first derivative at `xOpt pTrue` and second derivative `g''` at `xOpt pTrue`, then
$\mathbf{cost}(p_{\mathrm{perc}}) / (p_{\mathrm{perc}} - p_{\mathrm{true}})^2 \to
-\frac{1}{2} g'' d^2$ as $p_{\mathrm{perc}} \to p_{\mathrm{true}}$ ($p_{\mathrm{perc}} \ne
p_{\mathrm{true}}$), and $\mathbf{cost}(p_{\mathrm{perc}}) = O((p_{\mathrm{perc}} -
p_{\mathrm{true}})^2)$. -/
theorem natureActionCost_tendsto_of_hasDerivAt {gain : ℝ → ℝ → ℝ} {xOpt g' : ℝ → ℝ}
    {pTrue d g'' : ℝ} (hxOpt : HasDerivAt xOpt d pTrue)
    (hg : ∀ᶠ x in 𝓝 (xOpt pTrue), HasDerivAt (fun t ↦ gain t pTrue) (g' x) x)
    (hg0 : g' (xOpt pTrue) = 0) (hg' : HasDerivAt g' g'' (xOpt pTrue)) :
    Tendsto (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc / (pPerc - pTrue) ^ 2)
      (𝓝[≠] pTrue) (𝓝 (-(1 / 2) * g'' * d ^ 2)) :=
  (natureActionCost_asymptotics_of_remainder hxOpt (peano_taylor_second_zero hg hg0 hg')).1

/-- Big-O quadratic scaling of `natureActionCost` under the `HasDerivAt` hypotheses. -/
theorem natureActionCost_isBigO_of_hasDerivAt {gain : ℝ → ℝ → ℝ} {xOpt g' : ℝ → ℝ}
    {pTrue d g'' : ℝ} (hxOpt : HasDerivAt xOpt d pTrue)
    (hg : ∀ᶠ x in 𝓝 (xOpt pTrue), HasDerivAt (fun t ↦ gain t pTrue) (g' x) x)
    (hg0 : g' (xOpt pTrue) = 0) (hg' : HasDerivAt g' g'' (xOpt pTrue)) :
    (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc) =O[𝓝 pTrue]
      fun pPerc ↦ (pPerc - pTrue) ^ 2 :=
  (natureActionCost_asymptotics_of_remainder hxOpt (peano_taylor_second_zero hg hg0 hg')).2

private lemma contDiffAt_two_taylor_remainder {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g x₀) (hg0 : deriv g x₀ = 0) :
    (fun x ↦ g x - g x₀ - (1 / 2) * iteratedDeriv 2 g x₀ * (x - x₀) ^ 2) =o[𝓝 x₀]
      fun x ↦ (x - x₀) ^ 2 := by
  obtain ⟨u, huo, hxu, hcont⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp huo x₀ hxu
  have hball_cont : ContDiffOn ℝ 2 g (Metric.ball x₀ r) :=
    hcont.mono fun y hy ↦ ⟨by simp, hball hy⟩
  have htay := taylor_isLittleO (convex_ball x₀ r) (Metric.mem_ball_self hr0) hball_cont
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))] at htay
  have hud : UniqueDiffOn ℝ (Metric.ball x₀ r) := Metric.isOpen_ball.uniqueDiffOn
  have hmem : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr0
  have hd0 : iteratedDerivWithin 0 g (Metric.ball x₀ r) x₀ = g x₀ := by simp
  have hd1 : iteratedDerivWithin 1 g (Metric.ball x₀ r) x₀ = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hud (hg.of_le (by norm_num)) hmem,
      iteratedDeriv_one, hg0]
  have hd2 : iteratedDerivWithin 2 g (Metric.ball x₀ r) x₀ = iteratedDeriv 2 g x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv hud hg hmem
  refine htay.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hd0, hd1, hd2]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
    Nat.factorial_one, pow_one, mul_zero, add_zero, Nat.factorial_two, Nat.cast_ofNat, one_div]
  ring

/-- Error-squared quadratic asymptotic for `C^2` smooth optimization against nature: if
`xOpt` has derivative `d` at `pTrue` and $x \mapsto \mathbf{gain}(x, p_{\mathrm{true}})$ is `C^2`
at `xOpt pTrue` with vanishing first derivative, then
$\mathbf{cost}(p_{\mathrm{perc}}) / (p_{\mathrm{perc}} - p_{\mathrm{true}})^2 \to
-\frac{1}{2} g''(x_{\mathrm{opt}}(p_{\mathrm{true}})) d^2$. -/
theorem natureActionCost_tendsto_of_contDiffAt {gain : ℝ → ℝ → ℝ} {xOpt : ℝ → ℝ} {pTrue d : ℝ}
    (hxOpt : HasDerivAt xOpt d pTrue)
    (hg : ContDiffAt ℝ 2 (fun x ↦ gain x pTrue) (xOpt pTrue))
    (hg0 : deriv (fun x ↦ gain x pTrue) (xOpt pTrue) = 0) :
    Tendsto (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc / (pPerc - pTrue) ^ 2)
      (𝓝[≠] pTrue)
      (𝓝 (-(1 / 2) * iteratedDeriv 2 (fun x ↦ gain x pTrue) (xOpt pTrue) * d ^ 2)) :=
  (natureActionCost_asymptotics_of_remainder hxOpt (contDiffAt_two_taylor_remainder hg hg0)).1

/-- Big-O quadratic scaling of `natureActionCost` under `ContDiffAt ℝ 2` and vanishing first
derivative. -/
theorem natureActionCost_isBigO_of_contDiffAt {gain : ℝ → ℝ → ℝ} {xOpt : ℝ → ℝ} {pTrue d : ℝ}
    (hxOpt : HasDerivAt xOpt d pTrue)
    (hg : ContDiffAt ℝ 2 (fun x ↦ gain x pTrue) (xOpt pTrue))
    (hg0 : deriv (fun x ↦ gain x pTrue) (xOpt pTrue) = 0) :
    (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc) =O[𝓝 pTrue]
      fun pPerc ↦ (pPerc - pTrue) ^ 2 :=
  (natureActionCost_asymptotics_of_remainder hxOpt (contDiffAt_two_taylor_remainder hg hg0)).2

/-- Local-maximum specialization of the smooth optimization error-squared theorem: if `xOpt pTrue`
is a local maximizer of the `C^2` gain function $x \mapsto \mathbf{gain}(x, p_{\mathrm{true}})$,
then the first derivative vanishes automatically and the limiting quadratic coefficient is
nonnegative. -/
theorem natureActionCost_tendsto_of_isLocalMax {gain : ℝ → ℝ → ℝ} {xOpt : ℝ → ℝ} {pTrue d : ℝ}
    (hxOpt : HasDerivAt xOpt d pTrue)
    (hg : ContDiffAt ℝ 2 (fun x ↦ gain x pTrue) (xOpt pTrue))
    (hmax : IsLocalMax (fun x ↦ gain x pTrue) (xOpt pTrue)) :
    Tendsto (fun pPerc ↦ natureActionCost gain xOpt pTrue pPerc / (pPerc - pTrue) ^ 2)
      (𝓝[≠] pTrue)
      (𝓝 (-(1 / 2) * iteratedDeriv 2 (fun x ↦ gain x pTrue) (xOpt pTrue) * d ^ 2)) ∧
      0 ≤ -(1 / 2) * iteratedDeriv 2 (fun x ↦ gain x pTrue) (xOpt pTrue) * d ^ 2 := by
  have htend := natureActionCost_tendsto_of_contDiffAt hxOpt hg hmax.deriv_eq_zero
  refine ⟨htend, ?_⟩
  have hnonneg : ∀ᶠ pPerc in 𝓝[≠] pTrue,
      0 ≤ natureActionCost gain xOpt pTrue pPerc / (pPerc - pTrue) ^ 2 := by
    have hcomp : ∀ᶠ pPerc in 𝓝 pTrue,
        gain (xOpt pPerc) pTrue ≤ gain (xOpt pTrue) pTrue :=
      hxOpt.continuousAt.tendsto.eventually hmax
    filter_upwards [hcomp.filter_mono nhdsWithin_le_nhds] with pPerc hp
    rw [natureActionCost_def]
    exact div_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)
  exact ge_of_tendsto htend hnonneg

/-- Concrete non-degenerate smooth-optimization sanity check with quadratic gain
$\mathbf{gain}(x, p) = p x - x^2 / 2$ and optimal choice $x_{\mathrm{opt}}(p) = p$. -/
theorem natureActionCost_quadratic_example (pTrue pPerc : ℝ) :
    let gain : ℝ → ℝ → ℝ := fun x p ↦ p * x - x ^ 2 / 2
    let xOpt : ℝ → ℝ := id
    natureActionCost gain xOpt pTrue pPerc = (pPerc - pTrue) ^ 2 / 2 ∧
      Tendsto (fun p ↦ natureActionCost gain xOpt pTrue p / (p - pTrue) ^ 2)
        (𝓝[≠] pTrue) (𝓝 (1 / 2)) := by
  intro gain xOpt
  have hformula : ∀ p, natureActionCost gain xOpt pTrue p = (p - pTrue) ^ 2 / 2 := by
    intro p
    rw [natureActionCost_def]
    dsimp only [gain, xOpt, id_eq]
    ring
  refine ⟨hformula pPerc, ?_⟩
  have hconst : ∀ᶠ p in 𝓝[≠] pTrue,
      natureActionCost gain xOpt pTrue p / (p - pTrue) ^ 2 = 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hne : p - pTrue ≠ 0 := sub_ne_zero.mpr hp
    rw [hformula p]
    field_simp [hne]
  exact tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)

end SmoothNatureBets

section WeddingVenueExample

private lemma ite_of_pos {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_of_neg {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-- Expected utility of choosing the outdoor wedding venue A when rain occurs with probability `p`,
giving utility `a` on no rain and `b` on rain: $p b + (1 - p) a$. -/
def weddingUtilA (a b p : ℝ) : ℝ := p * b + (1 - p) * a

lemma weddingUtilA_def (a b p : ℝ) : weddingUtilA a b p = p * b + (1 - p) * a := rfl

/-- Expected utility of choosing the indoor wedding venue B when rain occurs with probability `p`,
giving utility `c` on no rain and `d` on rain: $p d + (1 - p) c$. -/
def weddingUtilB (c d p : ℝ) : ℝ := p * d + (1 - p) * c

lemma weddingUtilB_def (c d p : ℝ) : weddingUtilB c d p = p * d + (1 - p) * c := rfl

/-- Utility gap scale factor $z = a - b - c + d$ for the wedding-venue choice problem. -/
def weddingScale (a b c d : ℝ) : ℝ := a - b - c + d

lemma weddingScale_def (a b c d : ℝ) : weddingScale a b c d = a - b - c + d := rfl

/-- Critical rain probability $p_{\mathrm{crit}} = (a - c) / (a - b - c + d)$ at which the
expected utilities of venues A and B coincide. -/
noncomputable def weddingCritProb (a b c d : ℝ) : ℝ := (a - c) / (a - b - c + d)

lemma weddingCritProb_def (a b c d : ℝ) :
    weddingCritProb a b c d = (a - c) / (a - b - c + d) := rfl

/-- Positivity of `weddingScale a b c d` when `c < a` and `b < d`. -/
lemma weddingScale_pos {a b c d : ℝ} (hca : c < a) (hbd : b < d) :
    0 < weddingScale a b c d := by
  rw [weddingScale_def]
  linarith

/-- Under `c < a` and `b < d`, the indifference threshold `weddingCritProb a b c d` lies strictly
inside $(0, 1)$. -/
theorem weddingCritProb_mem_Ioo {a b c d : ℝ} (hca : c < a) (hbd : b < d) :
    weddingCritProb a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hz : 0 < a - b - c + d := weddingScale_pos hca hbd
  rw [weddingCritProb_def, Set.mem_Ioo]
  refine ⟨div_pos (sub_pos.mpr hca) hz, (div_lt_one hz).mpr ?_⟩
  linarith

/-- Odds ratio characterization $\frac{p_{\mathrm{crit}}}{1 - p_{\mathrm{crit}}} =
\frac{a - c}{d - b}$ of the wedding-venue critical probability. -/
theorem weddingCritProb_odds {a b c d : ℝ} (hca : c < a) (hbd : b < d) :
    weddingCritProb a b c d / (1 - weddingCritProb a b c d) = (a - c) / (d - b) := by
  have hz : a - b - c + d ≠ 0 := (weddingScale_pos hca hbd).ne'
  have h1 : 1 - (a - c) / (a - b - c + d) = (d - b) / (a - b - c + d) := by
    rw [one_sub_div hz]
    ring
  rw [weddingCritProb_def, h1, div_div_div_cancel_right₀ hz]

/-- Linear difference formula relating expected utilities of venues A and B. -/
lemma weddingUtilA_sub_weddingUtilB (a b c d p : ℝ) :
    weddingUtilA a b p - weddingUtilB c d p = (a - c) - p * weddingScale a b c d := by
  rw [weddingUtilA_def, weddingUtilB_def, weddingScale_def]
  ring

/-- Indifference at `weddingCritProb a b c d`: venues A and B yield equal expected utility. -/
theorem weddingUtilA_weddingCritProb_eq {a b c d : ℝ} (hca : c < a) (hbd : b < d) :
    weddingUtilA a b (weddingCritProb a b c d) = weddingUtilB c d (weddingCritProb a b c d) := by
  have hz : weddingScale a b c d ≠ 0 := (weddingScale_pos hca hbd).ne'
  rw [← sub_eq_zero, weddingUtilA_sub_weddingUtilB, weddingCritProb_def, ← weddingScale_def,
    div_mul_cancel₀ _ hz, sub_self]

/-- Venue A strictly outperforms venue B if and only if $p < p_{\mathrm{crit}}$. -/
theorem weddingUtilA_gt_weddingUtilB_iff {a b c d p : ℝ} (hca : c < a) (hbd : b < d) :
    weddingUtilA a b p > weddingUtilB c d p ↔ p < weddingCritProb a b c d := by
  have hz : 0 < weddingScale a b c d := weddingScale_pos hca hbd
  rw [gt_iff_lt, ← sub_pos, weddingUtilA_sub_weddingUtilB, weddingCritProb_def,
    ← weddingScale_def, lt_div_iff₀ hz]
  exact sub_pos

/-- Venue B strictly outperforms venue A if and only if $p_{\mathrm{crit}} < p$. -/
theorem weddingUtilB_gt_weddingUtilA_iff {a b c d p : ℝ} (hca : c < a) (hbd : b < d) :
    weddingUtilB c d p > weddingUtilA a b p ↔ weddingCritProb a b c d < p := by
  have hz : 0 < weddingScale a b c d := weddingScale_pos hca hbd
  rw [gt_iff_lt, ← sub_pos, ← neg_sub (weddingUtilA a b p), weddingUtilA_sub_weddingUtilB,
    weddingCritProb_def, ← weddingScale_def, div_lt_iff₀ hz]
  constructor <;> intro h <;> linarith

/-- Opportunity cost of choosing the venue optimal under `pPerc` when the true probability is
`pTrue` in the wedding-venue binary decision problem. -/
noncomputable def weddingCost (a b c d pTrue pPerc : ℝ) : ℝ :=
  max (weddingUtilA a b pTrue) (weddingUtilB c d pTrue) -
    if pPerc < weddingCritProb a b c d then weddingUtilA a b pTrue else weddingUtilB c d pTrue

lemma weddingCost_def (a b c d pTrue pPerc : ℝ) :
    weddingCost a b c d pTrue pPerc =
      max (weddingUtilA a b pTrue) (weddingUtilB c d pTrue) -
        if pPerc < weddingCritProb a b c d then weddingUtilA a b pTrue
        else weddingUtilB c d pTrue := rfl

/-- Nonnegativity of `weddingCost`. -/
lemma weddingCost_nonneg (a b c d pTrue pPerc : ℝ) :
    0 ≤ weddingCost a b c d pTrue pPerc := by
  rw [weddingCost_def]
  split_ifs
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact sub_nonneg.mpr (le_max_right _ _)

/-- Zero opportunity cost when both `pTrue` and `pPerc` lie strictly below `pCrit`. -/
theorem weddingCost_eq_zero_of_lt {a b c d pTrue pPerc : ℝ} (hca : c < a) (hbd : b < d)
    (htrue : pTrue < weddingCritProb a b c d) (hperc : pPerc < weddingCritProb a b c d) :
    weddingCost a b c d pTrue pPerc = 0 := by
  have hgt : weddingUtilB c d pTrue ≤ weddingUtilA a b pTrue :=
    ((weddingUtilA_gt_weddingUtilB_iff hca hbd).mpr htrue).le
  rw [weddingCost_def, ite_of_pos hperc, max_eq_left hgt, sub_self]

/-- Zero opportunity cost when both `pTrue` and `pPerc` lie at or above `pCrit`. -/
theorem weddingCost_eq_zero_of_le {a b c d pTrue pPerc : ℝ} (hca : c < a) (hbd : b < d)
    (htrue : weddingCritProb a b c d ≤ pTrue) (hperc : weddingCritProb a b c d ≤ pPerc) :
    weddingCost a b c d pTrue pPerc = 0 := by
  have hge : weddingUtilA a b pTrue ≤ weddingUtilB c d pTrue := by
    by_contra hlt
    push Not at hlt
    exact absurd htrue (not_le_of_gt ((weddingUtilA_gt_weddingUtilB_iff hca hbd).mp hlt))
  rw [weddingCost_def, ite_of_neg (not_lt_of_ge hperc), max_eq_right hge, sub_self]

/-- Piecewise threshold cost $|p_{\mathrm{true}} - p_{\mathrm{crit}}| \cdot z$ when
$p_{\mathrm{true}}$ and $p_{\mathrm{perc}}$ lie on opposite sides of $p_{\mathrm{crit}}$, and $0$
otherwise. -/
noncomputable def weddingThresholdCost (z pCrit pTrue pPerc : ℝ) : ℝ :=
  if (pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue) then
    |pTrue - pCrit| * z
  else 0

lemma weddingThresholdCost_def (z pCrit pTrue pPerc : ℝ) :
    weddingThresholdCost z pCrit pTrue pPerc =
      if (pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue) then
        |pTrue - pCrit| * z
      else 0 := rfl

/-- Exact equality between `weddingCost` and `weddingThresholdCost` under `c < a` and `b < d`. -/
theorem weddingCost_eq_weddingThresholdCost {a b c d : ℝ} (hca : c < a) (hbd : b < d)
    (pTrue pPerc : ℝ) :
    weddingCost a b c d pTrue pPerc =
      weddingThresholdCost (weddingScale a b c d) (weddingCritProb a b c d) pTrue pPerc := by
  let pCrit := weddingCritProb a b c d
  let z := weddingScale a b c d
  have hz : weddingScale a b c d ≠ 0 := (weddingScale_pos hca hbd).ne'
  have hdiff : weddingUtilA a b pTrue - weddingUtilB c d pTrue = (pCrit - pTrue) * z := by
    rw [weddingUtilA_sub_weddingUtilB]
    dsimp only [pCrit, z]
    rw [weddingCritProb_def, ← weddingScale_def, sub_mul, div_mul_cancel₀ _ hz]
  rcases lt_or_ge pTrue pCrit with ht_lt | ht_le <;> rcases lt_or_ge pPerc pCrit with hp_lt | hp_le
  · rw [weddingCost_eq_zero_of_lt hca hbd ht_lt hp_lt, weddingThresholdCost_def, ite_of_neg]
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · have hgt : weddingUtilB c d pTrue ≤ weddingUtilA a b pTrue :=
      ((weddingUtilA_gt_weddingUtilB_iff hca hbd).mpr ht_lt).le
    rw [weddingCost_def, ite_of_neg (not_lt_of_ge hp_le), max_eq_left hgt, hdiff,
      weddingThresholdCost_def, ite_of_pos (Or.inl ⟨ht_lt, hp_le⟩),
      abs_of_neg (sub_neg.mpr ht_lt)]
    ring
  · have hle : weddingUtilA a b pTrue ≤ weddingUtilB c d pTrue := by
      by_contra hlt
      push Not at hlt
      exact absurd ht_le (not_le_of_gt ((weddingUtilA_gt_weddingUtilB_iff hca hbd).mp hlt))
    rw [weddingCost_def, ite_of_pos hp_lt, max_eq_right hle, ← neg_sub (weddingUtilA a b pTrue),
      hdiff, weddingThresholdCost_def, ite_of_pos (Or.inr ⟨hp_lt, ht_le⟩),
      abs_of_nonneg (sub_nonneg.mpr ht_le)]
    ring
  · rw [weddingCost_eq_zero_of_le hca hbd ht_le hp_le, weddingThresholdCost_def, ite_of_neg]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith

/-- Explicit opposite-side formula for `weddingCost`: when `pTrue` and `pPerc` lie on opposite
sides of `pCrit`, the cost equals $|p_{\mathrm{true}} - p_{\mathrm{crit}}| \cdot z$. -/
theorem weddingCost_eq_abs_sub_mul_scale_of_opposite {a b c d pTrue pPerc : ℝ}
    (hca : c < a) (hbd : b < d)
    (hopp : (pTrue < weddingCritProb a b c d ∧ weddingCritProb a b c d ≤ pPerc) ∨
      (pPerc < weddingCritProb a b c d ∧ weddingCritProb a b c d ≤ pTrue)) :
    weddingCost a b c d pTrue pPerc =
      |pTrue - weddingCritProb a b c d| * weddingScale a b c d := by
  rw [weddingCost_eq_weddingThresholdCost hca hbd, weddingThresholdCost_def, ite_of_pos hopp]

private lemma weddingThresholdCost_eq_indicator (z pTrue pPerc : ℝ) :
    (fun pCrit ↦ weddingThresholdCost z pCrit pTrue pPerc) =
      (Set.Ioc (min pTrue pPerc) (max pTrue pPerc)).indicator
        (fun pCrit ↦ if pTrue ≤ pPerc then (pCrit - pTrue) * z else (pTrue - pCrit) * z) := by
  ext pCrit
  rw [weddingThresholdCost_def, Set.indicator_apply]
  rcases le_or_gt pTrue pPerc with h | h
  · rw [min_eq_left h, max_eq_right h, ite_of_pos h]
    by_cases hm : pCrit ∈ Set.Ioc pTrue pPerc
    · rw [ite_of_pos hm]
      have hcond : (pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue) :=
        Or.inl hm
      rw [ite_of_pos hcond, abs_of_neg (sub_neg.mpr hm.1)]
      ring
    · rw [ite_of_neg hm]
      have hcond : ¬ ((pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue)) := by
        rintro (h1 | h2)
        · exact hm h1
        · linarith [h, h2.1, h2.2]
      rw [ite_of_neg hcond]
  · rw [min_eq_right h.le, max_eq_left h.le, ite_of_neg (not_le_of_gt h)]
    by_cases hm : pCrit ∈ Set.Ioc pPerc pTrue
    · rw [ite_of_pos hm]
      have hcond : (pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue) :=
        Or.inr hm
      rw [ite_of_pos hcond, abs_of_nonneg (sub_nonneg.mpr hm.2)]
    · rw [ite_of_neg hm]
      have hcond : ¬ ((pTrue < pCrit ∧ pCrit ≤ pPerc) ∨ (pPerc < pCrit ∧ pCrit ≤ pTrue)) := by
        rintro (h1 | h2)
        · linarith [h, h1.1, h1.2]
        · exact hm h2
      rw [ite_of_neg hcond]

private lemma intervalIntegral_weddingThresholdCost_branch (z pTrue pPerc : ℝ) :
    (∫ pCrit in min pTrue pPerc..max pTrue pPerc,
      if pTrue ≤ pPerc then (pCrit - pTrue) * z else (pTrue - pCrit) * z) =
      z / 2 * (pPerc - pTrue) ^ 2 := by
  rcases le_or_gt pTrue pPerc with h | h
  · rw [min_eq_left h, max_eq_right h]
    simp_rw [ite_of_pos h]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [min_eq_right h.le, max_eq_left h.le]
    simp_rw [ite_of_neg (not_le_of_gt h)]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

private lemma integrableOn_weddingThresholdCost (z pTrue pPerc : ℝ) :
    IntegrableOn (fun pCrit ↦ weddingThresholdCost z pCrit pTrue pPerc)
      (Set.Ioc (min pTrue pPerc) (max pTrue pPerc)) := by
  have hcont : Continuous fun pCrit ↦
      if pTrue ≤ pPerc then (pCrit - pTrue) * z else (pTrue - pCrit) * z := by
    by_cases h : pTrue ≤ pPerc
    · simp only [ite_of_pos h]; fun_prop
    · simp only [ite_of_neg h]; fun_prop
  rw [weddingThresholdCost_eq_indicator]
  exact ((hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ioc)

/-- Exact Lebesgue integral of the piecewise threshold cost over $\mathbb{R}$:
$\int \mathrm{weddingThresholdCost}\,z\,p_{\mathrm{crit}}\,p_{\mathrm{true}}\,p_{\mathrm{perc}}
\,\mathrm{d}p_{\mathrm{crit}} = \frac{z}{2} (p_{\mathrm{perc}} - p_{\mathrm{true}})^2$. -/
theorem integral_weddingThresholdCost_eq (z pTrue pPerc : ℝ) :
    ∫ pCrit, weddingThresholdCost z pCrit pTrue pPerc = z / 2 * (pPerc - pTrue) ^ 2 := by
  rw [weddingThresholdCost_eq_indicator, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le min_le_max]
  exact intervalIntegral_weddingThresholdCost_branch z pTrue pPerc

/-- Exact expected cost under a uniform threshold prior `TauCeti.Probability.uniformMeasure u v`
when $u < v$ and $p_{\mathrm{true}}, p_{\mathrm{perc}} \in [u, v]$:
$\mathbb{E}_{p_{\mathrm{crit}} \sim \mathrm{Unif}(u, v)}[\mathrm{weddingThresholdCost}] =
\frac{z}{2 (v - u)} (p_{\mathrm{perc}} - p_{\mathrm{true}})^2$. -/
theorem integral_weddingThresholdCost_uniformMeasure {u v : ℝ} (huv : u < v)
    {pTrue pPerc : ℝ} (hpTrue : pTrue ∈ Set.Icc u v) (hpPerc : pPerc ∈ Set.Icc u v)
    (z : ℝ) :
    ∫ pCrit, weddingThresholdCost z pCrit pTrue pPerc
        ∂(TauCeti.Probability.uniformMeasure u v) =
      z / (2 * (v - u)) * (pPerc - pTrue) ^ 2 := by
  rw [TauCeti.Probability.integral_uniformMeasure huv.le, smul_eq_mul,
    intervalIntegral.integral_of_le huv.le, weddingThresholdCost_eq_indicator,
    setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc (min pTrue pPerc) (max pTrue pPerc) ⊆ Set.Ioc u v := by
    refine Set.Ioc_subset_Ioc ?_ ?_
    · exact le_min hpTrue.1 hpPerc.1
    · exact max_le hpTrue.2 hpPerc.2
  rw [Set.inter_eq_right.mpr hsub, ← intervalIntegral.integral_of_le min_le_max,
    intervalIntegral_weddingThresholdCost_branch]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Two-sided quadratic expectation bounds for `weddingThresholdCost` against any integrable
density function `f` satisfying $m \le f(t) \le M$ on
$[\min(p_{\mathrm{true}}, p_{\mathrm{perc}}), \max(p_{\mathrm{true}}, p_{\mathrm{perc}})]$:
$(m z / 2)(p_{\mathrm{perc}} - p_{\mathrm{true}})^2 \le
\int \mathrm{weddingThresholdCost}(z, p_{\mathrm{crit}}, p_{\mathrm{true}}, p_{\mathrm{perc}})
f(p_{\mathrm{crit}}) \, \mathrm{d}p_{\mathrm{crit}} \le
(M z / 2)(p_{\mathrm{perc}} - p_{\mathrm{true}})^2$. -/
theorem integral_weddingThresholdCost_mul_density_bounds {f : ℝ → ℝ} {z m M pTrue pPerc : ℝ}
    (hz : 0 ≤ z)
    (hm : ∀ t ∈ Set.Icc (min pTrue pPerc) (max pTrue pPerc), m ≤ f t)
    (hM : ∀ t ∈ Set.Icc (min pTrue pPerc) (max pTrue pPerc), f t ≤ M)
    (hf : IntegrableOn f (Set.Icc (min pTrue pPerc) (max pTrue pPerc))) :
    (m * z / 2) * (pPerc - pTrue) ^ 2 ≤
        ∫ pCrit, weddingThresholdCost z pCrit pTrue pPerc * f pCrit ∧
      ∫ pCrit, weddingThresholdCost z pCrit pTrue pPerc * f pCrit ≤
        (M * z / 2) * (pPerc - pTrue) ^ 2 := by
  let S : Set ℝ := Set.Ioc (min pTrue pPerc) (max pTrue pPerc)
  let w : ℝ → ℝ := fun pCrit ↦ weddingThresholdCost z pCrit pTrue pPerc
  have hw_nonneg : ∀ pCrit, 0 ≤ w pCrit := by
    intro pCrit
    dsimp only [w]
    rw [weddingThresholdCost_def]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) hz
    · exact le_rfl
  have hw_zero_of_notMem : ∀ pCrit, pCrit ∉ S → w pCrit = 0 := by
    intro pCrit hpCrit
    have hw_eq := congrFun (weddingThresholdCost_eq_indicator z pTrue pPerc) pCrit
    dsimp only [w]
    rw [hw_eq, Set.indicator_of_notMem hpCrit]
  have hw_int : Integrable w := by
    rw [show w = S.indicator w by
      ext pCrit
      by_cases h : pCrit ∈ S
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, hw_zero_of_notMem pCrit h]]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_weddingThresholdCost z pTrue pPerc)
  have hwf_int : Integrable (fun pCrit ↦ w pCrit * f pCrit) := by
    rw [show (fun pCrit ↦ w pCrit * f pCrit) = S.indicator (fun pCrit ↦ w pCrit * f pCrit) by
      ext pCrit
      by_cases h : pCrit ∈ S
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h, hw_zero_of_notMem pCrit h]]
    rw [integrable_indicator_iff measurableSet_Ioc]
    have hfS : IntegrableOn f S := hf.mono_set Set.Ioc_subset_Icc_self
    have hbdd : ∀ᵐ pCrit ∂(volume.restrict S), ‖w pCrit‖ ≤ |pPerc - pTrue| * z := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun pCrit hpCrit ↦ ?_
      rw [Real.norm_of_nonneg (hw_nonneg pCrit)]
      dsimp only [w]
      rw [weddingThresholdCost_def]
      split_ifs
      · refine mul_le_mul_of_nonneg_right ?_ hz
        rcases le_or_gt pTrue pPerc with h | h
        · rw [min_eq_left h, max_eq_right h] at hpCrit
          rw [abs_of_neg (sub_neg.mpr hpCrit.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hpCrit.2]
        · rw [min_eq_right h.le, max_eq_left h.le] at hpCrit
          rw [abs_of_nonneg (sub_nonneg.mpr hpCrit.2), abs_of_nonpos (sub_nonpos.mpr h.le)]
          linarith [hpCrit.1]
      · exact mul_nonneg (abs_nonneg _) hz
    have hw_meas : AEStronglyMeasurable w (volume.restrict S) :=
      hw_int.aestronglyMeasurable.restrict
    exact hfS.bdd_mul hw_meas hbdd
  have hlow_pt : ∀ pCrit, m * w pCrit ≤ w pCrit * f pCrit := by
    intro pCrit
    by_cases h : pCrit ∈ S
    · rw [mul_comm (w pCrit)]
      exact mul_le_mul_of_nonneg_right (hm pCrit (Set.Ioc_subset_Icc_self h)) (hw_nonneg pCrit)
    · simp [hw_zero_of_notMem pCrit h]
  have hupp_pt : ∀ pCrit, w pCrit * f pCrit ≤ M * w pCrit := by
    intro pCrit
    by_cases h : pCrit ∈ S
    · rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM pCrit (Set.Ioc_subset_Icc_self h)) (hw_nonneg pCrit)
    · simp [hw_zero_of_notMem pCrit h]
  have hw_val : ∫ pCrit, w pCrit = z / 2 * (pPerc - pTrue) ^ 2 :=
    integral_weddingThresholdCost_eq z pTrue pPerc
  have hlow := integral_mono (hw_int.const_mul m) hwf_int hlow_pt
  have hupp := integral_mono hwf_int (hw_int.const_mul M) hupp_pt
  rw [integral_const_mul, hw_val] at hlow hupp
  refine ⟨?_, ?_⟩
  · linarith [show m * (z / 2 * (pPerc - pTrue) ^ 2) = (m * z / 2) * (pPerc - pTrue) ^ 2 by ring]
  · linarith [show M * (z / 2 * (pPerc - pTrue) ^ 2) = (M * z / 2) * (pPerc - pTrue) ^ 2 by ring]

end WeddingVenueExample

end Papers.arxiv_2312_10331
