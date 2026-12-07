module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte van Hezewijk, Nico Dellaert, Willem
   van Jaarsveld, "On non-negative auto-correlated integer demand processes", arXiv:2312.11273
   (v2), https://arxiv.org/abs/2312.11273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Simple Exponential Smoothing Forecasts, Consistency, and Long-Term Moments

Formalizes the simple exponential smoothing (SES) forecast and mean-squared-error recurrences,
SES consistency of discrete non-negative demand generating processes (DGPs), long-term unbiasedness
and variance evolution, and Gaussian truncation bias from van Hezewijk, Dellaert, and van
Jaarsveld (2023), *On non-negative auto-correlated integer demand processes*
(`arXiv:2312.11273v2`).

## Main declarations

- **SES forecast and MSE recurrences**:
  `Papers.arxiv_2312_11273.sesMean`, `Papers.arxiv_2312_11273.sesMean_def`,
  `Papers.arxiv_2312_11273.sesMean_zero`, `Papers.arxiv_2312_11273.sesMean_succ`,
  `Papers.arxiv_2312_11273.sesMean_nonneg`, `Papers.arxiv_2312_11273.sesMean_pos`,
  `Papers.arxiv_2312_11273.sesMean_eq_of_prefix`,
  `Papers.arxiv_2312_11273.measurable_sesMean`,
  `Papers.arxiv_2312_11273.sesVar`, `Papers.arxiv_2312_11273.sesVar_def`,
  `Papers.arxiv_2312_11273.sesVar_zero`, `Papers.arxiv_2312_11273.sesVar_succ`,
  `Papers.arxiv_2312_11273.sesVar_nonneg`,
  `Papers.arxiv_2312_11273.sesVar_eq_of_prefix`,
  `Papers.arxiv_2312_11273.measurable_sesVar`.
- **Natural demand filtration and SES consistency**:
  `Papers.arxiv_2312_11273.demandFiltration`,
  `Papers.arxiv_2312_11273.demandFiltration_def`,
  `Papers.arxiv_2312_11273.demandFiltration_eval_eq_piLE`,
  `Papers.arxiv_2312_11273.IsSESConsistent`,
  `Papers.arxiv_2312_11273.isSESConsistent_def`,
  `Papers.arxiv_2312_11273.isSESConsistent_iff`,
  `Papers.arxiv_2312_11273.IsSESConsistent.isProbabilityMeasure`,
  `Papers.arxiv_2312_11273.IsSESConsistent.cond_integral_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.cond_sq_sub_integral_eq`,
  `Papers.arxiv_2312_11273.isSESConsistent_const`,
  `Papers.arxiv_2312_11273.isSESConsistent_iid_bernoulli`.
- **Long-term unbiasedness and variance evolution**:
  `Papers.arxiv_2312_11273.IsSESConsistent.memLp_sesMean`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integrable_sesVar`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_sesMean_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_demand_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_sq_sub_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.integral_sesVar_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.variance_sesMean_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.variance_demand_eq`,
  `Papers.arxiv_2312_11273.IsSESConsistent.cov_demand_sesMean_eq_of_lt`,
  `Papers.arxiv_2312_11273.IsSESConsistent.cov_demand_eq_of_lt`.
- **Gaussian moment matching and truncation bias**:
  `Papers.arxiv_2312_11273.gaussianReal_ses_mean_var`,
  `Papers.arxiv_2312_11273.integral_max_zero_gt_of_neg_measure_pos`,
  `Papers.arxiv_2312_11273.integral_max_zero_gaussianReal_gt`.

## Source correspondence

- `input/3-DemandModel.tex`:
  - Section 3.1: `\eqref{eq:ses}`, `\eqref{eq:ses-mse}`, `\eqref{eq:consistent-mean}`,
    `\eqref{eq:consistent-var}`.
  - Section 3.2: conditional Gaussian moment specification.
  - Section 3.4: `\eqref{eq:mean-expectation}`,
    `\eqref{eq:var-expectation-rewritten}`, and the ARIMA(0,1,1) truncation bias comparison in
    `\label{fig:bias-arima}`.

## Formalization Notes

None.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_11273

public section

/-! ### Simple exponential smoothing forecast and MSE recurrences -/

/-- Simple exponential smoothing (SES) one-step-ahead mean forecast sequence
`f_{t+1} = α * d_t + (1 - α) * f_t` starting from `f_0 = f₁`. -/
def sesMean (α f₁ : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => f₁
  | t + 1 => α * d t + (1 - α) * sesMean α f₁ d t

/-- Definitional unfolding of `sesMean`. -/
theorem sesMean_def (α f₁ : ℝ) (d : ℕ → ℝ) :
    sesMean α f₁ d = Nat.rec f₁ (fun t acc ↦ α * d t + (1 - α) * acc) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp [sesMean, ih]

/-- Initial value `sesMean α f₁ d 0 = f₁` of the SES mean forecast. -/
@[simp]
theorem sesMean_zero (α f₁ : ℝ) (d : ℕ → ℝ) : sesMean α f₁ d 0 = f₁ := by rfl

/-- One-step recurrence `sesMean α f₁ d (t + 1) = α * d t + (1 - α) * sesMean α f₁ d t`. -/
@[simp]
theorem sesMean_succ (α f₁ : ℝ) (d : ℕ → ℝ) (t : ℕ) :
    sesMean α f₁ d (t + 1) = α * d t + (1 - α) * sesMean α f₁ d t := by rfl

/-- Nonnegativity of SES mean forecasts when `α ∈ [0, 1]`, `f₁ ≥ 0`, and past demands are
nonnegative. -/
theorem sesMean_nonneg {α f₁ : ℝ} {d : ℕ → ℝ} {t : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf₁ : 0 ≤ f₁) (hd : ∀ s < t, 0 ≤ d s) :
    0 ≤ sesMean α f₁ d t := by
  induction t with
  | zero => exact hf₁
  | succ t ih =>
    rw [sesMean_succ]
    exact add_nonneg (mul_nonneg hα0 (hd t (Nat.lt_succ_self t)))
      (mul_nonneg (sub_nonneg.mpr hα1) (ih fun s hs ↦ hd s (Nat.lt_succ_of_lt hs)))

/-- Strict positivity of SES mean forecasts when `α ∈ [0, 1)`, `f₁ > 0`, and past demands are
nonnegative. -/
theorem sesMean_pos {α f₁ : ℝ} {d : ℕ → ℝ} {t : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hf₁ : 0 < f₁) (hd : ∀ s < t, 0 ≤ d s) :
    0 < sesMean α f₁ d t := by
  induction t with
  | zero => exact hf₁
  | succ t ih =>
    rw [sesMean_succ]
    have h1 : 0 ≤ α * d t := mul_nonneg hα0 (hd t (Nat.lt_succ_self t))
    have h2 : 0 < (1 - α) * sesMean α f₁ d t :=
      mul_pos (sub_pos.mpr hα1) (ih fun s hs ↦ hd s (Nat.lt_succ_of_lt hs))
    linarith

/-- Causal prefix dependence of `sesMean`: `sesMean α f₁ d t` depends only on `d s` for `s < t`. -/
theorem sesMean_eq_of_prefix (α f₁ : ℝ) {d₁ d₂ : ℕ → ℝ} {t : ℕ}
    (h : ∀ s < t, d₁ s = d₂ s) :
    sesMean α f₁ d₁ t = sesMean α f₁ d₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sesMean_succ, sesMean_succ, h t (Nat.lt_succ_self t),
      ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)]

/-- Measurability of the time-`t` SES mean forecast from measurability of past demands `D s` for
`s < t`. -/
theorem measurable_sesMean {Ω : Type*} [MeasurableSpace Ω] (α f₁ : ℝ)
    {D : ℕ → Ω → ℝ} {t : ℕ} (hD : ∀ s < t, Measurable (D s)) :
    Measurable (fun ω ↦ sesMean α f₁ (fun s ↦ D s ω) t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sesMean_succ]
    exact (measurable_const.mul (hD t (Nat.lt_succ_self t))).add
      (measurable_const.mul (ih fun s hs ↦ hD s (Nat.lt_succ_of_lt hs)))

/-- Simple exponential smoothing (SES) one-step-ahead mean-squared-error recurrence
`MSE_{t+1} = β * (d_t - f_t)^2 + (1 - β) * MSE_t` starting from `MSE_0 = mse₁`. -/
def sesVar (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => mse₁
  | t + 1 => β * (d t - sesMean α f₁ d t) ^ 2 + (1 - β) * sesVar α β f₁ mse₁ d t

/-- Definitional unfolding of `sesVar`. -/
theorem sesVar_def (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) :
    sesVar α β f₁ mse₁ d =
      Nat.rec mse₁ (fun t acc ↦ β * (d t - sesMean α f₁ d t) ^ 2 + (1 - β) * acc) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp [sesVar, ih]

/-- Initial value `sesVar α β f₁ mse₁ d 0 = mse₁` of the SES MSE forecast. -/
@[simp]
theorem sesVar_zero (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) : sesVar α β f₁ mse₁ d 0 = mse₁ := by rfl

/-- One-step recurrence for the SES MSE forecast. -/
@[simp]
theorem sesVar_succ (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) (t : ℕ) :
    sesVar α β f₁ mse₁ d (t + 1) =
      β * (d t - sesMean α f₁ d t) ^ 2 + (1 - β) * sesVar α β f₁ mse₁ d t := by rfl

/-- Nonnegativity of SES MSE forecasts when `β ∈ [0, 1]` and `mse₁ ≥ 0`. -/
theorem sesVar_nonneg {α β f₁ mse₁ : ℝ} {d : ℕ → ℝ} {t : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hmse₁ : 0 ≤ mse₁) :
    0 ≤ sesVar α β f₁ mse₁ d t := by
  induction t with
  | zero => exact hmse₁
  | succ t ih =>
    rw [sesVar_succ]
    exact add_nonneg (mul_nonneg hβ0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hβ1) ih)

/-- Causal prefix dependence of `sesVar`: `sesVar α β f₁ mse₁ d t` depends only on `d s` for
`s < t`. -/
theorem sesVar_eq_of_prefix (α β f₁ mse₁ : ℝ) {d₁ d₂ : ℕ → ℝ} {t : ℕ}
    (h : ∀ s < t, d₁ s = d₂ s) :
    sesVar α β f₁ mse₁ d₁ t = sesVar α β f₁ mse₁ d₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sesVar_succ, sesVar_succ, h t (Nat.lt_succ_self t),
      sesMean_eq_of_prefix α f₁ (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)),
      ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)]

/-- Measurability of the time-`t` SES MSE forecast from measurability of past demands `D s` for
`s < t`. -/
theorem measurable_sesVar {Ω : Type*} [MeasurableSpace Ω] (α β f₁ mse₁ : ℝ)
    {D : ℕ → Ω → ℝ} {t : ℕ} (hD : ∀ s < t, Measurable (D s)) :
    Measurable (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ D s ω) t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sesVar_succ]
    have hDt : Measurable (D t) := hD t (Nat.lt_succ_self t)
    have hft : Measurable (fun ω ↦ sesMean α f₁ (fun s ↦ D s ω) t) :=
      measurable_sesMean α f₁ fun s hs ↦ hD s (Nat.lt_succ_of_lt hs)
    have hvt : Measurable (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ D s ω) t) :=
      ih fun s hs ↦ hD s (Nat.lt_succ_of_lt hs)
    exact (measurable_const.mul ((hDt.sub hft).pow_const 2)).add (measurable_const.mul hvt)

/-! ### Natural demand filtration and SES consistency -/

/-- Natural filtration generated by a measurable integer-valued demand process `D : ℕ → Ω → ℕ`. -/
def demandFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (D : ℕ → Ω → ℕ) (hD : ∀ t, Measurable (D t)) : Filtration ℕ mΩ :=
  Filtration.natural D fun t ↦ (hD t).stronglyMeasurable

/-- Definitional unfolding of `demandFiltration`. -/
theorem demandFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (D : ℕ → Ω → ℕ) (hD : ∀ t, Measurable (D t)) :
    demandFiltration D hD = Filtration.natural D fun t ↦ (hD t).stronglyMeasurable := by rfl

/-- On the canonical trajectory space `ℕ → ℕ`, `demandFiltration` agrees with `Filtration.piLE`. -/
@[simp]
theorem demandFiltration_eval_eq_piLE (hD : ∀ t, Measurable (fun ω : ℕ → ℕ ↦ ω t)) (t : ℕ) :
    demandFiltration (fun s (ω : ℕ → ℕ) ↦ ω s) hD t = Filtration.piLE t := by
  rw [demandFiltration_def, Filtration.natural_eq_comap]
  rfl

private theorem measurable_demand_of_le {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ → Ω → ℕ} (hD : ∀ t, Measurable (D t)) {s t : ℕ} (hst : s ≤ t) :
    Measurable[demandFiltration D hD t] (D s) :=
  (comap_measurable (D s)).mono (le_iSup₂_of_le s hst le_rfl) le_rfl

private theorem stronglyMeasurable_sesMean_demandFiltration {Ω : Type*} [MeasurableSpace Ω]
    (α f₁ : ℝ) {D : ℕ → Ω → ℕ} (hD : ∀ t, Measurable (D t)) (t : ℕ) :
    StronglyMeasurable[demandFiltration D hD t]
      (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
  refine (@measurable_sesMean Ω (demandFiltration D hD t) α f₁
    (fun s ω ↦ (D s ω : ℝ)) (t + 1) fun s hs ↦ ?_).stronglyMeasurable
  exact measurable_from_top.comp (measurable_demand_of_le hD (Nat.lt_succ_iff.mp hs))

private theorem measurableSet_historyPrefix {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ → Ω → ℕ} (hD : ∀ t, Measurable (D t)) (t : ℕ) (d : ℕ → ℕ) :
    MeasurableSet[demandFiltration D hD t] {ω | ∀ s ≤ t, D s ω = d s} := by
  have hset : {ω | ∀ s ≤ t, D s ω = d s} =
      ⋂ s ∈ Finset.range (t + 1), (D s) ⁻¹' {d s} := by
    ext ω
    simp
  rw [hset]
  refine Finset.measurableSet_biInter _ fun s hs ↦ ?_
  exact (measurable_demand_of_le hD (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
    (MeasurableSet.singleton (d s))

/-- A demand process `D : ℕ → Ω → ℕ` on `(Ω, P)` is consistent with simple exponential smoothing
`(α, β, f₁, mse₁)` when `P` is a probability measure, each `D t` is measurable and
square-integrable, its initial mean and squared error match `(f₁, mse₁)`, and at every step `t`,
the conditional mean and conditional variance of `D (t + 1)` given the history up to `t` agree
`P`-almost surely with the SES updates `sesMean` and `sesVar`. -/
def IsSESConsistent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℕ → Ω → ℕ) (α β f₁ mse₁ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    ∃ hD : ∀ t, Measurable (D t),
      (∀ t, MemLp (fun ω ↦ (D t ω : ℝ)) 2 P) ∧
        ∫ ω, (D 0 ω : ℝ) ∂P = f₁ ∧
        ∫ ω, ((D 0 ω : ℝ) - f₁) ^ 2 ∂P = mse₁ ∧
        ∀ t,
          P[fun ω ↦ (D (t + 1) ω : ℝ) | demandFiltration D hD t] =ᵐ[P]
            (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ∧
          P[fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 |
              demandFiltration D hD t] =ᵐ[P]
            (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1))

/-- Definitional unfolding of `IsSESConsistent`. -/
theorem isSESConsistent_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℕ → Ω → ℕ) (α β f₁ mse₁ : ℝ) :
    IsSESConsistent P D α β f₁ mse₁ ↔
      IsProbabilityMeasure P ∧
        ∃ hD : ∀ t, Measurable (D t),
          (∀ t, MemLp (fun ω ↦ (D t ω : ℝ)) 2 P) ∧
            ∫ ω, (D 0 ω : ℝ) ∂P = f₁ ∧
            ∫ ω, ((D 0 ω : ℝ) - f₁) ^ 2 ∂P = mse₁ ∧
            ∀ t,
              P[fun ω ↦ (D (t + 1) ω : ℝ) | demandFiltration D hD t] =ᵐ[P]
                (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ∧
              P[fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 |
                  demandFiltration D hD t] =ᵐ[P]
                (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
  rfl

/-- Simp and grind normal form for `IsSESConsistent`. -/
@[simp, grind =]
theorem isSESConsistent_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℕ → Ω → ℕ) (α β f₁ mse₁ : ℝ) :
    IsSESConsistent P D α β f₁ mse₁ ↔
      IsProbabilityMeasure P ∧
        ∃ hD : ∀ t, Measurable (D t),
          (∀ t, MemLp (fun ω ↦ (D t ω : ℝ)) 2 P) ∧
            ∫ ω, (D 0 ω : ℝ) ∂P = f₁ ∧
            ∫ ω, ((D 0 ω : ℝ) - f₁) ^ 2 ∂P = mse₁ ∧
            ∀ t,
              P[fun ω ↦ (D (t + 1) ω : ℝ) | demandFiltration D hD t] =ᵐ[P]
                (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ∧
              P[fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 |
                  demandFiltration D hD t] =ᵐ[P]
                (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
  rfl

namespace IsSESConsistent

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℕ} {α β f₁ mse₁ : ℝ}

/-- Probability-measure witness carried by `IsSESConsistent`. -/
theorem isProbabilityMeasure (h : IsSESConsistent P D α β f₁ mse₁) : IsProbabilityMeasure P := by
  exact h.1

/-- Measurability of every coordinate of an SES-consistent demand process. -/
theorem measurable (h : IsSESConsistent P D α β f₁ mse₁) : ∀ t, Measurable (D t) := by
  exact h.2.choose

/-- Square-integrability of every coordinate of an SES-consistent demand process. -/
theorem memLp_demand (h : IsSESConsistent P D α β f₁ mse₁) :
    ∀ t, MemLp (fun ω ↦ (D t ω : ℝ)) 2 P := by
  exact h.2.choose_spec.1

/-- Initial mean condition for an SES-consistent demand process. -/
theorem integral_demand_zero (h : IsSESConsistent P D α β f₁ mse₁) :
    ∫ ω, (D 0 ω : ℝ) ∂P = f₁ := by
  exact h.2.choose_spec.2.1

/-- Initial mean-squared-error condition for an SES-consistent demand process. -/
theorem integral_sq_sub_zero (h : IsSESConsistent P D α β f₁ mse₁) :
    ∫ ω, ((D 0 ω : ℝ) - f₁) ^ 2 ∂P = mse₁ := by
  exact h.2.choose_spec.2.2.1

/-- Conditional expectation identity for `D (t + 1)` given the natural filtration at time `t`. -/
theorem condExp_demand_ae (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    P[fun ω ↦ (D (t + 1) ω : ℝ) | demandFiltration D h.measurable t] =ᵐ[P]
      (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
  exact (h.2.choose_spec.2.2.2 t).1

/-- Conditional variance identity for `D (t + 1)` given the natural filtration at time `t`. -/
theorem condExp_sq_sub_ae (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    P[fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 |
        demandFiltration D h.measurable t] =ᵐ[P]
      (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) := by
  exact (h.2.choose_spec.2.2.2 t).2

end Projections

/-! ### Long-term unbiasedness and variance evolution -/

section MomentsAndVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : ℕ → Ω → ℕ} {α β f₁ mse₁ : ℝ}

/-- Every SES mean forecast `sesMean α f₁ D t` is square-integrable under `P`. -/
theorem memLp_sesMean (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    MemLp (fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) 2 P := by
  let _ := h.isProbabilityMeasure
  induction t with
  | zero => simpa using memLp_const f₁
  | succ t ih =>
    simpa only [sesMean_succ, Pi.add_def] using
      ((h.memLp_demand t).const_mul α).add (ih.const_mul (1 - α))

/-- Every SES MSE forecast `sesVar α β f₁ mse₁ D t` is integrable under `P`. -/
theorem integrable_sesVar (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    Integrable (fun ω ↦ sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) t) P := by
  let _ := h.isProbabilityMeasure
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sesVar_succ]
    have hsq : Integrable (fun ω ↦
        ((D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ^ 2) P :=
      ((h.memLp_demand t).sub (h.memLp_sesMean t)).integrable_sq
    exact (hsq.const_mul β).add (ih.const_mul (1 - β))

/-- Conditional expectation of `D (t + 1)` given a positive-probability finite demand history
`∀ s ≤ t, D s ω = d s` equals the deterministic SES mean forecast `sesMean α f₁ d (t + 1)`. -/
theorem cond_integral_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) (d : ℕ → ℕ)
    (hd : P {ω | ∀ s ≤ t, D s ω = d s} ≠ 0) :
    ∫ ω, (D (t + 1) ω : ℝ) ∂P[|{ω | ∀ s ≤ t, D s ω = d s}] =
      sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) := by
  let _ := h.isProbabilityMeasure
  set S : Set Ω := {ω | ∀ s ≤ t, D s ω = d s}
  have hS_filt : MeasurableSet[demandFiltration D h.measurable t] S :=
    measurableSet_historyPrefix h.measurable t d
  have hm : demandFiltration D h.measurable t ≤ ‹MeasurableSpace Ω› :=
    (demandFiltration D h.measurable).le t
  have hS_meas : MeasurableSet S := hm S hS_filt
  have h_int : Integrable (fun ω ↦ (D (t + 1) ω : ℝ)) P :=
    (h.memLp_demand (t + 1)).integrable one_le_two
  calc
    ∫ ω, (D (t + 1) ω : ℝ) ∂P[|S]
      = (P S).toReal⁻¹ * ∫ ω in S, (D (t + 1) ω : ℝ) ∂P := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    _ = (P S).toReal⁻¹ *
          ∫ ω in S, (P[fun ω ↦ (D (t + 1) ω : ℝ) | demandFiltration D h.measurable t]) ω ∂P := by
        rw [setIntegral_condExp hm h_int hS_filt]
    _ = (P S).toReal⁻¹ *
          ∫ ω in S, sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1) ∂P := by
        rw [setIntegral_congr_ae hS_meas ((h.condExp_demand_ae t).mono fun ω hω _ ↦ hω)]
    _ = (P S).toReal⁻¹ *
          ∫ _ in S, sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) ∂P := by
        refine congrArg ((P S).toReal⁻¹ * ·) (setIntegral_congr_fun hS_meas fun ω hω ↦ ?_)
        exact sesMean_eq_of_prefix α f₁ fun s hs ↦ by simp [hω s (Nat.lt_succ_iff.mp hs)]
    _ = (P S).toReal⁻¹ * ((P S).toReal * sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) :=
        inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hd, measure_ne_top P S⟩) _

/-- Conditional MSE of `D (t + 1)` given a positive-probability finite demand history
`∀ s ≤ t, D s ω = d s` equals the deterministic SES MSE forecast `sesVar α β f₁ mse₁ d (t + 1)`. -/
theorem cond_sq_sub_integral_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) (d : ℕ → ℕ)
    (hd : P {ω | ∀ s ≤ t, D s ω = d s} ≠ 0) :
    ∫ ω, ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1)) ^ 2
        ∂P[|{ω | ∀ s ≤ t, D s ω = d s}] =
      sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1) := by
  let _ := h.isProbabilityMeasure
  set S : Set Ω := {ω | ∀ s ≤ t, D s ω = d s}
  have hS_filt : MeasurableSet[demandFiltration D h.measurable t] S :=
    measurableSet_historyPrefix h.measurable t d
  have hm : demandFiltration D h.measurable t ≤ ‹MeasurableSpace Ω› :=
    (demandFiltration D h.measurable).le t
  have hS_meas : MeasurableSet S := hm S hS_filt
  have h_int : Integrable
      (fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2) P :=
    ((h.memLp_demand (t + 1)).sub (h.memLp_sesMean (t + 1))).integrable_sq
  calc
    ∫ ω, ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1)) ^ 2 ∂P[|S]
      = (P S).toReal⁻¹ *
          ∫ ω in S, ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1)) ^ 2 ∂P := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    _ = (P S).toReal⁻¹ *
          ∫ ω in S,
            ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 ∂P := by
        refine congrArg ((P S).toReal⁻¹ * ·) (setIntegral_congr_fun hS_meas fun ω hω ↦ ?_)
        have hmean : sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) =
            sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1) :=
          sesMean_eq_of_prefix α f₁ fun s hs ↦ by simp [hω s (Nat.lt_succ_iff.mp hs)]
        rw [hmean]
    _ = (P S).toReal⁻¹ *
          ∫ ω in S,
            (P[fun ω ↦ ((D (t + 1) ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2 |
              demandFiltration D h.measurable t]) ω ∂P := by
        rw [setIntegral_condExp hm h_int hS_filt]
    _ = (P S).toReal⁻¹ *
          ∫ ω in S, sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) (t + 1) ∂P := by
        rw [setIntegral_congr_ae hS_meas ((h.condExp_sq_sub_ae t).mono fun ω hω _ ↦ hω)]
    _ = (P S).toReal⁻¹ *
          ∫ _ in S, sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1) ∂P := by
        refine congrArg ((P S).toReal⁻¹ * ·) (setIntegral_congr_fun hS_meas fun ω hω ↦ ?_)
        exact sesVar_eq_of_prefix α β f₁ mse₁ fun s hs ↦ by simp [hω s (Nat.lt_succ_iff.mp hs)]
    _ = (P S).toReal⁻¹ *
          ((P S).toReal * sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1) :=
        inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hd, measure_ne_top P S⟩) _

/-- Long-term unbiasedness of the SES mean forecast: `𝔼[sesMean α f₁ D t] = f₁` for all `t`. -/
theorem integral_sesMean_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    ∫ ω, sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t ∂P = f₁ := by
  let _ := h.isProbabilityMeasure
  induction t with
  | zero => simp
  | succ t ih =>
    have hDt : ∫ ω, (D t ω : ℝ) ∂P = f₁ := by
      cases t with
      | zero => exact h.integral_demand_zero
      | succ s =>
        have hm : demandFiltration D h.measurable s ≤ ‹MeasurableSpace Ω› :=
          (demandFiltration D h.measurable).le s
        calc
          ∫ ω, (D (s + 1) ω : ℝ) ∂P
            = ∫ ω, (P[fun ω ↦ (D (s + 1) ω : ℝ) |
                demandFiltration D h.measurable s]) ω ∂P :=
              (integral_condExp hm).symm
          _ = ∫ ω, sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1) ∂P :=
              integral_congr_ae (h.condExp_demand_ae s)
          _ = f₁ := ih
    have h1 : Integrable (fun ω ↦ α * (D t ω : ℝ)) P :=
      ((h.memLp_demand t).integrable one_le_two).const_mul α
    have h2 : Integrable (fun ω ↦ (1 - α) * sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) P :=
      ((h.memLp_sesMean t).integrable one_le_two).const_mul (1 - α)
    simp only [sesMean_succ]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hDt, ih]
    ring

/-- Long-term unbiasedness of demand: `𝔼[D t] = f₁` for all `t`. -/
theorem integral_demand_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    ∫ ω, (D t ω : ℝ) ∂P = f₁ := by
  let _ := h.isProbabilityMeasure
  cases t with
  | zero => exact h.integral_demand_zero
  | succ s =>
    have hm : demandFiltration D h.measurable s ≤ ‹MeasurableSpace Ω› :=
      (demandFiltration D h.measurable).le s
    exact (integral_condExp hm).symm.trans
      ((integral_congr_ae (h.condExp_demand_ae s)).trans (h.integral_sesMean_eq (s + 1)))

/-- Long-term expected SES MSE forecast: `𝔼[sesVar α β f₁ mse₁ D t] = mse₁` for all `t`. -/
theorem integral_sesVar_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    ∫ ω, sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) t ∂P = mse₁ := by
  let _ := h.isProbabilityMeasure
  induction t with
  | zero => simp
  | succ t ih =>
    have hsq_t : ∫ ω, ((D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ^ 2 ∂P = mse₁ := by
      cases t with
      | zero => simpa using h.integral_sq_sub_zero
      | succ s =>
        have hm : demandFiltration D h.measurable s ≤ ‹MeasurableSpace Ω› :=
          (demandFiltration D h.measurable).le s
        calc
          ∫ ω, ((D (s + 1) ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1)) ^ 2 ∂P
            = ∫ ω, (P[fun ω ↦ ((D (s + 1) ω : ℝ) -
                sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1)) ^ 2 |
                  demandFiltration D h.measurable s]) ω ∂P :=
              (integral_condExp hm).symm
          _ = ∫ ω, sesVar α β f₁ mse₁ (fun r ↦ (D r ω : ℝ)) (s + 1) ∂P :=
              integral_congr_ae (h.condExp_sq_sub_ae s)
          _ = mse₁ := ih
    have h1 : Integrable
        (fun ω ↦ β * ((D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ^ 2) P :=
      ((h.memLp_demand t).sub (h.memLp_sesMean t)).integrable_sq.const_mul β
    have h2 : Integrable
        (fun ω ↦ (1 - β) * sesVar α β f₁ mse₁ (fun s ↦ (D s ω : ℝ)) t) P :=
      (h.integrable_sesVar t).const_mul (1 - β)
    simp only [sesVar_succ]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hsq_t, ih]
    ring

/-- Long-term expected squared forecast error: `𝔼[(D t - sesMean α f₁ D t)^2] = mse₁` for all
`t`. -/
theorem integral_sq_sub_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    ∫ ω, ((D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ^ 2 ∂P = mse₁ := by
  let _ := h.isProbabilityMeasure
  cases t with
  | zero => simpa using h.integral_sq_sub_zero
  | succ s =>
    have hm : demandFiltration D h.measurable s ≤ ‹MeasurableSpace Ω› :=
      (demandFiltration D h.measurable).le s
    exact (integral_condExp hm).symm.trans
      ((integral_congr_ae (h.condExp_sq_sub_ae s)).trans (h.integral_sesVar_eq (s + 1)))

private theorem integral_sesMean_mul_sub_eq_zero (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    ∫ ω, sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t *
      ((D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t) ∂P = 0 := by
  let _ := h.isProbabilityMeasure
  cases t with
  | zero =>
    simp only [sesMean_zero]
    rw [integral_const_mul,
      integral_sub ((h.memLp_demand 0).integrable one_le_two) (integrable_const f₁),
      h.integral_demand_zero, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  | succ s =>
    have hm : demandFiltration D h.measurable s ≤ ‹MeasurableSpace Ω› :=
      (demandFiltration D h.measurable).le s
    set F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1)
    let E : Ω → ℝ := (fun ω ↦ (D (s + 1) ω : ℝ)) - F
    have hF_L2 : MemLp F 2 P := h.memLp_sesMean (s + 1)
    have hE_L2 : MemLp E 2 P := (h.memLp_demand (s + 1)).sub hF_L2
    have hF_sm : StronglyMeasurable[demandFiltration D h.measurable s] F :=
      stronglyMeasurable_sesMean_demandFiltration α f₁ h.measurable s
    have hcondE : P[E | demandFiltration D h.measurable s] =ᵐ[P] fun _ ↦ 0 := by
      have hsub := condExp_sub ((h.memLp_demand (s + 1)).integrable one_le_two)
        (hF_L2.integrable one_le_two) (demandFiltration D h.measurable s)
      have hself := condExp_of_stronglyMeasurable hm hF_sm (hF_L2.integrable one_le_two)
      filter_upwards [hsub, h.condExp_demand_ae s] with ω hω1 hω2
      rw [hω1, Pi.sub_apply, hω2, hself, sub_self]
    have hcondFE : P[F * E | demandFiltration D h.measurable s] =ᵐ[P] fun _ ↦ 0 := by
      have hmul := condExp_mul_of_stronglyMeasurable_left hF_sm
        (memLp_one_iff_integrable.mp (hF_L2.mul hE_L2)) (hE_L2.integrable one_le_two)
      filter_upwards [hmul, hcondE] with ω hω1 hω2
      rw [hω1, Pi.mul_apply, hω2, mul_zero]
    calc
      ∫ ω, F ω * E ω ∂P
        = ∫ ω, (P[F * E | demandFiltration D h.measurable s]) ω ∂P :=
          (integral_condExp hm).symm
      _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae hcondFE
      _ = 0 := integral_zero _ _

/-- Variance evolution of the SES mean forecast: `Var[sesMean α f₁ D t] = t * α^2 * mse₁` for all
`t`. -/
theorem variance_sesMean_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    Var[fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t; P] = t * α ^ 2 * mse₁ := by
  let _ := h.isProbabilityMeasure
  induction t with
  | zero =>
    simp [variance_eq_integral]
  | succ t ih =>
    set F : ℕ → Ω → ℝ := fun k ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) k
    set E : Ω → ℝ := fun ω ↦ (D t ω : ℝ) - F t ω
    have hF_L2 : MemLp (F t) 2 P := h.memLp_sesMean t
    have hE_L2 : MemLp E 2 P := (h.memLp_demand t).sub hF_L2
    have h1 : Integrable (fun ω ↦ F t ω ^ 2) P := hF_L2.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * α * (F t ω * E ω)) P :=
      (memLp_one_iff_integrable.mp (hF_L2.mul hE_L2)).const_mul (2 * α)
    have h12 : Integrable (fun ω ↦ F t ω ^ 2 + 2 * α * (F t ω * E ω)) P := h1.add h2
    have h3 : Integrable (fun ω ↦ α ^ 2 * E ω ^ 2) P :=
      hE_L2.integrable_sq.const_mul (α ^ 2)
    have hsq_exp : (fun ω ↦ F (t + 1) ω ^ 2) =
        fun ω ↦ (F t ω ^ 2 + 2 * α * (F t ω * E ω)) + α ^ 2 * E ω ^ 2 := by
      ext ω
      simp only [F, E, sesMean_succ]
      ring
    have hint_sq : ∫ ω, F (t + 1) ω ^ 2 ∂P = ∫ ω, F t ω ^ 2 ∂P + α ^ 2 * mse₁ := by
      rw [hsq_exp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
        integral_const_mul, integral_sesMean_mul_sub_eq_zero h t, h.integral_sq_sub_eq t]
      ring
    have hvar_t : Var[F t; P] = ∫ ω, F t ω ^ 2 ∂P - f₁ ^ 2 := by
      rw [variance_eq_sub hF_L2, Pi.pow_def, h.integral_sesMean_eq t]
    rw [variance_eq_sub (h.memLp_sesMean (t + 1)), Pi.pow_def, hint_sq,
      h.integral_sesMean_eq (t + 1)]
    calc
      ∫ ω, F t ω ^ 2 ∂P + α ^ 2 * mse₁ - f₁ ^ 2
        = (∫ ω, F t ω ^ 2 ∂P - f₁ ^ 2) + α ^ 2 * mse₁ := by ring
      _ = Var[F t; P] + α ^ 2 * mse₁ := by rw [hvar_t]
      _ = ↑t * α ^ 2 * mse₁ + α ^ 2 * mse₁ := by rw [ih]
      _ = ↑(t + 1) * α ^ 2 * mse₁ := by push_cast; ring

/-- Variance evolution of demand: `Var[D t] = (1 + t * α^2) * mse₁` for all `t`. -/
theorem variance_demand_eq (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    Var[fun ω ↦ (D t ω : ℝ); P] = (1 + t * α ^ 2) * mse₁ := by
  let _ := h.isProbabilityMeasure
  cases t with
  | zero =>
    rw [variance_eq_integral (h.memLp_demand 0).aemeasurable, h.integral_demand_zero]
    simpa using h.integral_sq_sub_zero
  | succ s =>
    set F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1)
    set E : Ω → ℝ := fun ω ↦ (D (s + 1) ω : ℝ) - F ω
    have hF_L2 : MemLp F 2 P := h.memLp_sesMean (s + 1)
    have hE_L2 : MemLp E 2 P := (h.memLp_demand (s + 1)).sub hF_L2
    have h1 : Integrable (fun ω ↦ F ω ^ 2) P := hF_L2.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * (F ω * E ω)) P :=
      (memLp_one_iff_integrable.mp (hF_L2.mul hE_L2)).const_mul 2
    have h12 : Integrable (fun ω ↦ F ω ^ 2 + 2 * (F ω * E ω)) P := h1.add h2
    have h3 : Integrable (fun ω ↦ E ω ^ 2) P := hE_L2.integrable_sq
    have hsq_exp : (fun ω ↦ (D (s + 1) ω : ℝ) ^ 2) =
        fun ω ↦ (F ω ^ 2 + 2 * (F ω * E ω)) + E ω ^ 2 := by
      ext ω
      simp only [E]
      ring
    have hint_sq : ∫ ω, (D (s + 1) ω : ℝ) ^ 2 ∂P = ∫ ω, F ω ^ 2 ∂P + mse₁ := by
      rw [hsq_exp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
        integral_sesMean_mul_sub_eq_zero h (s + 1), h.integral_sq_sub_eq (s + 1)]
      ring
    have hvar_F : Var[F; P] = ∫ ω, F ω ^ 2 ∂P - f₁ ^ 2 := by
      rw [variance_eq_sub hF_L2, Pi.pow_def, h.integral_sesMean_eq (s + 1)]
    rw [variance_eq_sub (h.memLp_demand (s + 1)), Pi.pow_def, hint_sq,
      h.integral_demand_eq (s + 1)]
    calc
      ∫ ω, F ω ^ 2 ∂P + mse₁ - f₁ ^ 2
        = (∫ ω, F ω ^ 2 ∂P - f₁ ^ 2) + mse₁ := by ring
      _ = Var[F; P] + mse₁ := by rw [hvar_F]
      _ = ↑(s + 1) * α ^ 2 * mse₁ + mse₁ := by rw [h.variance_sesMean_eq (s + 1)]
      _ = (1 + ↑(s + 1) * α ^ 2) * mse₁ := by push_cast; ring

/-- Orthogonality in covariance between the time-`t` SES forecast `sesMean α f₁ D t` and the
one-step forecast innovation `D t - sesMean α f₁ D t`. -/
theorem cov_sesMean_sub_eq_zero (h : IsSESConsistent P D α β f₁ mse₁) (t : ℕ) :
    cov[fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t,
      fun ω ↦ (D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t; P] = 0 := by
  let _ := h.isProbabilityMeasure
  set F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t
  set E : Ω → ℝ := fun ω ↦ (D t ω : ℝ) - sesMean α f₁ (fun s ↦ (D s ω : ℝ)) t
  have hF_L2 : MemLp F 2 P := h.memLp_sesMean t
  have hE_L2 : MemLp E 2 P := (h.memLp_demand t).sub hF_L2
  have hE_int : ∫ ω, E ω ∂P = 0 := by
    rw [integral_sub ((h.memLp_demand t).integrable one_le_two) (hF_L2.integrable one_le_two),
      h.integral_demand_eq t, h.integral_sesMean_eq t, sub_self]
  rw [covariance_eq_sub hF_L2 hE_L2, Pi.mul_def, integral_sesMean_mul_sub_eq_zero h t, hE_int,
    mul_zero, sub_zero]

private theorem cov_demand_sub_eq_mse_self (h : IsSESConsistent P D α β f₁ mse₁) (s : ℕ) :
    cov[fun ω ↦ (D s ω : ℝ),
      fun ω ↦ (D s ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s; P] = mse₁ := by
  let _ := h.isProbabilityMeasure
  set F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s
  set E : Ω → ℝ := fun ω ↦ (D s ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s
  have hF_L2 : MemLp F 2 P := h.memLp_sesMean s
  have hE_L2 : MemLp E 2 P := (h.memLp_demand s).sub hF_L2
  have hD_eq : (fun ω ↦ (D s ω : ℝ)) = F + E := by
    ext ω; simp [F, E]
  have hE_int : ∫ ω, E ω ∂P = 0 := by
    rw [integral_sub ((h.memLp_demand s).integrable one_le_two) (hF_L2.integrable one_le_two),
      h.integral_demand_eq s, h.integral_sesMean_eq s, sub_self]
  rw [hD_eq, covariance_add_left hF_L2 hE_L2 hE_L2, h.cov_sesMean_sub_eq_zero s, zero_add,
    covariance_self hE_L2.aemeasurable, variance_eq_sub hE_L2, Pi.pow_def,
    h.integral_sq_sub_eq s, hE_int]
  ring

private theorem cov_demand_sub_eq_zero_of_lt (h : IsSESConsistent P D α β f₁ mse₁) {s t : ℕ}
    (hst : s < t) :
    cov[fun ω ↦ (D s ω : ℝ),
      fun ω ↦ (D t ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t; P] = 0 := by
  let _ := h.isProbabilityMeasure
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hsu : s ≤ u := Nat.lt_succ_iff.mp hst
  have hDs_L2 : MemLp (fun ω ↦ (D s ω : ℝ)) 2 P := h.memLp_demand s
  have hFt_L2 : MemLp (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (u + 1)) 2 P :=
    h.memLp_sesMean (u + 1)
  have hEt_L2 : MemLp (fun ω ↦ (D (u + 1) ω : ℝ) -
      sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (u + 1)) 2 P :=
    (h.memLp_demand (u + 1)).sub hFt_L2
  have hEt_int :
      ∫ ω, ((D (u + 1) ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (u + 1)) ∂P = 0 := by
    rw [integral_sub ((h.memLp_demand (u + 1)).integrable one_le_two)
        (hFt_L2.integrable one_le_two),
      h.integral_demand_eq (u + 1), h.integral_sesMean_eq (u + 1), sub_self]
  rw [covariance_eq_sub hDs_L2 hEt_L2, hEt_int, mul_zero, sub_zero]
  have hm : demandFiltration D h.measurable u ≤ ‹MeasurableSpace Ω› :=
    (demandFiltration D h.measurable).le u
  set F : Ω → ℝ := fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (u + 1)
  let E : Ω → ℝ := (fun ω ↦ (D (u + 1) ω : ℝ)) - F
  have hDs_sm : StronglyMeasurable[demandFiltration D h.measurable u] (fun ω ↦ (D s ω : ℝ)) :=
    (measurable_from_top.comp (measurable_demand_of_le h.measurable hsu)).stronglyMeasurable
  have hF_sm : StronglyMeasurable[demandFiltration D h.measurable u] F :=
    stronglyMeasurable_sesMean_demandFiltration α f₁ h.measurable u
  have hF_L2 : MemLp F 2 P := h.memLp_sesMean (u + 1)
  have hE_L2 : MemLp E 2 P := (h.memLp_demand (u + 1)).sub hF_L2
  have hcondE : P[E | demandFiltration D h.measurable u] =ᵐ[P] fun _ ↦ 0 := by
    have hsub := condExp_sub ((h.memLp_demand (u + 1)).integrable one_le_two)
      (hF_L2.integrable one_le_two) (demandFiltration D h.measurable u)
    have hself := condExp_of_stronglyMeasurable hm hF_sm (hF_L2.integrable one_le_two)
    filter_upwards [hsub, h.condExp_demand_ae u] with ω hω1 hω2
    rw [hω1, Pi.sub_apply, hω2, hself, sub_self]
  have hcondDE : P[(fun ω ↦ (D s ω : ℝ)) * E | demandFiltration D h.measurable u] =ᵐ[P]
      fun _ ↦ 0 := by
    have hmul := condExp_mul_of_stronglyMeasurable_left hDs_sm
      (memLp_one_iff_integrable.mp (hDs_L2.mul hE_L2)) (hE_L2.integrable one_le_two)
    filter_upwards [hmul, hcondE] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2, mul_zero]
  calc
    ∫ ω, (D s ω : ℝ) * E ω ∂P
      = ∫ ω, (P[(fun ω ↦ (D s ω : ℝ)) * E | demandFiltration D h.measurable u]) ω ∂P :=
        (integral_condExp hm).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae hcondDE
    _ = 0 := integral_zero _ _

/-- For `s < t`, the covariance between demand `D s` and the time-`t` SES mean forecast
`sesMean α f₁ D t` equals `α * (1 + s * α) * mse₁`. -/
theorem cov_demand_sesMean_eq_of_lt (h : IsSESConsistent P D α β f₁ mse₁) {s t : ℕ}
    (hst : s < t) :
    cov[fun ω ↦ (D s ω : ℝ), fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t; P] =
      α * (1 + s * α) * mse₁ := by
  let _ := h.isProbabilityMeasure
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hst
  induction k with
  | zero =>
    have hFs_L2 : MemLp (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s) 2 P := h.memLp_sesMean s
    have hEs_L2 : MemLp (fun ω ↦ (D s ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s) 2 P :=
      (h.memLp_demand s).sub hFs_L2
    have hdecomp : (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + 1)) =
        (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s) +
          (fun ω ↦ α * ((D s ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s)) := by
      ext ω
      simp only [Pi.add_apply, sesMean_succ]
      ring
    have hDs_decomp : (fun ω ↦ (D s ω : ℝ)) =
        (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s) +
          (fun ω ↦ (D s ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s) := by
      ext ω; simp
    have hcov_DF : cov[fun ω ↦ (D s ω : ℝ),
        fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) s; P] = s * α ^ 2 * mse₁ := by
      rw [hDs_decomp, covariance_add_left hFs_L2 hEs_L2 hFs_L2,
        covariance_self hFs_L2.aemeasurable, h.variance_sesMean_eq s,
        covariance_comm, h.cov_sesMean_sub_eq_zero s, add_zero]
    rw [hdecomp, covariance_add_right (h.memLp_demand s) hFs_L2 (hEs_L2.const_mul α),
      covariance_const_mul_right, hcov_DF, h.cov_demand_sub_eq_mse_self s]
    ring
  | succ k ih =>
    have hidx : s + (k + 1) + 1 = (s + k + 1) + 1 := by omega
    rw [hidx]
    have hFu_L2 : MemLp (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + k + 1)) 2 P :=
      h.memLp_sesMean (s + k + 1)
    have hEu_L2 : MemLp (fun ω ↦ (D (s + k + 1) ω : ℝ) -
        sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + k + 1)) 2 P :=
      (h.memLp_demand (s + k + 1)).sub hFu_L2
    have hdecomp : (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) ((s + k + 1) + 1)) =
        (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + k + 1)) +
          (fun ω ↦ α * ((D (s + k + 1) ω : ℝ) -
            sesMean α f₁ (fun r ↦ (D r ω : ℝ)) (s + k + 1))) := by
      ext ω
      simp only [Pi.add_apply, sesMean_succ]
      ring
    have hslt : s < s + k + 1 := by omega
    rw [hdecomp, covariance_add_right (h.memLp_demand s) hFu_L2 (hEu_L2.const_mul α),
      covariance_const_mul_right, ih hslt, h.cov_demand_sub_eq_zero_of_lt hslt, mul_zero,
      add_zero]

/-- Autocorrelation covariance of an SES-consistent demand process: for any `s < t`,
`Cov(D s, D t) = α * (1 + s * α) * mse₁`. -/
theorem cov_demand_eq_of_lt (h : IsSESConsistent P D α β f₁ mse₁) {s t : ℕ} (hst : s < t) :
    cov[fun ω ↦ (D s ω : ℝ), fun ω ↦ (D t ω : ℝ); P] = α * (1 + s * α) * mse₁ := by
  let _ := h.isProbabilityMeasure
  have hFt_L2 : MemLp (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t) 2 P := h.memLp_sesMean t
  have hEt_L2 : MemLp (fun ω ↦ (D t ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t) 2 P :=
    (h.memLp_demand t).sub hFt_L2
  have hdecomp : (fun ω ↦ (D t ω : ℝ)) =
      (fun ω ↦ sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t) +
        (fun ω ↦ (D t ω : ℝ) - sesMean α f₁ (fun r ↦ (D r ω : ℝ)) t) := by
    ext ω; simp
  rw [hdecomp, covariance_add_right (h.memLp_demand s) hFt_L2 hEt_L2,
    h.cov_demand_sesMean_eq_of_lt hst, h.cov_demand_sub_eq_zero_of_lt hst, add_zero]

end MomentsAndVariance

end IsSESConsistent

/-! ### Concrete SES-consistent demand witnesses -/

/-- A deterministic constant demand process `D t ω = c` is SES-consistent for any smoothing
parameters `α, β : ℝ` with `f₁ = c` and `mse₁ = 0`. -/
theorem isSESConsistent_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (α β : ℝ) (c : ℕ) :
    IsSESConsistent P (fun _ _ ↦ c) α β c 0 := by
  have hmean : ∀ t, sesMean α (c : ℝ) (fun _ ↦ (c : ℝ)) t = c := by
    intro t
    induction t with
    | zero => rfl
    | succ s ih => simp [ih]; ring
  have hvar : ∀ t, sesVar α β (c : ℝ) 0 (fun _ ↦ (c : ℝ)) t = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ s ih => simp [hmean s, ih]
  refine ⟨inferInstance, fun _ ↦ measurable_const, fun _ ↦ memLp_const (c : ℝ),
    ?_, ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · simp
  · simp
  · simp only [hmean]
    rw [condExp_const ((demandFiltration _ _).le t)]
  · have hzero : (fun _ : Ω ↦
        ((c : ℝ) - sesMean α (c : ℝ) (fun _ ↦ (c : ℝ)) (t + 1)) ^ 2) = (0 : Ω → ℝ) := by
      ext _
      simp only [hmean, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rfl
    have hvar_zero : (fun _ : Ω ↦ sesVar α β (c : ℝ) 0 (fun _ ↦ (c : ℝ)) (t + 1)) =
        (0 : Ω → ℝ) := by
      ext _
      exact hvar (t + 1)
    rw [hzero, hvar_zero, condExp_zero]

/-- An i.i.d. symmetric `Bin(1, 1 / 2)` demand process on `ℕ → ℕ` is SES-consistent for `α = 0`,
`β = 0`, `f₁ = 1 / 2`, and `mse₁ = 1 / 4`, witnessing positive variance `mse₁ > 0`. -/
theorem isSESConsistent_iid_bernoulli :
    IsSESConsistent
      (Measure.infinitePi fun _ : ℕ ↦ binomial 1 ⟨1 / 2, by norm_num⟩)
      (fun t (ω : ℕ → ℕ) ↦ ω t) 0 0 (1 / 2) (1 / 4) := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ binomial 1 pHalf
  let D : ℕ → (ℕ → ℕ) → ℕ := fun t ω ↦ ω t
  have hD : ∀ t, Measurable (D t) := fun t ↦ measurable_pi_apply t
  have hL2 : ∀ t, MemLp (fun ω ↦ (D t ω : ℝ)) 2 P := by
    intro t
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 1 pHalf) t
    have hsq_bin : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (binomial 1 pHalf) :=
      integrable_binomial (fun n : ℕ ↦ (n : ℝ) ^ 2)
    have hsq_P : Integrable (fun ω : ℕ → ℕ ↦ (D t ω : ℝ) ^ 2) P := by
      have hm : Measurable (fun n : ℕ ↦ (n : ℝ) ^ 2) := Measurable.of_discrete
      exact (integrable_map_measure hm.aestronglyMeasurable (hD t).aemeasurable).mp
        (hmp.map_eq.symm ▸ hsq_bin)
    exact (memLp_two_iff_integrable_sq
      (measurable_from_top.comp (hD t)).aestronglyMeasurable).mpr hsq_P
  have hmean_eval : ∀ t, ∫ ω, (D t ω : ℝ) ∂P = 1 / 2 := by
    intro t
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 1 pHalf) t
    have hmap : ∫ n : ℕ, (n : ℝ) ∂(P.map (D t)) = ∫ ω, (D t ω : ℝ) ∂P :=
      integral_map (hD t).aemeasurable measurable_from_top.aestronglyMeasurable
    rw [← hmap, hmp.map_eq, integral_binomial]
    have hsum : Finset.Iic (1 : ℕ) = {0, 1} := by decide
    rw [hsum, Finset.sum_pair zero_ne_one]
    simp [pHalf]
  have hvar_eval : ∀ t, ∫ ω, ((D t ω : ℝ) - 1 / 2) ^ 2 ∂P = 1 / 4 := by
    intro t
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 1 pHalf) t
    have hmap : ∫ n : ℕ, ((n : ℝ) - 1 / 2) ^ 2 ∂(P.map (D t)) =
        ∫ ω, ((D t ω : ℝ) - 1 / 2) ^ 2 ∂P :=
      integral_map (hD t).aemeasurable
        (Measurable.of_discrete : Measurable fun n : ℕ ↦ ((n : ℝ) - 1 / 2) ^ 2).aestronglyMeasurable
    rw [← hmap, hmp.map_eq, integral_binomial]
    have hsum : Finset.Iic (1 : ℕ) = {0, 1} := by decide
    rw [hsum, Finset.sum_pair zero_ne_one]
    simp [pHalf]
    norm_num
  have hsesM : ∀ t ω, sesMean 0 (1 / 2) (fun s ↦ (D s ω : ℝ)) t = 1 / 2 := by
    intro t ω
    induction t with
    | zero => rfl
    | succ t ih => rw [sesMean_succ, ih]; ring
  have hsesV : ∀ t ω, sesVar 0 0 (1 / 2) (1 / 4) (fun s ↦ (D s ω : ℝ)) t = 1 / 4 := by
    intro t ω
    induction t with
    | zero => rfl
    | succ t ih => rw [sesVar_succ, ih]; ring
  let X : ℕ → (ℕ → ℕ) → ℝ := fun t ω ↦ (ω t : ℝ)
  have hX : ∀ t, Measurable (X t) := fun t ↦ measurable_from_top.comp (hD t)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ binomial 1 pHalf) (X := fun _ (n : ℕ) ↦ (n : ℝ))
      fun _ ↦ measurable_from_top
  have hfil : ∀ t, demandFiltration D hD t =
      Filtration.natural X (fun s ↦ (hX s).stronglyMeasurable) t := by
    intro t
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ ?_
      have heq : D s = Nat.floor ∘ X s := by
        ext ω
        exact (Nat.floor_natCast (ω s)).symm
      have hm_fl : Measurable (Nat.floor : ℝ → ℕ) :=
        (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ hab ↦ Nat.floor_mono hab).measurable
      have hm : Measurable[MeasurableSpace.comap (X s) inferInstance] (D s) := by
        rw [heq]
        exact hm_fl.comp (comap_measurable (X s))
      exact hm.comap_le.trans (le_iSup₂ (f := fun j (_ : j ≤ t) ↦
        MeasurableSpace.comap (X j) inferInstance) s hs)
    · refine iSup₂_le fun s hs ↦ ?_
      have heq : X s = (Nat.cast : ℕ → ℝ) ∘ D s := rfl
      have hm : Measurable[MeasurableSpace.comap (D s) inferInstance] (X s) := by
        rw [heq]
        exact measurable_from_top.comp (comap_measurable (D s))
      exact hm.comap_le.trans (le_iSup₂ (f := fun j (_ : j ≤ t) ↦
        MeasurableSpace.comap (D j) inferInstance) s hs)
  refine ⟨inferInstance, hD, hL2, hmean_eval 0, hvar_eval 0, fun t ↦ ⟨?_, ?_⟩⟩
  · have hind_t : Indep (MeasurableSpace.comap (X (t + 1)) inferInstance)
        (demandFiltration D hD t) P := by
      rw [hfil t]
      exact hind.indep_comap_natural_of_lt (fun s ↦ (hX s).stronglyMeasurable)
        (Nat.lt_succ_self t)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (X (t + 1)) inferInstance]
        (X (t + 1)) :=
      (comap_measurable (X (t + 1))).stronglyMeasurable
    have hce := condExp_indep_eq (hX (t + 1)).comap_le ((demandFiltration D hD).le t) hsm hind_t
    filter_upwards [hce] with ω hω
    rw [hω, hmean_eval (t + 1), hsesM (t + 1) ω]
  · have hind_t : Indep (MeasurableSpace.comap (X (t + 1)) inferInstance)
        (demandFiltration D hD t) P := by
      rw [hfil t]
      exact hind.indep_comap_natural_of_lt (fun s ↦ (hX s).stronglyMeasurable)
        (Nat.lt_succ_self t)
    have hsm : StronglyMeasurable[MeasurableSpace.comap (X (t + 1)) inferInstance]
        (fun ω ↦ (X (t + 1) ω - 1 / 2) ^ 2) :=
      (((continuous_id.sub continuous_const).pow 2).measurable.comp
        (comap_measurable (X (t + 1)))).stronglyMeasurable
    have hce := condExp_indep_eq (hX (t + 1)).comap_le ((demandFiltration D hD).le t) hsm hind_t
    have hfun : (fun ω ↦ ((D (t + 1) ω : ℝ) -
        sesMean 0 (1 / 2) (fun s ↦ (D s ω : ℝ)) (t + 1)) ^ 2) =
        fun ω ↦ (X (t + 1) ω - 1 / 2) ^ 2 := by
      ext ω
      rw [hsesM (t + 1) ω]
    rw [hfun]
    filter_upwards [hce] with ω hω
    rw [hω, hvar_eval (t + 1), hsesV (t + 1) ω]

/-! ### Gaussian moment matching and ARIMA(0,1,1) truncation bias -/

/-- Under a conditional Gaussian demand distribution `gaussianReal (sesMean α f₁ d t) v` whose
variance parameter satisfies `(v : ℝ) = sesVar α β f₁ mse₁ d t`, the mean and variance equal the
SES one-step-ahead forecasts `sesMean α f₁ d t` and `sesVar α β f₁ mse₁ d t`. -/
theorem gaussianReal_ses_mean_var (α β f₁ mse₁ : ℝ) (d : ℕ → ℝ) (t : ℕ) {v : ℝ≥0}
    (hv : (v : ℝ) = sesVar α β f₁ mse₁ d t) :
    ∫ x : ℝ, x ∂(gaussianReal (sesMean α f₁ d t) v) = sesMean α f₁ d t ∧
      Var[fun x : ℝ ↦ x; gaussianReal (sesMean α f₁ d t) v] = sesVar α β f₁ mse₁ d t :=
  ⟨integral_id_gaussianReal, variance_fun_id_gaussianReal.trans hv⟩

/-- Truncating an integrable real random variable `Z` at `0` strictly increases its expectation
whenever `Z` takes negative values with positive probability. -/
theorem integral_max_zero_gt_of_neg_measure_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : Integrable Z P) (hneg : 0 < P {ω | Z ω < 0}) :
    ∫ ω, Z ω ∂P < ∫ ω, max (Z ω) 0 ∂P := by
  have hW_int : Integrable (fun ω ↦ max (-Z ω) 0) P := by
    refine hZ.neg.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      hZ.neg.aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rcases le_total (-Z ω) 0 with hle | hle
    · simp [max_eq_right hle]
    · simp [max_eq_left hle]
  have hW_nonneg : (0 : Ω → ℝ) ≤ fun ω ↦ max (-Z ω) 0 := fun ω ↦ le_max_right _ _
  have hsupp : Function.support (fun ω ↦ max (-Z ω) 0) = {ω | Z ω < 0} := by
    ext ω
    simp
  have hpos : 0 < ∫ ω, max (-Z ω) 0 ∂P := by
    rw [integral_pos_iff_support_of_nonneg hW_nonneg hW_int, hsupp]
    exact hneg
  have hmax : (fun ω ↦ max (Z ω) 0) = fun ω ↦ Z ω + max (-Z ω) 0 := by
    ext ω
    rcases le_total (Z ω) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), add_neg_cancel]
    · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle), add_zero]
  rw [hmax, integral_add hZ hW_int]
  linarith

/-- Truncating a non-degenerate Gaussian distribution `gaussianReal μ v` (`v > 0`) at `0` strictly
increases its expectation above `μ`. -/
theorem integral_max_zero_gaussianReal_gt (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    μ < ∫ x : ℝ, max x 0 ∂(gaussianReal μ v) := by
  have hZ : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hneg : 0 < gaussianReal μ v {x : ℝ | x < 0} := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hvol : volume (Set.Iio (0 : ℝ)) = 0 :=
      gaussianReal_absolutelyContinuous' μ hv.ne' hzero
    simp [Real.volume_Iio] at hvol
  calc
    μ = ∫ x : ℝ, x ∂(gaussianReal μ v) := integral_id_gaussianReal.symm
    _ < ∫ x : ℝ, max x 0 ∂(gaussianReal μ v) :=
        integral_max_zero_gt_of_neg_measure_pos hZ hneg

end

end Papers.arxiv_2312_11273

end
