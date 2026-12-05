module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario
   V. Wüthrich, "A Classification of Observation-Driven State-Space Count Models for Panel
   Data", arXiv:2308.16058 (v1), https://arxiv.org/abs/2308.16058. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GammaBetaThinning.LukacsProduct
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Extended Harvey--Fernandes Observation-Driven State-Space Count Model

Core model specification and Bayes predictive/filtering disintegrations for Model 1 of
Jae Youn Ahn, Himchan Jeong, Yang Lu, and Mario V. Wüthrich, *A Classification of
Observation-Driven State-Space Count Models for Panel Data* (`arXiv:2308.16058v1`):

1. **Exogenous specification and recursive parameters** (`ThinningRates`, `ratePred`, `rateFilt`,
   `shapePredSeq`, `shapeFiltSeq`, `shapePred`, `shapeFilt`): zero-indexed time `t : ℕ`
   corresponds to paper period `t + 1` (`t = 0` is paper `t = 1`). Includes both observed and
   missing-observation updates (`observed : ℕ → Bool`).
2. **Observation and state filtrations** (`obsSigma`, `obsSigmaPred`, `stateSigma`, `jointSigma`,
   `measurementSigma`, `obsFiltration`, `stateFiltration`, `jointFiltration`) and canonical
   Markov kernels (`poissonStateKernel`, `filteringKernel`, `predictiveStateKernel`,
   `predictiveCountKernel`).
3. **Extended HF process** (`ExtendedHFProcess`) and derived exact consequences:
   - Marginal conditional Poisson measurement law `condDistrib_Y_given_Θ`.
   - Exact Negative Binomial predictive conditional distribution `condDistrib_Y_pred` and initial
     law `hasLaw_Y_zero`.
   - Bayes filtering conditional distribution `condDistrib_Θ_filt` derived from the scaled
     Gamma--Poisson conjugacy disintegration.
   - Explicit Gamma-function Negative Binomial PMF formula `predictiveCountKernel_real_singleton`,
     strict atom positivity `measure_Y_singleton_pos`, and predictive mean/variance formulas
     `integral_cast_predictiveCountKernel` and `variance_cast_predictiveCountKernel`.

## Main declarations

- `Papers.arxiv_2308_16058.ThinningRates`, `Papers.arxiv_2308_16058.ratePred`,
  `Papers.arxiv_2308_16058.rateFilt`, `Papers.arxiv_2308_16058.shapePredSeq`,
  `Papers.arxiv_2308_16058.shapeFiltSeq`, `Papers.arxiv_2308_16058.obsPrefix`,
  `Papers.arxiv_2308_16058.shapePred`, `Papers.arxiv_2308_16058.shapeFilt`.
- `Papers.arxiv_2308_16058.obsSigma`, `Papers.arxiv_2308_16058.obsSigmaPred`,
  `Papers.arxiv_2308_16058.stateSigma`, `Papers.arxiv_2308_16058.jointSigma`,
  `Papers.arxiv_2308_16058.measurementSigma`, `Papers.arxiv_2308_16058.obsFiltration`,
  `Papers.arxiv_2308_16058.stateFiltration`, `Papers.arxiv_2308_16058.jointFiltration`.
- `Papers.arxiv_2308_16058.poissonStateKernel`, `Papers.arxiv_2308_16058.filteringKernel`,
  `Papers.arxiv_2308_16058.predictiveStateKernel`,
  `Papers.arxiv_2308_16058.predictiveCountKernel`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condDistrib_Y_given_Θ`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condDistrib_Y_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.hasLaw_Y_zero`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condDistrib_Θ_filt`,
  `Papers.arxiv_2308_16058.predictiveCountKernel_real_singleton`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.measure_Y_singleton_pos`,
  `Papers.arxiv_2308_16058.integral_cast_predictiveCountKernel`,
  `Papers.arxiv_2308_16058.variance_cast_predictiveCountKernel`.

## Source correspondence

- `main.tex` (`arXiv:2308.16058v1`), Section 2.1:
  - Model 1 (`\label{mod.0}`), `\eqref{eq.21}`, `\eqref{eq1}`, `\eqref{eq41}`--`\eqref{eq42}`,
    `\eqref{stillgamma0}`: `ThinningRates`, `ratePred`, `rateFilt`, `shapePred`, `shapeFilt`,
    `ExtendedHFProcess`.
  - Bayes filtering law `\eqref{eq.3400}`: `ExtendedHFProcess.condDistrib_Θ_filt`.
  - Negative Binomial predictive law `\eqref{NB log-likelihood sequence}`:
    `ExtendedHFProcess.condDistrib_Y_pred`, `ExtendedHFProcess.hasLaw_Y_zero`.
  - Negative Binomial predictive PMF `\eqref{NB condi}`:
    `predictiveCountKernel_real_singleton`.
  - Predictive mean `\eqref{predictivemean}`: `integral_cast_predictiveCountKernel`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2308_16058

/-! ### 1. Exogenous specification and recursive rate/shape parameters -/

section Parameters

/-- Exogenous rate and thinning-parameter specification for the extended Harvey--Fernandes
observation-driven state-space count model: initial Gamma shape/rate
$\alpha_{1|0} = \beta_{1|0} > 0$, positive exposures $(\lambda_t)_{t \ge 0}$, thinning parameters
$0 \le q_t^\ast \le q_t^{\ast\ast} \le 1$ with $q_t^{\ast\ast} > 0$, and deterministic observation
indicators `observed : ℕ → Bool` (defaulting to all observations observed). Zero-indexed time
`t : ℕ` corresponds to paper period `t + 1`. -/
@[ext]
structure ThinningRates where
  /-- Initial Gamma shape and rate parameter $\alpha_{1|0} = \beta_{1|0} > 0$. -/
  β₀ : ℝ
  /-- Strict positivity $\beta_{1|0} > 0$. -/
  β₀_pos : 0 < β₀
  /-- Exogenous exposure/frequency sequence $(\lambda_{t+1})_{t \ge 0}$. -/
  lam : ℕ → ℝ
  /-- Strict positivity $\lambda_{t+1} > 0$. -/
  lam_pos : ∀ t, 0 < lam t
  /-- First thinning parameter sequence $(q_{t+1}^\ast)_{t \ge 0}$. -/
  qStar : ℕ → ℝ
  /-- Second thinning parameter sequence $(q_{t+1}^{\ast\ast})_{t \ge 0}$. -/
  qStarStar : ℕ → ℝ
  /-- Nonnegativity $0 \le q_{t+1}^\ast$. -/
  qStar_nonneg : ∀ t, 0 ≤ qStar t
  /-- Ordering $q_{t+1}^\ast \le q_{t+1}^{\ast\ast}$. -/
  qStar_le_qStarStar : ∀ t, qStar t ≤ qStarStar t
  /-- Upper bound $q_{t+1}^{\ast\ast} \le 1$. -/
  qStarStar_le_one : ∀ t, qStarStar t ≤ 1
  /-- Strict positivity $q_{t+1}^{\ast\ast} > 0$. -/
  qStarStar_pos : ∀ t, 0 < qStarStar t
  /-- Deterministic indicator recording whether $Y_{t+1}$ is observed. -/
  observed : ℕ → Bool := fun _ ↦ true

/-- Upper bound $q_t^\ast \le 1$ from $q_t^\ast \le q_t^{\ast\ast} \le 1$. -/
theorem ThinningRates.qStar_le_one (R : ThinningRates) (t : ℕ) : R.qStar t ≤ 1 :=
  (R.qStar_le_qStarStar t).trans (R.qStarStar_le_one t)

/-- Nonnegativity $0 \le q_t^{\ast\ast} - q_t^\ast$. -/
theorem ThinningRates.qStarStar_sub_qStar_nonneg (R : ThinningRates) (t : ℕ) :
    0 ≤ R.qStarStar t - R.qStar t :=
  sub_nonneg.mpr (R.qStar_le_qStarStar t)

/-- Nonnegativity $0 \le q_t^\ast / q_t^{\ast\ast}$. -/
theorem ThinningRates.qStar_div_qStarStar_nonneg (R : ThinningRates) (t : ℕ) :
    0 ≤ R.qStar t / R.qStarStar t :=
  div_nonneg (R.qStar_nonneg t) (R.qStarStar_pos t).le

/-- Upper bound $q_t^\ast / q_t^{\ast\ast} \le 1$. -/
theorem ThinningRates.qStar_div_qStarStar_le_one (R : ThinningRates) (t : ℕ) :
    R.qStar t / R.qStarStar t ≤ 1 :=
  (div_le_one (R.qStarStar_pos t)).mpr (R.qStar_le_qStarStar t)

/-- Lower bound $1 \le (q_t^{\ast\ast})^{-1}$. -/
theorem ThinningRates.one_le_inv_qStarStar (R : ThinningRates) (t : ℕ) :
    1 ≤ (R.qStarStar t)⁻¹ :=
  one_le_inv₀ (R.qStarStar_pos t) |>.mpr (R.qStarStar_le_one t)

/-- Deterministic predictive Gamma rate parameter $\beta_{t+1|t}$ (at zero-indexed time `t`). -/
def ratePred (R : ThinningRates) : ℕ → ℝ
  | 0 => R.β₀
  | t + 1 => R.qStarStar t * (if R.observed t then ratePred R t + R.lam t else ratePred R t)

/-- Deterministic filtering Gamma rate parameter $\beta_{t+1}$ (at zero-indexed time `t`). -/
def rateFilt (R : ThinningRates) (t : ℕ) : ℝ :=
  if R.observed t then ratePred R t + R.lam t else ratePred R t

@[simp]
theorem ratePred_zero (R : ThinningRates) : ratePred R 0 = R.β₀ := rfl

@[simp]
theorem ratePred_succ (R : ThinningRates) (t : ℕ) :
    ratePred R (t + 1) = R.qStarStar t * rateFilt R t := rfl

/-- Definitional formula for the filtering rate $\beta_{t+1}$. -/
theorem rateFilt_def (R : ThinningRates) (t : ℕ) :
    rateFilt R t = if R.observed t then ratePred R t + R.lam t else ratePred R t := rfl

/-- Filtering rate update when $Y_{t+1}$ is observed:
$\beta_{t+1} = \beta_{t+1|t} + \lambda_{t+1}$. -/
theorem rateFilt_of_observed (R : ThinningRates) {t : ℕ} (h : R.observed t = true) :
    rateFilt R t = ratePred R t + R.lam t := by
  rw [rateFilt_def, h]; simp only [↓reduceIte]

/-- Filtering rate update when $Y_{t+1}$ is unobserved: $\beta_{t+1} = \beta_{t+1|t}$. -/
theorem rateFilt_of_unobserved (R : ThinningRates) {t : ℕ} (h : R.observed t = false) :
    rateFilt R t = ratePred R t := by
  rw [rateFilt_def, h]; simp

/-- Initial filtering rate when the first observation is observed:
$\beta_1 = \beta_{1|0} + \lambda_1$. -/
theorem rateFilt_zero_of_observed (R : ThinningRates) (h : R.observed 0 = true) :
    rateFilt R 0 = R.β₀ + R.lam 0 := by
  rw [rateFilt_of_observed R h, ratePred_zero]

/-- Recursive filtering rate update when $Y_{t+2}$ is observed:
$\beta_{t+2} = q_{t+1}^{\ast\ast} \beta_{t+1} + \lambda_{t+2}$. -/
theorem rateFilt_succ_of_observed (R : ThinningRates) {t : ℕ} (h : R.observed (t + 1) = true) :
    rateFilt R (t + 1) = R.qStarStar t * rateFilt R t + R.lam (t + 1) := by
  rw [rateFilt_of_observed R h, ratePred_succ]

/-- Strict positivity of the predictive rate $\beta_{t+1|t} > 0$ for every $t \ge 0$. -/
theorem ratePred_pos (R : ThinningRates) (t : ℕ) : 0 < ratePred R t := by
  induction t with
  | zero => exact R.β₀_pos
  | succ t ih =>
    rw [ratePred_succ, rateFilt_def]
    refine mul_pos (R.qStarStar_pos t) ?_
    split_ifs
    · exact add_pos ih (R.lam_pos t)
    · exact ih

/-- Strict positivity of the filtering rate $\beta_{t+1} > 0$ for every $t \ge 0$. -/
theorem rateFilt_pos (R : ThinningRates) (t : ℕ) : 0 < rateFilt R t := by
  rw [rateFilt_def]
  split_ifs
  · exact add_pos (ratePred_pos R t) (R.lam_pos t)
  · exact ratePred_pos R t

/-- Monotonicity $\beta_{t+1|t} \le \beta_{t+1}$ at every step. -/
theorem ratePred_le_rateFilt (R : ThinningRates) (t : ℕ) : ratePred R t ≤ rateFilt R t := by
  rw [rateFilt_def]
  split_ifs
  · linarith [R.lam_pos t]
  · exact le_rfl

/-- Strict increase $\beta_{t+1|t} < \beta_{t+1}$ whenever $Y_{t+1}$ is observed. -/
theorem ratePred_lt_rateFilt_of_observed (R : ThinningRates) {t : ℕ} (h : R.observed t = true) :
    ratePred R t < rateFilt R t := by
  rw [rateFilt_of_observed R h]; linarith [R.lam_pos t]

/-- Deterministic predictive Gamma shape parameter $\alpha_{t+1|t}$ as a function of the finite
count history $(y_0, \dots, y_{t-1}) \in \mathbb{N}^t$. -/
def shapePredSeq (R : ThinningRates) : (t : ℕ) → (Fin t → ℕ) → ℝ
  | 0, _ => R.β₀
  | t + 1, y =>
      let filt := if R.observed t then
        shapePredSeq R t (Fin.init y) + (y (Fin.last t) : ℝ)
      else shapePredSeq R t (Fin.init y)
      R.qStar t * filt + (R.qStarStar t - R.qStar t) * rateFilt R t

/-- Deterministic filtering Gamma shape parameter $\alpha_{t+1}$ as a function of the finite
count history $(y_0, \dots, y_t) \in \mathbb{N}^{t+1}$. -/
def shapeFiltSeq (R : ThinningRates) (t : ℕ) (y : Fin (t + 1) → ℕ) : ℝ :=
  if R.observed t then
    shapePredSeq R t (Fin.init y) + (y (Fin.last t) : ℝ)
  else shapePredSeq R t (Fin.init y)

@[simp]
theorem shapePredSeq_zero (R : ThinningRates) (y : Fin 0 → ℕ) : shapePredSeq R 0 y = R.β₀ := rfl

@[simp]
theorem shapePredSeq_succ (R : ThinningRates) (t : ℕ) (y : Fin (t + 1) → ℕ) :
    shapePredSeq R (t + 1) y =
      R.qStar t * shapeFiltSeq R t y + (R.qStarStar t - R.qStar t) * rateFilt R t := rfl

/-- Definitional formula for `shapeFiltSeq`. -/
theorem shapeFiltSeq_def (R : ThinningRates) (t : ℕ) (y : Fin (t + 1) → ℕ) :
    shapeFiltSeq R t y =
      if R.observed t then shapePredSeq R t (Fin.init y) + (y (Fin.last t) : ℝ)
      else shapePredSeq R t (Fin.init y) := rfl

/-- Strict positivity of `shapePredSeq R t y` for every count prefix `y : Fin t → ℕ`. -/
theorem shapePredSeq_pos (R : ThinningRates) : ∀ (t : ℕ) (y : Fin t → ℕ), 0 < shapePredSeq R t y
  | 0, _ => R.β₀_pos
  | t + 1, y => by
    rw [shapePredSeq_succ]
    have hfilt : 0 < shapeFiltSeq R t y := by
      rw [shapeFiltSeq_def]
      split_ifs
      · exact add_pos_of_pos_of_nonneg (shapePredSeq_pos R t (Fin.init y)) (Nat.cast_nonneg _)
      · exact shapePredSeq_pos R t (Fin.init y)
    rcases (R.qStar_nonneg t).eq_or_lt with hq0 | hqpos
    · rw [← hq0, zero_mul, zero_add, sub_zero]
      exact mul_pos (R.qStarStar_pos t) (rateFilt_pos R t)
    · exact add_pos_of_pos_of_nonneg (mul_pos hqpos hfilt)
        (mul_nonneg (R.qStarStar_sub_qStar_nonneg t) (rateFilt_pos R t).le)

/-- Strict positivity of `shapeFiltSeq R t y` for every count prefix `y : Fin (t + 1) → ℕ`. -/
theorem shapeFiltSeq_pos (R : ThinningRates) (t : ℕ) (y : Fin (t + 1) → ℕ) :
    0 < shapeFiltSeq R t y := by
  rw [shapeFiltSeq_def]
  split_ifs
  · exact add_pos_of_pos_of_nonneg (shapePredSeq_pos R t (Fin.init y)) (Nat.cast_nonneg _)
  · exact shapePredSeq_pos R t (Fin.init y)

/-- Masked observed count prefix of length `t`: equals `Y i ω` when `obs i = true` and `0` when
`obs i = false`. -/
def obsPrefix {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) (ω : Ω) : Fin t → ℕ :=
  fun i ↦ if obs i.1 then Y i.1 ω else 0

/-- Definitional evaluation of `obsPrefix`. -/
@[simp]
theorem obsPrefix_apply {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) (ω : Ω)
    (i : Fin t) :
    obsPrefix Y obs t ω i = if obs i.1 then Y i.1 ω else 0 := rfl

@[simp]
theorem init_obsPrefix_succ {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) (ω : Ω) :
    Fin.init (obsPrefix Y obs (t + 1) ω) = obsPrefix Y obs t ω := rfl

/-- Observation-driven predictive Gamma shape process $\alpha_{t+1|t}(\omega)$. -/
def shapePred (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  shapePredSeq R t (obsPrefix Y R.observed t ω)

/-- Observation-driven filtering Gamma shape process $\alpha_{t+1}(\omega)$. -/
def shapeFilt (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  shapeFiltSeq R t (obsPrefix Y R.observed (t + 1) ω)

/-- Definitional formula for `shapePred`. -/
theorem shapePred_def (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    shapePred R Y t ω = shapePredSeq R t (obsPrefix Y R.observed t ω) := rfl

/-- Definitional formula for `shapeFilt`. -/
theorem shapeFilt_def (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    shapeFilt R Y t ω = shapeFiltSeq R t (obsPrefix Y R.observed (t + 1) ω) := rfl

@[simp]
theorem shapePred_zero (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (ω : Ω) :
    shapePred R Y 0 ω = R.β₀ := rfl

@[simp]
theorem shapePred_succ (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    shapePred R Y (t + 1) ω =
      R.qStar t * shapeFilt R Y t ω + (R.qStarStar t - R.qStar t) * rateFilt R t := rfl

/-- Pointwise filtering shape update (`\eqref{eq41}`):
$\alpha_{t+1} = \alpha_{t+1|t} + Y_{t+1}$ if observed, else $\alpha_{t+1|t}$. -/
theorem shapeFilt_eq (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    shapeFilt R Y t ω =
      if R.observed t then shapePred R Y t ω + (Y t ω : ℝ) else shapePred R Y t ω := by
  rw [shapeFilt_def, shapeFiltSeq_def, init_obsPrefix_succ, shapePred_def]
  by_cases h : R.observed t = true
  · simp [h, obsPrefix_apply]
  · simp [h]

/-- Filtering shape update when $Y_{t+1}$ is observed: $\alpha_{t+1} = \alpha_{t+1|t} + Y_{t+1}$. -/
theorem shapeFilt_of_observed (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) {t : ℕ}
    (h : R.observed t = true) (ω : Ω) :
    shapeFilt R Y t ω = shapePred R Y t ω + (Y t ω : ℝ) := by
  rw [shapeFilt_eq, h]; simp only [↓reduceIte]

/-- Filtering shape update when $Y_{t+1}$ is unobserved: $\alpha_{t+1} = \alpha_{t+1|t}$. -/
theorem shapeFilt_of_unobserved (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) {t : ℕ}
    (h : R.observed t = false) (ω : Ω) :
    shapeFilt R Y t ω = shapePred R Y t ω := by
  rw [shapeFilt_eq, h]; simp

/-- Initial filtering shape when $Y_1$ is observed: $\alpha_1 = \beta_{1|0} + Y_1$. -/
theorem shapeFilt_zero_of_observed (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (h : R.observed 0 = true) (ω : Ω) :
    shapeFilt R Y 0 ω = R.β₀ + (Y 0 ω : ℝ) := by
  rw [shapeFilt_of_observed R Y h, shapePred_zero]

/-- Recursive filtering shape update when $Y_{t+2}$ is observed:
$\alpha_{t+2} = q_{t+1}^\ast \alpha_{t+1} + (q_{t+1}^{\ast\ast} - q_{t+1}^\ast)\beta_{t+1} +
Y_{t+2}$. -/
theorem shapeFilt_succ_of_observed (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) {t : ℕ}
    (h : R.observed (t + 1) = true) (ω : Ω) :
    shapeFilt R Y (t + 1) ω =
      R.qStar t * shapeFilt R Y t ω + (R.qStarStar t - R.qStar t) * rateFilt R t +
        (Y (t + 1) ω : ℝ) := by
  rw [shapeFilt_of_observed R Y h, shapePred_succ]

/-- Pointwise strict positivity $\alpha_{t+1|t}(\omega) > 0$. -/
theorem shapePred_pos (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    0 < shapePred R Y t ω :=
  shapePredSeq_pos R t (obsPrefix Y R.observed t ω)

/-- Pointwise strict positivity $\alpha_{t+1}(\omega) > 0$. -/
theorem shapeFilt_pos (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    0 < shapeFilt R Y t ω :=
  shapeFiltSeq_pos R t (obsPrefix Y R.observed (t + 1) ω)

/-- Pointwise identity for the predictive shape-to-rate ratio:
$\alpha_{t+2|t+1}/\beta_{t+2|t+1} = (q_{t+1}^\ast / q_{t+1}^{\ast\ast})(\alpha_{t+1}/\beta_{t+1}) +
(1 - q_{t+1}^\ast / q_{t+1}^{\ast\ast})$. -/
theorem shapePred_div_ratePred_succ (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) :
    shapePred R Y (t + 1) ω / ratePred R (t + 1) =
      (R.qStar t / R.qStarStar t) * (shapeFilt R Y t ω / rateFilt R t) +
        (1 - R.qStar t / R.qStarStar t) := by
  rw [shapePred_succ, ratePred_succ]
  have hq : R.qStarStar t ≠ 0 := (R.qStarStar_pos t).ne'
  have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
  field_simp [hq, hβ]

end Parameters

/-! ### 2. Filtrations and canonical Markov kernels -/

section FiltrationsAndKernels

/-- Observed count $\sigma$-algebra $\mathcal{F}_t = \sigma(Y_s : s \le t,\ \mathrm{obs}(s))$. -/
@[instance_reducible]
def obsSigma {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ≤ t, if obs s then MeasurableSpace.comap (Y s) inferInstance else ⊥

/-- Predictive observed count $\sigma$-algebra $\mathcal{F}_{t-1}$
(with $\mathcal{F}_{-1} = \bot$). -/
@[instance_reducible]
def obsSigmaPred {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) : ℕ → MeasurableSpace Ω
  | 0 => ⊥
  | t + 1 => obsSigma Y obs t

/-- Latent state $\sigma$-algebra $\sigma(\Theta_0, \dots, \Theta_t)$. -/
@[instance_reducible]
def stateSigma {Ω : Type*} (Θ : ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (Θ s) inferInstance

/-- Joint history $\sigma$-algebra $\mathcal{G}_t = \mathcal{F}_t \vee \sigma(\Theta_{0:t})$. -/
@[instance_reducible]
def jointSigma {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (obs : ℕ → Bool) (t : ℕ) :
    MeasurableSpace Ω :=
  obsSigma Y obs t ⊔ stateSigma Θ t

/-- Measurement conditioning $\sigma$-algebra $\mathcal{F}_{t-1} \vee \sigma(\Theta_{0:t})$ for
Model 1 (i). -/
@[instance_reducible]
def measurementSigma {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (obs : ℕ → Bool) (t : ℕ) :
    MeasurableSpace Ω :=
  obsSigmaPred Y obs t ⊔ stateSigma Θ t

/-- Definitional formula for `obsSigma`. -/
theorem obsSigma_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) :
    obsSigma Y obs t = ⨆ s ≤ t, if obs s then MeasurableSpace.comap (Y s) inferInstance else ⊥ :=
  rfl

@[simp]
theorem obsSigmaPred_zero {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) :
    obsSigmaPred Y obs 0 = ⊥ := rfl

@[simp]
theorem obsSigmaPred_succ {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) :
    obsSigmaPred Y obs (t + 1) = obsSigma Y obs t := rfl

/-- Definitional formula for `stateSigma`. -/
theorem stateSigma_def {Ω : Type*} (Θ : ℕ → Ω → ℝ) (t : ℕ) :
    stateSigma Θ t = ⨆ s ≤ t, MeasurableSpace.comap (Θ s) inferInstance := rfl

/-- Definitional formula for `jointSigma`. -/
theorem jointSigma_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (obs : ℕ → Bool) (t : ℕ) :
    jointSigma Y Θ obs t = obsSigma Y obs t ⊔ stateSigma Θ t := rfl

/-- Definitional formula for `measurementSigma`. -/
theorem measurementSigma_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (obs : ℕ → Bool) (t : ℕ) :
    measurementSigma Y Θ obs t = obsSigmaPred Y obs t ⊔ stateSigma Θ t := rfl

/-- Monotonicity of `obsSigma` in time. -/
theorem obsSigma_mono {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) : Monotone (obsSigma Y obs) :=
  fun _ _ h ↦ biSup_mono fun _ hs ↦ hs.trans h

/-- Monotonicity of `stateSigma` in time. -/
theorem stateSigma_mono {Ω : Type*} (Θ : ℕ → Ω → ℝ) : Monotone (stateSigma Θ) :=
  fun _ _ h ↦ biSup_mono fun _ hs ↦ hs.trans h

/-- Monotonicity of `jointSigma` in time. -/
theorem jointSigma_mono {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (obs : ℕ → Bool) :
    Monotone (jointSigma Y Θ obs) :=
  fun _ _ h ↦ sup_le_sup (obsSigma_mono Y obs h) (stateSigma_mono Θ h)

/-- One-step decomposition of the observed count $\sigma$-algebra:
$\mathcal{F}_t = \mathcal{F}_{t-1} \vee \sigma(Y_t)$ when $\mathrm{obs}(t) = \mathrm{true}$,
and $\mathcal{F}_t = \mathcal{F}_{t-1}$ otherwise. -/
theorem obsSigma_eq_sup_comap {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) :
    obsSigma Y obs t =
      obsSigmaPred Y obs t ⊔ if obs t then MeasurableSpace.comap (Y t) inferInstance else ⊥ := by
  cases t with
  | zero =>
    rw [obsSigma_def, obsSigmaPred_zero, bot_sup_eq]
    apply le_antisymm
    · exact iSup₂_le fun s hs ↦ by rw [Nat.le_zero.mp hs]
    · exact le_iSup₂ (f := fun s (_ : s ≤ 0) ↦
        if obs s then MeasurableSpace.comap (Y s) inferInstance else ⊥) 0 le_rfl
  | succ t =>
    rw [obsSigma_def, obsSigmaPred_succ, obsSigma_def]
    apply le_antisymm
    · refine iSup₂_le fun s hs ↦ ?_
      rcases Nat.of_le_succ hs with hst | rfl
      · exact le_sup_of_le_left
          (le_iSup₂ (f := fun j (_ : j ≤ t) ↦
            if obs j then MeasurableSpace.comap (Y j) inferInstance else ⊥) s hst)
      · exact le_sup_right
    · refine sup_le (biSup_mono fun _ hs ↦ hs.trans (Nat.le_succ t)) ?_
      exact le_iSup₂ (f := fun j (_ : j ≤ t + 1) ↦
        if obs j then MeasurableSpace.comap (Y j) inferInstance else ⊥) (t + 1) le_rfl

/-- Ambient $\sigma$-algebra bound for `obsSigma`. -/
theorem obsSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℕ → Ω → ℕ}
    (hY : ∀ t, Measurable (Y t)) (obs : ℕ → Bool) (t : ℕ) :
    obsSigma Y obs t ≤ mΩ := by
  refine iSup₂_le fun s _ ↦ ?_
  split_ifs
  · exact (hY s).comap_le
  · exact bot_le

/-- Ambient $\sigma$-algebra bound for `obsSigmaPred`. -/
theorem obsSigmaPred_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℕ → Ω → ℕ}
    (hY : ∀ t, Measurable (Y t)) (obs : ℕ → Bool) (t : ℕ) :
    obsSigmaPred Y obs t ≤ mΩ := by
  cases t with
  | zero => exact bot_le
  | succ t => exact obsSigma_le hY obs t

/-- Ambient $\sigma$-algebra bound for `stateSigma`. -/
theorem stateSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Θ : ℕ → Ω → ℝ}
    (hΘ : ∀ t, Measurable (Θ t)) (t : ℕ) :
    stateSigma Θ t ≤ mΩ :=
  iSup₂_le fun s _ ↦ (hΘ s).comap_le

/-- Ambient $\sigma$-algebra bound for `jointSigma`. -/
theorem jointSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℕ → Ω → ℕ}
    (hY : ∀ t, Measurable (Y t)) {Θ : ℕ → Ω → ℝ} (hΘ : ∀ t, Measurable (Θ t))
    (obs : ℕ → Bool) (t : ℕ) :
    jointSigma Y Θ obs t ≤ mΩ :=
  sup_le (obsSigma_le hY obs t) (stateSigma_le hΘ t)

/-- Ambient $\sigma$-algebra bound for `measurementSigma`. -/
theorem measurementSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℕ → Ω → ℕ}
    (hY : ∀ t, Measurable (Y t)) {Θ : ℕ → Ω → ℝ} (hΘ : ∀ t, Measurable (Θ t))
    (obs : ℕ → Bool) (t : ℕ) :
    measurementSigma Y Θ obs t ≤ mΩ :=
  sup_le (obsSigmaPred_le hY obs t) (stateSigma_le hΘ t)

/-- Observed count filtration `Filtration ℕ mΩ`. -/
def obsFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℕ)
    (hY : ∀ t, Measurable (Y t)) (obs : ℕ → Bool) : Filtration ℕ mΩ where
  seq := obsSigma Y obs
  mono' := obsSigma_mono Y obs
  le' := obsSigma_le hY obs

/-- Latent state filtration `Filtration ℕ mΩ`. -/
def stateFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (Θ : ℕ → Ω → ℝ)
    (hΘ : ∀ t, Measurable (Θ t)) : Filtration ℕ mΩ where
  seq := stateSigma Θ
  mono' := stateSigma_mono Θ
  le' := stateSigma_le hΘ

/-- Joint observation--state filtration `Filtration ℕ mΩ`. -/
def jointFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℕ)
    (hY : ∀ t, Measurable (Y t)) (Θ : ℕ → Ω → ℝ) (hΘ : ∀ t, Measurable (Θ t))
    (obs : ℕ → Bool) : Filtration ℕ mΩ where
  seq := jointSigma Y Θ obs
  mono' := jointSigma_mono Y Θ obs
  le' := jointSigma_le hY hΘ obs

@[simp]
theorem obsFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℕ)
    (hY : ∀ t, Measurable (Y t)) (obs : ℕ → Bool) (t : ℕ) :
    obsFiltration Y hY obs t = obsSigma Y obs t := rfl

@[simp]
theorem stateFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (Θ : ℕ → Ω → ℝ)
    (hΘ : ∀ t, Measurable (Θ t)) (t : ℕ) :
    stateFiltration Θ hΘ t = stateSigma Θ t := rfl

@[simp]
theorem jointFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℕ)
    (hY : ∀ t, Measurable (Y t)) (Θ : ℕ → Ω → ℝ) (hΘ : ∀ t, Measurable (Θ t))
    (obs : ℕ → Bool) (t : ℕ) :
    jointFiltration Y hY Θ hΘ obs t = jointSigma Y Θ obs t := rfl

/-- When every observation is observed (`∀ t, obs t = true`), `obsFiltration` coincides with the
natural filtration `Filtration.natural` of `Y`. -/
theorem obsFiltration_eq_natural {Ω : Type*} [mΩ : MeasurableSpace Ω] (Y : ℕ → Ω → ℕ)
    (hY : ∀ t, Measurable (Y t)) {obs : ℕ → Bool} (hobs : ∀ t, obs t = true) :
    obsFiltration Y hY obs = Filtration.natural Y (fun s ↦ (hY s).stronglyMeasurable) := by
  ext t s
  have heq : obsSigma Y obs t =
      ⨆ j ≤ t, MeasurableSpace.comap (Y j) inferInstance := by
    rw [obsSigma_def]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    rw [hobs j]; rfl
  change @MeasurableSet Ω (obsSigma Y obs t) s ↔
    @MeasurableSet Ω (⨆ j ≤ t, MeasurableSpace.comap (Y j) inferInstance) s
  rw [heq]

/-- Measurability of $\Theta_t$ with respect to `stateSigma Θ t`. -/
theorem measurable_theta_stateSigma {Ω : Type*} (Θ : ℕ → Ω → ℝ) (t : ℕ) :
    @Measurable Ω ℝ (stateSigma Θ t) inferInstance (Θ t) :=
  measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (Θ s) inferInstance) t le_rfl)

/-- Measurability of $\Theta_t$ with respect to `measurementSigma Y Θ obs t`. -/
theorem measurable_theta_measurementSigma {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ)
    (obs : ℕ → Bool) (t : ℕ) :
    @Measurable Ω ℝ (measurementSigma Y Θ obs t) inferInstance (Θ t) :=
  (measurable_theta_stateSigma Θ t).mono le_sup_right le_rfl

/-- Measurability of `obsPrefix Y obs t` with respect to `obsSigmaPred Y obs t`. -/
theorem measurable_obsPrefix {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) :
    @Measurable Ω (Fin t → ℕ) (obsSigmaPred Y obs t) inferInstance (obsPrefix Y obs t) := by
  cases t with
  | zero => exact @measurable_of_subsingleton_codomain _ _ (obsSigmaPred Y obs 0) _ _ _
  | succ t =>
    rw [obsSigmaPred_succ]
    refine @Measurable.of_eval Ω (Fin (t + 1)) (fun _ ↦ ℕ) (obsSigma Y obs t) _ _ fun i ↦ ?_
    change @Measurable Ω ℕ (obsSigma Y obs t) _ (fun ω ↦ if obs i.1 then Y i.1 ω else 0)
    by_cases hi : obs i.1 = true
    · simp only [hi, ite_true]
      refine measurable_iff_comap_le.mpr ?_
      have hle : i.1 ≤ t := Nat.lt_succ_iff.mp i.2
      exact (show MeasurableSpace.comap (Y i.1) inferInstance =
        (if obs i.1 then MeasurableSpace.comap (Y i.1) inferInstance else ⊥) by simp [hi]).trans_le
        (le_iSup₂ (f := fun s (_ : s ≤ t) ↦
          if obs s then MeasurableSpace.comap (Y s) inferInstance else ⊥) i.1 hle)
    · simp only [hi]
      exact @measurable_const ℕ Ω _ (obsSigma Y obs t) 0

/-- Measurability of `obsPrefix Y obs (t + 1)` with respect to `obsSigma Y obs t`. -/
theorem measurable_obsPrefix_succ {Ω : Type*} (Y : ℕ → Ω → ℕ) (obs : ℕ → Bool) (t : ℕ) :
    @Measurable Ω (Fin (t + 1) → ℕ) (obsSigma Y obs t) inferInstance (obsPrefix Y obs (t + 1)) :=
  measurable_obsPrefix Y obs (t + 1)

/-- Measurability of $\alpha_{t+1|t}$ with respect to `obsSigmaPred Y R.observed t`. -/
theorem measurable_shapePred (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    @Measurable Ω ℝ (obsSigmaPred Y R.observed t) inferInstance (shapePred R Y t) :=
  Measurable.of_discrete.comp (measurable_obsPrefix Y R.observed t)

/-- Strong measurability of $\alpha_{t+1|t}$ with respect to `obsSigmaPred Y R.observed t`. -/
theorem stronglyMeasurable_shapePred (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    StronglyMeasurable[obsSigmaPred Y R.observed t] (shapePred R Y t) :=
  (measurable_shapePred R Y t).stronglyMeasurable

/-- Measurability of $\alpha_{t+1}$ with respect to `obsSigma Y R.observed t`. -/
theorem measurable_shapeFilt (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    @Measurable Ω ℝ (obsSigma Y R.observed t) inferInstance (shapeFilt R Y t) :=
  Measurable.of_discrete.comp (measurable_obsPrefix_succ Y R.observed t)

/-- Strong measurability of $\alpha_{t+1}$ with respect to `obsSigma Y R.observed t`. -/
theorem stronglyMeasurable_shapeFilt (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    StronglyMeasurable[obsSigma Y R.observed t] (shapeFilt R Y t) :=
  (measurable_shapeFilt R Y t).stronglyMeasurable

/-- Canonical Poisson measurement kernel $\omega \mapsto \mathrm{Pois}(\max(\lambda_{t+1}
\Theta_{t+1}(\omega), 0))$ on `measurementSigma Y Θ R.observed t`. -/
def poissonStateKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (t : ℕ) :
    @Kernel Ω ℕ (measurementSigma Y Θ R.observed t) inferInstance :=
  (scaledPoissonKernel (R.lam t)).comap (Θ t) (measurable_theta_measurementSigma Y Θ R.observed t)

/-- Pointwise evaluation of `poissonStateKernel`. -/
@[simp]
theorem poissonStateKernel_apply (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    poissonStateKernel R Y Θ t ω = scaledPoissonKernel (R.lam t) (Θ t ω) := rfl

/-- `poissonStateKernel R Y Θ t` is a Markov kernel. -/
instance instIsMarkovKernelPoissonStateKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (Θ : ℕ → Ω → ℝ) (t : ℕ) :
    IsMarkovKernel (poissonStateKernel R Y Θ t) where
  isProbabilityMeasure ω := by rw [poissonStateKernel_apply]; infer_instance

/-- Canonical Gamma filtering kernel on the finite count prefix space `Fin (t + 1) → ℕ`. -/
def gammaFiltSeqKernel (R : ThinningRates) (t : ℕ) : Kernel (Fin (t + 1) → ℕ) ℝ where
  toFun y := gammaMeasure (shapeFiltSeq R t y) (rateFilt R t)
  measurable' := Measurable.of_discrete

/-- Canonical Gamma predictive kernel on the finite count prefix space `Fin t → ℕ`. -/
def gammaPredSeqKernel (R : ThinningRates) (t : ℕ) : Kernel (Fin t → ℕ) ℝ where
  toFun y := gammaMeasure (shapePredSeq R t y) (ratePred R t)
  measurable' := Measurable.of_discrete

/-- Canonical Gamma filtering kernel $\omega \mapsto \mathrm{Gamma}(\alpha_{t+1}(\omega),
\beta_{t+1})$ on `obsSigma Y R.observed t`. -/
def filteringKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    @Kernel Ω ℝ (obsSigma Y R.observed t) inferInstance :=
  (gammaFiltSeqKernel R t).comap (obsPrefix Y R.observed (t + 1))
    (measurable_obsPrefix_succ Y R.observed t)

/-- Pointwise evaluation of `filteringKernel`. -/
@[simp]
theorem filteringKernel_apply (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    filteringKernel R Y t ω = gammaMeasure (shapeFilt R Y t ω) (rateFilt R t) := rfl

/-- `filteringKernel R Y t` is a Markov kernel. -/
instance instIsMarkovKernelFilteringKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) :
    IsMarkovKernel (filteringKernel R Y t) where
  isProbabilityMeasure ω := by
    rw [filteringKernel_apply]
    exact isProbabilityMeasure_gammaMeasure (shapeFilt_pos R Y t ω) (rateFilt_pos R t)

/-- Canonical Gamma predictive kernel $\omega \mapsto \mathrm{Gamma}(\alpha_{t+1|t}(\omega),
\beta_{t+1|t})$ on `obsSigmaPred Y R.observed t`. -/
def predictiveStateKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    @Kernel Ω ℝ (obsSigmaPred Y R.observed t) inferInstance :=
  (gammaPredSeqKernel R t).comap (obsPrefix Y R.observed t) (measurable_obsPrefix Y R.observed t)

/-- Pointwise evaluation of `predictiveStateKernel`. -/
@[simp]
theorem predictiveStateKernel_apply (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ)
    (ω : Ω) :
    predictiveStateKernel R Y t ω = gammaMeasure (shapePred R Y t ω) (ratePred R t) := rfl

/-- `predictiveStateKernel R Y t` is a Markov kernel. -/
instance instIsMarkovKernelPredictiveStateKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) :
    IsMarkovKernel (predictiveStateKernel R Y t) where
  isProbabilityMeasure ω := by
    rw [predictiveStateKernel_apply]
    exact isProbabilityMeasure_gammaMeasure (shapePred_pos R Y t ω) (ratePred_pos R t)

/-- Canonical Negative Binomial predictive count kernel
$\omega \mapsto \mathrm{NB}(\alpha_{t+1|t}(\omega), \beta_{t+1|t}/(\beta_{t+1|t}+\lambda_{t+1}))$
on `obsSigmaPred Y R.observed t`, defined as the kernel composition of `scaledPoissonKernel` with
`predictiveStateKernel`. -/
def predictiveCountKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) :
    @Kernel Ω ℕ (obsSigmaPred Y R.observed t) inferInstance :=
  (scaledPoissonKernel (R.lam t)) ∘ₖ (predictiveStateKernel R Y t)

/-- Pointwise evaluation of `predictiveCountKernel` as a Negative Binomial law. -/
@[simp]
theorem predictiveCountKernel_apply (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ)
    (ω : Ω) :
    predictiveCountKernel R Y t ω =
      TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
        (ratePred R t / (ratePred R t + R.lam t)) := by
  change (predictiveStateKernel R Y t ω).bind (scaledPoissonKernel (R.lam t)) = _
  rw [predictiveStateKernel_apply,
    bind_gammaMeasure_scaledPoissonKernel (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t)]

/-- `predictiveCountKernel R Y t` is a Markov kernel. -/
instance instIsMarkovKernelPredictiveCountKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) :
    IsMarkovKernel (predictiveCountKernel R Y t) where
  isProbabilityMeasure ω := by
    rw [predictiveCountKernel_apply]
    exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (shapePred_pos R Y t ω).le
      (div_pos (ratePred_pos R t) (add_pos (ratePred_pos R t) (R.lam_pos t)))
      ((div_le_one (add_pos (ratePred_pos R t) (R.lam_pos t))).mpr
        (by linarith [R.lam_pos t]))

/-- Explicit Gamma-function formula for the conditional Negative Binomial predictive PMF. -/
theorem predictiveCountKernel_real_singleton (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) (k : ℕ) :
    (predictiveCountKernel R Y t ω).real {k} =
      Real.Gamma ((k : ℝ) + shapePred R Y t ω) /
          ((k.factorial : ℝ) * Real.Gamma (shapePred R Y t ω)) *
        (R.lam t / (R.lam t + ratePred R t)) ^ k *
        (ratePred R t / (R.lam t + ratePred R t)) ^ shapePred R Y t ω := by
  have ha : 0 < shapePred R Y t ω := shapePred_pos R Y t ω
  have hβ : 0 < ratePred R t := ratePred_pos R t
  have hlam : 0 < R.lam t := R.lam_pos t
  have hsum : 0 < ratePred R t + R.lam t := add_pos hβ hlam
  have hp : 0 < ratePred R t / (ratePred R t + R.lam t) := div_pos hβ hsum
  have hp1 : ratePred R t / (ratePred R t + R.lam t) ≤ 1 :=
    (div_le_one hsum).mpr (by linarith)
  rw [predictiveCountKernel_apply,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton ha.le hp hp1 k,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma ha.ne' k]
  have h1p : 1 - ratePred R t / (ratePred R t + R.lam t) =
      R.lam t / (R.lam t + ratePred R t) := by
    field_simp [hsum.ne', (show R.lam t + ratePred R t ≠ 0 by linarith)]
    ring
  rw [h1p, add_comm (ratePred R t) (R.lam t),
    show (ratePred R t / (R.lam t + ratePred R t)).rpow (shapePred R Y t ω) =
      (ratePred R t / (R.lam t + ratePred R t)) ^ shapePred R Y t ω from rfl]
  ring

/-- Every integer count $k \in \mathbb{N}$ has strictly positive predictive probability mass. -/
theorem predictiveCountKernel_singleton_pos (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) (k : ℕ) :
    0 < predictiveCountKernel R Y t ω {k} := by
  rw [pos_iff_ne_zero, predictiveCountKernel_apply]
  have ha : 0 < shapePred R Y t ω := shapePred_pos R Y t ω
  have hβ : 0 < ratePred R t := ratePred_pos R t
  have hlam : 0 < R.lam t := R.lam_pos t
  have hsum : 0 < ratePred R t + R.lam t := add_pos hβ hlam
  have hp : 0 < ratePred R t / (ratePred R t + R.lam t) := div_pos hβ hsum
  have hp1 : ratePred R t / (ratePred R t + R.lam t) < 1 := (div_lt_one hsum).mpr (by linarith)
  exact (TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff
    ha.le hp hp1.le k).mpr (Or.inr ⟨ha, hp1⟩)

/-- Predictive mean under `predictiveCountKernel`:
$\int k \, d\kappa_{\mathrm{NB}}(\omega) = \lambda_{t+1} \alpha_{t+1|t}(\omega) / \beta_{t+1|t}$. -/
theorem integral_cast_predictiveCountKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) :
    ∫ k : ℕ, (k : ℝ) ∂predictiveCountKernel R Y t ω =
      R.lam t * (shapePred R Y t ω / ratePred R t) := by
  rw [predictiveCountKernel_apply]
  have hmap := integral_id_map_cast_negativeBinomialMeasure_div_add
    (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t)
  have hint := integral_map (μ := TauCeti.Probability.negativeBinomialMeasure
      (shapePred R Y t ω) (ratePred R t / (ratePred R t + R.lam t)))
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun x : ℝ ↦ x) _)
  dsimp only [id] at hint
  rw [hint] at hmap
  rw [hmap]
  ring

/-- Predictive variance under `predictiveCountKernel`:
$\mathrm{Var}_{\kappa_{\mathrm{NB}}(\omega)}(k) = \lambda_{t+1} (\alpha_{t+1|t}/\beta_{t+1|t}) +
\lambda_{t+1}^2 (\alpha_{t+1|t}/\beta_{t+1|t}^2)$. -/
theorem variance_cast_predictiveCountKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) :
    variance (fun k : ℕ ↦ (k : ℝ)) (predictiveCountKernel R Y t ω) =
      R.lam t * (shapePred R Y t ω / ratePred R t) +
        (R.lam t) ^ 2 * (shapePred R Y t ω / (ratePred R t) ^ 2) := by
  rw [predictiveCountKernel_apply]
  have hvar := variance_id_map_cast_negativeBinomialMeasure_div_add
    (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t)
  rw [variance_map aemeasurable_id (measurable_of_countable _).aemeasurable] at hvar
  change variance (fun k : ℕ ↦ (k : ℝ)) _ = _ at hvar
  rw [hvar]
  have hβ : ratePred R t ≠ 0 := (ratePred_pos R t).ne'
  field_simp [hβ]

end FiltrationsAndKernels

/-! ### 3. Extended Harvey--Fernandes process and Bayes disintegrations -/

section Process

/-- Helper criterion for `@HasCondDistrib Ω Ω β mΩ m _ X id κ P` from rectangle identities
$P(s \cap X^{-1}(u)) = \int_s \kappa(\omega, u) \, dP(\omega)$ for $s \in m$ and measurable
$u \subseteq \beta$. -/
private theorem hasCondDistrib_id_of_prod {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → β} (hX : Measurable X)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hrect : ∀ (s : Set Ω), @MeasurableSet Ω m s → ∀ (u : Set β), MeasurableSet u →
      P (s ∩ X ⁻¹' u) = ∫⁻ ω in s, κ ω u ∂P) :
    @HasCondDistrib Ω Ω β mΩ m _ X id κ P := by
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  refine ⟨@Measurable.aemeasurable Ω (Ω × β) mΩ (m.prod inferInstance) _ _ hprod, ?_⟩
  have htrim : @Measure.map Ω Ω mΩ m id P = P.trim hm := (trim_eq_map hm).symm
  rw [htrim]
  let _ : IsProbabilityMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  let _ : IsProbabilityMeasure
      (@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) :=
    ⟨by
      rw [@Measure.map_apply Ω (Ω × β) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω)) hprod
        Set.univ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine @Measure.ext_prod Ω β m _ _ _ _ fun {s u} hs hu ↦ ?_
  dsimp only [id]
  rw [@Measure.map_apply Ω (Ω × β) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω)) hprod (s ×ˢ u)
        (hs.prod hu),
    @Measure.compProd_apply_prod Ω β m _ (P.trim hm) κ _ _ s u hs hu,
    setLIntegral_trim hm (κ.measurable_coe hu) hs]
  exact hrect s hs u hu

/-- Extended Harvey--Fernandes observation-driven state-space count process: specifies the
conditional Poisson measurement law given past observed counts and latent states up to time $t$,
the initial Gamma prior $\Theta_0 \sim \mathrm{Gamma}(\beta_0, \beta_0)$, and the
observation-driven Gamma predictive laws $\Theta_{t+1} \mid \mathcal{F}_t \sim
\mathrm{Gamma}(\alpha_{t+1|t}, \beta_{t+1|t})$. The Gamma filtering law and Negative Binomial
predictive laws follow from scaled Gamma--Poisson Bayes disintegration. -/
structure ExtendedHFProcess (R : ThinningRates) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) : Prop where
  /-- Each count observation $Y_t$ is measurable. -/
  measurable_Y : ∀ t, Measurable (Y t)
  /-- Each latent risk factor $\Theta_t$ is measurable. -/
  measurable_Θ : ∀ t, Measurable (Θ t)
  /-- Conditional Poisson measurement law:
  $Y_t \mid (\mathcal{F}_{t-1} \vee \sigma(\Theta_{0:t})) \sim \mathrm{Pois}(\lambda_t \Theta_t)$
  for every $t \ge 0$. -/
  condDistrib_Y : ∀ t,
    @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
      (Y t) id (poissonStateKernel R Y Θ t) P
  /-- Initial Gamma prior $\Theta_0 \sim \mathrm{Gamma}(\beta_0, \beta_0)$. -/
  law_Θ_zero : HasLaw (Θ 0) (gammaMeasure R.β₀ R.β₀) P
  /-- Predictive Gamma conditional law:
  $\Theta_{t+1} \mid \mathcal{F}_t \sim \mathrm{Gamma}(\alpha_{t+1|t}, \beta_{t+1|t})$ for every
  $t \ge 0$. -/
  condDistrib_Θ_pred : ∀ t,
    @HasCondDistrib Ω Ω ℝ mΩ (obsSigma Y R.observed t) _
      (Θ (t + 1)) id (predictiveStateKernel R Y (t + 1)) P

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- Unified Gamma predictive conditional distribution for all $t \ge 0$ (including $t = 0$ with
trivial predictive $\sigma$-algebra $\bot$). -/
theorem condDistrib_Θ_pred_all (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
      (Θ t) id (predictiveStateKernel R Y t) P := by
  cases t with
  | zero =>
    refine hasCondDistrib_id_of_prod (hM.measurable_Θ 0) bot_le fun s hs u hu ↦ ?_
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · rw [Set.univ_inter, Measure.restrict_univ]
      have hconst : ∀ ω, predictiveStateKernel R Y 0 ω u = gammaMeasure R.β₀ R.β₀ u := fun _ ↦ rfl
      simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one, ← Measure.map_apply (hM.measurable_Θ 0) hu,
        hM.law_Θ_zero.map_eq]
  | succ t =>
    exact hM.condDistrib_Θ_pred t

/-- Marginal conditional Poisson measurement law $Y_t \mid \Theta_t \sim \mathrm{Pois}(\lambda_t
\Theta_t)$ obtained by restricting the measurement kernel from
$\mathcal{F}_{t-1} \vee \sigma(\Theta_{0:t})$ to $\Theta_t$. -/
theorem condDistrib_Y_given_Θ (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    HasCondDistrib (Y t) (Θ t) (scaledPoissonKernel (R.lam t)) P := by
  have hmeas_le : measurementSigma Y Θ R.observed t ≤ mΩ :=
    measurementSigma_le hM.measurable_Y hM.measurable_Θ R.observed t
  have hΘm : @Measurable Ω ℝ (measurementSigma Y Θ R.observed t) inferInstance (Θ t) :=
    measurable_theta_measurementSigma Y Θ R.observed t
  have hprod_m : @Measurable Ω (Ω × ℕ) mΩ
      ((measurementSigma Y Θ R.observed t).prod inferInstance) (fun ω ↦ (ω, Y t ω)) :=
    (measurable_id'' hmeas_le).prodMk (hM.measurable_Y t)
  have hmap_eq := (hM.condDistrib_Y t).map_eq
  dsimp only [id] at hmap_eq
  have htrim : @Measure.map Ω Ω mΩ (measurementSigma Y Θ R.observed t) id P = P.trim hmeas_le :=
    (trim_eq_map hmeas_le).symm
  rw [htrim] at hmap_eq
  let _ : IsProbabilityMeasure (P.trim hmeas_le) :=
    ⟨by rw [trim_measurableSet_eq hmeas_le MeasurableSet.univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map (Θ t)) :=
    ⟨by rw [Measure.map_apply (hM.measurable_Θ t) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ (Θ t ω, Y t ω))) :=
    ⟨by rw [Measure.map_apply ((hM.measurable_Θ t).prodMk (hM.measurable_Y t)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨((hM.measurable_Θ t).prodMk (hM.measurable_Y t)).aemeasurable, ?_⟩
  refine Measure.ext_prod fun {s u} hs hu ↦ ?_
  rw [Measure.map_apply ((hM.measurable_Θ t).prodMk (hM.measurable_Y t)) (hs.prod hu),
    Measure.compProd_apply_prod hs hu]
  have hA : @MeasurableSet Ω (measurementSigma Y Θ R.observed t) (Θ t ⁻¹' s) := hΘm hs
  have hpre : (fun ω ↦ (Θ t ω, Y t ω)) ⁻¹' (s ×ˢ u) =
      (fun ω ↦ (ω, Y t ω)) ⁻¹' ((Θ t ⁻¹' s) ×ˢ u) := rfl
  rw [hpre,
    ← @Measure.map_apply Ω (Ω × ℕ) mΩ ((measurementSigma Y Θ R.observed t).prod inferInstance)
        P (fun ω ↦ (ω, Y t ω)) hprod_m ((Θ t ⁻¹' s) ×ˢ u) (hA.prod hu),
    hmap_eq, @Measure.compProd_apply_prod Ω ℕ (measurementSigma Y Θ R.observed t) _
      (P.trim hmeas_le) (poissonStateKernel R Y Θ t) _ _ (Θ t ⁻¹' s) u hA hu,
    setLIntegral_trim hmeas_le ((poissonStateKernel R Y Θ t).measurable_coe hu) hA]
  simp_rw [poissonStateKernel_apply]
  rw [← lintegral_indicator (hmeas_le _ hA), ← lintegral_indicator hs,
    lintegral_map (((scaledPoissonKernel (R.lam t)).measurable_coe hu).indicator hs)
      (hM.measurable_Θ t)]
  refine lintegral_congr fun ω ↦ by by_cases hω : Θ t ω ∈ s <;> simp [hω]

/-- Joint predictive disintegration of $(\Theta_t, Y_t)$ given `obsSigmaPred Y R.observed t` in
terms of the Gamma predictive law and rate-scaled Poisson kernel. -/
private theorem lintegral_pred_joint (hM : ExtendedHFProcess R P Y Θ) (t : ℕ)
    {s : Set Ω} (hs : @MeasurableSet Ω (obsSigmaPred Y R.observed t) s)
    {u : Set ℕ} (hu : MeasurableSet u) {v : Set ℝ} (hv : MeasurableSet v) :
    P (s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v) =
      ∫⁻ ω in s,
        (gammaMeasure (shapePred R Y t ω) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
          (v ×ˢ u) ∂P := by
  have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ :=
    obsSigmaPred_le hM.measurable_Y R.observed t
  have hmeas_le : measurementSigma Y Θ R.observed t ≤ mΩ :=
    measurementSigma_le hM.measurable_Y hM.measurable_Θ R.observed t
  have hΘm : @Measurable Ω ℝ (measurementSigma Y Θ R.observed t) inferInstance (Θ t) :=
    measurable_theta_measurementSigma Y Θ R.observed t
  have hprod_m : @Measurable Ω (Ω × ℕ) mΩ
      ((measurementSigma Y Θ R.observed t).prod inferInstance) (fun ω ↦ (ω, Y t ω)) :=
    (measurable_id'' hmeas_le).prodMk (hM.measurable_Y t)
  have hA : @MeasurableSet Ω (measurementSigma Y Θ R.observed t) (s ∩ Θ t ⁻¹' v) :=
    ((le_sup_left : obsSigmaPred Y R.observed t ≤ measurementSigma Y Θ R.observed t) s hs).inter
      (hΘm hv)
  have hpre : s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v = (fun ω ↦ (ω, Y t ω)) ⁻¹' ((s ∩ Θ t ⁻¹' v) ×ˢ u) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
  have hmapY := (hM.condDistrib_Y t).map_eq
  dsimp only [id] at hmapY
  have htrim_m : @Measure.map Ω Ω mΩ (measurementSigma Y Θ R.observed t) id P = P.trim hmeas_le :=
    (trim_eq_map hmeas_le).symm
  rw [htrim_m] at hmapY
  let _ : IsProbabilityMeasure (P.trim hmeas_le) :=
    ⟨by rw [trim_measurableSet_eq hmeas_le MeasurableSet.univ, measure_univ]⟩
  rw [hpre,
    ← @Measure.map_apply Ω (Ω × ℕ) mΩ ((measurementSigma Y Θ R.observed t).prod inferInstance)
        P (fun ω ↦ (ω, Y t ω)) hprod_m ((s ∩ Θ t ⁻¹' v) ×ˢ u) (hA.prod hu),
    hmapY, @Measure.compProd_apply_prod Ω ℕ (measurementSigma Y Θ R.observed t) _
      (P.trim hmeas_le) (poissonStateKernel R Y Θ t) _ _ (s ∩ Θ t ⁻¹' v) u hA hu,
    setLIntegral_trim hmeas_le ((poissonStateKernel R Y Θ t).measurable_coe hu) hA]
  simp_rw [poissonStateKernel_apply]
  have hΘ_map := (hM.condDistrib_Θ_pred_all t).map_eq
  dsimp only [id] at hΘ_map
  have htrim_p : @Measure.map Ω Ω mΩ (obsSigmaPred Y R.observed t) id P = P.trim hprev_le :=
    (trim_eq_map hprev_le).symm
  rw [htrim_p] at hΘ_map
  let _ : IsProbabilityMeasure (P.trim hprev_le) :=
    ⟨by rw [trim_measurableSet_eq hprev_le MeasurableSet.univ, measure_univ]⟩
  have hprod_Θ : @Measurable Ω (Ω × ℝ) mΩ
      ((obsSigmaPred Y R.observed t).prod inferInstance) (fun ω ↦ (ω, Θ t ω)) :=
    (measurable_id'' hprev_le).prodMk (hM.measurable_Θ t)
  let g : Ω × ℝ → ℝ≥0∞ :=
    (s ×ˢ v).indicator (fun p ↦ scaledPoissonKernel (R.lam t) p.2 u)
  have hg_meas : @Measurable (Ω × ℝ) ℝ≥0∞
      ((obsSigmaPred Y R.observed t).prod inferInstance) _ g :=
    (((scaledPoissonKernel (R.lam t)).measurable_coe hu).comp measurable_snd).indicator
      (hs.prod hv)
  have hstep1 : ∫⁻ ω in s ∩ Θ t ⁻¹' v, scaledPoissonKernel (R.lam t) (Θ t ω) u ∂P =
      ∫⁻ p, g p ∂(@Measure.map Ω (Ω × ℝ) mΩ
        ((obsSigmaPred Y R.observed t).prod inferInstance) (fun ω ↦ (ω, Θ t ω)) P) := by
    rw [@lintegral_map Ω (Ω × ℝ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
          P g (fun ω ↦ (ω, Θ t ω)) hg_meas hprod_Θ,
      ← lintegral_indicator (hmeas_le _ hA)]
    refine lintegral_congr fun ω ↦ by
      by_cases h1 : ω ∈ s <;> by_cases h2 : Θ t ω ∈ v <;> simp [g, h1, h2]
  rw [hstep1, hΘ_map, @Measure.lintegral_compProd Ω ℝ (obsSigmaPred Y R.observed t) _
    (P.trim hprev_le) (predictiveStateKernel R Y t) _ _ g hg_meas]
  have hinner : ∀ ω, ∫⁻ θ, g (ω, θ) ∂predictiveStateKernel R Y t ω =
      s.indicator (fun ω ↦
        (gammaMeasure (shapePred R Y t ω) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
          (v ×ˢ u)) ω := fun ω ↦ by
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, predictiveStateKernel_apply]
      let _ := isProbabilityMeasure_gammaMeasure (shapePred_pos R Y t ω) (ratePred_pos R t)
      rw [Measure.compProd_apply_prod hv hu, ← lintegral_indicator hv]
      congr 1; ext θ
      by_cases hθ : θ ∈ v <;> simp [g, hω, hθ]
    · simp [g, hω]
  simp_rw [hinner]
  have houter_meas : @Measurable Ω ℝ≥0∞ (obsSigmaPred Y R.observed t) _
      (s.indicator fun ω ↦
        (gammaMeasure (shapePred R Y t ω) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
          (v ×ˢ u)) := by
    refine Measurable.indicator ?_ hs
    have hcomp : (fun ω ↦
        (gammaMeasure (shapePred R Y t ω) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
          (v ×ˢ u)) =
        (fun y : Fin t → ℕ ↦
          (gammaMeasure (shapePredSeq R t y) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
            (v ×ˢ u)) ∘ obsPrefix Y R.observed t := rfl
    rw [hcomp]
    exact Measurable.of_discrete.comp (measurable_obsPrefix Y R.observed t)
  rw [lintegral_trim hprev_le houter_meas, lintegral_indicator (hprev_le s hs)]

/-- Exact Negative Binomial predictive conditional distribution:
$Y_t \mid \mathcal{F}_{t-1} \sim \mathrm{NB}(\alpha_{t|t-1},
\beta_{t|t-1} / (\beta_{t|t-1} + \lambda_t))$ for every $t \ge 0$. -/
theorem condDistrib_Y_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    @HasCondDistrib Ω Ω ℕ mΩ (obsSigmaPred Y R.observed t) _
      (Y t) id (predictiveCountKernel R Y t) P := by
  refine hasCondDistrib_id_of_prod (hM.measurable_Y t)
    (obsSigmaPred_le hM.measurable_Y R.observed t) fun s hs u hu ↦ ?_
  have hpre : s ∩ Y t ⁻¹' u = s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' Set.univ := by ext ω; simp
  rw [hpre, hM.lintegral_pred_joint t hs hu MeasurableSet.univ]
  refine setLIntegral_congr_fun (obsSigmaPred_le hM.measurable_Y R.observed t s hs) fun ω _ ↦ ?_
  rw [predictiveCountKernel_apply]
  have hsnd := snd_compProd_gammaMeasure_scaledPoissonKernel
    (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t)
  rw [← hsnd, Measure.snd_apply hu, Set.univ_prod]

/-- Marginal Negative Binomial distribution of the initial count $Y_0$:
$Y_0 \sim \mathrm{NB}(\beta_0, \beta_0 / (\beta_0 + \lambda_0))$. -/
theorem hasLaw_Y_zero (hM : ExtendedHFProcess R P Y Θ) :
    HasLaw (Y 0)
      (TauCeti.Probability.negativeBinomialMeasure R.β₀ (R.β₀ / (R.β₀ + R.lam 0))) P := by
  refine ⟨(hM.measurable_Y 0).aemeasurable, ?_⟩
  ext u hu
  rw [Measure.map_apply (hM.measurable_Y 0) hu]
  have hjoint := hM.lintegral_pred_joint 0 MeasurableSet.univ hu MeasurableSet.univ
  have hpre : Set.univ ∩ Y 0 ⁻¹' u ∩ Θ 0 ⁻¹' Set.univ = Y 0 ⁻¹' u := by ext ω; simp
  rw [hpre] at hjoint
  rw [hjoint]
  have hconst : ∀ ω,
      (gammaMeasure (shapePred R Y 0 ω) (ratePred R 0) ⊗ₘ scaledPoissonKernel (R.lam 0))
        (Set.univ ×ˢ u) =
      TauCeti.Probability.negativeBinomialMeasure R.β₀ (R.β₀ / (R.β₀ + R.lam 0)) u := fun _ ↦ by
    have hsnd := snd_compProd_gammaMeasure_scaledPoissonKernel R.β₀_pos R.β₀_pos (R.lam_pos 0)
    rw [shapePred_zero, ratePred_zero, ← hsnd, Measure.snd_apply hu, Set.univ_prod]
  simp_rw [hconst, setLIntegral_const, measure_univ, mul_one]

/-- Posterior integral identity on measurable events $E \subseteq \Omega \times \mathbb{N}$ in
`obsSigmaPred × ℕ` when $Y_t$ is observed. -/
private theorem lintegral_filt_joint_of_observed (hM : ExtendedHFProcess R P Y Θ) {t : ℕ}
    (hobs : R.observed t = true) {E : Set (Ω × ℕ)}
    (hE : @MeasurableSet (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) E)
    {v : Set ℝ} (hv : MeasurableSet v) :
    P ((fun ω ↦ (ω, Y t ω)) ⁻¹' E ∩ Θ t ⁻¹' v) =
      ∫⁻ ω in (fun ω ↦ (ω, Y t ω)) ⁻¹' E, filteringKernel R Y t ω v ∂P := by
  have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ :=
    obsSigmaPred_le hM.measurable_Y R.observed t
  let ψ : Ω → Ω × ℕ := fun ω ↦ (ω, Y t ω)
  have hψ_m : @Measurable Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) ψ :=
    (measurable_id'' hprev_le).prodMk (hM.measurable_Y t)
  let postSeqK : Kernel ((Fin t → ℕ) × ℕ) ℝ :=
    { toFun := fun q ↦ gammaMeasure (shapePredSeq R t q.1 + (q.2 : ℝ)) (ratePred R t + R.lam t)
      measurable' := Measurable.of_discrete }
  let postK : @Kernel (Ω × ℕ) ℝ ((obsSigmaPred Y R.observed t).prod inferInstance) inferInstance :=
    postSeqK.comap (Prod.map (obsPrefix Y R.observed t) id)
      (((measurable_obsPrefix Y R.observed t).comp
        (@measurable_fst Ω ℕ (obsSigmaPred Y R.observed t) _)).prodMk
        (@measurable_snd Ω ℕ (obsSigmaPred Y R.observed t) _))
  let μL : @Measure (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) :=
    @Measure.map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
      ψ (P.restrict (Θ t ⁻¹' v))
  let μR : @Measure (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) :=
    (@Measure.map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) ψ P).withDensity
      (fun p ↦ postK p v)
  have hmap_ψ := (hM.condDistrib_Y_pred t).map_eq
  dsimp only [id] at hmap_ψ
  have htrim_p : @Measure.map Ω Ω mΩ (obsSigmaPred Y R.observed t) id P = P.trim hprev_le :=
    (trim_eq_map hprev_le).symm
  rw [htrim_p] at hmap_ψ
  let _ : IsProbabilityMeasure (P.trim hprev_le) :=
    ⟨by rw [trim_measurableSet_eq hprev_le MeasurableSet.univ, measure_univ]⟩
  have hμL_fin : IsFiniteMeasure μL :=
    ⟨by
      rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
        (P.restrict (Θ t ⁻¹' v)) ψ hψ_m Set.univ MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  have hμLR : μL = μR := by
    refine @Measure.ext_prod Ω ℕ (obsSigmaPred Y R.observed t) _ μL μR hμL_fin
      fun {s u} hs hu ↦ ?_
    have hL : μL (s ×ˢ u) = P (s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v) := by
      rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
            (P.restrict (Θ t ⁻¹' v)) ψ hψ_m (s ×ˢ u) (hs.prod hu),
        Measure.restrict_apply (hψ_m (hs.prod hu))]
      rfl
    have hR : μR (s ×ˢ u) =
        ∫⁻ ω in s,
          (TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
              (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
            scaledGammaPoissonKernel (shapePred R Y t ω) (ratePred R t) (R.lam t))
            (u ×ˢ v) ∂P := by
      rw [withDensity_apply _ (hs.prod hu), hmap_ψ,
        ← @lintegral_indicator (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance)
            _ _ (hs.prod hu),
        @Measure.lintegral_compProd Ω ℕ (obsSigmaPred Y R.observed t) _ (P.trim hprev_le)
          (predictiveCountKernel R Y t) _ _
          ((s ×ˢ u).indicator fun p ↦ postK p v) ((postK.measurable_coe hv).indicator (hs.prod hu))]
      have hinner : ∀ ω, ∫⁻ k, (s ×ˢ u).indicator (fun p ↦ postK p v) (ω, k)
          ∂predictiveCountKernel R Y t ω =
          s.indicator (fun ω ↦
            (TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
                (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
              scaledGammaPoissonKernel (shapePred R Y t ω) (ratePred R t) (R.lam t))
              (u ×ˢ v)) ω := fun ω ↦ by
        by_cases hω : ω ∈ s
        · rw [Set.indicator_of_mem hω, predictiveCountKernel_apply]
          have ha := shapePred_pos R Y t ω
          have hβ := ratePred_pos R t
          have hlam := R.lam_pos t
          let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le
            (div_pos hβ (add_pos hβ hlam))
            ((div_le_one (add_pos hβ hlam)).mpr (by linarith))
          let _ := isMarkovKernel_scaledGammaPoissonKernel ha hβ hlam
          rw [Measure.compProd_apply_prod hu hv, ← lintegral_indicator hu]
          congr 1; ext k; by_cases hk : k ∈ u <;> simp [postK, postSeqK, shapePred_def, hω, hk]
        · simp [hω]
      simp_rw [hinner]
      have houter_m : @Measurable Ω ℝ≥0∞ (obsSigmaPred Y R.observed t) _
          (s.indicator fun ω ↦
            (TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
                (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
              scaledGammaPoissonKernel (shapePred R Y t ω) (ratePred R t) (R.lam t))
              (u ×ˢ v)) := by
        refine Measurable.indicator ?_ hs
        have hfac : (fun ω ↦
            (TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
                (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
              scaledGammaPoissonKernel (shapePred R Y t ω) (ratePred R t) (R.lam t))
              (u ×ˢ v)) =
            (fun y : Fin t → ℕ ↦
              (TauCeti.Probability.negativeBinomialMeasure (shapePredSeq R t y)
                  (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
                scaledGammaPoissonKernel (shapePredSeq R t y) (ratePred R t) (R.lam t))
                (u ×ˢ v)) ∘ obsPrefix Y R.observed t := rfl
        rw [hfac]; exact Measurable.of_discrete.comp (measurable_obsPrefix Y R.observed t)
      rw [lintegral_trim hprev_le houter_m, lintegral_indicator (hprev_le s hs)]
    rw [hL, hR, hM.lintegral_pred_joint t hs hu hv]
    refine setLIntegral_congr_fun (hprev_le s hs) fun ω _ ↦ ?_
    rw [← map_swap_compProd_gammaMeasure_scaledPoissonKernel
      (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t),
      Measure.map_apply measurable_swap (hu.prod hv), Set.preimage_swap_prod]
  have heq := congrArg (fun μ ↦ μ E) hμLR
  rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
        (P.restrict (Θ t ⁻¹' v)) ψ hψ_m E hE,
    Measure.restrict_apply (hψ_m hE), withDensity_apply _ hE,
    ← @lintegral_indicator (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) _ _ hE,
    @lintegral_map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) P
      (E.indicator fun p ↦ postK p v) ψ ((postK.measurable_coe hv).indicator hE) hψ_m] at heq
  rw [heq, ← lintegral_indicator (hψ_m hE)]
  congr 1; ext ω
  by_cases hω : ψ ω ∈ E
  · simp only [Set.mem_preimage, hω, Set.indicator_of_mem]
    rw [filteringKernel_apply, shapeFilt_of_observed R Y hobs, rateFilt_of_observed R hobs]
    rfl
  · simp [hω]

/-- Bayes filtering conditional distribution:
$\Theta_t \mid \mathcal{F}_t \sim \mathrm{Gamma}(\alpha_t, \beta_t)$ for every $t \ge 0$, derived
from scaled Gamma--Poisson conjugacy. -/
theorem condDistrib_Θ_filt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    @HasCondDistrib Ω Ω ℝ mΩ (obsSigma Y R.observed t) _
      (Θ t) id (filteringKernel R Y t) P := by
  refine hasCondDistrib_id_of_prod (hM.measurable_Θ t)
    (obsSigma_le hM.measurable_Y R.observed t) fun S hS v hv ↦ ?_
  by_cases hobs : R.observed t = true
  · let ψ : Ω → Ω × ℕ := fun ω ↦ (ω, Y t ω)
    have hcomap : obsSigma Y R.observed t =
        MeasurableSpace.comap ψ ((obsSigmaPred Y R.observed t).prod inferInstance) := by
      rw [obsSigma_eq_sup_comap, hobs]; simp only [↓reduceIte]
      change obsSigmaPred Y R.observed t ⊔ MeasurableSpace.comap (Y t) inferInstance =
        MeasurableSpace.comap ψ
          (MeasurableSpace.comap Prod.fst (obsSigmaPred Y R.observed t) ⊔
            MeasurableSpace.comap Prod.snd inferInstance)
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      change obsSigmaPred Y R.observed t ⊔ MeasurableSpace.comap (Y t) inferInstance =
        MeasurableSpace.comap id (obsSigmaPred Y R.observed t) ⊔
          MeasurableSpace.comap (Y t) inferInstance
      rw [MeasurableSpace.comap_id]
    rw [hcomap] at hS
    obtain ⟨E, hE, rfl⟩ := hS
    exact hM.lintegral_filt_joint_of_observed hobs hE hv
  · have hobsF : R.observed t = false := Bool.eq_false_iff.mpr hobs
    have hsig : obsSigma Y R.observed t = obsSigmaPred Y R.observed t := by
      rw [obsSigma_eq_sup_comap, hobsF]; simp
    have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ :=
      obsSigmaPred_le hM.measurable_Y R.observed t
    have hS' : @MeasurableSet Ω (obsSigmaPred Y R.observed t) S := hsig ▸ hS
    have hprod_m : @Measurable Ω (Ω × ℝ) mΩ
        ((obsSigmaPred Y R.observed t).prod inferInstance) (fun ω ↦ (ω, Θ t ω)) :=
      (measurable_id'' hprev_le).prodMk (hM.measurable_Θ t)
    have hmap := (hM.condDistrib_Θ_pred_all t).map_eq
    dsimp only [id] at hmap
    have htrim : @Measure.map Ω Ω mΩ (obsSigmaPred Y R.observed t) id P = P.trim hprev_le :=
      (trim_eq_map hprev_le).symm
    rw [htrim] at hmap
    let _ : IsProbabilityMeasure (P.trim hprev_le) :=
      ⟨by rw [trim_measurableSet_eq hprev_le MeasurableSet.univ, measure_univ]⟩
    have heq := congrArg (fun μ ↦ μ (S ×ˢ v)) hmap
    rw [@Measure.map_apply Ω (Ω × ℝ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
          P (fun ω ↦ (ω, Θ t ω)) hprod_m (S ×ˢ v) (hS'.prod hv),
      @Measure.compProd_apply_prod Ω ℝ (obsSigmaPred Y R.observed t) _
        (P.trim hprev_le) (predictiveStateKernel R Y t) _ _ S v hS' hv,
      setLIntegral_trim hprev_le ((predictiveStateKernel R Y t).measurable_coe hv) hS'] at heq
    change P (S ∩ Θ t ⁻¹' v) = _ at heq
    rw [heq]
    refine setLIntegral_congr_fun (hprev_le S hS') fun ω _ ↦ ?_
    rw [filteringKernel_apply, predictiveStateKernel_apply,
      shapeFilt_of_unobserved R Y hobsF, rateFilt_of_unobserved R hobsF]

/-- Every integer count $k \in \mathbb{N}$ occurs with strictly positive marginal probability
$P(Y_t = k) > 0$ at every time $t \ge 0$. -/
theorem measure_Y_singleton_pos (hM : ExtendedHFProcess R P Y Θ) (t k : ℕ) :
    0 < P (Y t ⁻¹' {k}) := by
  have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ :=
    obsSigmaPred_le hM.measurable_Y R.observed t
  have hmap := (hM.condDistrib_Y_pred t).map_eq
  dsimp only [id] at hmap
  have htrim : @Measure.map Ω Ω mΩ (obsSigmaPred Y R.observed t) id P = P.trim hprev_le :=
    (trim_eq_map hprev_le).symm
  rw [htrim] at hmap
  let _ : IsProbabilityMeasure (P.trim hprev_le) :=
    ⟨by rw [trim_measurableSet_eq hprev_le MeasurableSet.univ, measure_univ]⟩
  have hprod_m : @Measurable Ω (Ω × ℕ) mΩ
      ((obsSigmaPred Y R.observed t).prod inferInstance) (fun ω ↦ (ω, Y t ω)) :=
    (measurable_id'' hprev_le).prodMk (hM.measurable_Y t)
  have heq := congrArg (fun μ ↦ μ (Set.univ ×ˢ ({k} : Set ℕ))) hmap
  rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
        P (fun ω ↦ (ω, Y t ω)) hprod_m (Set.univ ×ˢ ({k} : Set ℕ))
        (MeasurableSet.univ.prod (MeasurableSet.singleton k)),
    @Measure.compProd_apply_prod Ω ℕ (obsSigmaPred Y R.observed t) _
      (P.trim hprev_le) (predictiveCountKernel R Y t) _ _ Set.univ ({k} : Set ℕ)
      MeasurableSet.univ (MeasurableSet.singleton k),
    setLIntegral_trim hprev_le
      ((predictiveCountKernel R Y t).measurable_coe (MeasurableSet.singleton k))
      MeasurableSet.univ,
    Measure.restrict_univ] at heq
  have hpre : (fun ω ↦ (ω, Y t ω)) ⁻¹' (Set.univ ×ˢ ({k} : Set ℕ)) = Y t ⁻¹' {k} := by
    ext ω; simp
  rw [hpre] at heq
  rw [heq, pos_iff_ne_zero]
  intro hzero
  have hae := (lintegral_eq_zero_iff
    (((predictiveCountKernel R Y t).measurable_coe (MeasurableSet.singleton k)).mono
      hprev_le le_rfl)).mp hzero
  obtain ⟨ω, hω⟩ : ∃ ω, predictiveCountKernel R Y t ω {k} = 0 := hae.exists
  exact (predictiveCountKernel_singleton_pos R Y t ω k).ne' hω

end ExtendedHFProcess

end Process

end Papers.arxiv_2308_16058
