module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v1), https://arxiv.org/abs/2308.12670v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Initial Gamma Prior and Conjugate Hyperparameter Updating (`arXiv:2308.12670v1`)

This module formalizes the initial Gamma prior distribution $\Lambda \sim \mathrm{Gamma}(\alpha_0,
\beta_0)$ and the pooled conjugate hyperparameter updating scheme of Section 2
(`\label{cbmPoolFormulation}` and Equation `\label{updatingChap5}`) of Collin Drent, Melvin Drent,
and Geert-Jan van Houtum, *Optimal data pooling for shared learning in maintenance operations*
(`arXiv:2308.12670v1`, `paper.tex`).

## Main declarations

* `Papers.arxiv_2308_12670.GammaPrior`: positive shape-rate parameter pair
  $(\alpha_0, \beta_0) \in (0, \infty)^2$ for the prior distribution of the common rate $\Lambda$.
* `Papers.arxiv_2308_12670.GammaPrior.priorMeasure`,
  `Papers.arxiv_2308_12670.instIsProbabilityMeasurePriorMeasure`,
  `Papers.arxiv_2308_12670.GammaPrior.mean`, `Papers.arxiv_2308_12670.GammaPrior.cv`,
  `Papers.arxiv_2308_12670.GammaPrior.ofMeanCv`: prior Gamma measure on $\mathbb{R}$, prior
  mean $\alpha_0 / \beta_0$, coefficient of variation $1 / \sqrt{\alpha_0}$, and inverse
  reparameterization.
* `Papers.arxiv_2308_12670.integral_id_priorMeasure`,
  `Papers.arxiv_2308_12670.variance_id_priorMeasure`,
  `Papers.arxiv_2308_12670.sqrt_variance_div_mean_priorMeasure`: first and second moments of
  `GammaPrior.priorMeasure`.
* `Papers.arxiv_2308_12670.posteriorAlpha`, `Papers.arxiv_2308_12670.posteriorBeta`,
  `Papers.arxiv_2308_12670.posteriorPrior`, `Papers.arxiv_2308_12670.posteriorMeasure`,
  `Papers.arxiv_2308_12670.posteriorSuccessProb`: pooled conjugate Gamma posterior parameters
  $\alpha_t = \alpha_0 + k$ and $\beta_t = \beta_0 + N \cdot t$, posterior measure, and
  negative-binomial success probability $\beta_t / (\beta_t + 1)$.

## Source correspondence

`paper.tex` (`arXiv:2308.12670v1`):
* Section 2: `GammaPrior`, `GammaPrior.priorMeasure`,
  `instIsProbabilityMeasurePriorMeasure`, `GammaPrior.mean`, `GammaPrior.cv`,
  `GammaPrior.ofMeanCv`, `integral_id_priorMeasure`, `variance_id_priorMeasure`,
  `sqrt_variance_div_mean_priorMeasure`.
* Equation (1): `posteriorAlpha`, `posteriorBeta`, `posteriorPrior`,
  `posteriorMeasure`, `instIsProbabilityMeasurePosteriorMeasure`, `integral_id_posteriorMeasure`,
  `variance_id_posteriorMeasure`.
* Equation (2): `posteriorSuccessProb`, `posteriorSuccessProb_pos`,
  `posteriorSuccessProb_lt_one`, `posteriorSuccessProb_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_12670

/-! ### Initial Gamma Prior and Moment Parameterization -/

/-- Initial Gamma prior distribution $\mathrm{Gamma}(\alpha_0, \beta_0)$ for the common unknown
deterioration rate $\Lambda$, parameterized by shape $\alpha_0 > 0$ and rate $\beta_0 > 0$. -/
@[ext]
structure GammaPrior : Type where
  /-- Shape parameter $\alpha_0 > 0$ of the initial Gamma prior. -/
  alpha₀ : ℝ
  /-- Rate parameter $\beta_0 > 0$ of the initial Gamma prior. -/
  beta₀ : ℝ
  /-- Positivity of the initial shape parameter $\alpha_0$. -/
  alpha₀_pos : 0 < alpha₀
  /-- Positivity of the initial rate parameter $\beta_0$. -/
  beta₀_pos : 0 < beta₀

namespace GammaPrior

/-- The Gamma probability measure $\mathrm{Gamma}(\alpha_0, \beta_0)$ on $\mathbb{R}$
associated with `prior`. -/
def priorMeasure (prior : GammaPrior) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure prior.alpha₀ prior.beta₀

/-- Definitional equation for `GammaPrior.priorMeasure`. -/
theorem priorMeasure_def (prior : GammaPrior) :
    prior.priorMeasure = ProbabilityTheory.gammaMeasure prior.alpha₀ prior.beta₀ := rfl

/-- Prior mean $\mathbb{E}[\Lambda] = \alpha_0 / \beta_0$ of `prior`. -/
def mean (prior : GammaPrior) : ℝ :=
  prior.alpha₀ / prior.beta₀

/-- Definitional equation for `GammaPrior.mean`. -/
theorem mean_def (prior : GammaPrior) :
    prior.mean = prior.alpha₀ / prior.beta₀ := rfl

/-- Positivity of the prior mean $\mathbb{E}[\Lambda] = \alpha_0 / \beta_0 > 0$. -/
theorem mean_pos (prior : GammaPrior) : 0 < prior.mean :=
  div_pos prior.alpha₀_pos prior.beta₀_pos

/-- Prior coefficient of variation $\mathrm{cv}_\Lambda = 1 / \sqrt{\alpha_0}$ of `prior`. -/
def cv (prior : GammaPrior) : ℝ :=
  1 / Real.sqrt prior.alpha₀

/-- Definitional equation for `GammaPrior.cv`. -/
theorem cv_def (prior : GammaPrior) :
    prior.cv = 1 / Real.sqrt prior.alpha₀ := rfl

/-- Positivity of the prior coefficient of variation $\mathrm{cv}_\Lambda > 0$. -/
theorem cv_pos (prior : GammaPrior) : 0 < prior.cv :=
  one_div_pos.mpr (Real.sqrt_pos.mpr prior.alpha₀_pos)

/-- Constructs a `GammaPrior` with specified positive mean $\mu > 0$ and coefficient of
variation $\mathrm{cv} > 0$ via $\alpha_0 = 1 / \mathrm{cv}^2$ and
$\beta_0 = 1 / (\mu \cdot \mathrm{cv}^2)$. -/
def ofMeanCv {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) : GammaPrior where
  alpha₀ := 1 / cv ^ 2
  beta₀ := 1 / (μ * cv ^ 2)
  alpha₀_pos := div_pos one_pos (sq_pos_of_pos hcv)
  beta₀_pos := div_pos one_pos (mul_pos hμ (sq_pos_of_pos hcv))

/-- Definitional equation for `GammaPrior.ofMeanCv`. -/
theorem ofMeanCv_def {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    ofMeanCv hμ hcv =
      ⟨1 / cv ^ 2, 1 / (μ * cv ^ 2), div_pos one_pos (sq_pos_of_pos hcv),
        div_pos one_pos (mul_pos hμ (sq_pos_of_pos hcv))⟩ := rfl

/-- Shape coordinate of `GammaPrior.ofMeanCv`. -/
@[simp]
theorem ofMeanCv_alpha₀ {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    (ofMeanCv hμ hcv).alpha₀ = 1 / cv ^ 2 := rfl

/-- Rate coordinate of `GammaPrior.ofMeanCv`. -/
@[simp]
theorem ofMeanCv_beta₀ {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    (ofMeanCv hμ hcv).beta₀ = 1 / (μ * cv ^ 2) := rfl

/-- The prior mean of `GammaPrior.ofMeanCv hμ hcv` equals $\mu$. -/
@[simp]
theorem ofMeanCv_mean {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    (ofMeanCv hμ hcv).mean = μ := by
  rw [mean_def, ofMeanCv_alpha₀, ofMeanCv_beta₀]
  field_simp

/-- The prior coefficient of variation of `GammaPrior.ofMeanCv hμ hcv` equals $\mathrm{cv}$. -/
@[simp]
theorem ofMeanCv_cv {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    (ofMeanCv hμ hcv).cv = cv := by
  rw [cv_def, ofMeanCv_alpha₀, Real.sqrt_div one_pos.le, Real.sqrt_one, Real.sqrt_sq hcv.le,
    one_div_one_div]

end GammaPrior

/-- `prior.priorMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasurePriorMeasure (prior : GammaPrior) :
    IsProbabilityMeasure prior.priorMeasure := by
  rw [GammaPrior.priorMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure prior.alpha₀_pos prior.beta₀_pos

/-- Expected value of the unknown rate under the initial Gamma prior:
$\mathbb{E}[\Lambda] = \alpha_0 / \beta_0$. -/
theorem integral_id_priorMeasure (prior : GammaPrior) :
    ∫ lam, lam ∂prior.priorMeasure = prior.alpha₀ / prior.beta₀ := by
  rw [GammaPrior.priorMeasure_def]
  exact TauCeti.Probability.integral_id_gammaMeasure prior.alpha₀_pos prior.beta₀_pos

/-- Expected value of the unknown rate under the initial Gamma prior in terms of
`GammaPrior.mean`. -/
theorem integral_id_priorMeasure_eq_mean (prior : GammaPrior) :
    ∫ lam, lam ∂prior.priorMeasure = prior.mean :=
  integral_id_priorMeasure prior

/-- Variance of the unknown rate under the initial Gamma prior:
$\mathrm{Var}(\Lambda) = \alpha_0 / \beta_0^2$. -/
theorem variance_id_priorMeasure (prior : GammaPrior) :
    ProbabilityTheory.variance id prior.priorMeasure = prior.alpha₀ / prior.beta₀ ^ 2 := by
  rw [GammaPrior.priorMeasure_def]
  exact TauCeti.Probability.variance_id_gammaMeasure prior.alpha₀_pos prior.beta₀_pos

/-- The ratio $\sqrt{\mathrm{Var}(\Lambda)} / \mathbb{E}[\Lambda]$ under `prior.priorMeasure`
equals `prior.cv`. -/
theorem sqrt_variance_div_mean_priorMeasure (prior : GammaPrior) :
    Real.sqrt (ProbabilityTheory.variance id prior.priorMeasure) / prior.mean = prior.cv := by
  rw [variance_id_priorMeasure, GammaPrior.mean_def, GammaPrior.cv_def,
    Real.sqrt_div prior.alpha₀_pos.le, Real.sqrt_sq prior.beta₀_pos.le]
  have hsqrt : Real.sqrt prior.alpha₀ ≠ 0 := (Real.sqrt_pos.mpr prior.alpha₀_pos).ne'
  have hbeta : prior.beta₀ ≠ 0 := prior.beta₀_pos.ne'
  calc
    (Real.sqrt prior.alpha₀ / prior.beta₀) / (prior.alpha₀ / prior.beta₀)
        = Real.sqrt prior.alpha₀ / prior.alpha₀ := by field_simp
    _ = Real.sqrt prior.alpha₀ / (Real.sqrt prior.alpha₀ * Real.sqrt prior.alpha₀) := by
        rw [Real.mul_self_sqrt prior.alpha₀_pos.le]
    _ = 1 / Real.sqrt prior.alpha₀ := by field_simp

/-! ### Pooled Conjugate Gamma Hyperparameter Updating -/

/-- Posterior Gamma shape parameter $\alpha_t = \alpha_0 + k$ after observing $k$ cumulative
deterioration increments. -/
def posteriorAlpha (prior : GammaPrior) (k : ℕ) : ℝ :=
  prior.alpha₀ + (k : ℝ)

/-- Definitional equation for `posteriorAlpha`. -/
theorem posteriorAlpha_def (prior : GammaPrior) (k : ℕ) :
    posteriorAlpha prior k = prior.alpha₀ + (k : ℝ) := rfl

/-- Positivity of the posterior shape parameter $\alpha_t = \alpha_0 + k > 0$. -/
theorem posteriorAlpha_pos (prior : GammaPrior) (k : ℕ) :
    0 < posteriorAlpha prior k :=
  add_pos_of_pos_of_nonneg prior.alpha₀_pos (Nat.cast_nonneg k)

/-- At $k = 0$ cumulative increments, the posterior shape equals $\alpha_0$. -/
@[simp]
theorem posteriorAlpha_zero (prior : GammaPrior) :
    posteriorAlpha prior 0 = prior.alpha₀ := by
  rw [posteriorAlpha_def, Nat.cast_zero, add_zero]

/-- Monotonicity of `posteriorAlpha prior` in the cumulative increment count $k$. -/
theorem posteriorAlpha_mono (prior : GammaPrior) :
    Monotone (posteriorAlpha prior) := by
  intro k₁ k₂ hk
  rw [posteriorAlpha_def, posteriorAlpha_def]
  exact add_le_add_right (Nat.cast_le.mpr hk) prior.alpha₀

/-- Strict monotonicity of `posteriorAlpha prior` in the cumulative increment count $k$. -/
theorem posteriorAlpha_strictMono (prior : GammaPrior) :
    StrictMono (posteriorAlpha prior) := by
  intro k₁ k₂ hk
  rw [posteriorAlpha_def, posteriorAlpha_def]
  exact add_lt_add_right (Nat.cast_lt.mpr hk) prior.alpha₀

/-- Posterior Gamma rate parameter $\beta_t = \beta_0 + N \cdot t$ across $N$ systems at
decision epoch $t$. -/
def posteriorBeta (prior : GammaPrior) (N t : ℕ) : ℝ :=
  prior.beta₀ + ((N * t : ℕ) : ℝ)

/-- Definitional equation for `posteriorBeta`. -/
theorem posteriorBeta_def (prior : GammaPrior) (N t : ℕ) :
    posteriorBeta prior N t = prior.beta₀ + ((N * t : ℕ) : ℝ) := rfl

/-- Positivity of the posterior rate parameter $\beta_t = \beta_0 + N \cdot t > 0$. -/
theorem posteriorBeta_pos (prior : GammaPrior) (N t : ℕ) :
    0 < posteriorBeta prior N t :=
  add_pos_of_pos_of_nonneg prior.beta₀_pos (Nat.cast_nonneg (N * t))

/-- At decision epoch $t = 0$, the posterior rate equals $\beta_0$. -/
@[simp]
theorem posteriorBeta_zero (prior : GammaPrior) (N : ℕ) :
    posteriorBeta prior N 0 = prior.beta₀ := by
  rw [posteriorBeta_def, mul_zero, Nat.cast_zero, add_zero]

/-- With $N = 0$ systems, the posterior rate equals $\beta_0$. -/
@[simp]
theorem posteriorBeta_zero_systems (prior : GammaPrior) (t : ℕ) :
    posteriorBeta prior 0 t = prior.beta₀ := by
  rw [posteriorBeta_def, zero_mul, Nat.cast_zero, add_zero]

/-- Updated `GammaPrior` with parameters $(\alpha_0 + k, \beta_0 + N \cdot t)$ after $t$
decision epochs across $N$ systems with $k$ cumulative increments. -/
def posteriorPrior (prior : GammaPrior) (N t k : ℕ) : GammaPrior where
  alpha₀ := posteriorAlpha prior k
  beta₀ := posteriorBeta prior N t
  alpha₀_pos := posteriorAlpha_pos prior k
  beta₀_pos := posteriorBeta_pos prior N t

/-- Definitional equation for `posteriorPrior`. -/
theorem posteriorPrior_def (prior : GammaPrior) (N t k : ℕ) :
    posteriorPrior prior N t k =
      ⟨posteriorAlpha prior k, posteriorBeta prior N t,
        posteriorAlpha_pos prior k, posteriorBeta_pos prior N t⟩ := rfl

/-- Shape parameter of `posteriorPrior prior N t k`. -/
@[simp]
theorem posteriorPrior_alpha₀ (prior : GammaPrior) (N t k : ℕ) :
    (posteriorPrior prior N t k).alpha₀ = posteriorAlpha prior k := rfl

/-- Rate parameter of `posteriorPrior prior N t k`. -/
@[simp]
theorem posteriorPrior_beta₀ (prior : GammaPrior) (N t k : ℕ) :
    (posteriorPrior prior N t k).beta₀ = posteriorBeta prior N t := rfl

/-- At $t = 0$ and $k = 0$, `posteriorPrior` reduces to `prior`. -/
@[simp]
theorem posteriorPrior_zero (prior : GammaPrior) (N : ℕ) :
    posteriorPrior prior N 0 0 = prior := by
  ext <;> simp

/-- Posterior Gamma distribution $\mathrm{Gamma}(\alpha_0 + k, \beta_0 + N \cdot t)$ on
$\mathbb{R}$ after $t$ epochs across $N$ systems with $k$ cumulative increments. -/
def posteriorMeasure (prior : GammaPrior) (N t k : ℕ) : Measure ℝ :=
  (posteriorPrior prior N t k).priorMeasure

/-- Definitional equation for `posteriorMeasure`. -/
theorem posteriorMeasure_def (prior : GammaPrior) (N t k : ℕ) :
    posteriorMeasure prior N t k = (posteriorPrior prior N t k).priorMeasure := rfl

/-- Expression of `posteriorMeasure` as `ProbabilityTheory.gammaMeasure`. -/
theorem posteriorMeasure_eq_gammaMeasure (prior : GammaPrior) (N t k : ℕ) :
    posteriorMeasure prior N t k =
      ProbabilityTheory.gammaMeasure (posteriorAlpha prior k) (posteriorBeta prior N t) := by
  rw [posteriorMeasure_def, GammaPrior.priorMeasure_def, posteriorPrior_alpha₀,
    posteriorPrior_beta₀]

/-- `posteriorMeasure prior N t k` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasurePosteriorMeasure (prior : GammaPrior) (N t k : ℕ) :
    IsProbabilityMeasure (posteriorMeasure prior N t k) :=
  instIsProbabilityMeasurePriorMeasure (posteriorPrior prior N t k)

/-- At $t = 0$ and $k = 0$, `posteriorMeasure` equals `prior.priorMeasure`. -/
@[simp]
theorem posteriorMeasure_zero (prior : GammaPrior) (N : ℕ) :
    posteriorMeasure prior N 0 0 = prior.priorMeasure := by
  rw [posteriorMeasure_def, posteriorPrior_zero]

/-- Posterior mean of the unknown rate:
$\mathbb{E}[\Lambda \mid t, k] = (\alpha_0 + k) / (\beta_0 + N \cdot t)$. -/
theorem integral_id_posteriorMeasure (prior : GammaPrior) (N t k : ℕ) :
    ∫ lam, lam ∂posteriorMeasure prior N t k =
      posteriorAlpha prior k / posteriorBeta prior N t :=
  integral_id_priorMeasure (posteriorPrior prior N t k)

/-- Posterior variance of the unknown rate:
$\mathrm{Var}(\Lambda \mid t, k) = (\alpha_0 + k) / (\beta_0 + N \cdot t)^2$. -/
theorem variance_id_posteriorMeasure (prior : GammaPrior) (N t k : ℕ) :
    ProbabilityTheory.variance id (posteriorMeasure prior N t k) =
      posteriorAlpha prior k / posteriorBeta prior N t ^ 2 :=
  variance_id_priorMeasure (posteriorPrior prior N t k)

/-- Success probability parameter $p = \beta_t / (\beta_t + 1)$ of the negative-binomial
posterior predictive distribution at epoch $t$ across $N$ systems. -/
def posteriorSuccessProb (prior : GammaPrior) (N t : ℕ) : ℝ :=
  posteriorBeta prior N t / (posteriorBeta prior N t + 1)

/-- Definitional equation for `posteriorSuccessProb`. -/
theorem posteriorSuccessProb_def (prior : GammaPrior) (N t : ℕ) :
    posteriorSuccessProb prior N t =
      posteriorBeta prior N t / (posteriorBeta prior N t + 1) := rfl

/-- Strict positivity $0 < p$ of `posteriorSuccessProb`. -/
theorem posteriorSuccessProb_pos (prior : GammaPrior) (N t : ℕ) :
    0 < posteriorSuccessProb prior N t := by
  rw [posteriorSuccessProb_def]
  have hβ : 0 < posteriorBeta prior N t := posteriorBeta_pos prior N t
  exact div_pos hβ (by linarith)

/-- Strict upper bound $p < 1$ on `posteriorSuccessProb`. -/
theorem posteriorSuccessProb_lt_one (prior : GammaPrior) (N t : ℕ) :
    posteriorSuccessProb prior N t < 1 := by
  rw [posteriorSuccessProb_def]
  have hβ : 0 < posteriorBeta prior N t := posteriorBeta_pos prior N t
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Non-strict upper bound $p \le 1$ on `posteriorSuccessProb`. -/
theorem posteriorSuccessProb_le_one (prior : GammaPrior) (N t : ℕ) :
    posteriorSuccessProb prior N t ≤ 1 :=
  (posteriorSuccessProb_lt_one prior N t).le

end Papers.arxiv_2308_12670

end
