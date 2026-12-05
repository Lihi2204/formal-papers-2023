module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hugo J. Bello, "Granger causality test for heteroskedastic and structural-break time series using
generalized least squares", arXiv:2301.03085 (v1), https://arxiv.org/abs/2301.03085v1. Original
paper copyright (c) 2023 Hugo J. Bello, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2301_03085/README.md. -/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Papers.arxiv_2301_03085.GrangerFTestAndWald
public import Papers.arxiv_2301_03085.SlidingAutocovariance

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Generalized Least Squares Granger Causality Test

Formalization of Section 2.2 (*Generalized least squares Granger causality test*,
`Method \ref{meth_gls_granger}` and `\eqref{eq_mod_gls_granger}`) of Hugo J. Bello, *Granger
causality test for heteroskedastic and structural-break time series using generalized least
squares*, `arXiv:2301.03085v1` (`https://arxiv.org/abs/2301.03085v1`).

## Main declarations

* `Papers.arxiv_2301_03085.glsGrangerOlsEstimate`,
  `Papers.arxiv_2301_03085.glsGrangerOlsResiduals`,
  `Papers.arxiv_2301_03085.glsGrangerOlsResiduals_eq_expanded`,
  `Papers.arxiv_2301_03085.sum_glsGrangerOlsResiduals_eq_zero`: Step 1 and Step 2 unrestricted
  OLS parameter estimates, residual vector $r_t = y_t - \hat{\beta}_0 - \sum_{k=1}^p \hat{\beta}_k
  y_{t-k} - \sum_{k=1}^p \hat{\beta}_k' x_{t-k}$, regressor orthogonality, and zero sample mean.
* `Papers.arxiv_2301_03085.glsGrangerResidualSeries`,
  `Papers.arxiv_2301_03085.glsGrangerSlidingCov`,
  `Papers.arxiv_2301_03085.glsGrangerNuggetCov`,
  `Papers.arxiv_2301_03085.glsGrangerSlidingCov_isSymm_and_posSemidef`,
  `Papers.arxiv_2301_03085.posDef_glsGrangerNuggetCov`: Step 2 sliding autocovariance matrix
  $\widehat{\Omega}_\tau$ of the OLS residuals (using even-reflection boundary completion
  `Observation \ref{ref_obs_complete}`) and its strictly positive definite nugget regularization
  $\widehat{\Omega}_{\tau, \delta} = \widehat{\Omega}_\tau + \delta I_N$ ($\delta > 0$).
* `Papers.arxiv_2301_03085.glsGrangerEstimate`,
  `Papers.arxiv_2301_03085.glsGrangerDispersion`,
  `Papers.arxiv_2301_03085.glsGrangerWaldStat`,
  `Papers.arxiv_2301_03085.feasibleGlsGrangerEstimate`,
  `Papers.arxiv_2301_03085.feasibleGlsGrangerWaldStat`: Step 3 GLS parameter and dispersion
  estimates (`\eqref{eq_gls}`, `\eqref{eq_var_gls}`) and Step 4 GLS Granger Wald test statistic
  for $H_0 : \beta_{\mathrm{GLS}, k}' = 0$ ($\forall k \le p$).
* `Papers.arxiv_2301_03085.posDef_glsGrangerDispersion`,
  `Papers.arxiv_2301_03085.posDef_glsGrangerRestrictionCov`,
  `Papers.arxiv_2301_03085.glsGrangerWaldStat_nonneg`,
  `Papers.arxiv_2301_03085.glsGrangerWaldStat_eq_zero_iff`,
  `Papers.arxiv_2301_03085.glsGrangerWaldStat_pos_of_ne_zero`,
  `Papers.arxiv_2301_03085.glsGrangerWaldStat_spherical_eq`,
  `Papers.arxiv_2301_03085.hasLaw_glsGrangerWaldStat_chiSquared`,
  `Papers.arxiv_2301_03085.glsGranger_aitken_blue_dominance`: positive definiteness of the GLS
  dispersion and restriction covariance matrices, exact zero-vs-positive null characterization,
  spherical OLS/F-test specialization, exact finite-sample $\chi^2(p)$ null distribution under
  known covariance $\Omega \succ 0$ and Gaussian innovations, and Aitken BLUE variance dominance.
* `Papers.arxiv_2301_03085.feasibleGlsGranger_witness`,
  `Papers.arxiv_2301_03085.oracleHeteroskedasticGlsGranger_witness`: end-to-end 4-step feasible
  GLS Granger witness and heteroskedastic oracle witness.

## Source correspondence

From `granger_generalized_least_squares2.tex` (`arXiv:2301.03085v1`):

* Section 2.2 & `Method \ref{meth_gls_granger}` Step 1 (lines 498--512,
  `\eqref{eq_mod_gls_granger}`): `glsGrangerOlsEstimate`.
* `Method \ref{meth_gls_granger}` Step 2 (lines 515--520): `glsGrangerOlsResiduals`,
  `glsGrangerOlsResiduals_eq_expanded`, `transpose_mulVec_glsGrangerOlsResiduals`,
  `sum_glsGrangerOlsResiduals_eq_zero`, `glsGrangerResidualSeries`, `glsGrangerSlidingCov`,
  `glsGrangerNuggetCov`, `glsGrangerSlidingCov_isSymm_and_posSemidef`,
  `posDef_glsGrangerNuggetCov`.
* `Method \ref{meth_gls_granger}` Step 3 (lines 521--523): `glsGrangerEstimate`,
  `glsGrangerDispersion`, `feasibleGlsGrangerEstimate`, `posDef_glsGrangerDispersion`,
  `glsGranger_aitken_blue_dominance`.
* `Method \ref{meth_gls_granger}` Step 4 (lines 524--531): `glsGrangerWaldStat`,
  `feasibleGlsGrangerWaldStat`, `posDef_glsGrangerRestrictionCov`, `glsGrangerWaldStat_nonneg`,
  `glsGrangerWaldStat_eq_zero_iff`, `glsGrangerWaldStat_pos_of_ne_zero`,
  `glsGrangerWaldStat_spherical_eq`, `hasLaw_glsGrangerWaldStat_chiSquared`.

## Formalization Notes

* In `Method \ref{meth_gls_granger}` Step 4 (lines 524--529), the paper invokes the Wald statistic
  `\eqref{eq_wald}` (which contains an extraneous $1 / n$ factor and omits the restriction-rank
  divisor $Q$ when compared with an $F$-distribution; see `Papers/arxiv_2301_03085/Errata.lean`).
  Here we use the standard linear Wald statistic `linearWaldStat` (`\chi^2(p)` under known
  $\Omega \succ 0$ and Gaussian errors, and $p \cdot F_{\mathrm{Granger}}$ under spherical plug-in
  covariance), and provide nugget regularization $\widehat{\Omega}_{\tau, \delta} =
  \widehat{\Omega}_\tau + \delta I_N$ ($\delta > 0$) so Step 3's matrix inverse
  $\widehat{\Omega}^{-1}$ is unconditionally nonsingular even when $N > \tau$ (such as
  $\tau = N / 3$ or $\tau = N / 5$).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_03085

/-! ### Step 1 and Step 2: Unrestricted OLS Residuals and Sliding Autocovariance Estimate -/

section StepOneAndTwo

/-- **Step 1 of `Method \ref{meth_gls_granger}`**: unrestricted OLS parameter estimate
$(\hat{\beta}_{\mathrm{OLS}}, \hat{\beta}_{\mathrm{OLS}}') \in
\mathbb{R}^{\mathrm{Fin}\, (1 + p + p)}$ for the bivariate autoregressive model
`\eqref{eq_mod_gls_granger}`. -/
noncomputable def glsGrangerOlsEstimate (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    Fin (1 + p + p) → ℝ :=
  multipleOlsEstimate (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerOlsEstimate`. -/
lemma glsGrangerOlsEstimate_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    glsGrangerOlsEstimate x y p t₀ N =
      multipleOlsEstimate (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N) := rfl

/-- **Step 2 residual vector of `Method \ref{meth_gls_granger}`**: unrestricted OLS residuals
$r = y_{\mathrm{vec}} - X_{\mathrm{UM}} \hat{\theta}_{\mathrm{OLS}} \in
\mathbb{R}^{\mathrm{Fin}\, N}$. -/
noncomputable def glsGrangerOlsResiduals (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    Fin N → ℝ :=
  multipleOlsResidual (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerOlsResiduals`. -/
lemma glsGrangerOlsResiduals_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    glsGrangerOlsResiduals x y p t₀ N =
      multipleOlsResidual (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2301_03085.glsGrangerOlsResiduals`. -/
@[simp, grind =]
lemma glsGrangerOlsResiduals_apply (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) (i : Fin N) :
    glsGrangerOlsResiduals x y p t₀ N i =
      y (t₀ + (i : ℤ)) -
        (grangerUnrestrictedDesign x y p t₀ N *ᵥ glsGrangerOlsEstimate x y p t₀ N) i := rfl

/-- Expanded component formula for the Step 2 OLS residuals
(`granger_generalized_least_squares2.tex`, line 516):
$$r_i = y_{t_0 + i} - \hat{\theta}_0 - \sum_{k = 0}^{p - 1} \hat{\theta}_{1 + k}
(B^{k + 1} y)_{t_0 + i} - \sum_{k = 0}^{p - 1} \hat{\theta}_{1 + p + k}
(B^{k + 1} x)_{t_0 + i}.$$ -/
theorem glsGrangerOlsResiduals_eq_expanded (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) (i : Fin N) :
    let θHat := glsGrangerOlsEstimate x y p t₀ N
    glsGrangerOlsResiduals x y p t₀ N i =
      y (t₀ + (i : ℤ)) - θHat 0 -
        (∑ k : Fin p, θHat ⟨1 + k.val, by omega⟩ * backshift (k.val + 1) y (t₀ + (i : ℤ))) -
        (∑ k : Fin p,
          θHat ⟨1 + p + k.val, by omega⟩ * backshift (k.val + 1) x (t₀ + (i : ℤ))) := by
  intro θHat
  rw [glsGrangerOlsResiduals_apply, grangerUnrestrictedDesign_mulVec]
  change y (t₀ + (i : ℤ)) - (θHat 0 + _ + _) = _
  ring

/-- When $X_{\mathrm{UM}}$ has full column rank, the Step 2 OLS residual vector is orthogonal to
every column of $X_{\mathrm{UM}}$. -/
theorem transpose_mulVec_glsGrangerOlsResiduals (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det) :
    (grangerUnrestrictedDesign x y p t₀ N)ᵀ *ᵥ glsGrangerOlsResiduals x y p t₀ N = 0 :=
  transpose_mulVec_multipleOlsResidual hX (grangerResponse y t₀ N)

/-- Because column $0$ of $X_{\mathrm{UM}}$ is the all-ones intercept column, the Step 2 OLS
residuals have zero sample sum $\sum_{i \in \mathrm{Fin}\, N} r_i = 0$ whenever $X_{\mathrm{UM}}$
has full column rank. -/
theorem sum_glsGrangerOlsResiduals_eq_zero (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det) :
    ∑ i : Fin N, glsGrangerOlsResiduals x y p t₀ N i = 0 := by
  have h0 := congrFun (transpose_mulVec_glsGrangerOlsResiduals x y p t₀ N hX) 0
  simpa [Matrix.mulVec, dotProduct] using h0

/-- Two-sided residual sequence $r : \mathbb{Z} \to \mathbb{R}$ obtained from the $N$-vector
`glsGrangerOlsResiduals` via even reflection $r_{-t} = r_t$ (`Observation \ref{ref_obs_complete}`)
and zero padding beyond $N - 1$. -/
noncomputable def glsGrangerResidualSeries (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) (t : ℤ) : ℝ :=
  evenReflectExtension
    (fun k : ℕ ↦ if hk : k < N then glsGrangerOlsResiduals x y p t₀ N ⟨k, hk⟩ else 0) t

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerResidualSeries`. -/
lemma glsGrangerResidualSeries_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    glsGrangerResidualSeries x y p t₀ N =
      fun t : ℤ ↦ evenReflectExtension
        (fun k : ℕ ↦ if hk : k < N then glsGrangerOlsResiduals x y p t₀ N ⟨k, hk⟩ else 0) t :=
  rfl

/-- On sample indices $i \in \mathrm{Fin}\, N$, `glsGrangerResidualSeries` recovers
`glsGrangerOlsResiduals`. -/
@[simp, grind =]
lemma glsGrangerResidualSeries_fin (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) (i : Fin N) :
    glsGrangerResidualSeries x y p t₀ N (i : ℤ) = glsGrangerOlsResiduals x y p t₀ N i := by
  simp [glsGrangerResidualSeries, evenReflectExtension_apply, i.isLt]

/-- **Step 2 residual sliding autocovariance matrix** $\widehat{\Omega}_\tau$ of window length
$\tau$ (`Method \ref{meth_gls_granger}`, line 519). -/
noncomputable def glsGrangerSlidingCov (x y : ℤ → ℝ) (p τ : ℕ) (t₀ : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  slidingAutocovMatrix (glsGrangerResidualSeries x y p t₀ N) τ N

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerSlidingCov`. -/
lemma glsGrangerSlidingCov_def (x y : ℤ → ℝ) (p τ : ℕ) (t₀ : ℤ) (N : ℕ) :
    glsGrangerSlidingCov x y p τ t₀ N =
      slidingAutocovMatrix (glsGrangerResidualSeries x y p t₀ N) τ N := rfl

/-- Nugget-regularized Step 2 residual covariance estimator
$\widehat{\Omega}_{\tau, \delta} = \widehat{\Omega}_\tau + \delta I_N$, ensuring strict positive
definiteness (and hence invertibility in Step 3) for every $\delta > 0$ and all
$\tau, N \in \mathbb{N}$ (including $N > \tau$, such as $\tau = N / 3$ or $\tau = N / 5$). -/
noncomputable def glsGrangerNuggetCov (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  nuggetMatrix (glsGrangerSlidingCov x y p τ t₀ N) δ

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerNuggetCov`. -/
lemma glsGrangerNuggetCov_def (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    glsGrangerNuggetCov x y p τ δ t₀ N =
      nuggetMatrix (glsGrangerSlidingCov x y p τ t₀ N) δ := rfl

/-- The Step 2 residual sliding autocovariance matrix $\widehat{\Omega}_\tau$ is symmetric and
positive semidefinite. -/
theorem glsGrangerSlidingCov_isSymm_and_posSemidef (x y : ℤ → ℝ) (p τ : ℕ) (t₀ : ℤ) (N : ℕ) :
    (glsGrangerSlidingCov x y p τ t₀ N).IsSymm ∧
      (glsGrangerSlidingCov x y p τ t₀ N).PosSemidef :=
  ⟨isSymm_slidingAutocovMatrix _ τ N, posSemidef_slidingAutocovMatrix _ τ N⟩

/-- When $\tau > 0$ and the centered residual windows are linearly independent in
$\mathbb{R}^{\tau + 1}$, the unregularized Step 2 sliding autocovariance matrix
$\widehat{\Omega}_\tau$ is strictly positive definite. -/
theorem posDef_glsGrangerSlidingCov_of_linearIndependent (x y : ℤ → ℝ) (p : ℕ) {τ : ℕ}
    (hτ : 0 < τ) (t₀ : ℤ) (N : ℕ)
    (hli : LinearIndependent ℝ
      (fun i : Fin N ↦ fun k : Fin (τ + 1) ↦
        timeWindow (glsGrangerResidualSeries x y p t₀ N) τ (i : ℤ) k -
          windowMean (glsGrangerResidualSeries x y p t₀ N) τ (i : ℤ))) :
    (glsGrangerSlidingCov x y p τ t₀ N).PosDef :=
  posDef_slidingAutocovMatrix hτ hli

/-- For every $\delta > 0$, the nugget-regularized Step 2 covariance estimator
$\widehat{\Omega}_{\tau, \delta} = \widehat{\Omega}_\tau + \delta I_N$ is unconditionally symmetric
positive definite (and hence has unit determinant). -/
theorem posDef_glsGrangerNuggetCov (x y : ℤ → ℝ) (p τ : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (t₀ : ℤ) (N : ℕ) :
    (glsGrangerNuggetCov x y p τ δ t₀ N).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_slidingAutocovMatrix _ τ N) hδ

end StepOneAndTwo

/-! ### Step 3 and Step 4: GLS Estimation and GLS Granger Wald Test -/

section StepThreeAndFour

/-- **Step 3 of `Method \ref{meth_gls_granger}`**: GLS parameter estimate
$(\hat{\beta}_{\mathrm{GLS}}, \hat{\beta}_{\mathrm{GLS}}') =
(X_{\mathrm{UM}}^\top \Omega^{-1} X_{\mathrm{UM}})^{-1} X_{\mathrm{UM}}^\top \Omega^{-1} y$
for the unrestricted model `\eqref{eq_mod_gls_granger}` given covariance matrix $\Omega$. -/
noncomputable def glsGrangerEstimate {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) : Fin (1 + p + p) → ℝ :=
  glsEstimator Ω (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerEstimate`. -/
lemma glsGrangerEstimate_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) :
    glsGrangerEstimate Ω x y p t₀ =
      glsEstimator Ω (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N) := rfl

/-- **Step 3 dispersion matrix**: $\widehat{V}_{\mathrm{GLS}} =
(X_{\mathrm{UM}}^\top \Omega^{-1} X_{\mathrm{UM}})^{-1}$ from `\eqref{eq_var_gls}`. -/
noncomputable def glsGrangerDispersion {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) : Matrix (Fin (1 + p + p)) (Fin (1 + p + p)) ℝ :=
  glsDispersionMatrix Ω (grangerUnrestrictedDesign x y p t₀ N)

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerDispersion`. -/
lemma glsGrangerDispersion_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) :
    glsGrangerDispersion Ω x y p t₀ =
      glsDispersionMatrix Ω (grangerUnrestrictedDesign x y p t₀ N) := rfl

/-- **Step 4 of `Method \ref{meth_gls_granger}`**: GLS Granger causality Wald test statistic
$$W_{\mathrm{GLS}}(\Omega) = (R \hat{\theta}_{\mathrm{GLS}})^\top
(R \widehat{V}_{\mathrm{GLS}} R^\top)^{-1} (R \hat{\theta}_{\mathrm{GLS}})$$
testing $H_0 : \beta_{\mathrm{GLS}, k}' = 0$ for all $k \le p$. -/
noncomputable def glsGrangerWaldStat {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) : ℝ :=
  linearWaldStat (grangerRestrictionMatrix p) 0
    (glsGrangerEstimate Ω x y p t₀) (glsGrangerDispersion Ω x y p t₀)

/-- Unfolding equation for `Papers.arxiv_2301_03085.glsGrangerWaldStat`. -/
lemma glsGrangerWaldStat_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) :
    glsGrangerWaldStat Ω x y p t₀ =
      linearWaldStat (grangerRestrictionMatrix p) 0
        (glsGrangerEstimate Ω x y p t₀) (glsGrangerDispersion Ω x y p t₀) := rfl

/-- Feasible GLS Granger parameter estimate obtained by plugging Step 2's nugget-regularized
sliding residual autocovariance matrix $\widehat{\Omega}_{\tau, \delta}$ into Step 3. -/
noncomputable def feasibleGlsGrangerEstimate (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    Fin (1 + p + p) → ℝ :=
  glsGrangerEstimate (glsGrangerNuggetCov x y p τ δ t₀ N) x y p t₀

/-- Unfolding equation for `Papers.arxiv_2301_03085.feasibleGlsGrangerEstimate`. -/
lemma feasibleGlsGrangerEstimate_def (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    feasibleGlsGrangerEstimate x y p τ δ t₀ N =
      glsGrangerEstimate (glsGrangerNuggetCov x y p τ δ t₀ N) x y p t₀ := rfl

/-- Feasible GLS Granger causality Wald statistic obtained by plugging Step 2's
nugget-regularized sliding residual autocovariance matrix $\widehat{\Omega}_{\tau, \delta}$ into
Steps 3 and 4 of `Method \ref{meth_gls_granger}`. -/
noncomputable def feasibleGlsGrangerWaldStat (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    ℝ :=
  glsGrangerWaldStat (glsGrangerNuggetCov x y p τ δ t₀ N) x y p t₀

/-- Unfolding equation for `Papers.arxiv_2301_03085.feasibleGlsGrangerWaldStat`. -/
lemma feasibleGlsGrangerWaldStat_def (x y : ℤ → ℝ) (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) :
    feasibleGlsGrangerWaldStat x y p τ δ t₀ N =
      glsGrangerWaldStat (glsGrangerNuggetCov x y p τ δ t₀ N) x y p t₀ := rfl

/-- For positive definite $\Omega$ and full-column-rank $X_{\mathrm{UM}}$, the GLS dispersion
matrix $\widehat{V}_{\mathrm{GLS}} = (X_{\mathrm{UM}}^\top \Omega^{-1} X_{\mathrm{UM}})^{-1}$ is
symmetric positive definite. -/
theorem posDef_glsGrangerDispersion {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec) :
    (glsGrangerDispersion Ω x y p t₀).PosDef :=
  posDef_glsDispersionMatrix hΩ hX

/-- For positive definite $\Omega$ and full-column-rank $X_{\mathrm{UM}}$, the restriction
covariance matrix $R \widehat{V}_{\mathrm{GLS}} R^\top \in \mathbb{R}^{\mathrm{Fin}\, p \times
\mathrm{Fin}\, p}$ is symmetric positive definite. -/
theorem posDef_glsGrangerRestrictionCov {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec) :
    (grangerRestrictionMatrix p * glsGrangerDispersion Ω x y p t₀ *
      (grangerRestrictionMatrix p)ᵀ).PosDef := by
  have hΓ : (glsGrangerDispersion Ω x y p t₀).PosDef := posDef_glsGrangerDispersion hΩ hX
  have hR : Function.Injective (grangerRestrictionMatrix p)ᵀ.mulVec :=
    injective_transpose_mulVec_grangerRestrictionMatrix p
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      show (glsGrangerDispersion Ω x y p t₀)ᵀ = glsGrangerDispersion Ω x y p t₀ by
        simpa [Matrix.IsHermitian] using hΓ.isHermitian,
      Matrix.mul_assoc]
  · have hRu : (grangerRestrictionMatrix p)ᵀ *ᵥ u ≠ 0 :=
      fun h ↦ hu (hR (h.trans (Matrix.mulVec_zero _).symm))
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    exact hΓ.dotProduct_mulVec_pos hRu

/-- Expresses `glsGrangerWaldStat` as the Euclidean Mahalanobis quadratic form
`mahalanobisForm (R * VHat * Rᵀ) (WithLp.toLp 2 (R *ᵥ θHat))`. -/
theorem glsGrangerWaldStat_eq_mahalanobisForm {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) :
    glsGrangerWaldStat Ω x y p t₀ =
      mahalanobisForm
        (grangerRestrictionMatrix p * glsGrangerDispersion Ω x y p t₀ *
          (grangerRestrictionMatrix p)ᵀ)
        (WithLp.toLp 2 (grangerRestrictionMatrix p *ᵥ glsGrangerEstimate Ω x y p t₀)) := by
  rw [glsGrangerWaldStat_def, linearWaldStat_def, sub_zero, mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

/-- Nonnegativity of the GLS Granger Wald statistic for $\Omega \succ 0$ and full-column-rank
$X_{\mathrm{UM}}$. -/
theorem glsGrangerWaldStat_nonneg {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec) :
    0 ≤ glsGrangerWaldStat Ω x y p t₀ := by
  rw [glsGrangerWaldStat_eq_mahalanobisForm]
  exact mahalanobisForm_nonneg (posDef_glsGrangerRestrictionCov hΩ hX) _

/-- Exact null characterization: for $\Omega \succ 0$ and full-column-rank $X_{\mathrm{UM}}$,
`glsGrangerWaldStat Ω x y p t₀ = 0` holds if and only if all $p$ lagged-$x$ GLS coefficients
vanish ($\hat{\theta}_{\mathrm{GLS}, 1 + p + q} = 0$ for every $q \in \mathrm{Fin}\, p$). -/
theorem glsGrangerWaldStat_eq_zero_iff {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec) :
    glsGrangerWaldStat Ω x y p t₀ = 0 ↔
      ∀ q : Fin p, glsGrangerEstimate Ω x y p t₀ ⟨1 + p + q.val, by omega⟩ = 0 := by
  rw [glsGrangerWaldStat_eq_mahalanobisForm,
    mahalanobisForm_eq_zero_iff (posDef_glsGrangerRestrictionCov hΩ hX),
    ← grangerRestrictionMatrix_mulVec_eq_zero_iff p]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact congrArg WithLp.ofLp h

/-- Strict positivity of `glsGrangerWaldStat` whenever at least one lagged-$x$ GLS coefficient is
nonzero. -/
theorem glsGrangerWaldStat_pos_of_ne_zero {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec)
    {q : Fin p} (hq : glsGrangerEstimate Ω x y p t₀ ⟨1 + p + q.val, by omega⟩ ≠ 0) :
    0 < glsGrangerWaldStat Ω x y p t₀ :=
  lt_of_le_of_ne (glsGrangerWaldStat_nonneg hΩ hX)
    (fun h0 ↦ hq ((glsGrangerWaldStat_eq_zero_iff hΩ hX).mp h0.symm q))

/-- **Spherical specialization of the GLS Granger Wald statistic**: under spherical covariance
$\Omega = \sigma^2 I_N$ ($\sigma^2 > 0$) and full-column-rank $X_{\mathrm{UM}}$,
$W_{\mathrm{GLS}}(\sigma^2 I_N) = (\mathrm{SSR}_{\mathrm{RM}} - \mathrm{SSR}_{\mathrm{UM}}) /
\sigma^2$; in particular, at $\hat{\sigma}^2 = \mathrm{SSR}_{\mathrm{UM}} / (N - 2p - 1) > 0$,
$W_{\mathrm{GLS}}(\hat{\sigma}^2 I_N) = p \cdot F_{\mathrm{Granger}}$. -/
theorem glsGrangerWaldStat_spherical_eq (x y : ℤ → ℝ) {p : ℕ} (hp : 0 < p) (t₀ : ℤ)
    {N : ℕ} (hN : 2 * p + 1 < N)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det)
    (hRSS : grangerUnrestrictedSSR x y p t₀ N ≠ 0) :
    let sSq : ℝ := grangerUnrestrictedSSR x y p t₀ N / ((N : ℝ) - (2 * p + 1))
    glsGrangerWaldStat (sSq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y p t₀ =
      (p : ℝ) * grangerFStat x y p t₀ N := by
  intro sSq
  have hdf_pos : (0 : ℝ) < (N : ℝ) - (2 * (p : ℝ) + 1) := by
    have hlt : 2 * p + 1 < N := hN
    have hcast : ((2 * p + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
    push_cast at hcast
    linarith
  have hsSq_ne : sSq ≠ 0 := div_ne_zero hRSS hdf_pos.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hest : glsGrangerEstimate (sSq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y p t₀ =
      multipleOlsEstimate (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N) :=
    glsEstimator_smul_one hsSq_ne hX _
  have hdisp : glsGrangerDispersion (sSq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y p t₀ =
      sSq • (gramMatrix (grangerUnrestrictedDesign x y p t₀ N))⁻¹ :=
    glsDispersionMatrix_smul_one hsSq_ne hX
  have hFW := grangerFStat_eq_div_p_linearWaldStat x y hp t₀ hN hX hRSS
  rw [glsGrangerWaldStat_def, hest, hdisp]
  rw [hFW, mul_div_cancel₀ _ hp_ne]

/-- **Exact finite-sample $\chi^2(p)$ null distribution of the GLS Granger Wald statistic**:
under known covariance $\Omega \succ 0$, full-column-rank $X_{\mathrm{UM}}$, Gaussian errors
$Y = X_{\mathrm{UM}} \theta + \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, \Omega)$, and the
Granger non-causality null $H_0 : \theta_{1 + p + q} = 0$ ($\forall q \in \mathrm{Fin}\, p$), the
GLS Wald statistic `linearWaldStat (grangerRestrictionMatrix p) 0 θHat_GLS VHat_GLS` follows
`chiSquaredMeasure p`. -/
theorem hasLaw_glsGrangerWaldStat_chiSquared
    {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ) (hΩ : Ω.PosDef)
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ)
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec)
    (θ : Fin (1 + p + p) → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    (Y : Ω' → Fin N → ℝ) (ε : Ω' → EuclideanSpace ℝ (Fin N))
    (hY : ∀ ω i, Y ω i = (grangerUnrestrictedDesign x y p t₀ N *ᵥ θ) i + (ε ω).ofLp i)
    (hε : HasLaw ε (multivariateGaussian 0 Ω) P)
    (hH0 : ∀ q : Fin p, θ ⟨1 + p + q.val, by omega⟩ = 0) :
    HasLaw (fun ω ↦
      linearWaldStat (grangerRestrictionMatrix p) 0
        (glsEstimator Ω (grangerUnrestrictedDesign x y p t₀ N) (Y ω))
        (glsGrangerDispersion Ω x y p t₀))
      (chiSquaredMeasure p) P := by
  let XUM := grangerUnrestrictedDesign x y p t₀ N
  let R := grangerRestrictionMatrix p
  have hΓ_psd : (glsDispersionMatrix Ω XUM).PosSemidef :=
    (posDef_glsDispersionMatrix hΩ hX).posSemidef
  have hlaw_θ : HasLaw (fun ω ↦ WithLp.toLp 2 (glsEstimator Ω XUM (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 θ) (glsDispersionMatrix Ω XUM)) P :=
    (glsEstimator_gaussian_law Ω XUM θ Y ε hY hε hΩ hX).1
  have hRθ : R.toEuclideanLin (WithLp.toLp 2 θ) + 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext q
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_zero,
      Pi.zero_apply]
    exact (grangerRestrictionMatrix_mulVec_eq_zero_iff p θ).mpr hH0 ▸ rfl
  have hmap : HasLaw (fun z : EuclideanSpace ℝ (Fin (1 + p + p)) ↦ R.toEuclideanLin z + 0)
      (multivariateGaussian 0 (R * glsDispersionMatrix Ω XUM * Rᵀ))
      (multivariateGaussian (WithLp.toLp 2 θ) (glsDispersionMatrix Ω XUM)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [hRθ] using
      map_affine_multivariateGaussian (WithLp.toLp 2 θ) hΓ_psd R 0
  have hlaw_Rθ : HasLaw
      (fun ω ↦ WithLp.toLp 2 (R *ᵥ glsEstimator Ω XUM (Y ω)))
      (multivariateGaussian 0 (R * glsDispersionMatrix Ω XUM * Rᵀ)) P := by
    have hcomp := hmap.fun_comp hlaw_θ
    have heq : (fun ω ↦ R.toEuclideanLin (WithLp.toLp 2 (glsEstimator Ω XUM (Y ω))) + 0) =
        fun ω ↦ WithLp.toLp 2 (R *ᵥ glsEstimator Ω XUM (Y ω)) := by
      funext ω
      apply WithLp.ofLp_injective 2
      ext q
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simpa only [Function.comp_def, heq] using hcomp
  have hmah := hasLaw_mahalanobisForm_multivariateGaussian_zero
    (posDef_glsGrangerRestrictionCov hΩ hX) hlaw_Rθ
  rw [Fintype.card_fin] at hmah
  refine hmah.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [linearWaldStat_def, sub_zero, mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]
  rfl

/-- **Aitken BLUE variance dominance for Step 3 GLS**: under known covariance $\Omega \succ 0$
and full-column-rank $X_{\mathrm{UM}}$, for every linear unbiased estimator $C X_{\mathrm{UM}} = I$
(including Step 1 OLS), the dispersion difference $C \Omega C^\top - \widehat{V}_{\mathrm{GLS}}$
is positive semidefinite. -/
theorem glsGranger_aitken_blue_dominance {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : Ω.PosDef)
    {x y : ℤ → ℝ} {p : ℕ} {t₀ : ℤ}
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec)
    (C : Matrix (Fin (1 + p + p)) (Fin N) ℝ)
    (hC : C * grangerUnrestrictedDesign x y p t₀ N = 1) :
    (C * Ω * Cᵀ - glsGrangerDispersion Ω x y p t₀).PosSemidef :=
  glsEstimator_aitken_blue hΩ hX hC

end StepThreeAndFour

/-! ### Concrete Non-Vacuity Witnesses for the GLS Granger Causality Test -/

section ConcreteWitnesses

private lemma witnessXUM_gram_eq :
    gramMatrix (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5) =
      Matrix.of fun (i j : Fin 3) ↦
        (if i.val = 0 then ![5, 2, 1] else if i.val = 1 then ![2, 2, 0] else ![1, 0, 3]) j := by
  rw [witnessXUM_eq]; ext i j
  simp only [gramMatrix_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessXUM_gram_inv_eq :
    (gramMatrix (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5))⁻¹ =
      Matrix.of fun (i j : Fin 3) ↦
        (if i.val = 0 then ![3 / 8, -3 / 8, -1 / 8]
         else if i.val = 1 then ![-3 / 8, 7 / 8, 1 / 8]
         else ![-1 / 8, 1 / 8, 3 / 8]) j := by
  refine Matrix.inv_eq_left_inv ?_
  rw [witnessXUM_gram_eq]; ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessθ_ols_eq :
    glsGrangerOlsEstimate witnessXSeries witnessYSeries 1 1 5 = ![3 / 4, -1 / 4, -1 / 4] := by
  rw [glsGrangerOlsEstimate_def, multipleOlsEstimate_def, witnessXUM_gram_inv_eq, witnessXUM_eq,
    witnessYVec_eq]
  ext j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases j <;> simp <;> norm_num

private lemma witnessR_ols_eq :
    glsGrangerOlsResiduals witnessXSeries witnessYSeries 1 1 5 =
      ![1 / 2, -1 / 2, -1 / 2, 0, 1 / 2] := by
  rw [glsGrangerOlsResiduals_def, multipleOlsResidual_def]
  change grangerResponse witnessYSeries 1 5 -
    grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5 *ᵥ
      glsGrangerOlsEstimate witnessXSeries witnessYSeries 1 1 5 = _
  rw [witnessθ_ols_eq, witnessXUM_eq, witnessYVec_eq]; ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> simp <;> norm_num

private lemma witnessTimeWindow_eq (i : Fin 5) (k : Fin 3) :
    timeWindow (glsGrangerResidualSeries witnessXSeries witnessYSeries 1 1 5) 2 (i : ℤ) k =
      (if i.val = 0 then ![1 / 2, -1 / 2, -1 / 2]
       else if i.val = 1 then ![-1 / 2, 1 / 2, -1 / 2]
       else if i.val = 2 then ![-1 / 2, -1 / 2, 1 / 2]
       else if i.val = 3 then ![0, -1 / 2, -1 / 2]
       else ![1 / 2, 0, -1 / 2]) k := by
  rw [timeWindow_apply, glsGrangerResidualSeries_def]; dsimp only
  rw [evenReflectExtension_apply, witnessR_ols_eq]
  fin_cases i <;> fin_cases k <;> simp

private lemma witnessWindowMean_eq (i : Fin 5) :
    windowMean (glsGrangerResidualSeries witnessXSeries witnessYSeries 1 1 5) 2 (i : ℤ) =
      (if i.val = 0 then -1 / 6 else if i.val = 1 then -1 / 6
       else if i.val = 2 then -1 / 6 else if i.val = 3 then -1 / 3 else 0) := by
  rw [windowMean_apply, Fin.sum_univ_three]
  simp_rw [witnessTimeWindow_eq]
  fin_cases i <;> simp <;> norm_num

private lemma witnessΩHat_eq :
    glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5 =
      Matrix.of fun i j : Fin 5 ↦
        (if i.val = 0 then ![4 / 3, -1 / 6, -1 / 6, 1 / 6, 1 / 4]
         else if i.val = 1 then ![-1 / 6, 4 / 3, -1 / 6, -1 / 12, 0]
         else if i.val = 2 then ![-1 / 6, -1 / 6, 4 / 3, -1 / 12, -1 / 4]
         else if i.val = 3 then ![1 / 6, -1 / 12, -1 / 12, 13 / 12, 1 / 8]
         else ![1 / 4, 0, -1 / 4, 1 / 8, 5 / 4]) j := by
  ext i j
  simp only [glsGrangerNuggetCov_def, nuggetMatrix_apply, glsGrangerSlidingCov_def,
    slidingAutocovMatrix_apply, windowedSampleAutocov_apply, windowedCrossCov_apply,
    witnessTimeWindow_eq, witnessWindowMean_eq, Matrix.of_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessΩHat_inv_eq :
    (glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5)⁻¹ =
      Matrix.of fun i j : Fin 5 ↦
        (if i.val = 0 then ![429 / 529, 56 / 529, 44 / 529, -50 / 529, -72 / 529]
         else if i.val = 1 then ![56 / 529, 413 / 529, 60 / 529, 28 / 529, -2 / 529]
         else if i.val = 2 then ![44 / 529, 60 / 529, 425 / 529, 22 / 529, 74 / 529]
         else if i.val = 3 then ![-50 / 529, 28 / 529, 22 / 529, 504 / 529, -36 / 529]
         else ![-72 / 529, -2 / 529, 74 / 529, -36 / 529, 456 / 529]) j := by
  refine Matrix.inv_eq_left_inv ?_
  rw [witnessΩHat_eq]; ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessGlsGram_eq :
    glsGramMatrix (glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5)
        (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5) =
      Matrix.of fun i j : Fin 3 ↦
        (if i.val = 0 then ![2475 / 529, 975 / 529, 564 / 529]
         else if i.val = 1 then ![975 / 529, 865 / 529, 126 / 529]
         else ![564 / 529, 126 / 529, 1502 / 529]) j := by
  have hmul :
      (glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5)⁻¹ *
          grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5 =
        Matrix.of fun (i : Fin 5) (j : Fin 3) ↦
          (if i.val = 0 then ![407 / 529, -16 / 529, 523 / 529]
           else if i.val = 1 then ![555 / 529, 411 / 529, 88 / 529]
           else if i.val = 2 then ![625 / 529, 134 / 529, 447 / 529]
           else if i.val = 3 then ![468 / 529, -8 / 529, -532 / 529]
           else ![420 / 529, 454 / 529, 38 / 529]) j := by
    rw [witnessΩHat_inv_eq, witnessXUM_eq]; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [glsGramMatrix_def, Matrix.mul_assoc, hmul, witnessXUM_eq]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessGlsDispersion_eq :
    glsDispersionMatrix (glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5)
        (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5) =
      Matrix.of fun i j : Fin 3 ↦
        (if i.val = 0 then ![1213 / 2880, -439 / 960, -23 / 192]
         else if i.val = 1 then ![-439 / 960, 357 / 320, 5 / 64]
         else ![-23 / 192, 5 / 64, 25 / 64]) j := by
  rw [glsDispersionMatrix_def]; refine Matrix.inv_eq_left_inv ?_
  rw [witnessGlsGram_eq]; ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **End-to-end 4-step feasible GLS Granger witness**: on `witnessXSeries` and `witnessYSeries`
($p = 1$, $t_0 = 1$, $N = 5$), executes Steps 1--4 of `Method \ref{meth_gls_granger}` with
$\tau = 2$ and $\delta = 1$:
1. Step 1 OLS yields $\hat{\theta}_{\mathrm{OLS}} = (3/4, -1/4, -1/4)^\top$.
2. Step 2 residuals $r_{\mathrm{OLS}} = (1/2, -1/2, -1/2, 0, 1/2)^\top$ have exact zero sum
   $\sum_i r_{\mathrm{OLS}, i} = 0$, and $\widehat{\Omega}_{2, 1}$ is strictly positive definite.
3. Step 3 and Step 4 feasible GLS dispersion $\widehat{V}_{\mathrm{GLS}}$ and restriction
   covariance $R \widehat{V}_{\mathrm{GLS}} R^\top$ are strictly positive definite,
   $\hat{\theta}_{\mathrm{GLS}} = (47/72, -5/24, -5/24)^\top$, and
   `feasibleGlsGrangerWaldStat` equals $1 / 9 > 0$. -/
theorem feasibleGlsGranger_witness :
    let ΩHat := glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2 1 1 5
    glsGrangerOlsEstimate witnessXSeries witnessYSeries 1 1 5 = ![3 / 4, -1 / 4, -1 / 4] ∧
      glsGrangerOlsResiduals witnessXSeries witnessYSeries 1 1 5 =
        ![1 / 2, -1 / 2, -1 / 2, 0, 1 / 2] ∧
      ∑ i : Fin 5, glsGrangerOlsResiduals witnessXSeries witnessYSeries 1 1 5 i = 0 ∧
      ΩHat.PosDef ∧
      (glsGrangerDispersion ΩHat witnessXSeries witnessYSeries 1 1).PosDef ∧
      (grangerRestrictionMatrix 1 * glsGrangerDispersion ΩHat witnessXSeries witnessYSeries 1 1 *
        (grangerRestrictionMatrix 1)ᵀ).PosDef ∧
      feasibleGlsGrangerEstimate witnessXSeries witnessYSeries 1 2 1 1 5 =
        ![47 / 72, -5 / 24, -5 / 24] ∧
      feasibleGlsGrangerWaldStat witnessXSeries witnessYSeries 1 2 1 1 5 = 1 / 9 ∧
      0 < feasibleGlsGrangerWaldStat witnessXSeries witnessYSeries 1 2 1 1 5 ∧
      0 ≤ feasibleGlsGrangerWaldStat witnessXSeries witnessYSeries 1 2 1 1 5 ∧
      (feasibleGlsGrangerWaldStat witnessXSeries witnessYSeries 1 2 1 1 5 = 0 ↔
        feasibleGlsGrangerEstimate witnessXSeries witnessYSeries 1 2 1 1 5 ⟨2, by decide⟩ =
          0) := by
  intro ΩHat
  have hX_unit :
      IsUnit (gramMatrix (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5)).det := by
    rw [witnessXUM_gram_eq, Matrix.det_fin_three, isUnit_iff_ne_zero]; norm_num
  have hX_inj :
      Function.Injective (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5).mulVec :=
    (isUnit_det_gramMatrix_iff_injective _).mp hX_unit
  have hΩ_pos : ΩHat.PosDef := posDef_glsGrangerNuggetCov witnessXSeries witnessYSeries 1 2
    (by norm_num : (0 : ℝ) < 1) 1 5
  have hX_Ωinv_y :
      (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5)ᵀ *ᵥ
          (ΩHat⁻¹ *ᵥ grangerResponse witnessYSeries 1 5) =
        ![1295 / 529, 430 / 529, 29 / 529] := by
    have hΩinv_y :
        ΩHat⁻¹ *ᵥ grangerResponse witnessYSeries 1 5 =
          ![307 / 529, 82 / 529, 140 / 529, 418 / 529, 348 / 529] := by
      dsimp only [ΩHat]; rw [witnessΩHat_inv_eq, witnessYVec_eq]; ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply]
      fin_cases i <;> simp <;> norm_num
    rw [hΩinv_y, witnessXUM_eq]; ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
      Matrix.of_apply]
    fin_cases j <;> simp <;> norm_num
  have hθ_gls :
      feasibleGlsGrangerEstimate witnessXSeries witnessYSeries 1 2 1 1 5 =
        ![47 / 72, -5 / 24, -5 / 24] := by
    rw [feasibleGlsGrangerEstimate_def, glsGrangerEstimate_def, glsEstimator_def]
    change glsDispersionMatrix ΩHat
        (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5) *ᵥ
      ((grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5)ᵀ *ᵥ
        (ΩHat⁻¹ *ᵥ grangerResponse witnessYSeries 1 5)) = _
    rw [hX_Ωinv_y]; dsimp only [ΩHat]; rw [witnessGlsDispersion_eq]; ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply]
    fin_cases j <;> simp <;> norm_num
  have hW_eq : feasibleGlsGrangerWaldStat witnessXSeries witnessYSeries 1 2 1 1 5 = 1 / 9 := by
    have hRθ :
        grangerRestrictionMatrix 1 *ᵥ
            feasibleGlsGrangerEstimate witnessXSeries witnessYSeries 1 2 1 1 5 = ![-5 / 24] := by
      ext q; fin_cases q; rw [grangerRestrictionMatrix_mulVec, hθ_gls]; norm_num
    have hRVR :
        grangerRestrictionMatrix 1 * glsGrangerDispersion ΩHat witnessXSeries witnessYSeries 1 1 *
            (grangerRestrictionMatrix 1)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ (25 / 64 : ℝ) := by
      dsimp only [ΩHat]; rw [glsGrangerDispersion_def, witnessGlsDispersion_eq]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, grangerRestrictionMatrix_apply, Fin.sum_univ_three]
    have hRVR_inv :
        (grangerRestrictionMatrix 1 * glsGrangerDispersion ΩHat witnessXSeries witnessYSeries 1 1 *
            (grangerRestrictionMatrix 1)ᵀ)⁻¹ =
          Matrix.of fun _ _ : Fin 1 ↦ (64 / 25 : ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hRVR]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [feasibleGlsGrangerWaldStat_def, glsGrangerWaldStat_def, linearWaldStat_def,
      ← feasibleGlsGrangerEstimate_def, hRθ, hRVR_inv]
    simp [dotProduct, Matrix.mulVec]; norm_num
  refine ⟨witnessθ_ols_eq, witnessR_ols_eq,
    sum_glsGrangerOlsResiduals_eq_zero witnessXSeries witnessYSeries 1 1 5 hX_unit,
    hΩ_pos, posDef_glsGrangerDispersion hΩ_pos hX_inj,
    posDef_glsGrangerRestrictionCov hΩ_pos hX_inj,
    hθ_gls, hW_eq, by rw [hW_eq]; norm_num, glsGrangerWaldStat_nonneg hΩ_pos hX_inj, ?_⟩
  rw [feasibleGlsGrangerWaldStat_def, feasibleGlsGrangerEstimate_def,
    glsGrangerWaldStat_eq_zero_iff hΩ_pos hX_inj]
  exact ⟨fun h ↦ h ⟨0, by decide⟩, fun h q ↦ by fin_cases q; exact h⟩

/-- **Oracle heteroskedastic GLS Granger witness**: on `witnessXSeries` and `witnessYSeries`
($p = 1$, $t_0 = 1$, $N = 5$) with heteroskedastic diagonal error covariance
$\Omega = \mathrm{diag}(1, 1, 4, 9, 4)$, verifies strict positive definiteness of $\Omega$ and
$\widehat{V}_{\mathrm{GLS}}$, exact $\chi^2(1)$ null distribution of the GLS Wald statistic under
$\varepsilon \sim \mathcal{N}(0, \Omega)$, Aitken BLUE positive-semidefinite covariance dominance
over all linear unbiased estimators, and strict coordinatewise variance dominance of GLS over
OLS ($\widehat{V}_{\mathrm{GLS}, j, j} < (C_{\mathrm{OLS}} \Omega C_{\mathrm{OLS}}^\top)_{j, j}$
for every $j \in \mathrm{Fin}\, 3$, where $49/20 < 41/16$ and $13/4 < 61/16$). -/
theorem oracleHeteroskedasticGlsGranger_witness :
    let Ω : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 4, 9, 4]
    let XUM := grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5
    let θ₀ : Fin 3 → ℝ := ![1, -1, 0]
    let P₅ := multivariateGaussian 0 Ω
    let Y : EuclideanSpace ℝ (Fin 5) → Fin 5 → ℝ :=
      fun ε i ↦ (XUM *ᵥ θ₀) i + ε.ofLp i
    Ω.PosDef ∧
      (glsGrangerDispersion Ω witnessXSeries witnessYSeries 1 1).PosDef ∧
      HasLaw (fun ε ↦
        linearWaldStat (grangerRestrictionMatrix 1) 0
          (glsEstimator Ω XUM (Y ε))
          (glsGrangerDispersion Ω witnessXSeries witnessYSeries 1 1))
        (chiSquaredMeasure 1) P₅ ∧
      (∀ C : Matrix (Fin (1 + 1 + 1)) (Fin 5) ℝ, C * XUM = 1 →
        (C * Ω * Cᵀ - glsGrangerDispersion Ω witnessXSeries witnessYSeries 1 1).PosSemidef) ∧
      (let C_OLS := (gramMatrix XUM)⁻¹ * XUMᵀ
      C_OLS * XUM = 1 ∧
        ∀ j : Fin 3,
          glsGrangerDispersion Ω witnessXSeries witnessYSeries 1 1 j j <
            (C_OLS * Ω * C_OLSᵀ) j j) := by
  intro Ω XUM θ₀ P₅ Y
  have hΩ : Ω.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_unit : IsUnit (gramMatrix XUM).det := by
    rw [show XUM = grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5 from rfl,
      witnessXUM_gram_eq, Matrix.det_fin_three, isUnit_iff_ne_zero]; norm_num
  have hX_inj : Function.Injective XUM.mulVec :=
    (isUnit_det_gramMatrix_iff_injective XUM).mp hX_unit
  have hH0 : ∀ q : Fin 1, θ₀ ⟨1 + 1 + q.val, by omega⟩ = 0 := fun q ↦ by fin_cases q; rfl
  have hε : HasLaw (id : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)) P₅ P₅ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨hΩ, posDef_glsGrangerDispersion hΩ hX_inj,
    by simpa only [Nat.cast_one] using
      hasLaw_glsGrangerWaldStat_chiSquared Ω hΩ witnessXSeries witnessYSeries 1 1 hX_inj
        θ₀ Y id (fun _ _ ↦ rfl) hε hH0,
    fun C hC ↦ glsGranger_aitken_blue_dominance hΩ hX_inj C hC, ?_⟩
  intro C_OLS
  have hC_OLS_unbiased : C_OLS * XUM = 1 := by
    dsimp only [C_OLS]; rw [Matrix.mul_assoc, ← gramMatrix_def, Matrix.nonsing_inv_mul _ hX_unit]
  have hΩ_inv : Ω⁻¹ = Matrix.diagonal ![1, 1, 1 / 4, 1 / 9, 1 / 4] := by
    refine Matrix.inv_eq_left_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hglsGram :
      glsGramMatrix Ω XUM = Matrix.of fun i j : Fin 3 ↦
        (if i.val = 0 then ![47 / 18, 5 / 4, 41 / 36]
         else if i.val = 1 then ![5 / 4, 5 / 4, 0] else ![41 / 36, 0, 49 / 36]) j := by
    rw [glsGramMatrix_def, hΩ_inv]
    change (grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5)ᵀ *
        Matrix.diagonal ![1, 1, 1 / 4, 1 / 9, 1 / 4] *
        grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5 = _
    rw [witnessXUM_eq]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fin.sum_univ_five, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hglsDisp :
      glsDispersionMatrix Ω XUM = Matrix.of fun i j : Fin 3 ↦
        (if i.val = 0 then ![49 / 20, -49 / 20, -41 / 20]
         else if i.val = 1 then ![-49 / 20, 13 / 4, 41 / 20]
         else ![-41 / 20, 41 / 20, 49 / 20]) j := by
    rw [glsDispersionMatrix_def]; refine Matrix.inv_eq_left_inv ?_
    rw [hglsGram]; ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hC_OLS_eq :
      C_OLS = Matrix.of fun (i : Fin 3) (j : Fin 5) ↦
        (if i.val = 0 then ![1 / 4, 0, 1 / 4, 1 / 2, 0]
         else if i.val = 1 then ![-1 / 4, 1 / 2, -1 / 4, -1 / 2, 1 / 2]
         else ![1 / 4, 0, 1 / 4, -1 / 2, 0]) j := by
    dsimp only [C_OLS, XUM]; rw [witnessXUM_gram_inv_eq, witnessXUM_eq]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hC_OLS_cov :
      C_OLS * Ω * C_OLSᵀ = Matrix.of fun i j : Fin 3 ↦
        (if i.val = 0 then ![41 / 16, -41 / 16, -31 / 16]
         else if i.val = 1 then ![-41 / 16, 61 / 16, 31 / 16]
         else ![-31 / 16, 31 / 16, 41 / 16]) j := by
    rw [hC_OLS_eq]; ext i j
    simp only [Ω, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fin.sum_univ_five, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hC_OLS_unbiased, fun j ↦ ?_⟩
  rw [glsGrangerDispersion_def]
  change glsDispersionMatrix Ω XUM j j < (C_OLS * Ω * C_OLSᵀ) j j
  rw [hglsDisp, hC_OLS_cov]; fin_cases j <;> simp <;> norm_num

end ConcreteWitnesses

end Papers.arxiv_2301_03085
