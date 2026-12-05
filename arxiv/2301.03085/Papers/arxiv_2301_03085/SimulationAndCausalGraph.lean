module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hugo J. Bello, "Granger causality test for heteroskedastic and structural-break time series using
generalized least squares", arXiv:2301.03085 (v1), https://arxiv.org/abs/2301.03085v1. Original
paper copyright (c) 2023 Hugo J. Bello, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2301_03085/README.md. -/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_03085.GLSGrangerTest

import Mathlib.Probability.Independence.Integration

/-!
# Synthetic Data-Generating Regimes, First-Difference Detrending, and Causal Digraphs

Formalization of Section 3.1 (*Simulated dataset*, , `\eqref{eq_sumulated_ts}`,
innovation models `(M1)`--`(M3)`, non-causal `\eqref{sim_non_causal}` `(AR1)`, and
`Observation \ref{obs_methods}`) and Section 3.2 (*Real dataset* methodology: first-order
differentiation and pairwise Granger causal digraphs ) of Hugo J.
Bello, *Granger causality test for heteroskedastic and structural-break time series using
generalized least squares*, `arXiv:2301.03085v1` (`https://arxiv.org/abs/2301.03085v1`).

## Main declarations

* `Papers.arxiv_2301_03085.indepGaussianMeasure`,
  `Papers.arxiv_2301_03085.indepGaussianProcess`: bi-infinite independent Gaussian coordinate
  processes $X_t \sim \mathcal{N}(m_t, v_t^2)$ on $(\mathbb{Z} \to \mathbb{R})$ with exact
  coordinate laws, moments, and off-diagonal covariance vanishing.
* `Papers.arxiv_2301_03085.simulatedCausedSeries`,
  `Papers.arxiv_2301_03085.observation_methods_residual_recovery`: caused time-series generator
  $y_t = \sum_{k=1}^L x_{t-k} \beta_k + \varepsilon_t$ (`\eqref{eq_sumulated_ts}`) and exact
  unrestricted autoregressive residual recovery (`Observation \ref{obs_methods}`).
* `Papers.arxiv_2301_03085.m1GaussianMeasure`, `Papers.arxiv_2301_03085.m1_isWhiteNoise`,
  `Papers.arxiv_2301_03085.m2MeanProfile`, `Papers.arxiv_2301_03085.m2GaussianMeasure`,
  `Papers.arxiv_2301_03085.m2_not_weaklyStationary`,
  `Papers.arxiv_2301_03085.m2_isLocallyJointlyStationary`,
  `Papers.arxiv_2301_03085.m3GaussianMeasure`, `Papers.arxiv_2301_03085.m3_variance_eq`,
  `Papers.arxiv_2301_03085.m3_not_weaklyStationary`,
  `Papers.arxiv_2301_03085.posDef_m3_sampleCovMatrix`: exact Gaussian constructions and
  stationarity/homoscedasticity properties for `(M1)` stationary white noise, `(M2)` structural
  breaks, and `(M3)` growing-variance heteroskedasticity $\varepsilon_t \sim \mathcal{N}(0,
  (t \cdot \sigma)^2)$.
* `Papers.arxiv_2301_03085.arOneBivariateNonCausal_uncorrelated`,
  `Papers.arxiv_2301_03085.arOneBivariateNonCausal_gaussian_witness`,
  `Papers.arxiv_2301_03085.arOneSharedInnovation_correlated`,
  `Papers.arxiv_2301_03085.arOneSharedInnovation_gaussian_witness`: non-causal bivariate `AR(1)`
  model (`\eqref{sim_non_causal}`), vanishing cross-covariances under independent innovations,
  concrete independent Gaussian `AR(1)` witness, and bivariate shared-innovation cross-covariance
  propagation (`cov[X_t, Y_t] = \phi \phi' cov[X_{t-1}, Y_{t-1}] + \mathrm{Var}(\varepsilon_t)`).
* `Papers.arxiv_2301_03085.firstDifference_linear_trend`,
  `Papers.arxiv_2301_03085.IsRandomWalk`,
  `Papers.arxiv_2301_03085.cumulativeSum`,
  `Papers.arxiv_2301_03085.isRandomWalk_cumulativeSum`,
  `Papers.arxiv_2301_03085.m1_randomWalk_firstDifference_weaklyStationary`,
  `Papers.arxiv_2301_03085.m3_randomWalk_firstDifference_heteroskedastic`,
  `Papers.arxiv_2301_03085.randomWalk_firstDifference_witness`: first-order differentiation
  detrending, canonical cumulative-sum random walks, random-walk stationarization, and persistence
  of `(M3)`-type heteroskedasticity after differentiation.
* `Papers.arxiv_2301_03085.causalDigraph`,
  `Papers.arxiv_2301_03085.grangerCausalDigraph`,
  `Papers.arxiv_2301_03085.causalDigraph_antitone_threshold`,
  `Papers.arxiv_2301_03085.causalDigraph_mono_score`,
  `Papers.arxiv_2301_03085.causalDigraph_three_node_witness`: directed causal graphs on time
  series, threshold/score monotonicity, and concrete multi-node witness.

## Source correspondence

From `granger_generalized_least_squares2.tex` (`arXiv:2301.03085v1`):

* Section 3.1, `\eqref{eq_sumulated_ts}` (lines 538--549): `simulatedCausedSeries`.
* `(M1)` (line 552): `m1GaussianMeasure`, `m1_isWhiteNoise`, `m1_isWeaklyStationary`.
* `(M2)` (lines 554--556): `m2MeanProfile`, `m2GaussianMeasure`, `m2_hasLaw`,
  `m2_not_weaklyStationary`, `m2_isLocallyJointlyStationary`,
  `m2_structuralBreak_locallyJointlyStationary`.
* `(M3)` (lines 558--559): `m3GaussianMeasure`, `m3_hasLaw`, `m3_variance_eq`,
  `m3_not_weaklyStationary`, `m3SampleCovMatrix`, `posDef_m3_sampleCovMatrix`.
* `\eqref{sim_non_causal}` `(AR1)` (lines 562--569): `arOneBivariateNonCausal_uncorrelated`,
  `arOneBivariateNonCausal_gaussian_witness`, `arOneSharedInnovation_correlated`,
  `arOneSharedInnovation_gaussian_witness`.
* `Observation \ref{obs_methods}` (lines 571--585): `observation_methods_residual_recovery`.
* Section 3.2 first-order differentiation (lines 656--661): `firstDifference_linear_trend`,
  `IsRandomWalk`, `cumulativeSum`, `isRandomWalk_cumulativeSum`,
  `m1_randomWalk_firstDifference_weaklyStationary`,
  `m3_randomWalk_firstDifference_heteroskedastic`, `randomWalk_firstDifference_witness`.
* Section 3.2 causal graphs (lines 671--689): `causalDigraph`, `grangerCausalDigraph`,
  `causalDigraph_irrefl`, `causalDigraph_antitone_threshold`, `causalDigraph_mono_score`,
  `causalDigraph_three_node_witness`.

## Formalization Notes

* In `\eqref{sim_non_causal}` (lines 567--568), both `AR(1)` equations $x_t = x_{t-1} \phi +
  \varepsilon_t$ and $y_t = y_{t-1} \phi' + \varepsilon_t$ print the same innovation symbol
  $\varepsilon_t$, though independent innovation processes $\varepsilon^{(x)}, \varepsilon^{(y)}$
  are intended for non-causality (`arOneSharedInnovation_correlated` and
  `arOneSharedInnovation_gaussian_witness`).
* In `Observation \ref{obs_methods}` (line 573), the unrestricted predictors are printed as
  "$B^k \mathbf{y}$ and $B^k \mathbf{y}$" (a typographical duplicate for $B^k \mathbf{y}$ and
  $B^k \mathbf{x}$).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2301_03085

/-! ### Independent Bi-Infinite Gaussian Coordinate Processes -/

section GaussianProcesses

/-- Product probability measure on $\mathbb{Z} \to \mathbb{R}$ with independent coordinates
$\omega_t \sim \mathcal{N}(m_t, v_t^2)$. -/
noncomputable def indepGaussianMeasure (m v : ℤ → ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun t : ℤ ↦ gaussianReal (m t) ⟨(v t) ^ 2, sq_nonneg (v t)⟩)

/-- Unfolding equation for `Papers.arxiv_2301_03085.indepGaussianMeasure`. -/
lemma indepGaussianMeasure_def (m v : ℤ → ℝ) :
    indepGaussianMeasure m v =
      Measure.infinitePi (fun t : ℤ ↦ gaussianReal (m t) ⟨(v t) ^ 2, sq_nonneg (v t)⟩) := rfl

instance instIsProbabilityMeasureIndepGaussianMeasure (m v : ℤ → ℝ) :
    IsProbabilityMeasure (indepGaussianMeasure m v) := by
  have : ∀ t : ℤ, IsProbabilityMeasure (gaussianReal (m t) ⟨(v t) ^ 2, sq_nonneg (v t)⟩) :=
    fun t ↦ instIsProbabilityMeasureGaussianReal _ _
  rw [indepGaussianMeasure_def]
  infer_instance

/-- Canonical coordinate process $X_t(\omega) = \omega_t$ on $\mathbb{Z} \to \mathbb{R}$. -/
def indepGaussianProcess (t : ℤ) (ω : ℤ → ℝ) : ℝ := ω t

/-- Unfolding equation for `Papers.arxiv_2301_03085.indepGaussianProcess`. -/
lemma indepGaussianProcess_def (t : ℤ) :
    indepGaussianProcess t = fun ω : ℤ → ℝ ↦ ω t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.indepGaussianProcess`. -/
@[simp, grind =]
lemma indepGaussianProcess_apply (t : ℤ) (ω : ℤ → ℝ) :
    indepGaussianProcess t ω = ω t := rfl

/-- Under `indepGaussianMeasure m v`, coordinate $t$ has exact law
$\mathcal{N}(m_t, v_t^2)$. -/
theorem hasLaw_indepGaussianProcess (m v : ℤ → ℝ) (t : ℤ) :
    HasLaw (indepGaussianProcess t) (gaussianReal (m t) ⟨(v t) ^ 2, sq_nonneg (v t)⟩)
      (indepGaussianMeasure m v) where
  aemeasurable := (measurable_pi_apply t).aemeasurable
  map_eq := by
    have : ∀ k : ℤ, IsProbabilityMeasure (gaussianReal (m k) ⟨(v k) ^ 2, sq_nonneg (v k)⟩) :=
      fun k ↦ instIsProbabilityMeasureGaussianReal _ _
    exact Measure.infinitePi_map_eval _ t

/-- Every coordinate of `indepGaussianProcess` belongs to
$L^2(\mathrm{indepGaussianMeasure}\ m\ v)$. -/
theorem memLp_indepGaussianProcess (m v : ℤ → ℝ) (t : ℤ) :
    MemLp (indepGaussianProcess t) 2 (indepGaussianMeasure m v) :=
  (hasLaw_indepGaussianProcess m v t).memLp (memLp_id_gaussianReal 2)

/-- Expectation of `indepGaussianProcess t` equals $m_t$. -/
theorem integral_indepGaussianProcess (m v : ℤ → ℝ) (t : ℤ) :
    ∫ ω, indepGaussianProcess t ω ∂indepGaussianMeasure m v = m t := by
  rw [(hasLaw_indepGaussianProcess m v t).integral_eq]
  exact integral_id_gaussianReal

/-- Variance of `indepGaussianProcess t` equals $v_t^2$. -/
@[simp]
theorem variance_indepGaussianProcess (m v : ℤ → ℝ) (t : ℤ) :
    Var[indepGaussianProcess t; indepGaussianMeasure m v] = (v t) ^ 2 := by
  rw [(hasLaw_indepGaussianProcess m v t).variance_eq,
    variance_id_gaussianReal (μ := m t) (v := ⟨(v t) ^ 2, sq_nonneg (v t)⟩)]
  rfl

/-- Distinct coordinates $t \neq s$ of `indepGaussianProcess` are probabilistically independent. -/
theorem indepFun_indepGaussianProcess (m v : ℤ → ℝ) {t s : ℤ} (hts : t ≠ s) :
    IndepFun (indepGaussianProcess t) (indepGaussianProcess s) (indepGaussianMeasure m v) := by
  have : ∀ k : ℤ, IsProbabilityMeasure (gaussianReal (m k) ⟨(v k) ^ 2, sq_nonneg (v k)⟩) :=
    fun k ↦ instIsProbabilityMeasureGaussianReal _ _
  have hi := iIndepFun_infinitePi
    (P := fun k : ℤ ↦ gaussianReal (m k) ⟨(v k) ^ 2, sq_nonneg (v k)⟩)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  exact hi.indepFun hts

/-- Distinct coordinates $t \neq s$ of `indepGaussianProcess` have zero covariance. -/
theorem cov_indepGaussianProcess_eq_zero (m v : ℤ → ℝ) {t s : ℤ} (hts : t ≠ s) :
    cov[indepGaussianProcess t, indepGaussianProcess s; indepGaussianMeasure m v] = 0 :=
  (indepFun_indepGaussianProcess m v hts).covariance_eq_zero
    (memLp_indepGaussianProcess m v t) (memLp_indepGaussianProcess m v s)

end GaussianProcesses

/-! ### Section 3.1: Simulated Causal Series and Regimes `(M1)`, `(M2)`, `(M3)` -/

section SimulatedDataset

/-- Synthetic caused time series (`\eqref{eq_sumulated_ts}`, line 544):
$$y_t = \sum_{k = 1}^L x_{t - k} \beta_k + \varepsilon_t.$$ -/
def simulatedCausedSeries (x : ℤ → ℝ) (L : ℕ) (β : Fin L → ℝ) (ε : ℤ → ℝ) (t : ℤ) : ℝ :=
  (∑ k : Fin L, x (t - (k.val + 1 : ℤ)) * β k) + ε t

/-- Unfolding equation for `Papers.arxiv_2301_03085.simulatedCausedSeries`. -/
lemma simulatedCausedSeries_def (x : ℤ → ℝ) (L : ℕ) (β : Fin L → ℝ) (ε : ℤ → ℝ) :
    simulatedCausedSeries x L β ε =
      fun t : ℤ ↦ (∑ k : Fin L, x (t - (k.val + 1 : ℤ)) * β k) + ε t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.simulatedCausedSeries`. -/
@[simp, grind =]
lemma simulatedCausedSeries_apply (x : ℤ → ℝ) (L : ℕ) (β : Fin L → ℝ) (ε : ℤ → ℝ) (t : ℤ) :
    simulatedCausedSeries x L β ε t = (∑ k : Fin L, x (t - (k.val + 1 : ℤ)) * β k) + ε t := rfl

/-- **Regime `(M1)` measure** (, line 552): stationary Gaussian white noise
$\varepsilon_t \sim \mathcal{N}(0, \sigma^2)$. -/
noncomputable def m1GaussianMeasure (σ : ℝ) : Measure (ℤ → ℝ) :=
  indepGaussianMeasure (fun _ ↦ 0) (fun _ ↦ σ)

/-- Unfolding equation for `Papers.arxiv_2301_03085.m1GaussianMeasure`. -/
lemma m1GaussianMeasure_def (σ : ℝ) :
    m1GaussianMeasure σ = indepGaussianMeasure (fun _ ↦ 0) (fun _ ↦ σ) := rfl

instance instIsProbabilityMeasureM1GaussianMeasure (σ : ℝ) :
    IsProbabilityMeasure (m1GaussianMeasure σ) :=
  instIsProbabilityMeasureIndepGaussianMeasure _ _

/-- Under `(M1)`, `indepGaussianProcess` is centered white noise with variance $\sigma^2$. -/
theorem m1_isWhiteNoise (σ : ℝ) :
    IsWhiteNoise indepGaussianProcess (σ ^ 2) (m1GaussianMeasure σ) :=
  ⟨fun t ↦ memLp_indepGaussianProcess _ _ t,
   fun t ↦ integral_indepGaussianProcess _ _ t,
   fun t ↦ variance_indepGaussianProcess _ _ t,
   fun _ _ hts ↦ cov_indepGaussianProcess_eq_zero _ _ hts⟩

/-- Under `(M1)`, `indepGaussianProcess` is globally weakly stationary. -/
theorem m1_isWeaklyStationary (σ : ℝ) :
    IsWeaklyStationary indepGaussianProcess (m1GaussianMeasure σ) :=
  (m1_isWhiteNoise σ).isWeaklyStationary

/-- Step-mean profile $\mu_t$ for regime `(M2)` (, lines 554--556):
$\mu_t = 0$ for $t \le t_b$ and $\mu_t = \mu$ for $t > t_b$. -/
def m2MeanProfile (μ : ℝ) (t_b t : ℤ) : ℝ :=
  μ * structuralBreakIndicator t_b t

/-- Unfolding equation for `Papers.arxiv_2301_03085.m2MeanProfile`. -/
lemma m2MeanProfile_def (μ : ℝ) (t_b : ℤ) :
    m2MeanProfile μ t_b = fun t : ℤ ↦ μ * structuralBreakIndicator t_b t := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.m2MeanProfile`: equals $0$ for $t \le t_b$
and $\mu$ for $t > t_b$. -/
lemma m2MeanProfile_apply (μ : ℝ) (t_b t : ℤ) :
    m2MeanProfile μ t_b t = if t ≤ t_b then 0 else μ := by
  dsimp only [m2MeanProfile]
  rw [structuralBreakIndicator_apply]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

/-- **Regime `(M2)` measure** (, lines 554--556): Gaussian innovations with
structural break $\varepsilon_t \sim \mathcal{N}(\mu_t, \sigma^2)$. -/
noncomputable def m2GaussianMeasure (μ σ : ℝ) (t_b : ℤ) : Measure (ℤ → ℝ) :=
  indepGaussianMeasure (m2MeanProfile μ t_b) (fun _ ↦ σ)

/-- Unfolding equation for `Papers.arxiv_2301_03085.m2GaussianMeasure`. -/
lemma m2GaussianMeasure_def (μ σ : ℝ) (t_b : ℤ) :
    m2GaussianMeasure μ σ t_b = indepGaussianMeasure (m2MeanProfile μ t_b) (fun _ ↦ σ) := rfl

/-- Under `(M2)`, coordinate $t$ has law $\mathcal{N}(\mu_t, \sigma^2)$ with $\mu_t = 0$ for
$t \le t_b$ and $\mu_t = \mu$ for $t > t_b$. -/
theorem m2_hasLaw (μ σ : ℝ) (t_b t : ℤ) :
    HasLaw (indepGaussianProcess t)
      (gaussianReal (if t ≤ t_b then 0 else μ) ⟨σ ^ 2, sq_nonneg σ⟩)
      (m2GaussianMeasure μ σ t_b) := by
  simpa only [m2GaussianMeasure_def, m2MeanProfile_apply] using
    hasLaw_indepGaussianProcess (m2MeanProfile μ t_b) (fun _ ↦ σ) t

/-- Under `(M2)` with nonzero mean shift $\mu \neq 0$, `indepGaussianProcess` fails global weak
stationarity because
$\mathbb{E}[\varepsilon_{t_b}] = 0 \neq \mu = \mathbb{E}[\varepsilon_{t_b + 1}]$. -/
theorem m2_not_weaklyStationary {μ : ℝ} (hμ : μ ≠ 0) (σ : ℝ) (t_b : ℤ) :
    ¬ IsWeaklyStationary indepGaussianProcess (m2GaussianMeasure μ σ t_b) := by
  intro hws
  have heq := (hws.integral_eq (t_b + 1)).trans (hws.integral_eq t_b).symm
  rw [m2GaussianMeasure_def, integral_indepGaussianProcess, integral_indepGaussianProcess,
    m2MeanProfile_apply, m2MeanProfile_apply] at heq
  simp only [show ¬ (t_b + 1 ≤ t_b) by omega, ↓reduceIte, le_refl] at heq
  exact hμ heq

/-- Directly under the `(M2)` Gaussian measure `m2GaussianMeasure μ σ t_b`, the coordinate
process `indepGaussianProcess` is locally jointly-stationary on $[0, \infty)$ with single break
point $t_b + 1$. -/
theorem m2_isLocallyJointlyStationary (μ σ : ℝ) (t_b : ℤ) :
    IsLocallyJointlyStationary indepGaussianProcess (m2GaussianMeasure μ σ t_b)
      (Set.Ici 0) (fun _ : Fin 1 ↦ t_b + 1) := by
  rw [isLocallyJointlyStationary_iff]
  refine ⟨fun i j hij ↦ by omega, fun j k ↦ ?_⟩
  have hmean : ∀ l : Fin 2, ∀ t ∈ piecewiseRegime (Set.Ici 0) (fun _ : Fin 1 ↦ t_b + 1) l,
      ∫ ω, indepGaussianProcess t ω ∂m2GaussianMeasure μ σ t_b = if l = 0 then 0 else μ := by
    intro l t ht
    rw [mem_piecewiseRegime_iff] at ht
    rw [m2GaussianMeasure_def, integral_indepGaussianProcess, m2MeanProfile_apply]
    fin_cases l
    · have hlt : t < t_b + 1 := ht.2.2 (by decide)
      simp [show t ≤ t_b by omega]
    · have hge : t_b + 1 ≤ t := ht.2.1 (by decide)
      simp [show ¬ (t ≤ t_b) by omega]
  have hcov : ∀ u v : ℤ,
      cov[indepGaussianProcess u, indepGaussianProcess v; m2GaussianMeasure μ σ t_b] =
        if u = v then σ ^ 2 else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [m2GaussianMeasure_def,
        covariance_self (memLp_indepGaussianProcess _ _ _).aemeasurable,
        variance_indepGaussianProcess, ite_eq_left rfl]
    · rw [m2GaussianMeasure_def, cov_indepGaussianProcess_eq_zero _ _ huv, ite_eq_right huv]
  rw [isJointlyWeaklyStationary_iff]
  refine ⟨fun t _ ↦ memLp_indepGaussianProcess _ _ t,
    fun s _ ↦ memLp_indepGaussianProcess _ _ s,
    fun t₁ ht₁ t₂ ht₂ ↦ (hmean j t₁ ht₁).trans (hmean j t₂ ht₂).symm,
    fun s₁ hs₁ s₂ hs₂ ↦ (hmean k s₁ hs₁).trans (hmean k s₂ hs₂).symm,
    fun t s h _ _ _ _ ↦ ?_⟩
  rw [hcov, hcov]
  simp only [add_left_inj]

/-- Furthermore, viewing `(M2)` as `structuralBreakProcess 0 μ t_b indepGaussianProcess` over the
stationary Gaussian white-noise measure `m1GaussianMeasure σ` yields a locally jointly-stationary
process on $[0, \infty)$ with break $t_b + 1$. -/
theorem m2_structuralBreak_locallyJointlyStationary (μ σ : ℝ) (t_b : ℤ) :
    IsLocallyJointlyStationary (structuralBreakProcess 0 μ t_b indepGaussianProcess)
      (m1GaussianMeasure σ) (Set.Ici 0) (fun _ : Fin 1 ↦ t_b + 1) :=
  isLocallyJointlyStationary_structuralBreakProcess 0 μ t_b
    (m1_isWeaklyStationary σ) (Set.Ici 0)

/-- **Regime `(M3)` measure** (, lines 558--559): non-stationary
heteroskedastic Gaussian innovations $\varepsilon_t \sim \mathcal{N}(0, (t \cdot \sigma)^2)$. -/
noncomputable def m3GaussianMeasure (σ : ℝ) : Measure (ℤ → ℝ) :=
  indepGaussianMeasure (fun _ ↦ 0) (fun t ↦ (t : ℝ) * σ)

/-- Unfolding equation for `Papers.arxiv_2301_03085.m3GaussianMeasure`. -/
lemma m3GaussianMeasure_def (σ : ℝ) :
    m3GaussianMeasure σ = indepGaussianMeasure (fun _ ↦ 0) (fun t ↦ (t : ℝ) * σ) := rfl

/-- Under `(M3)`, coordinate $t$ has exact law $\mathcal{N}(0, (t \cdot \sigma)^2)$. -/
theorem m3_hasLaw (σ : ℝ) (t : ℤ) :
    HasLaw (indepGaussianProcess t)
      (gaussianReal 0 ⟨((t : ℝ) * σ) ^ 2, sq_nonneg ((t : ℝ) * σ)⟩)
      (m3GaussianMeasure σ) :=
  hasLaw_indepGaussianProcess (fun _ ↦ 0) (fun s ↦ (s : ℝ) * σ) t

/-- Under `(M3)`, the variance at time $t$ equals $(t \cdot \sigma)^2$. -/
@[simp]
theorem m3_variance_eq (σ : ℝ) (t : ℤ) :
    Var[indepGaussianProcess t; m3GaussianMeasure σ] = ((t : ℝ) * σ) ^ 2 :=
  variance_indepGaussianProcess (fun _ ↦ 0) (fun s ↦ (s : ℝ) * σ) t

/-- Under `(M3)` with $\sigma \neq 0$, homoscedasticity `(P4)` fails ($\mathrm{Var}(\varepsilon_1)
= \sigma^2 \neq 4 \sigma^2 = \mathrm{Var}(\varepsilon_2)$) and `indepGaussianProcess` is not
weakly stationary. -/
theorem m3_not_weaklyStationary {σ : ℝ} (hσ : σ ≠ 0) :
    Var[indepGaussianProcess 1; m3GaussianMeasure σ] ≠
      Var[indepGaussianProcess 2; m3GaussianMeasure σ] ∧
      ¬ IsWeaklyStationary indepGaussianProcess (m3GaussianMeasure σ) := by
  have hvar : Var[indepGaussianProcess 1; m3GaussianMeasure σ] ≠
      Var[indepGaussianProcess 2; m3GaussianMeasure σ] := by
    rw [m3_variance_eq, m3_variance_eq]
    intro heq
    have hsq : σ ^ 2 = 0 := by
      push_cast at heq
      linarith
    exact hσ (sq_eq_zero_iff.mp hsq)
  refine ⟨hvar, fun hws ↦ hvar ?_⟩
  rw [← hws.autocovariance_zero_eq_variance 1, hws.autocovariance_zero_eq_variance 2]

/-- Population covariance matrix $\Omega_{i, j} = \mathrm{Cov}(\varepsilon_{t_0 + i},
\varepsilon_{t_0 + j})$ of `(M3)` on the window $t_0, \dots, t_0 + N - 1$:
$\Omega = \mathrm{diag}\bigl(((t_0 + i) \sigma)^2\bigr)_{i \in \mathrm{Fin}\, N}$. -/
noncomputable def m3SampleCovMatrix (σ : ℝ) (t₀ : ℤ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ (((t₀ + (i : ℤ) : ℤ) : ℝ) * σ) ^ 2

/-- Unfolding equation for `Papers.arxiv_2301_03085.m3SampleCovMatrix`. -/
lemma m3SampleCovMatrix_def (σ : ℝ) (t₀ : ℤ) (N : ℕ) :
    m3SampleCovMatrix σ t₀ N =
      Matrix.diagonal fun i : Fin N ↦ (((t₀ + (i : ℤ) : ℤ) : ℝ) * σ) ^ 2 := rfl

/-- Entrywise identity between `m3SampleCovMatrix` and the population covariances under
`m3GaussianMeasure σ`. -/
theorem m3SampleCovMatrix_eq_cov (σ : ℝ) (t₀ : ℤ) (N : ℕ) (i j : Fin N) :
    m3SampleCovMatrix σ t₀ N i j =
      cov[indepGaussianProcess (t₀ + (i : ℤ)), indepGaussianProcess (t₀ + (j : ℤ));
        m3GaussianMeasure σ] := by
  rw [m3SampleCovMatrix_def, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    rw [m3GaussianMeasure_def,
      covariance_self (memLp_indepGaussianProcess _ _ _).aemeasurable,
      variance_indepGaussianProcess]
  · have hne : t₀ + (i : ℤ) ≠ t₀ + (j : ℤ) := fun h ↦ hij (Fin.ext (by omega))
    exact (cov_indepGaussianProcess_eq_zero _ _ hne).symm

/-- For positive starting time $1 \le t_0$ and $\sigma \neq 0$, the `(M3)` covariance matrix
`m3SampleCovMatrix σ t₀ N` is strictly positive definite (`PosDef`). -/
theorem posDef_m3_sampleCovMatrix {σ : ℝ} (hσ : σ ≠ 0) {t₀ : ℤ} (ht₀ : 1 ≤ t₀) (N : ℕ) :
    (m3SampleCovMatrix σ t₀ N).PosDef := by
  rw [m3SampleCovMatrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ sq_pos_of_ne_zero (mul_ne_zero ?_ hσ)
  exact Int.cast_ne_zero.mpr (by omega)

/-! ### Non-Causal `AR(1)` (`\eqref{sim_non_causal}`) and `Observation \ref{obs_methods}` -/

/-- **Non-causal bivariate `AR(1)` (`\eqref{sim_non_causal}`, lines 566--569)**: when two
$L^2(\mu)$ processes $X, Y$ have mutually uncorrelated values ($\forall t, s,\,
\mathrm{Cov}_\mu(X_t, Y_s) = 0$) and $Y_t = \phi' Y_{t - 1} + \varepsilon^{(y)}_t$ has
innovations orthogonal to past $Y$-states, every lagged predictor $B^k X_t$ has zero covariance
with $Y_t$ and the population `AR(1)` projection of $Y_t$ onto $(1, B^1 Y_t, \dots, B^p Y_t,
B^1 X_t, \dots, B^p X_t)$ ($p \ge 1$) satisfies the Granger non-causality null $R \theta = 0$
with residual $\varepsilon^{(y)}_t$ orthogonal to all lagged-$X$ and lagged-$Y$ regressors. -/
theorem arOneBivariateNonCausal_uncorrelated
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y εY : ℤ → Ω → ℝ} {φ' : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hY : IsWeaklyStationary Y μ)
    (hX_L2 : ∀ t : ℤ, MemLp (X t) 2 μ)
    (hY_ar : ∀ t : ℤ, Y t =ᵐ[μ] fun ω ↦ φ' * Y (t - 1) ω + εY t ω)
    (hεY_cov : ∀ t s : ℤ, s < t → cov[εY t, Y s; μ] = 0)
    (hXY_uncorr : ∀ t s : ℤ, cov[X t, Y s; μ] = 0) :
    let θ : Fin (1 + p + p) → ℝ := fun j ↦
      if j.val = 0 then (1 - φ') * ∫ ω, Y 0 ω ∂μ
      else if j.val = 1 then φ'
      else 0
    (∀ t : ℤ, ∀ k : ℕ, cov[Y t, fun ω ↦ backshift k (fun s ↦ X s ω) t; μ] = 0) ∧
      grangerRestrictionMatrix p *ᵥ θ = 0 ∧
      (∀ t : ℤ, ∀ ω : Ω,
        Y t ω - (θ 0 +
          (∑ k : Fin p, θ ⟨1 + k.val, by omega⟩ * Y (t - (k.val + 1 : ℤ)) ω) +
          (∑ k : Fin p, θ ⟨1 + p + k.val, by omega⟩ * X (t - (k.val + 1 : ℤ)) ω)) =
        Y t ω - ((1 - φ') * ∫ ω', Y 0 ω' ∂μ + φ' * Y (t - 1) ω)) ∧
      (∀ t : ℤ, ∀ k : Fin p,
        cov[εY t, Y (t - (k.val + 1 : ℤ)); μ] = 0 ∧
          cov[εY t, X (t - (k.val + 1 : ℤ)); μ] = 0) := by
  intro θ
  have hRθ : grangerRestrictionMatrix p *ᵥ θ = 0 := by
    rw [grangerRestrictionMatrix_mulVec_eq_zero_iff]
    intro q
    simp only [θ]
    rw [ite_eq_right (by omega : ¬ (1 + p + q.val = 0)),
      ite_eq_right (by omega : ¬ (1 + p + q.val = 1))]
  have hlin : ∀ t : ℤ, ∀ ω : Ω,
      Y t ω - (θ 0 +
        (∑ k : Fin p, θ ⟨1 + k.val, by omega⟩ * Y (t - (k.val + 1 : ℤ)) ω) +
        (∑ k : Fin p, θ ⟨1 + p + k.val, by omega⟩ * X (t - (k.val + 1 : ℤ)) ω)) =
      Y t ω - ((1 - φ') * ∫ ω', Y 0 ω' ∂μ + φ' * Y (t - 1) ω) := by
    intro t ω
    have hθ0 : θ 0 = (1 - φ') * ∫ ω', Y 0 ω' ∂μ := by simp [θ]
    let k₀ : Fin p := ⟨0, by omega⟩
    have hsumY : (∑ k : Fin p, θ ⟨1 + k.val, by omega⟩ * Y (t - (k.val + 1 : ℤ)) ω) =
        φ' * Y (t - 1) ω := by
      rw [Finset.sum_eq_single k₀]
      · simp [θ, k₀]
      · intro k _ hk
        have hk_ne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [θ, hk_ne]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    have hsumX : (∑ k : Fin p, θ ⟨1 + p + k.val, by omega⟩ * X (t - (k.val + 1 : ℤ)) ω) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [θ]
      rw [ite_eq_right (by omega : ¬ (1 + p + k.val = 0)),
        ite_eq_right (by omega : ¬ (1 + p + k.val = 1)), zero_mul]
    rw [hθ0, hsumY, hsumX, add_zero]
  have horth : ∀ t : ℤ, ∀ k : Fin p,
      cov[εY t, Y (t - (k.val + 1 : ℤ)); μ] = 0 ∧
        cov[εY t, X (t - (k.val + 1 : ℤ)); μ] = 0 := by
    intro t k
    refine ⟨hεY_cov t (t - (k.val + 1 : ℤ)) (by omega), ?_⟩
    have hsub : (fun ω ↦ Y t ω - φ' * Y (t - 1) ω) =ᵐ[μ] εY t := by
      filter_upwards [hY_ar t] with ω hω
      linarith
    have hcov_congr : cov[εY t, X (t - (k.val + 1 : ℤ)); μ] =
        cov[fun ω ↦ Y t ω - φ' * Y (t - 1) ω, X (t - (k.val + 1 : ℤ)); μ] := by
      simp only [covariance, integral_congr_ae hsub.symm]
      refine integral_congr_ae ?_
      filter_upwards [hsub] with ω hω
      rw [hω]
    have hsub_eq : (fun ω ↦ Y t ω - φ' * Y (t - 1) ω) =
        Y t + fun ω ↦ (-φ') * Y (t - 1) ω := by
      funext ω
      simp [sub_eq_add_neg]
    rw [hcov_congr, hsub_eq,
      covariance_add_left (hY.memLp t) ((hY.memLp (t - 1)).const_mul (-φ')) (hX_L2 _),
      covariance_const_mul_left,
      covariance_comm (Y t), hXY_uncorr,
      covariance_comm (Y (t - 1)), hXY_uncorr]
    ring
  refine ⟨fun t k ↦ ?_, hRθ, hlin, horth⟩
  simp only [backshift_apply]
  rw [covariance_comm]
  exact hXY_uncorr (t - (k : ℤ)) t

/-- Clarification of the shared-symbol notation in `\eqref{sim_non_causal}` (lines 567--568):
if two $L^2(\mu)$ `AR(1)` processes $X_t = \phi X_{t-1} + \varepsilon_t$ and
$Y_t = \phi' Y_{t-1} + \varepsilon_t$ share the same innovation sequence $\varepsilon_t$
orthogonal to past states $X_{t-1}$ and $Y_{t-1}$, then
$$\mathrm{Cov}_\mu(X_t, Y_t) = \phi \phi' \, \mathrm{Cov}_\mu(X_{t-1}, Y_{t-1}) +
\mathrm{Var}_\mu(\varepsilon_t).$$
In particular, whenever $\phi = 0$ or $\phi' = 0$ (or
$0 \le \phi \phi' \mathrm{Cov}_\mu(X_{t-1}, Y_{t-1})$) and $\mathrm{Var}_\mu(\varepsilon_t) > 0$,
$\mathrm{Cov}_\mu(X_t, Y_t) > 0$. -/
theorem arOneSharedInnovation_correlated
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y ε : ℤ → Ω → ℝ} {φ φ' : ℝ}
    (hX_L2 : ∀ t : ℤ, MemLp (X t) 2 μ) (hY_L2 : ∀ t : ℤ, MemLp (Y t) 2 μ)
    (hε_L2 : ∀ t : ℤ, MemLp (ε t) 2 μ)
    (hX_ar : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ * X (t - 1) ω + ε t ω)
    (hY_ar : ∀ t : ℤ, Y t =ᵐ[μ] fun ω ↦ φ' * Y (t - 1) ω + ε t ω)
    (hεX : ∀ t : ℤ, cov[ε t, X (t - 1); μ] = 0)
    (hεY : ∀ t : ℤ, cov[ε t, Y (t - 1); μ] = 0) (t : ℤ) :
    cov[X t, Y t; μ] = φ * φ' * cov[X (t - 1), Y (t - 1); μ] + Var[ε t; μ] ∧
      ((φ = 0 ∨ φ' = 0) → cov[X t, Y t; μ] = Var[ε t; μ]) ∧
      (0 ≤ φ * φ' * cov[X (t - 1), Y (t - 1); μ] → 0 < Var[ε t; μ] → 0 < cov[X t, Y t; μ]) := by
  have hcov_congr :
      cov[X t, Y t; μ] =
        cov[fun ω ↦ φ * X (t - 1) ω + ε t ω, fun ω ↦ φ' * Y (t - 1) ω + ε t ω; μ] := by
    have hX := hX_ar t
    have hY := hY_ar t
    simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
    refine integral_congr_ae ?_
    filter_upwards [hX, hY] with ω hωX hωY
    rw [hωX, hωY]
  have hX_rhs : (fun ω ↦ φ * X (t - 1) ω + ε t ω) =
      (fun ω ↦ φ * X (t - 1) ω) + ε t := rfl
  have hY_rhs : (fun ω ↦ φ' * Y (t - 1) ω + ε t ω) =
      (fun ω ↦ φ' * Y (t - 1) ω) + ε t := rfl
  have hX1_L2 : MemLp (fun ω ↦ φ * X (t - 1) ω) 2 μ := (hX_L2 (t - 1)).const_mul φ
  have hY1_L2 : MemLp (fun ω ↦ φ' * Y (t - 1) ω) 2 μ := (hY_L2 (t - 1)).const_mul φ'
  have hcov_eq : cov[X t, Y t; μ] =
      φ * φ' * cov[X (t - 1), Y (t - 1); μ] + Var[ε t; μ] := by
    rw [hcov_congr, hX_rhs, hY_rhs,
      covariance_add_left hX1_L2 (hε_L2 t) (hY1_L2.add (hε_L2 t)),
      covariance_add_right hX1_L2 hY1_L2 (hε_L2 t),
      covariance_add_right (hε_L2 t) hY1_L2 (hε_L2 t),
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_comm (X (t - 1)) (ε t), hεX t, hεY t,
      covariance_self (hε_L2 t).aemeasurable]
    ring
  refine ⟨hcov_eq, fun hφ ↦ ?_, fun hnonneg hvar ↦ ?_⟩
  · rcases hφ with rfl | rfl <;> rw [hcov_eq] <;> ring
  · linarith

/-- **Concrete Gaussian witness for shared-innovation correlation**: on `stdGaussianSeqMeasure`,
`X = ar1GaussianProcess (1 / 2)` and `Y = ar1GaussianProcess 0` share the standard Gaussian
white-noise innovation $\varepsilon_t(\omega) = \omega_t$ and satisfy every hypothesis of
`arOneSharedInnovation_correlated` with exact unit covariance $\mathrm{Cov}(X_t, Y_t) = 1 > 0$.
-/
theorem arOneSharedInnovation_gaussian_witness (t : ℤ) :
    let μ := stdGaussianSeqMeasure
    let X : ℤ → (ℤ → ℝ) → ℝ := ar1GaussianProcess (1 / 2)
    let Y : ℤ → (ℤ → ℝ) → ℝ := ar1GaussianProcess 0
    let ε : ℤ → (ℤ → ℝ) → ℝ := fun s ω ↦ ω s
    (∀ s : ℤ, MemLp (X s) 2 μ) ∧
      (∀ s : ℤ, MemLp (Y s) 2 μ) ∧
      (∀ s : ℤ, MemLp (ε s) 2 μ) ∧
      (∀ s : ℤ, X s =ᵐ[μ] fun ω ↦ (1 / 2 : ℝ) * X (s - 1) ω + ε s ω) ∧
      (∀ s : ℤ, Y s =ᵐ[μ] fun ω ↦ (0 : ℝ) * Y (s - 1) ω + ε s ω) ∧
      (∀ s : ℤ, cov[ε s, X (s - 1); μ] = 0) ∧
      (∀ s : ℤ, cov[ε s, Y (s - 1); μ] = 0) ∧
      Var[ε t; μ] = 1 ∧
      cov[X t, Y t; μ] = 1 := by
  intro μ X Y ε
  have hlamX : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hlamY : |(0 : ℝ)| < 1 := by norm_num
  have hX_L2 : ∀ s : ℤ, MemLp (X s) 2 μ := memLp_two_ar1GaussianProcess hlamX
  have hY_L2 : ∀ s : ℤ, MemLp (Y s) 2 μ := memLp_two_ar1GaussianProcess hlamY
  have hε_law : ∀ s : ℤ, HasLaw (ε s) (gaussianReal 0 1) μ := fun s ↦
    ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  have hε_L2 : ∀ s : ℤ, MemLp (ε s) 2 μ := fun s ↦
    (hε_law s).memLp (memLp_id_gaussianReal 2)
  have hX_ar : ∀ s : ℤ, X s =ᵐ[μ] fun ω ↦ (1 / 2 : ℝ) * X (s - 1) ω + ε s ω := fun s ↦ by
    have hrec := ar1GaussianProcess_succ_ae hlamX (s - 1)
    rwa [sub_add_cancel] at hrec
  have hY_ar : ∀ s : ℤ, Y s =ᵐ[μ] fun ω ↦ (0 : ℝ) * Y (s - 1) ω + ε s ω := fun s ↦ by
    have hrec := ar1GaussianProcess_succ_ae hlamY (s - 1)
    rwa [sub_add_cancel] at hrec
  have hind_cov : ∀ {lam : ℝ}, |lam| < 1 → ∀ s : ℤ,
      cov[ε s, ar1GaussianProcess lam (s - 1); μ] = 0 := fun {lam} hlam s ↦ by
    have hind_fil :=
      indep_innovationFiltration_futureInnovationFiltration (fun _ : ℤ ↦ gaussianReal 0 1)
        (s - 1)
    have hm_past : Measurable[innovationFiltration ℝ (s - 1)] (ar1GaussianProcess lam (s - 1)) :=
      measurable_innovationFiltration_ar1GaussianProcess lam (s - 1)
    have hm_fut : Measurable[futureInnovationFiltration ℝ (s - 1)] (ε s) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun k (ω' : ℤ → ℝ) ↦ ω' k) (S := Set.Ioi (s - 1))
        (Set.mem_Ioi.mpr (by omega : s - 1 < s))
    have hind_fun : IndepFun (ε s) (ar1GaussianProcess lam (s - 1)) μ :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_fil.symm hm_fut.comap_le)
        hm_past.comap_le
    exact hind_fun.covariance_eq_zero (hε_L2 s) (memLp_two_ar1GaussianProcess hlam (s - 1))
  have hεX : ∀ s : ℤ, cov[ε s, X (s - 1); μ] = 0 := hind_cov hlamX
  have hεY : ∀ s : ℤ, cov[ε s, Y (s - 1); μ] = 0 := hind_cov hlamY
  have hvar : Var[ε t; μ] = 1 := by
    rw [(hε_law t).variance_eq, variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)]
    rfl
  have hcov_one : cov[X t, Y t; μ] = 1 := by
    have hcorr :=
      (arOneSharedInnovation_correlated hX_L2 hY_L2 hε_L2 hX_ar hY_ar hεX hεY t).2.1
        (Or.inr rfl)
    rw [hcorr, hvar]
  exact ⟨hX_L2, hY_L2, hε_L2, hX_ar, hY_ar, hεX, hεY, hvar, hcov_one⟩

/-- **Concrete non-vacuity witness for non-causal bivariate `AR(1)` (`\eqref{sim_non_causal}`)**:
on the product space $(\mathbb{Z} \to \mathbb{R}) \times (\mathbb{Z} \to \mathbb{R})$ equipped with
$\mu = \mathrm{stdGaussianSeqMeasure} \otimes \mathrm{stdGaussianSeqMeasure}$, two independent
stationary causal Gaussian `AR(1)` processes $X_t(\omega) = \sum_{j \ge 0} (1/2)^j
\omega_{1, t - j}$ and $Y_t(\omega) = \sum_{j \ge 0} (1/3)^j \omega_{2, t - j}$ driven by
independent standard Gaussian white-noise innovations $\varepsilon^{(y)}_t(\omega) = \omega_{2, t}$
unconditionally satisfy every hypothesis of `arOneBivariateNonCausal_uncorrelated`. -/
theorem arOneBivariateNonCausal_gaussian_witness :
    let μ : Measure ((ℤ → ℝ) × (ℤ → ℝ)) := stdGaussianSeqMeasure.prod stdGaussianSeqMeasure
    let X : ℤ → ((ℤ → ℝ) × (ℤ → ℝ)) → ℝ := fun t ω ↦ ar1GaussianProcess (1 / 2) t ω.1
    let Y : ℤ → ((ℤ → ℝ) × (ℤ → ℝ)) → ℝ := fun t ω ↦ ar1GaussianProcess (1 / 3) t ω.2
    let εY : ℤ → ((ℤ → ℝ) × (ℤ → ℝ)) → ℝ := fun t ω ↦ ω.2 t
    IsWeaklyStationary Y μ ∧
      (∀ t : ℤ, MemLp (X t) 2 μ) ∧
      (∀ t : ℤ, Y t =ᵐ[μ] fun ω ↦ (1 / 3 : ℝ) * Y (t - 1) ω + εY t ω) ∧
      (∀ t s : ℤ, s < t → cov[εY t, Y s; μ] = 0) ∧
      (∀ t s : ℤ, cov[X t, Y s; μ] = 0) := by
  intro μ X Y εY
  have hfst : MeasurePreserving Prod.fst μ stdGaussianSeqMeasure :=
    MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd μ stdGaussianSeqMeasure :=
    MeasureTheory.measurePreserving_snd
  have hlamX : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hlamY : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hX_mem : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦
    (memLp_two_ar1GaussianProcess hlamX t).comp_measurePreserving hfst
  have hY_mem : ∀ t : ℤ, MemLp (Y t) 2 μ := fun t ↦
    (memLp_two_ar1GaussianProcess hlamY t).comp_measurePreserving hsnd
  have hεY_base : ∀ t : ℤ, MemLp (fun ω' : ℤ → ℝ ↦ ω' t) 2 stdGaussianSeqMeasure := fun t ↦ by
    have hlaw : HasLaw (fun ω' : ℤ → ℝ ↦ ω' t) (gaussianReal 0 1) stdGaussianSeqMeasure :=
      ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩
    exact hlaw.memLp (memLp_id_gaussianReal 2)
  have hY_ws : IsWeaklyStationary Y μ := by
    rw [isWeaklyStationary_iff]
    refine ⟨hY_mem, fun t ↦ ?_, fun t s ↦ ?_⟩
    · have hint : ∀ u : ℤ, ∫ ω, Y u ω ∂μ =
          ∫ ω', ar1GaussianProcess (1 / 3) u ω' ∂stdGaussianSeqMeasure := fun u ↦ by
        rw [← hsnd.map_eq,
          integral_map hsnd.aemeasurable
            (measurable_ar1GaussianProcess (1 / 3) u).aestronglyMeasurable]
      rw [hint t, hint 0, integral_ar1GaussianProcess_eq_zero hlamY t,
        integral_ar1GaussianProcess_eq_zero hlamY 0]
    · have hcovY : ∀ u v : ℤ, cov[Y u, Y v; μ] =
          cov[ar1GaussianProcess (1 / 3) u, ar1GaussianProcess (1 / 3) v;
            stdGaussianSeqMeasure] := fun u v ↦ by
        rw [← hsnd.map_eq,
          covariance_map (measurable_ar1GaussianProcess (1 / 3) u).aestronglyMeasurable
            (measurable_ar1GaussianProcess (1 / 3) v).aestronglyMeasurable hsnd.aemeasurable]
        rfl
      rw [hcovY, hcovY]
      exact (isWeaklyStationary_ar1GaussianProcess hlamY).2.2 t s
  have hY_rec : ∀ t : ℤ, Y t =ᵐ[μ] fun ω ↦ (1 / 3 : ℝ) * Y (t - 1) ω + εY t ω := fun t ↦ by
    have hrec := ar1GaussianProcess_succ_ae hlamY (t - 1)
    rw [sub_add_cancel] at hrec
    exact QuasiMeasurePreserving.ae_eq_comp hsnd.quasiMeasurePreserving hrec
  have hεY_orth : ∀ t s : ℤ, s < t → cov[εY t, Y s; μ] = 0 := fun t s hst ↦ by
    have hcov_map : cov[εY t, Y s; μ] =
        cov[fun ω' : ℤ → ℝ ↦ ω' t, ar1GaussianProcess (1 / 3) s; stdGaussianSeqMeasure] := by
      rw [← hsnd.map_eq,
        covariance_map (measurable_pi_apply t).aestronglyMeasurable
          (measurable_ar1GaussianProcess (1 / 3) s).aestronglyMeasurable hsnd.aemeasurable]
      rfl
    rw [hcov_map]
    have hind_fil :=
      indep_innovationFiltration_futureInnovationFiltration (fun _ : ℤ ↦ gaussianReal 0 1) s
    have hm_past : Measurable[innovationFiltration ℝ s] (ar1GaussianProcess (1 / 3) s) :=
      measurable_innovationFiltration_ar1GaussianProcess (1 / 3) s
    have hm_fut : Measurable[futureInnovationFiltration ℝ s] (fun ω' : ℤ → ℝ ↦ ω' t) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun k (ω' : ℤ → ℝ) ↦ ω' k) (S := Set.Ioi s) (Set.mem_Ioi.mpr hst)
    have hind_fun : IndepFun (fun ω' : ℤ → ℝ ↦ ω' t) (ar1GaussianProcess (1 / 3) s)
        stdGaussianSeqMeasure :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_fil.symm hm_fut.comap_le)
        hm_past.comap_le
    exact hind_fun.covariance_eq_zero (hεY_base t) (memLp_two_ar1GaussianProcess hlamY s)
  have hind_pair : IndepFun (Prod.fst : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre1 : (Prod.fst : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) ⁻¹' s = s ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp
    have hpre2 : (Prod.snd : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) ⁻¹' t = Set.univ ×ˢ t := by
      ext ⟨a, b⟩; simp
    have hinter :
        (Prod.fst : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) ⁻¹' s ∩
          (Prod.snd : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) ⁻¹' t = s ×ˢ t := by
      rw [hpre1, hpre2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
    rw [hinter, hpre1, hpre2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hXY_zero : ∀ t s : ℤ, cov[X t, Y s; μ] = 0 := fun t s ↦ by
    have hind_XY : IndepFun (X t) (Y s) μ :=
      hind_pair.comp (measurable_ar1GaussianProcess (1 / 2) t)
        (measurable_ar1GaussianProcess (1 / 3) s)
    exact hind_XY.covariance_eq_zero (hX_mem t) (hY_mem s)
  exact ⟨hY_ws, hX_mem, hY_rec, hεY_orth, hXY_zero⟩

/-- **`Observation \ref{obs_methods}` (lines 571--585)**: when $y_t = \sum_{k = 1}^L x_{t - k}
\beta_k + \varepsilon_t$ (`\eqref{eq_sumulated_ts}`) and $p \ge L$, embedding $\beta$ into the
unrestricted parameter vector $\theta^* \in \mathbb{R}^{\mathrm{Fin}\, (1 + p + p)}$
($\theta^*_0 = 0$, $\theta^*_{1 + k} = 0$, $\theta^*_{1 + p + k} = \beta_k$ for $k < L$ and $0$ for
$k \ge L$) recovers the exact innovation vector $y_{t_0 + i} - (X_{\mathrm{UM}} \theta^*)_i =
\varepsilon_{t_0 + i}$ for all $i \in \mathrm{Fin}\, N$, and satisfies the causal alternative
$R \theta^* \neq 0$ whenever $\beta_k \neq 0$ for some $k \in \mathrm{Fin}\, L$. -/
theorem observation_methods_residual_recovery
    (x ε : ℤ → ℝ) {L p : ℕ} (hLp : L ≤ p) (β : Fin L → ℝ) (t₀ : ℤ) (N : ℕ) :
    let y := simulatedCausedSeries x L β ε
    let θStar : Fin (1 + p + p) → ℝ := fun j ↦
      if h : 1 + p ≤ j.val ∧ j.val - (1 + p) < L then β ⟨j.val - (1 + p), h.2⟩ else 0
    (∀ i : Fin N,
      grangerResponse y t₀ N i -
        (grangerUnrestrictedDesign x y p t₀ N *ᵥ θStar) i = ε (t₀ + (i : ℤ))) ∧
      ((∃ k : Fin L, β k ≠ 0) → grangerRestrictionMatrix p *ᵥ θStar ≠ 0) := by
  intro y θStar
  have hres : ∀ i : Fin N,
      grangerResponse y t₀ N i -
        (grangerUnrestrictedDesign x y p t₀ N *ᵥ θStar) i = ε (t₀ + (i : ℤ)) := by
    intro i
    rw [grangerResponse_apply, grangerUnrestrictedDesign_mulVec]
    have hθ0 : θStar 0 = 0 := by simp [θStar]
    have hsumY : (∑ k : Fin p,
        θStar ⟨1 + k.val, by omega⟩ * backshift (k.val + 1) y (t₀ + (i : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (1 + p ≤ 1 + k.val ∧ (1 + k.val) - (1 + p) < L) := by omega
      dsimp only [θStar]
      rw [dite_eq_right hnot, zero_mul]
    have hsumX : (∑ k : Fin p,
        θStar ⟨1 + p + k.val, by omega⟩ * backshift (k.val + 1) x (t₀ + (i : ℤ))) =
        ∑ k : Fin L, x (t₀ + (i : ℤ) - (k.val + 1 : ℤ)) * β k := by
      rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin L)).map (Fin.castLEEmb hLp))
        (Finset.subset_univ _)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.coe_castLEEmb, Fin.val_castLE]
        have hcond : 1 + p ≤ 1 + p + k.val ∧ (1 + p + k.val) - (1 + p) < L :=
          ⟨by omega, by omega⟩
        have hval : θStar ⟨1 + p + k.val, by omega⟩ = β k := by
          dsimp only [θStar]
          rw [dite_eq_left hcond]
          congr 1
          ext
          dsimp
          omega
        rw [hval, backshift_apply, Nat.cast_add, Nat.cast_one]
        ring
      · intro k _ hk
        rw [Finset.mem_map] at hk
        have hge : L ≤ k.val := by
          by_contra hlt
          push Not at hlt
          exact hk ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hnot : ¬ (1 + p ≤ 1 + p + k.val ∧ (1 + p + k.val) - (1 + p) < L) := by omega
        dsimp only [θStar]
        rw [dite_eq_right hnot, zero_mul]
    rw [hθ0, hsumY, hsumX]
    simp only [y, simulatedCausedSeries_apply]
    ring
  refine ⟨hres, fun ⟨k, hk⟩ hzero ↦ hk ?_⟩
  have hq := (grangerRestrictionMatrix_mulVec_eq_zero_iff p θStar).mp hzero
    ⟨k.val, lt_of_lt_of_le k.isLt hLp⟩
  have hcond : 1 + p ≤ 1 + p + k.val ∧ (1 + p + k.val) - (1 + p) < L :=
    ⟨by omega, by omega⟩
  dsimp only [θStar] at hq
  rw [dite_eq_left hcond] at hq
  have hidx : (⟨(1 + p + k.val) - (1 + p), hcond.2⟩ : Fin L) = k := by
    ext
    dsimp
    omega
  rwa [hidx] at hq

end SimulatedDataset

/-! ### Section 3.2: First-Order Differentiation and Causal Digraphs -/

section DetrendingAndCausalGraphs

/-- First-order differentiation $(\Delta x)_t = x_t - x_{t - 1}$
(`granger_generalized_least_squares2.tex`, line 656) eliminates linear trends
$x_t = a + b t \mapsto b$, and second-order differentiation annihilates linear trends
identically. -/
theorem firstDifference_linear_trend (a b : ℝ) (t : ℤ) :
    firstDifference (fun s : ℤ ↦ a + b * (s : ℝ)) t = b ∧
      firstDifference (firstDifference (fun s : ℤ ↦ a + b * (s : ℝ))) t = 0 := by
  have h1 : ∀ s : ℤ, firstDifference (fun u : ℤ ↦ a + b * (u : ℝ)) s = b := fun s ↦ by
    rw [firstDifference_apply, Int.cast_sub, Int.cast_one]
    ring
  refine ⟨h1 t, ?_⟩
  rw [firstDifference_apply, h1 t, h1 (t - 1), sub_self]

/-- A discrete-time stochastic process $S : \mathbb{Z} \to \Omega \to \mathbb{R}$ is a random
walk driven by innovations $\varepsilon$ if $S_t = S_{t - 1} + \varepsilon_t$ for all $t, \omega$.
-/
def IsRandomWalk {Ω : Type*} (S ε : ℤ → Ω → ℝ) : Prop :=
  ∀ t : ℤ, ∀ ω : Ω, S t ω = S (t - 1) ω + ε t ω

/-- Unfolding equation for `Papers.arxiv_2301_03085.IsRandomWalk`. -/
lemma isRandomWalk_def {Ω : Type*} (S ε : ℤ → Ω → ℝ) :
    IsRandomWalk S ε = ∀ t : ℤ, ∀ ω : Ω, S t ω = S (t - 1) ω + ε t ω := rfl

/-- Canonical two-sided cumulative-sum random walk $S_t(\omega)$ driven by innovations
$\varepsilon_t(\omega)$ with $S_0 = 0$:
$S_t = \sum_{k = 1}^{t} \varepsilon_k$ for $t \ge 0$ and
$S_t = -\sum_{k = 0}^{-t - 1} \varepsilon_{-k}$ for $t < 0$. -/
def cumulativeSum {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  if 0 ≤ t then ∑ k ∈ Finset.range t.toNat, ε ((k : ℤ) + 1) ω
  else - ∑ k ∈ Finset.range (-t).toNat, ε (-(k : ℤ)) ω

/-- Unfolding equation for `Papers.arxiv_2301_03085.cumulativeSum`. -/
lemma cumulativeSum_def {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) :
    cumulativeSum ε t = fun ω ↦
      if 0 ≤ t then ∑ k ∈ Finset.range t.toNat, ε ((k : ℤ) + 1) ω
      else - ∑ k ∈ Finset.range (-t).toNat, ε (-(k : ℤ)) ω := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.cumulativeSum`. -/
@[simp, grind =]
lemma cumulativeSum_apply {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    cumulativeSum ε t ω =
      if 0 ≤ t then ∑ k ∈ Finset.range t.toNat, ε ((k : ℤ) + 1) ω
      else - ∑ k ∈ Finset.range (-t).toNat, ε (-(k : ℤ)) ω := rfl

/-- The two-sided cumulative sum `cumulativeSum ε` satisfies the random walk recurrence
$S_t = S_{t - 1} + \varepsilon_t$ for every $t \in \mathbb{Z}$. -/
theorem isRandomWalk_cumulativeSum {Ω : Type*} (ε : ℤ → Ω → ℝ) :
    IsRandomWalk (cumulativeSum ε) ε := by
  intro t ω
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnot0 : ¬ (0 ≤ t) := by omega
    have hnot1 : ¬ (0 ≤ t - 1) := by omega
    have hnat : (-(t - 1)).toNat = (-t).toNat + 1 := by omega
    have hidx : -(((-t).toNat : ℕ) : ℤ) = t := by omega
    simp only [cumulativeSum_apply, hnot0, hnot1, ↓reduceIte, hnat, Finset.sum_range_succ, hidx]
    ring
  · simp [cumulativeSum_apply]
  · have h0 : 0 ≤ t := by omega
    have h1 : 0 ≤ t - 1 := by omega
    have hnat : t.toNat = (t - 1).toNat + 1 := by omega
    have hidx : (((t - 1).toNat : ℕ) : ℤ) + 1 = t := by omega
    simp only [cumulativeSum_apply, h0, h1, ↓reduceIte, hnat, Finset.sum_range_succ, hidx]

/-- Applying `firstDifference` pathwise to a random walk $S_t = S_{t - 1} + \varepsilon_t$
recovers the innovation process $\varepsilon_t$. -/
theorem firstDifference_randomWalk {Ω : Type*} {S ε : ℤ → Ω → ℝ}
    (hRW : IsRandomWalk S ε) (t : ℤ) (ω : Ω) :
    firstDifference (fun s ↦ S s ω) t = ε t ω := by
  rw [firstDifference_apply, hRW t ω]
  ring

/-- Under `(M1)` white-noise innovations, first-order differentiation transforms a random walk
into a globally weakly stationary process. -/
theorem m1_randomWalk_firstDifference_weaklyStationary (σ : ℝ)
    {S : ℤ → (ℤ → ℝ) → ℝ} (hRW : IsRandomWalk S indepGaussianProcess) :
    IsWeaklyStationary (fun t ω ↦ firstDifference (fun s ↦ S s ω) t) (m1GaussianMeasure σ) := by
  have heq : (fun t ω ↦ firstDifference (fun s ↦ S s ω) t) = indepGaussianProcess := by
    funext t ω
    exact firstDifference_randomWalk hRW t ω
  rw [heq]
  exact m1_isWeaklyStationary σ

/-- Under `(M3)` heteroskedastic innovations ($\sigma \neq 0$), first-order differentiation of
an integrated process $S_t = S_{t - 1} + \varepsilon_t$ preserves the progressive variance growth
$\mathrm{Var}((\Delta S)_t) = (t \cdot \sigma)^2$ and therefore remains non-stationary and
heteroskedastic (`granger_generalized_least_squares2.tex`, lines 656--661). -/
theorem m3_randomWalk_firstDifference_heteroskedastic {σ : ℝ} (hσ : σ ≠ 0)
    {S : ℤ → (ℤ → ℝ) → ℝ} (hRW : IsRandomWalk S indepGaussianProcess) :
    let ΔS : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ firstDifference (fun s ↦ S s ω) t
    (∀ t : ℤ, Var[ΔS t; m3GaussianMeasure σ] = ((t : ℝ) * σ) ^ 2) ∧
      Var[ΔS 1; m3GaussianMeasure σ] ≠ Var[ΔS 2; m3GaussianMeasure σ] ∧
      ¬ IsWeaklyStationary ΔS (m3GaussianMeasure σ) := by
  intro ΔS
  have heq : ΔS = indepGaussianProcess := by
    funext t ω
    exact firstDifference_randomWalk hRW t ω
  rw [heq]
  exact ⟨fun t ↦ m3_variance_eq σ t, m3_not_weaklyStationary hσ⟩

/-- **Concrete random-walk detrending witness**: `cumulativeSum indepGaussianProcess` is a
concrete random walk whose first difference is globally weakly stationary under `(M1)` unit white
noise (`m1GaussianMeasure 1`) and fails global weak stationarity under `(M3)` heteroskedastic
noise (`m3GaussianMeasure 1`). -/
theorem randomWalk_firstDifference_witness :
    IsRandomWalk (cumulativeSum indepGaussianProcess) indepGaussianProcess ∧
      IsWeaklyStationary
        (fun t ω ↦ firstDifference (fun s ↦ cumulativeSum indepGaussianProcess s ω) t)
        (m1GaussianMeasure 1) ∧
      ¬ IsWeaklyStationary
        (fun t ω ↦ firstDifference (fun s ↦ cumulativeSum indepGaussianProcess s ω) t)
        (m3GaussianMeasure 1) := by
  have hRW := isRandomWalk_cumulativeSum indepGaussianProcess
  exact ⟨hRW, m1_randomWalk_firstDifference_weaklyStationary 1 hRW,
    (m3_randomWalk_firstDifference_heteroskedastic one_ne_zero hRW).2.2⟩

/-- **Directed causal graph** (`Digraph V`, Section 3.2, lines 671--673): given a pairwise
directed causality score $s(u, v)$ on time-series nodes $V$ and significance threshold $c \in
\mathbb{R}$, draw a directed edge $u \to v$ iff $u \neq v$ and $c < s(u, v)$. -/
def causalDigraph {V : Type*} (score : V → V → ℝ) (threshold : ℝ) : Digraph V where
  Adj u v := u ≠ v ∧ threshold < score u v

/-- Unfolding equation for `Papers.arxiv_2301_03085.causalDigraph`. -/
lemma causalDigraph_def {V : Type*} (score : V → V → ℝ) (threshold : ℝ) :
    causalDigraph score threshold = ⟨fun u v ↦ u ≠ v ∧ threshold < score u v⟩ := rfl

/-- Adjacency characterization for `Papers.arxiv_2301_03085.causalDigraph`. -/
@[simp, grind =]
lemma causalDigraph_adj {V : Type*} (score : V → V → ℝ) (threshold : ℝ) (u v : V) :
    (causalDigraph score threshold).Adj u v ↔ u ≠ v ∧ threshold < score u v := Iff.rfl

noncomputable instance instDecidableRelCausalDigraph {V : Type*} [DecidableEq V]
    (score : V → V → ℝ) (threshold : ℝ) :
    DecidableRel (causalDigraph score threshold).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ threshold < score u v))

/-- Every causal digraph is irreflexive (no self-loops $v \to v$). -/
theorem causalDigraph_irrefl {V : Type*} (score : V → V → ℝ) (threshold : ℝ) (v : V) :
    ¬ (causalDigraph score threshold).Adj v v := by
  simp

/-- **Threshold antitonicity**: lowering the critical value $c_1 \le c_2$ yields a denser causal
digraph $\mathrm{causalDigraph}\ s\ c_2 \le \mathrm{causalDigraph}\ s\ c_1$. -/
theorem causalDigraph_antitone_threshold {V : Type*} (score : V → V → ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    causalDigraph score c₂ ≤ causalDigraph score c₁ := by
  intro u v ⟨hne, hgt⟩
  exact ⟨hne, lt_of_le_of_lt hc hgt⟩

/-- **Score monotonicity**: if test statistic $s_2$ dominates $s_1$ off the diagonal
($s_1(u, v) \le s_2(u, v)$ for all $u \neq v$), then $s_2$ captures at least every causal edge
detected by $s_1$ (`granger_generalized_least_squares2.tex`, lines 679--680). -/
theorem causalDigraph_mono_score {V : Type*} {s₁ s₂ : V → V → ℝ}
    (hs : ∀ u v : V, u ≠ v → s₁ u v ≤ s₂ u v) (threshold : ℝ) :
    causalDigraph s₁ threshold ≤ causalDigraph s₂ threshold := by
  intro u v ⟨hne, hgt⟩
  exact ⟨hne, lt_of_lt_of_le hgt (hs u v hne)⟩

/-- **Feasible GLS Granger causal digraph** on a family of time series `series : V → ℤ → ℝ`:
draws directed edge $u \to v$ ($u \neq v$) whenever `feasibleGlsGrangerWaldStat (series u)
(series v) p τ δ t₀ N > threshold`. -/
noncomputable def grangerCausalDigraph {V : Type*} (series : V → ℤ → ℝ)
    (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) (threshold : ℝ) : Digraph V :=
  causalDigraph (fun u v ↦ feasibleGlsGrangerWaldStat (series u) (series v) p τ δ t₀ N) threshold

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerCausalDigraph`. -/
lemma grangerCausalDigraph_def {V : Type*} (series : V → ℤ → ℝ)
    (p τ : ℕ) (δ : ℝ) (t₀ : ℤ) (N : ℕ) (threshold : ℝ) :
    grangerCausalDigraph series p τ δ t₀ N threshold =
      causalDigraph (fun u v ↦ feasibleGlsGrangerWaldStat (series u) (series v) p τ δ t₀ N)
        threshold := rfl

/-- Non-causal integer time series $z_t$ supported on $\{2, 3, 4\}$ that is orthogonal to both the
restricted OLS residuals and the restricted GLS precision-weighted residuals of `witnessYSeries` at
$t_0 = 1$, $N = 5$, $\tau = 2$, $\delta = 1$, yielding a full-rank unrestricted design matrix with
exact `feasibleGlsGrangerWaldStat = 0`. -/
def witnessZSeries (t : ℤ) : ℝ :=
  if t = 2 then 23094 else if t = 3 then 60387 else if t = 4 then -9466 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.witnessZSeries`. -/
lemma witnessZSeries_def :
    witnessZSeries = fun t : ℤ ↦
      if t = 2 then 23094 else if t = 3 then 60387 else if t = 4 then -9466 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.witnessZSeries`. -/
@[simp, grind =]
lemma witnessZSeries_apply (t : ℤ) :
    witnessZSeries t =
      if t = 2 then 23094 else if t = 3 then 60387 else if t = 4 then -9466 else 0 := rfl

private lemma witnessZ_XUM_eq :
    grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5 =
      Matrix.of fun (i : Fin 5) (j : Fin 3) ↦
        (if i.val = 0 then ![1, 0, 0]
         else if i.val = 1 then ![1, 1, 0]
         else if i.val = 2 then ![1, 0, 23094]
         else if i.val = 3 then ![1, 0, 60387]
         else ![1, 1, -9466]) j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grangerUnrestrictedDesign_apply, backshift_apply, witnessZSeries_apply,
      witnessYSeries_apply]

private lemma witnessZ_XUM_gram_det_ne_zero :
    (gramMatrix (grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5)).det ≠ 0 := by
  have hgram :
      gramMatrix (grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5) =
        Matrix.of fun (i j : Fin (1 + 1 + 1)) ↦
          (if i.val = 0 then ![5, 2, 74015]
           else if i.val = 1 then ![2, 2, -9466]
           else ![74015, -9466, 4269527761]) j := by
    rw [witnessZ_XUM_eq]
    ext i j
    simp only [gramMatrix_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hgram, Matrix.det_fin_three]
  norm_num

private lemma witnessZ_ols_eq :
    glsGrangerOlsEstimate witnessZSeries witnessYSeries 1 1 5 = ![2 / 3, -1 / 6, 0] := by
  let X₀ := grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5
  let yVec := grangerResponse witnessYSeries 1 5
  have hunit : IsUnit (gramMatrix X₀).det :=
    isUnit_iff_ne_zero.mpr witnessZ_XUM_gram_det_ne_zero
  have hmul : gramMatrix X₀ *ᵥ ![2 / 3, -1 / 6, (0 : ℝ)] = X₀ᵀ *ᵥ yVec := by
    change gramMatrix (grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5) *ᵥ
        ![2 / 3, -1 / 6, 0] =
      (grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5)ᵀ *ᵥ
        grangerResponse witnessYSeries 1 5
    rw [gramMatrix_def, witnessZ_XUM_eq, witnessYVec_eq]
    ext j
    simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases j <;> simp <;> norm_num
  have hinv_mul : (gramMatrix X₀)⁻¹ * gramMatrix X₀ = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  calc
    glsGrangerOlsEstimate witnessZSeries witnessYSeries 1 1 5
        = (gramMatrix X₀)⁻¹ *ᵥ (X₀ᵀ *ᵥ yVec) := rfl
    _ = (gramMatrix X₀)⁻¹ *ᵥ (gramMatrix X₀ *ᵥ ![2 / 3, -1 / 6, (0 : ℝ)]) := by rw [← hmul]
    _ = ((gramMatrix X₀)⁻¹ * gramMatrix X₀) *ᵥ ![2 / 3, -1 / 6, (0 : ℝ)] := by
          rw [Matrix.mulVec_mulVec]
    _ = ![2 / 3, -1 / 6, 0] := by rw [hinv_mul, Matrix.one_mulVec]

private lemma witnessZ_r_ols_eq :
    glsGrangerOlsResiduals witnessZSeries witnessYSeries 1 1 5 =
      ![1 / 3, -1 / 2, -2 / 3, 1 / 3, 1 / 2] := by
  rw [glsGrangerOlsResiduals_def, multipleOlsResidual_def]
  change grangerResponse witnessYSeries 1 5 -
    grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5 *ᵥ
      glsGrangerOlsEstimate witnessZSeries witnessYSeries 1 1 5 = _
  rw [witnessZ_ols_eq, witnessZ_XUM_eq, witnessYVec_eq]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> simp <;> norm_num

private lemma witnessZ_timeWindow_eq (i : Fin 5) (k : Fin 3) :
    timeWindow (glsGrangerResidualSeries witnessZSeries witnessYSeries 1 1 5) 2 (i : ℤ) k =
      (if i.val = 0 then ![1 / 3, -1 / 2, -2 / 3]
       else if i.val = 1 then ![-1 / 2, 1 / 3, -1 / 2]
       else if i.val = 2 then ![-2 / 3, -1 / 2, 1 / 3]
       else if i.val = 3 then ![1 / 3, -2 / 3, -1 / 2]
       else ![1 / 2, 1 / 3, -2 / 3]) k := by
  rw [timeWindow_apply, glsGrangerResidualSeries_def]
  dsimp only
  rw [evenReflectExtension_apply, witnessZ_r_ols_eq]
  fin_cases i <;> fin_cases k <;> simp

private lemma witnessZ_windowMean_eq (i : Fin 5) :
    windowMean (glsGrangerResidualSeries witnessZSeries witnessYSeries 1 1 5) 2 (i : ℤ) =
      (if i.val = 0 then -5 / 18
       else if i.val = 1 then -2 / 9
       else if i.val = 2 then -5 / 18
       else if i.val = 3 then -5 / 18
       else 1 / 18) := by
  rw [windowMean_apply, Fin.sum_univ_three]
  simp_rw [witnessZ_timeWindow_eq]
  fin_cases i <;> simp <;> norm_num

private lemma witnessZ_ΩHat_eq :
    glsGrangerNuggetCov witnessZSeries witnessYSeries 1 2 1 1 5 =
      Matrix.of fun i j : Fin 5 ↦
        (if i.val = 0 then ![139 / 108, -5 / 54, -23 / 108, 59 / 216, 53 / 216]
         else if i.val = 1 then ![-5 / 54, 133 / 108, -5 / 54, -35 / 216, 25 / 216]
         else if i.val = 2 then ![-23 / 108, -5 / 54, 139 / 108, -31 / 216, -73 / 216]
         else if i.val = 3 then ![59 / 216, -35 / 216, -31 / 216, 139 / 108, 35 / 216]
         else ![53 / 216, 25 / 216, -73 / 216, 35 / 216, 151 / 108]) j := by
  ext i j
  simp only [glsGrangerNuggetCov_def, nuggetMatrix_apply, glsGrangerSlidingCov_def,
    slidingAutocovMatrix_apply, windowedSampleAutocov_apply, windowedCrossCov_apply,
    witnessZ_timeWindow_eq, witnessZ_windowMean_eq, Matrix.of_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma witnessZ_gls_wald_eq_zero :
    feasibleGlsGrangerWaldStat witnessZSeries witnessYSeries 1 2 1 1 5 = 0 := by
  let X₀ := grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5
  let Ω₀ := glsGrangerNuggetCov witnessZSeries witnessYSeries 1 2 1 1 5
  let yVec := grangerResponse witnessYSeries 1 5
  let θ_gls : Fin 3 → ℝ := ![49157 / 86323, -31225 / 172646, 0]
  let v : Fin 5 → ℝ :=
    ![26365 / 172646, -29097 / 86323, -57463 / 172646, 15549 / 86323, 29097 / 86323]
  have hΩ_pos : Ω₀.PosDef := posDef_glsGrangerNuggetCov witnessZSeries witnessYSeries 1 2
    (by norm_num : (0 : ℝ) < 1) 1 5
  have hX_inj : Function.Injective X₀.mulVec :=
    (isUnit_det_gramMatrix_iff_injective X₀).mp
      (isUnit_iff_ne_zero.mpr witnessZ_XUM_gram_det_ne_zero)
  have hΩ_mul_v : Ω₀ *ᵥ v = yVec - X₀ *ᵥ θ_gls := by
    change glsGrangerNuggetCov witnessZSeries witnessYSeries 1 2 1 1 5 *ᵥ v =
      grangerResponse witnessYSeries 1 5 -
        grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5 *ᵥ θ_gls
    rw [witnessZ_ΩHat_eq, witnessZ_XUM_eq, witnessYVec_eq]
    ext i
    simp only [v, θ_gls, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.of_apply]
    fin_cases i <;> simp <;> norm_num
  have hΩ_inv_res : Ω₀⁻¹ *ᵥ (yVec - X₀ *ᵥ θ_gls) = v := by
    rw [← hΩ_mul_v, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hΩ_pos.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hX_v : X₀ᵀ *ᵥ v = 0 := by
    change (grangerUnrestrictedDesign witnessZSeries witnessYSeries 1 1 5)ᵀ *ᵥ v = 0
    rw [witnessZ_XUM_eq]
    ext j
    simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
      Pi.zero_apply]
    fin_cases j <;> simp <;> norm_num
  have hnorm_eq : glsGramMatrix Ω₀ X₀ *ᵥ θ_gls = X₀ᵀ *ᵥ (Ω₀⁻¹ *ᵥ yVec) := by
    have hdiff : X₀ᵀ *ᵥ (Ω₀⁻¹ *ᵥ yVec) - glsGramMatrix Ω₀ X₀ *ᵥ θ_gls = 0 := by
      rw [glsGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, hΩ_inv_res, hX_v]
    exact (sub_eq_zero.mp hdiff).symm
  have hG_unit : IsUnit (glsGramMatrix Ω₀ X₀).det :=
    (posDef_glsGramMatrix hΩ_pos hX_inj).det_pos.ne'.isUnit
  have hest : glsGrangerEstimate Ω₀ witnessZSeries witnessYSeries 1 1 = θ_gls := by
    rw [glsGrangerEstimate_def, glsEstimator_def, glsDispersionMatrix_def, ← hnorm_eq,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mulVec]
  rw [feasibleGlsGrangerWaldStat_def, glsGrangerWaldStat_eq_zero_iff hΩ_pos hX_inj]
  intro q
  fin_cases q
  rw [hest]
  simp [θ_gls]

/-- **Concrete 3-node causal digraph witness**: on a 3-node (`Fin 3`) time-series network where
node $0$ is `witnessXSeries`, node $1$ is `witnessYSeries`, and node $2$ is the non-causal
full-rank integer series `witnessZSeries`, the feasible GLS Granger digraph at threshold $0$ has
no self-loops, unconditionally contains the directed causal edge $0 \to 1$
(`feasibleGlsGrangerWaldStat = 1 / 9 > 0`), unconditionally has a full-rank design matrix yet no
directed edge $2 \to 1$ (`feasibleGlsGrangerWaldStat = 0`), and contains the threshold-$1$ causal
digraph as a subgraph. -/
theorem causalDigraph_three_node_witness :
    let series : Fin 3 → ℤ → ℝ := fun v ↦
      if v.val = 0 then witnessXSeries
      else if v.val = 1 then witnessYSeries
      else witnessZSeries
    let G := grangerCausalDigraph series 1 2 1 1 5 0
    (∀ v : Fin 3, ¬ G.Adj v v) ∧
      G.Adj 0 1 ∧
      IsUnit (gramMatrix (grangerUnrestrictedDesign (series 2) (series 1) 1 1 5)).det ∧
      ¬ G.Adj 2 1 ∧
      (grangerCausalDigraph series 1 2 1 1 5 1 ≤ G) := by
  intro series G
  have hs0 : series 0 = witnessXSeries := funext fun t ↦ by simp [series]
  have hs1 : series 1 = witnessYSeries := funext fun t ↦ by simp [series]
  have hs2 : series 2 = witnessZSeries := funext fun t ↦ by simp [series]
  have hadj01 : G.Adj 0 1 := by
    refine ⟨by decide, ?_⟩
    simpa only [G, grangerCausalDigraph_def, causalDigraph_adj, hs0, hs1] using
      feasibleGlsGranger_witness.2.2.2.2.2.2.2.2.1
  have hunit21 :
      IsUnit (gramMatrix (grangerUnrestrictedDesign (series 2) (series 1) 1 1 5)).det := by
    rw [hs2, hs1]
    exact isUnit_iff_ne_zero.mpr witnessZ_XUM_gram_det_ne_zero
  have hnot21 : ¬ G.Adj 2 1 := by
    intro hadj
    simp only [G, grangerCausalDigraph_def, causalDigraph_adj, hs2, hs1] at hadj
    linarith [hadj.2, witnessZ_gls_wald_eq_zero]
  exact ⟨fun v ↦ causalDigraph_irrefl _ 0 v, hadj01, hunit21, hnot21,
    causalDigraph_antitone_threshold _ (by norm_num : (0 : ℝ) ≤ 1)⟩

end DetrendingAndCausalGraphs

end Papers.arxiv_2301_03085
