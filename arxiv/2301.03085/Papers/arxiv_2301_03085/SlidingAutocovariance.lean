module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hugo J. Bello, "Granger causality test for heteroskedastic and structural-break time series using
generalized least squares", arXiv:2301.03085 (v1), https://arxiv.org/abs/2301.03085v1. Original
paper copyright (c) 2023 Hugo J. Bello, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2301_03085/README.md. -/

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.TimeSeries.AR1GaussianProcess
public import PaperLib.Statistics.TimeSeries.LocalStationarity

/-!
# Locally Jointly-Stationary Time Series and the Sliding Autocovariance Matrix

Formalization of Section 2.1 ( through ) of Hugo J.
Bello, *Granger causality test for heteroskedastic and structural-break time series using
generalized least squares*, `arXiv:2301.03085v1` (`https://arxiv.org/abs/2301.03085v1`).

## Main declarations

* `Papers.arxiv_2301_03085.breakMinDist`, `Papers.arxiv_2301_03085.breakMinDist_le`:
  minimum break-boundary distance $\tau = \min_{1 \le m \le n,\, T \in \{t, t'\}} |T - b_m|$
  (repaired from `\mathrm{argmin}` in Property `\ref{proper_estimator}`).
* `Papers.arxiv_2301_03085.stationary_isLocallyJointlyStationary`: globally weakly stationary
  series are locally jointly-stationary (Example 1, Section 2.1).
* `Papers.arxiv_2301_03085.structuralBreak_isLocallyJointlyStationary`,
  `Papers.arxiv_2301_03085.structuralBreak_not_weaklyStationary`: structural-break processes
  $X_t = \alpha + \delta \mathbf{1}_{\{t \ge T_B + 1\}} + \varepsilon_t$ are locally
  jointly-stationary with break $b_0 = T_B + 1 > 0$ ($T_B \ge 0$) yet fail global weak
  stationarity when $\delta \neq 0$ (Example 2 and Property `\ref{prop_structural}`).
* `Papers.arxiv_2301_03085.windowedSampleAutocov_symm`,
  `Papers.arxiv_2301_03085.windowedSampleAutocov_eq_normalized_mul`: symmetry of the windowed
  sample autocovariance (`\eqref{def_windowed_sample}`) and exact scaling between Bessel-corrected
  ($\tau^{-1}$) and normalized ($(\tau + 1)^{-1}$) estimators.
* `Papers.arxiv_2301_03085.windowedAutocov_interior_regimes`,
  `Papers.arxiv_2301_03085.oracleWindowedAutocov_unbiased`,
  `Papers.arxiv_2301_03085.oracleWindowedAutocov_unbiased_at_breakMinDist`,
  `Papers.arxiv_2301_03085.windowedSampleAutocov_centering_bias`: interior window regime
  containment, unbiasedness of the population-mean oracle estimator
  $\mathbb{E}[\hat{\gamma}_\tau^{\mathrm{or}}] = \mathrm{Cov}(X_t, X_{t'})$ (including direct
  instantiation at $\tau = \mathrm{breakMinDist}$), and exact finite-sample mean-centering bias
  $-\mathrm{Cov}(\bar{X}_{t, \tau}, \bar{X}_{t', \tau})$ (Property `\ref{proper_estimator}` and
  Observation, Section 2.1).
* `Papers.arxiv_2301_03085.slidingAutocovMatrix_isSymm_and_posSemidef`,
  `Papers.arxiv_2301_03085.slidingAutocovMatrix_posDef_of_linearIndependent`,
  `Papers.arxiv_2301_03085.det_slidingAutocovMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2301_03085.not_posDef_slidingAutocovMatrix_of_lt`,
  `Papers.arxiv_2301_03085.det_slidingAutocovMatrixNormalized_eq_zero_of_lt`,
  `Papers.arxiv_2301_03085.nuggetSlidingAutocovMatrix_posDef`,
  `Papers.arxiv_2301_03085.evenReflectExtension_slidingAutocov_eq`: symmetry, positive
  semidefiniteness, strict positive definiteness under linearly independent centered windows,
  singularity and failure of positive definiteness when $\tau < N$, nugget regularization, and
  even-reflection boundary completion $x_{-t} = x_t$ (`\eqref{eq_sliding_autocov_matrix}` and
  Observation `\ref{ref_obs_complete}`).
* `Papers.arxiv_2301_03085.arOne_cov_formula`,
  `Papers.arxiv_2301_03085.arOne_pointNine_cov_formula`,
  `Papers.arxiv_2301_03085.arOne_pointNine_gaussian_witness`,
  `Papers.arxiv_2301_03085.slidingAutocov_structuralBreak_witness`: `AR(1)` autocovariance formula
  $\mathrm{Cov}(x_t, x_{t + h}) = \phi_1^h \mathrm{Var}(x_t)$ (`\eqref{eq_cov_ar1}`, including
  $\phi_1 = 0.9$ and a concrete stationary Gaussian `AR(1)` witness) and concrete structural-break
  Rademacher witness.

## Source correspondence

From `granger_generalized_least_squares2.tex` (`arXiv:2301.03085v1`):

*  (lines 329--336): `IsJointlyWeaklyStationary`,
  `IsLocallyJointlyStationary`, `piecewiseRegime`.
* Example 1 (lines 339--344): `stationary_isLocallyJointlyStationary`.
* Example 2 &  (lines 347--380): `structuralBreakIndicator`,
  `structuralBreakProcess`, `structuralBreak_isLocallyJointlyStationary`,
  `structuralBreak_not_weaklyStationary`.
* Window & `\eqref{def_windowed_sample}` (lines 384--412): `timeWindow`, `windowMean`,
  `windowedCrossCov`, `windowedSampleAutocov`, `windowedSampleAutocov_symm`,
  `windowedSampleAutocov_eq_normalized_mul`.
*  & Observation (lines 415--452): `breakMinDist`,
  `windowedAutocov_interior_regimes`, `oracleWindowedAutocov_unbiased`,
  `oracleWindowedAutocov_unbiased_at_breakMinDist`, `windowedSampleAutocov_centering_bias`.
* `\eqref{eq_sliding_autocov_matrix}` &  (lines 456--472):
  `slidingAutocovMatrix`, `slidingAutocovMatrix_isSymm_and_posSemidef`,
  `slidingAutocovMatrix_posDef_of_linearIndependent`, `det_slidingAutocovMatrix_eq_zero_of_lt`,
  `not_posDef_slidingAutocovMatrix_of_lt`, `det_slidingAutocovMatrixNormalized_eq_zero_of_lt`,
  `nuggetSlidingAutocovMatrix_posDef`, `evenReflectExtension`,
  `evenReflectExtension_slidingAutocov_eq`.
* AR(1) Example & `\eqref{eq_cov_ar1}` (lines 475--496): `arOne_cov_formula`,
  `arOne_pointNine_cov_formula`, `arOne_pointNine_gaussian_witness`,
  `slidingAutocov_structuralBreak_witness`.

## Formalization Notes

* In Property `\ref{proper_estimator}` (line 418), the window distance $\tau$ is printed as
  `\mathrm{argmin}_{1 \le m \le n,\, T = t, t'} |T - t_m|` (an index argmin) rather than
  `\min_{1 \le m \le n,\, T = t, t'} |T - t_m|` (the minimum boundary distance), and in
  `\eqref{def_windowed_sample}` (line 403) together with the Observation (lines 447--452), the
  $(\tau + 1)$-point sum $\sum_{k = 0}^\tau$ is divided by $\tau$ rather than $\tau + 1$, which
  leaves the known-mean estimator biased by a factor $(\tau + 1) / \tau$. Counterexamples to both
  printed expressions are formalized in `Papers/arxiv_2301_03085/Errata.lean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2301_03085

/-! ### Local Joint Stationarity and Structural Breaks -/

section LocalStationaritySection

/-- Globally weakly stationary time series are locally jointly-stationary on $[0, \infty)$ for any
strictly increasing break sequence $b : \mathrm{Fin}\, n \to \mathbb{Z}$ (Example 1, Section 2.1).
-/
theorem stationary_isLocallyJointlyStationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) {n : ℕ} {b : Fin n → ℤ} (hb : StrictMono b) :
    IsLocallyJointlyStationary X μ (Set.Ici 0) b :=
  hX.isLocallyJointlyStationary (Set.Ici 0) hb

/-- Structural-break processes $X_t = \alpha + \delta \mathbf{1}_{\{t \ge T_B + 1\}} +
\varepsilon_t$ with weakly stationary innovations $\varepsilon$ are locally jointly-stationary on
$[0, \infty)$ with single positive break point $b_0 = T_B + 1$ whenever $T_B \ge 0$
(Property `\ref{prop_structural}`). -/
theorem structuralBreak_isLocallyJointlyStationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α δ : ℝ) (TB : ℤ) (hTB : 0 ≤ TB) {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) :
    0 < (fun _ : Fin 1 ↦ TB + 1) 0 ∧
      IsLocallyJointlyStationary (structuralBreakProcess α δ TB ε) μ
        (Set.Ici 0) (fun _ : Fin 1 ↦ TB + 1) :=
  ⟨by simp only; omega, isLocallyJointlyStationary_structuralBreakProcess α δ TB hε (Set.Ici 0)⟩

/-- Structural-break processes with nonzero mean shift $\delta \neq 0$ and constant-mean $L^2$
innovations fail global weak stationarity (`\ref{prop_structural}` contrast). -/
theorem structuralBreak_not_weaklyStationary
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (α δ : ℝ) (TB : ℤ) (hδ : δ ≠ 0) {ε : ℤ → Ω → ℝ}
    (hL2 : ∀ t : ℤ, MemLp (ε t) 2 μ) (hmean : ∀ t : ℤ, ∫ ω, ε t ω ∂μ = ∫ ω, ε 0 ω ∂μ) :
    ¬ IsWeaklyStationary (structuralBreakProcess α δ TB ε) μ :=
  not_isWeaklyStationary_structuralBreakProcess α δ TB hδ hL2 hmean

end LocalStationaritySection

/-! ### Windowed Sample Autocovariance, Unbiasedness, and Bias -/

section WindowedAutocovarianceSection

/-- Symmetry of the windowed sample autocovariance $\hat{\gamma}_\tau(t, t') =
\hat{\gamma}_\tau(t', t)$ (`\eqref{def_windowed_sample}`). -/
theorem windowedSampleAutocov_symm (x : ℤ → ℝ) (τ : ℕ) (t t' : ℤ) :
    windowedSampleAutocov x τ t t' = windowedSampleAutocov x τ t' t := by
  simp only [windowedSampleAutocov_apply, windowedCrossCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Exact scaling relation between the Bessel-corrected ($\tau^{-1}$) and normalized
($(\tau + 1)^{-1}$) windowed sample autocovariances for $\tau > 0$:
$\tau \cdot \hat{\gamma}_\tau(t, t') = (\tau + 1) \cdot \hat{\gamma}_\tau^{\mathrm{norm}}(t, t')$.
-/
theorem windowedSampleAutocov_eq_normalized_mul (x : ℤ → ℝ) {τ : ℕ} (hτ : 0 < τ) (t t' : ℤ) :
    (τ : ℝ) * windowedSampleAutocov x τ t t' =
      ((τ : ℝ) + 1) * windowedCrossCovNormalized x x τ t t' := by
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hτ1_ne : (τ : ℝ) + 1 ≠ 0 := by positivity
  simp only [windowedSampleAutocov_apply, windowedCrossCov_apply, windowedCrossCovNormalized_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hτ1_ne, one_mul]

/-- Minimum boundary distance $\tau = \min_{i \in \mathrm{Fin}\, n,\, T \in \{t, t'\}} |T - b_i|$
between $\{t, t'\}$ and the break points $b_0 < \dots < b_{n - 1}$ for $n > 0$ (repaired from
`\mathrm{argmin}` in Property `\ref{proper_estimator}`). -/
noncomputable def breakMinDist {n : ℕ} (hn : 0 < n) (b : Fin n → ℤ) (t t' : ℤ) : ℕ :=
  (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    fun i ↦ min (t - b i).natAbs (t' - b i).natAbs

/-- Unfolding equation for `Papers.arxiv_2301_03085.breakMinDist`. -/
lemma breakMinDist_def {n : ℕ} (hn : 0 < n) (b : Fin n → ℤ) (t t' : ℤ) :
    breakMinDist hn b t t' =
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        fun i ↦ min (t - b i).natAbs (t' - b i).natAbs :=
  rfl

/-- `breakMinDist hn b t t'` bounds the integer distance from both $t$ and $t'$ to every break
point $b_i$ from below. -/
theorem breakMinDist_le {n : ℕ} (hn : 0 < n) (b : Fin n → ℤ) (t t' : ℤ) (i : Fin n) :
    (breakMinDist hn b t t' : ℤ) ≤ |t - b i| ∧ (breakMinDist hn b t t' : ℤ) ≤ |t' - b i| := by
  have hle : breakMinDist hn b t t' ≤ min (t - b i).natAbs (t' - b i).natAbs :=
    Finset.inf'_le (f := fun j : Fin n ↦ min (t - b j).natAbs (t' - b j).natAbs)
      (Finset.mem_univ i)
  have h1 : (breakMinDist hn b t t' : ℤ) ≤ ((t - b i).natAbs : ℤ) :=
    Int.ofNat_le.mpr (le_trans hle (min_le_left _ _))
  have h2 : (breakMinDist hn b t t' : ℤ) ≤ ((t' - b i).natAbs : ℤ) :=
    Int.ofNat_le.mpr (le_trans hle (min_le_right _ _))
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact ⟨h1, h2⟩

/-- Interior window regime containment and shift-invariant cross-covariance (Property
`\ref{proper_estimator}`): when $t, t' \ge \tau$ and $|t - b_i|, |t' - b_i| \ge \tau$ for every
break point $b_i$, the entire backward windows $w_\tau(X, t)$ and $w_\tau(X, t')$ stay inside
their respective stationary regimes and $\mathrm{Cov}(X_{t - k}, X_{t' - k}) = \mathrm{Cov}(X_t,
X_{t'})$ for all $0 \le k \le \tau$. -/
theorem windowedAutocov_interior_regimes
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    (∃ j j' : Fin (n + 1),
      (∀ k : Fin (τ + 1), t - (k : ℤ) ∈ piecewiseRegime (Set.Ici 0) b j) ∧
      (∀ k : Fin (τ + 1), t' - (k : ℤ) ∈ piecewiseRegime (Set.Ici 0) b j')) ∧
      (∀ k : Fin (τ + 1), cov[X (t - (k : ℤ)), X (t' - (k : ℤ)); μ] = cov[X t, X t'; μ]) := by
  obtain ⟨j, hj⟩ := exists_mem_piecewiseRegime (Set.Ici 0) b (show t ∈ Set.Ici 0 from ht)
  obtain ⟨j', hj'⟩ := exists_mem_piecewiseRegime (Set.Ici 0) b (show t' ∈ Set.Ici 0 from ht')
  refine ⟨⟨j, j', sub_mem_piecewiseRegime_of_le_dist b j hj hτt fun i ↦ (hdist i).1,
    sub_mem_piecewiseRegime_of_le_dist b j' hj' hτt' fun i ↦ (hdist i).2⟩,
    hX.cov_sub_eq ht ht' hτt hτt' hdist⟩

/-- **Exact unbiasedness of the known-mean windowed autocovariance** (Observation, lines 447--452,
with the $(\tau + 1)$-point normalization): under local joint stationarity on $[0, \infty)$ and
a finite measure $\mu$, away from $0$ and break points by at least $\tau$,
$\mathbb{E}[\hat{\gamma}_\tau^{\mathrm{or}}(X, \mu; t, t')] = \mathrm{Cov}(X_t, X_{t'})$. -/
theorem oracleWindowedAutocov_unbiased
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∫ ω, oracleWindowedAutocov X μ τ t t' ω ∂μ = cov[X t, X t'; μ] :=
  hX.integral_oracleWindowedAutocov ht ht' hτt hτt' hdist

/-- Direct instantiation of Property `\ref{proper_estimator}` at the minimum break-boundary
distance $\tau = \mathrm{breakMinDist}(b, t, t')$: whenever $t, t' \ge \tau$, the population-mean
oracle windowed autocovariance of length $\tau$ is an unbiased estimator of
$\mathrm{Cov}(X_t, X_{t'})$. -/
theorem oracleWindowedAutocov_unbiased_at_breakMinDist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hτt : (breakMinDist hn b t t' : ℤ) ≤ t) (hτt' : (breakMinDist hn b t t' : ℤ) ≤ t') :
    ∫ ω, oracleWindowedAutocov X μ (breakMinDist hn b t t') t t' ω ∂μ = cov[X t, X t'; μ] :=
  oracleWindowedAutocov_unbiased hX ht ht' hτt hτt' (breakMinDist_le hn b t t')

/-- **Exact finite-sample bias of the sample-mean windowed autocovariance** (Observation, lines
447--452): replacing population expectations by the sample window means $\bar{X}_{t, \tau}$ and
$\bar{X}_{t', \tau}$ introduces the exact negative-covariance bias
$-\mathrm{Cov}(\bar{X}_{t, \tau}, \bar{X}_{t', \tau})$. -/
theorem windowedSampleAutocov_centering_bias
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {b : Fin n → ℤ} (hX : IsLocallyJointlyStationary X μ (Set.Ici 0) b)
    {t t' : ℤ} {τ : ℕ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hτt : (τ : ℤ) ≤ t) (hτt' : (τ : ℤ) ≤ t')
    (hdist : ∀ i : Fin n, (τ : ℤ) ≤ |t - b i| ∧ (τ : ℤ) ≤ |t' - b i|) :
    ∫ ω, windowedCrossCovNormalized (fun s ↦ X s ω) (fun s ↦ X s ω) τ t t' ∂μ =
      cov[X t, X t'; μ] -
        cov[fun ω ↦ windowMean (fun s ↦ X s ω) τ t,
            fun ω ↦ windowMean (fun s ↦ X s ω) τ t'; μ] :=
  hX.integral_windowedCrossCovNormalized ht ht' hτt hτt' hdist

end WindowedAutocovarianceSection

/-! ### Sliding Autocovariance Matrix, Reflection Completion, and AR(1) Example -/

section SlidingMatrixAndAR1

/-- Both the Bessel-corrected sliding autocovariance matrix `slidingAutocovMatrix x τ N`
(`\eqref{eq_sliding_autocov_matrix}`) and its normalized counterpart `slidingAutocovMatrixNormalized
x τ N` are symmetric and positive semidefinite for every sequence $x : \mathbb{Z} \to \mathbb{R}$
and all $\tau, N \in \mathbb{N}$. -/
theorem slidingAutocovMatrix_isSymm_and_posSemidef (x : ℤ → ℝ) (τ N : ℕ) :
    (slidingAutocovMatrix x τ N).IsSymm ∧
      (slidingAutocovMatrix x τ N).PosSemidef ∧
      (slidingAutocovMatrixNormalized x τ N).IsSymm ∧
      (slidingAutocovMatrixNormalized x τ N).PosSemidef :=
  ⟨isSymm_slidingAutocovMatrix x τ N, posSemidef_slidingAutocovMatrix x τ N,
    isSymm_slidingAutocovMatrixNormalized x τ N, posSemidef_slidingAutocovMatrixNormalized x τ N⟩

/-- When $\tau > 0$ and the centered backward window vectors are linearly independent in
$\mathbb{R}^{\tau + 1}$, `slidingAutocovMatrix x τ N` is strictly positive definite (and hence
nonsingular for GLS). -/
theorem slidingAutocovMatrix_posDef_of_linearIndependent {x : ℤ → ℝ} {τ N : ℕ} (hτ : 0 < τ)
    (hli : LinearIndependent ℝ
      (fun i : Fin N ↦ fun k : Fin (τ + 1) ↦
        timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ))) :
    (slidingAutocovMatrix x τ N).PosDef :=
  posDef_slidingAutocovMatrix hτ hli

private lemma sum_centeredWindow_eq_zero (x : ℤ → ℝ) (τ : ℕ) (t₀ : ℤ) :
    ∑ k : Fin (τ + 1), (timeWindow x τ t₀ k - windowMean x τ t₀) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, windowMean_apply]
  have hτ1 : (τ : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hτ1, one_mul, sub_self]

private lemma exists_ne_zero_centeredWindow_linear_relation
    (x : ℤ → ℝ) {τ N : ℕ} (hτN : τ < N) :
    ∃ c : Fin N → ℝ, c ≠ 0 ∧ ∀ m : Fin (τ + 1),
      ∑ i : Fin N, c i * (timeWindow x τ (i : ℤ) m - windowMean x τ (i : ℤ)) = 0 := by
  let w : Fin N → Fin (τ + 1) → ℝ :=
    fun i k ↦ timeWindow x τ (i : ℤ) k - windowMean x τ (i : ℤ)
  let f : (Fin N → ℝ) →ₗ[ℝ] (Fin τ → ℝ) :=
    { toFun := fun c k ↦ ∑ i : Fin N, c i * w i k.castSucc
      map_add' := fun c₁ c₂ ↦ by
        ext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hfin : Module.finrank ℝ (Fin τ → ℝ) < Module.finrank ℝ (Fin N → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
    exact hτN
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hfin)
  rw [LinearMap.mem_ker] at hc_ker
  refine ⟨c, hc_ne, fun m ↦ ?_⟩
  have hfc : (f c : Fin τ → ℝ) = 0 := hc_ker
  have hcast : ∀ k : Fin τ, ∑ i : Fin N, c i * w i k.castSucc = 0 := fun k ↦ congrFun hfc k
  refine Fin.lastCases ?_ hcast m
  have hlast : ∀ i : Fin N, w i (Fin.last τ) = - ∑ k : Fin τ, w i k.castSucc := fun i ↦ by
    have h0 := sum_centeredWindow_eq_zero x τ (i : ℤ)
    change ∑ k : Fin (τ + 1), w i k = 0 at h0
    rw [Fin.sum_univ_castSucc] at h0
    linarith
  change ∑ i : Fin N, c i * w i (Fin.last τ) = 0
  simp_rw [hlast, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hcast, Finset.sum_const_zero, neg_zero]

private lemma det_scaled_centeredGram_eq_zero (x : ℤ → ℝ) {τ N : ℕ} (hτN : τ < N) (a : ℝ) :
    (Matrix.of fun i j : Fin N ↦ a * ∑ m : Fin (τ + 1),
      (timeWindow x τ (i : ℤ) m - windowMean x τ (i : ℤ)) *
        (timeWindow x τ (j : ℤ) m - windowMean x τ (j : ℤ))).det = 0 := by
  obtain ⟨c, hc_ne, hc_sum⟩ := exists_ne_zero_centeredWindow_linear_relation x hτN
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, hc_ne, ?_⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  let w : Fin N → Fin (τ + 1) → ℝ :=
    fun i m ↦ timeWindow x τ (i : ℤ) m - windowMean x τ (i : ℤ)
  have hc_w : ∀ m : Fin (τ + 1), ∑ i : Fin N, c i * w i m = 0 := hc_sum
  change ∑ i : Fin N, (a * ∑ m : Fin (τ + 1), w j m * w i m) * c i = 0
  calc
    ∑ i : Fin N, (a * ∑ m : Fin (τ + 1), w j m * w i m) * c i
      = a * ∑ i : Fin N, (∑ m : Fin (τ + 1), w j m * w i m) * c i := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = a * ∑ i : Fin N, ∑ m : Fin (τ + 1), w j m * (c i * w i m) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = a * ∑ m : Fin (τ + 1), ∑ i : Fin N, w j m * (c i * w i m) := by
        rw [Finset.sum_comm]
    _ = a * ∑ m : Fin (τ + 1), w j m * (∑ i : Fin N, c i * w i m) := by
        simp_rw [← Finset.mul_sum]
    _ = 0 := by
        simp only [hc_w, mul_zero, Finset.sum_const_zero]

/-- When $\tau < N$, the $N$ centered backward windows of length $\tau + 1$ lie in the
zero-sum hyperplane of $\mathbb{R}^{\tau + 1}$ (dimension $\tau < N$), so the $N \times N$
Bessel-corrected sliding autocovariance matrix `slidingAutocovMatrix x τ N` is singular
($\det = 0$). -/
theorem det_slidingAutocovMatrix_eq_zero_of_lt (x : ℤ → ℝ) {τ N : ℕ} (hτN : τ < N) :
    (slidingAutocovMatrix x τ N).det = 0 := by
  have hmat : slidingAutocovMatrix x τ N = Matrix.of fun i j : Fin N ↦
      (τ : ℝ)⁻¹ * ∑ m : Fin (τ + 1),
        (timeWindow x τ (i : ℤ) m - windowMean x τ (i : ℤ)) *
          (timeWindow x τ (j : ℤ) m - windowMean x τ (j : ℤ)) := by
    ext i j
    simp only [slidingAutocovMatrix_apply, windowedSampleAutocov_apply, windowedCrossCov_apply,
      Matrix.of_apply]
  rw [hmat]
  exact det_scaled_centeredGram_eq_zero x hτN (τ : ℝ)⁻¹

/-- Because `slidingAutocovMatrix x τ N` has determinant $0$ whenever $\tau < N$, it cannot be
strictly positive definite without regularization (such as the nugget shift in
`nuggetSlidingAutocovMatrix_posDef` or choosing $\tau \ge N$). -/
theorem not_posDef_slidingAutocovMatrix_of_lt (x : ℤ → ℝ) {τ N : ℕ} (hτN : τ < N) :
    ¬ (slidingAutocovMatrix x τ N).PosDef :=
  fun h ↦ absurd (det_slidingAutocovMatrix_eq_zero_of_lt x hτN) h.det_pos.ne'

/-- When $\tau < N$, the $N \times N$ normalized sliding autocovariance matrix
`slidingAutocovMatrixNormalized x τ N` is likewise singular ($\det = 0$). -/
theorem det_slidingAutocovMatrixNormalized_eq_zero_of_lt (x : ℤ → ℝ) {τ N : ℕ} (hτN : τ < N) :
    (slidingAutocovMatrixNormalized x τ N).det = 0 := by
  have hmat : slidingAutocovMatrixNormalized x τ N = Matrix.of fun i j : Fin N ↦
      ((τ : ℝ) + 1)⁻¹ * ∑ m : Fin (τ + 1),
        (timeWindow x τ (i : ℤ) m - windowMean x τ (i : ℤ)) *
          (timeWindow x τ (j : ℤ) m - windowMean x τ (j : ℤ)) := by
    ext i j
    simp only [slidingAutocovMatrixNormalized_apply, windowedCrossCovNormalized_apply,
      Matrix.of_apply]
  rw [hmat]
  exact det_scaled_centeredGram_eq_zero x hτN ((τ : ℝ) + 1)⁻¹

/-- Nugget-regularized sliding autocovariance matrix `nuggetMatrix (slidingAutocovMatrix x τ N) δ`
is unconditionally symmetric positive definite for every $\delta > 0$. -/
theorem nuggetSlidingAutocovMatrix_posDef (x : ℤ → ℝ) (τ N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (nuggetMatrix (slidingAutocovMatrix x τ N) δ).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_slidingAutocovMatrix x τ N) hδ

/-- Even-reflection boundary completion (`\ref{ref_obs_complete}`, lines 468--472): completing a
one-sided sequence $z : \mathbb{N} \to \mathbb{R}$ to $\mathbb{Z}$ via $x_{-t} = x_t$
(`evenReflectExtension z`) preserves $z$ on $\mathbb{N}$ and expresses negative-time window
samples in terms of nonnegative indices $z_{|t - k|}$. -/
theorem evenReflectExtension_slidingAutocov_eq (z : ℕ → ℝ) (τ N : ℕ) (i j : Fin N) :
    slidingAutocovMatrix (evenReflectExtension z) τ N i j =
      (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
        (z ((i : ℤ) - (k : ℤ)).natAbs -
            ((τ : ℝ) + 1)⁻¹ * ∑ m : Fin (τ + 1), z ((i : ℤ) - (m : ℤ)).natAbs) *
          (z ((j : ℤ) - (k : ℤ)).natAbs -
            ((τ : ℝ) + 1)⁻¹ * ∑ m : Fin (τ + 1), z ((j : ℤ) - (m : ℤ)).natAbs) := by
  simp [slidingAutocovMatrix_apply, windowedSampleAutocov_apply, windowedCrossCov_apply,
    windowMean_apply, timeWindow_apply, evenReflectExtension_apply]

/-- First-order autoregressive covariance formula (`\eqref{eq_cov_ar1}`, lines 475--482): for an
$L^2(\mu)$ `AR(1)` process $X_t = \phi_1 X_{t - 1} + \varepsilon_t$ with centered innovations
orthogonal to past states, $\mathrm{Cov}(X_{t + h}, X_t) = \phi_1^h \mathrm{Var}(X_t)$ for all
$t \in \mathbb{Z}$ and $h \in \mathbb{N}$ (and when weakly stationary with $|\phi_1| < 1$,
$\mathrm{Var}(X_t) = \mathrm{Var}(\varepsilon_t) / (1 - \phi_1^2)$). -/
theorem arOne_cov_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X ε : ℤ → Ω → ℝ} (φ₁ : ℝ) (hL2 : ∀ t : ℤ, MemLp (X t) 2 μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ φ₁ * X (t - 1) ω + ε t ω)
    (hε_int : ∀ t : ℤ, Integrable (ε t) μ) (hε_mean : ∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0) (t : ℤ) (h : ℕ) :
    cov[X (t + (h : ℤ)), X t; μ] = φ₁ ^ h * Var[X t; μ] :=
  arOne_cov_add_nat φ₁ hL2 har hε_int hε_mean hcov t h

/-- Specialization of `arOne_cov_formula` to the paper's benchmark parameter $\phi_1 = 0.9 = 9 / 10$
(Example and Figure `\ref{fig_windowed}`, line 476), including the stationary variance
$\mathrm{Var}(X_t) = \frac{100}{19} \mathrm{Var}(\varepsilon_t)$. -/
theorem arOne_pointNine_cov_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X ε : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X μ)
    (har : ∀ t : ℤ, X t =ᵐ[μ] fun ω ↦ (9 / 10 : ℝ) * X (t - 1) ω + ε t ω)
    (hcov : ∀ t s : ℤ, s < t → cov[ε t, X s; μ] = 0) (t : ℤ) (h : ℤ) :
    autocovariance X μ h = (9 / 10 : ℝ) ^ h.natAbs * ((100 / 19 : ℝ) * Var[ε 0; μ]) ∧
      Var[X t; μ] = (100 / 19 : ℝ) * Var[ε t; μ] := by
  have hφ : |(9 / 10 : ℝ)| < 1 := by norm_num
  have hauto := arOne_autocovariance_eq hX har hcov hφ h
  have hvar := arOne_variance_eq hX har hcov hφ t
  refine ⟨?_, ?_⟩
  · rw [hauto]
    ring
  · rw [hvar]
    ring

/-- Concrete nontrivial stationary Gaussian `AR(1)` witness at $\phi_1 = 0.9 = 9 / 10$
(Example and Figure `\ref{fig_windowed}`, line 476): `ar1GaussianProcess (9 / 10)` under the
bi-infinite standard Gaussian sequence measure `stdGaussianSeqMeasure` is weakly stationary with
variance $100 / 19$ and lag-$h$ autocovariance $(9 / 10)^h \cdot (100 / 19)$. -/
theorem arOne_pointNine_gaussian_witness :
    IsWeaklyStationary (ar1GaussianProcess (9 / 10)) stdGaussianSeqMeasure ∧
      Var[ar1GaussianProcess (9 / 10) 0; stdGaussianSeqMeasure] = 100 / 19 ∧
      ∀ h : ℕ,
        cov[ar1GaussianProcess (9 / 10) (h : ℤ), ar1GaussianProcess (9 / 10) 0;
          stdGaussianSeqMeasure] = (9 / 10 : ℝ) ^ h * (100 / 19) := by
  have hφ : |(9 / 10 : ℝ)| < 1 := by norm_num
  have h19 : (1 - (9 / 10 : ℝ) ^ 2)⁻¹ = 100 / 19 := by norm_num
  refine ⟨isWeaklyStationary_ar1GaussianProcess hφ, ?_, fun h ↦ ?_⟩
  · rw [variance_ar1GaussianProcess hφ 0, h19]
  · rw [covariance_ar1GaussianProcess hφ (h : ℤ) 0, zero_sub, Int.natAbs_neg,
      Int.natAbs_natCast, h19, mul_comm]

/-- Concrete nontrivial witness on $(\mathbb{Z} \to \mathrm{Bool}, \bigotimes_{\mathbb{Z}}
\mu_{1/2})$ for structural-break local joint stationarity, non-stationarity, oracle unbiasedness,
exact $-1 / (\tau + 1)$ sample-mean bias, and positive definiteness of a deterministic sliding
autocovariance matrix on $\mathrm{Fin}\, 3$ with $\tau = 3$. -/
theorem slidingAutocov_structuralBreak_witness :
    let μ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let X := structuralBreakProcess 1 3 4 rademacherCoordProcess
    let xSample : ℤ → ℝ := evenReflectExtension
      (fun n : ℕ ↦ if n = 0 then 1 else if n = 2 then 2 else if n = 3 then 5 else 0)
    Nontrivial (ℤ → Bool) ∧
      IsLocallyJointlyStationary X μ (Set.Ici 0) (fun _ : Fin 1 ↦ 5) ∧
      ¬ IsWeaklyStationary X μ ∧
      ∫ ω, oracleWindowedAutocov X μ 2 8 8 ω ∂μ = 1 ∧
      ∫ ω, windowedCrossCovNormalized (fun s ↦ X s ω) (fun s ↦ X s ω) 2 8 8 ∂μ = 2 / 3 ∧
      (slidingAutocovMatrix xSample 3 3).PosDef := by
  intro μ X xSample
  have hw := structuralBreak_rademacher_witness 1 3 (by norm_num) 4 (by norm_num)
  have h45 : (4 : ℤ) + 1 = 5 := by norm_num
  rw [h45] at hw
  obtain ⟨hnt, _, _, hLJS, hnot, hfor⟩ := hw
  obtain ⟨hcov1, hor1, hbias1⟩ := hfor 2 8 (by norm_num) (by norm_num)
  have hnorm_eq :
      ∫ ω, windowedCrossCovNormalized (fun s ↦ X s ω) (fun s ↦ X s ω) 2 8 8 ∂μ = 2 / 3 := by
    rw [hcov1] at hbias1
    linarith
  have hli : LinearIndependent ℝ
      (fun i : Fin 3 ↦ fun k : Fin (3 + 1) ↦
        timeWindow xSample 3 (i : ℤ) k - windowMean xSample 3 (i : ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      timeWindow_apply, windowMean_apply, xSample,
      evenReflectExtension_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ] at h0 h1 h2
    norm_num at h0 h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  exact ⟨hnt, hLJS, hnot, hor1, hnorm_eq, posDef_slidingAutocovMatrix (by decide) hli⟩

end SlidingMatrixAndAR1

end Papers.arxiv_2301_03085
