module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041, https://arxiv.org/abs/2312.07041v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2312_07041.ZeroInflatedGains

/-!
# Goodness-of-Fit and Maximum Likelihood Estimation for Dual Gains

This module formalizes the Kolmogorov–Smirnov goodness-of-fit analysis and maximum likelihood
estimation procedures from Section 5 of Mexi, Shamsi, Besançon, and Le Bodic
(`arXiv:2312.07041v1`).

All results use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and standard Lean
axioms. The empirical cumulative distribution function and Kolmogorov–Smirnov distance reuse
`ProbabilityTheory.empiricalCdfOfFintype` and `ProbabilityTheory.kolmogorovSmirnovDist`.

## Main declarations

- `kolmogorovSmirnovDist_empirical_eq_sSup`, `abs_empiricalCdf_sub_cdf_le_kolmogorovSmirnovDist`,
  `kolmogorovSmirnovDist_empirical_comp_equiv`,
  `kolmogorovSmirnovDist_zeroInflatedGainLaw_zero_le`,
  `one_sub_cdf_le_kolmogorovSmirnovDist_of_le`, `kolmogorovSmirnovDist_pos_of_cdf_lt_one_of_le`:
  Kolmogorov–Smirnov goodness-of-fit bounds on finite empirical samples.
- `zeroMassLogLik`, `zeroMassMLE`, `zeroMassLogLik_le_zeroMassMLE`,
  `zeroMassLogLik_lt_zeroMassMLE_of_ne`, `empiricalCdfOfFintype_zero_eq_zeroMassMLE`:
  Bernoulli MLE for the zero-gain weight `p₀`.
- `expLogLikelihood`, `expMLERate`, `sum_log_exponentialPDFReal_eq_expLogLikelihood`,
  `expMLERate_pos`, `expLogLikelihood_le_expMLERate`, `expLogLikelihood_lt_expMLERate_of_ne`:
  exponential MLE on strictly positive dual gains.
- `paretoLogLikelihood`, `paretoMLEThreshold`, `paretoMLEShape`,
  `sum_log_paretoPDFReal_eq_paretoLogLikelihood`, `paretoLogLikelihood_le_paretoMLE`,
  `paretoLogLikelihood_lt_paretoMLE_of_ne`: joint Pareto MLE.
- `logNormalLogLikelihood`, `logNormalMLEMean`, `logNormalMLEVar`,
  `sum_log_logNormalPDFReal_eq_logNormalLogLikelihood`, `logNormalMLEVar_pos`,
  `logNormalLogLikelihood_le_logNormalMLE`, `logNormalLogLikelihood_lt_logNormalMLE_of_ne`:
  joint log-normal MLE on nonconstant positive dual gains.

## Source correspondence

Corresponds to `arXiv:2312.07041v1`, Section 5 (`\label{sec:distribfitting}`, "The Geometric Mean
of Dual Gains Follows a Mixed Distribution"):
- Kolmogorov–Smirnov comparison of empirical cumulative distributions with candidate laws:
  `kolmogorovSmirnovDist_empirical_eq_sSup`, `kolmogorovSmirnovDist_zeroInflatedGainLaw_zero_le`,
  `kolmogorovSmirnovDist_pos_of_cdf_lt_one_of_le`.
- Fitting zero-atom weight `p_0` and candidate continuous families via maximum likelihood on
  positive dual gains: `zeroMassMLE`, `expMLERate`, `paretoMLEThreshold`, `paretoMLEShape`,
  `logNormalMLEMean`, `logNormalMLEVar`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Empirical Kolmogorov–Smirnov Goodness-of-Fit -/

section KolmogorovSmirnov

/-- The Kolmogorov–Smirnov distance between the empirical measure of `sample` and `μ` equals
the supremum of `|empiricalCdfOfFintype sample x - cdf μ x|` over `x : ℝ`. -/
theorem kolmogorovSmirnovDist_empirical_eq_sSup {κ : Type*} [Fintype κ] [Nonempty κ]
    (sample : κ → ℝ) (μ : Measure ℝ) :
    kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) μ =
      sSup (Set.range fun x : ℝ ↦ |empiricalCdfOfFintype sample x - cdf μ x|) := by
  rw [kolmogorovSmirnovDist_def]
  simp_rw [empiricalCdfOfFintype_def]

/-- Pointwise bound on `|empiricalCdfOfFintype sample x - cdf μ x|` by the Kolmogorov–Smirnov
distance. -/
theorem abs_empiricalCdf_sub_cdf_le_kolmogorovSmirnovDist {κ : Type*} [Fintype κ] [Nonempty κ]
    (sample : κ → ℝ) (μ : Measure ℝ) (x : ℝ) :
    |empiricalCdfOfFintype sample x - cdf μ x| ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) μ := by
  rw [empiricalCdfOfFintype_def]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist _ μ x

/-- Reindexing a nonempty finite sample along an equivalence `e : κ' ≃ κ` preserves its
Kolmogorov–Smirnov distance to `μ`. -/
theorem kolmogorovSmirnovDist_empirical_comp_equiv {κ κ' : Type*} [Fintype κ] [Nonempty κ]
    [Fintype κ'] [Nonempty κ'] (e : κ' ≃ κ) (sample : κ → ℝ) (μ : Measure ℝ) :
    kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (sample ∘ e) : Measure ℝ) μ =
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) μ := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]

/-- When `μ` assigns zero measure to `(-∞, 0]`, the Kolmogorov–Smirnov distance to
`zeroInflatedGainLaw μ p₀` controls the mismatch between `empiricalCdfOfFintype sample 0` and
the zero-atom weight `p₀`. -/
theorem kolmogorovSmirnovDist_zeroInflatedGainLaw_zero_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (sample : κ → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iic 0) = 0)
    (p₀ : unitInterval) :
    |(empiricalCdfOfFintype sample 0 : ℝ) - (p₀ : ℝ)| ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ)
        (zeroInflatedGainLaw μ p₀) := by
  have hcdf0 : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, hμ, ENNReal.toReal_zero]
  have hmix0 : cdf (zeroInflatedGainLaw μ p₀) 0 = (p₀ : ℝ) := by
    rw [cdf_zeroInflatedGainLaw_of_nonneg μ p₀ le_rfl, hcdf0, mul_zero, add_zero]
  simpa only [hmix0] using
    abs_empiricalCdf_sub_cdf_le_kolmogorovSmirnovDist sample (zeroInflatedGainLaw μ p₀) 0

/-- If every observation satisfies `sample k ≤ gMax`, then `1 - cdf μ gMax` lower-bounds the
empirical Kolmogorov–Smirnov distance to `μ`. -/
theorem one_sub_cdf_le_kolmogorovSmirnovDist_of_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} {gMax : ℝ} (hsample : ∀ k, sample k ≤ gMax) (μ : Measure ℝ) :
    1 - cdf μ gMax ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) μ := by
  have h1 : empiricalCdfOfFintype sample gMax = 1 := by
    rw [empiricalCdfOfFintype_def]
    exact cdf_empiricalMeasureOfFintype_eq_one_of_le hsample
  have hle := abs_empiricalCdf_sub_cdf_le_kolmogorovSmirnovDist sample μ gMax
  rwa [h1, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ gMax))] at hle

/-- If every observation satisfies `sample k ≤ gMax` and `cdf μ gMax < 1`, then the empirical
Kolmogorov–Smirnov distance to `μ` is strictly positive. -/
theorem kolmogorovSmirnovDist_pos_of_cdf_lt_one_of_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} {gMax : ℝ} (hsample : ∀ k, sample k ≤ gMax) {μ : Measure ℝ}
    (hcdf : cdf μ gMax < 1) :
    0 < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) μ :=
  lt_of_lt_of_le (sub_pos.mpr hcdf) (one_sub_cdf_le_kolmogorovSmirnovDist_of_le hsample μ)

end KolmogorovSmirnov

/-! ### Zero-Mass Bernoulli Maximum Likelihood Estimation -/

section ZeroMassMLE

/-- Bernoulli log-likelihood `n₀ * log p + n₁ * log (1 - p)` of zero-gain probability `p` for
`n₀` zero gains and `n₁` strictly positive gains. -/
def zeroMassLogLik (n₀ n₁ : ℕ) (p : ℝ) : ℝ :=
  (n₀ : ℝ) * Real.log p + (n₁ : ℝ) * Real.log (1 - p)

/-- Unfolding identity for `zeroMassLogLik`. -/
theorem zeroMassLogLik_def (n₀ n₁ : ℕ) (p : ℝ) :
    zeroMassLogLik n₀ n₁ p = (n₀ : ℝ) * Real.log p + (n₁ : ℝ) * Real.log (1 - p) :=
  (rfl)

/-- Maximum likelihood estimator `n₀ / (n₀ + n₁)` for the zero-atom weight `p₀`. -/
def zeroMassMLE (n₀ n₁ : ℕ) : ℝ :=
  (n₀ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ)

/-- Unfolding identity for `zeroMassMLE`. -/
theorem zeroMassMLE_def (n₀ n₁ : ℕ) :
    zeroMassMLE n₀ n₁ = (n₀ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) :=
  (rfl)

/-- The zero-mass estimator `zeroMassMLE n₀ n₁` is nonnegative. -/
theorem zeroMassMLE_nonneg (n₀ n₁ : ℕ) : 0 ≤ zeroMassMLE n₀ n₁ :=
  div_nonneg (Nat.cast_nonneg n₀) (Nat.cast_nonneg (n₀ + n₁))

/-- The zero-mass estimator `zeroMassMLE n₀ n₁` is at most `1`. -/
theorem zeroMassMLE_le_one (n₀ n₁ : ℕ) : zeroMassMLE n₀ n₁ ≤ 1 := by
  rw [zeroMassMLE_def]
  rcases Nat.eq_zero_or_pos (n₀ + n₁) with h0 | hpos
  · have hn0 : n₀ = 0 := by omega
    simp [hn0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr (Nat.le_add_right n₀ n₁))

/-- When `0 < n₀`, `zeroMassMLE n₀ n₁` is strictly positive. -/
theorem zeroMassMLE_pos {n₀ : ℕ} (hn₀ : 0 < n₀) (n₁ : ℕ) : 0 < zeroMassMLE n₀ n₁ :=
  div_pos (Nat.cast_pos.mpr hn₀) (Nat.cast_pos.mpr (by omega))

/-- When `0 < n₁`, `zeroMassMLE n₀ n₁ < 1`. -/
theorem zeroMassMLE_lt_one (n₀ : ℕ) {n₁ : ℕ} (hn₁ : 0 < n₁) : zeroMassMLE n₀ n₁ < 1 := by
  rw [zeroMassMLE_def, div_lt_one (Nat.cast_pos.mpr (by omega))]
  exact Nat.cast_lt.mpr (by omega)

/-- Complement identity `1 - zeroMassMLE n₀ n₁ = n₁ / (n₀ + n₁)` whenever `0 < n₀ + n₁`. -/
theorem one_sub_zeroMassMLE {n₀ n₁ : ℕ} (hpos : 0 < n₀ + n₁) :
    1 - zeroMassMLE n₀ n₁ = (n₁ : ℝ) / ((n₀ + n₁ : ℕ) : ℝ) := by
  rw [zeroMassMLE_def, one_sub_div (Nat.cast_pos.mpr hpos).ne', Nat.cast_add]
  ring

private lemma zeroMassLogLik_sub_zeroMassMLE_eq {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    zeroMassLogLik n₀ n₁ p - zeroMassLogLik n₀ n₁ (zeroMassMLE n₀ n₁) =
      (n₀ : ℝ) * Real.log (p / zeroMassMLE n₀ n₁) +
        (n₁ : ℝ) * Real.log ((1 - p) / (1 - zeroMassMLE n₀ n₁)) := by
  have hp_hat0 : 0 < zeroMassMLE n₀ n₁ := zeroMassMLE_pos hn₀ n₁
  have hp_hat1 : 0 < 1 - zeroMassMLE n₀ n₁ := sub_pos.mpr (zeroMassMLE_lt_one n₀ hn₁)
  rw [zeroMassLogLik_def, zeroMassLogLik_def, Real.log_div hp0.ne' hp_hat0.ne',
    Real.log_div (sub_pos.mpr hp1).ne' hp_hat1.ne']
  ring

private lemma zeroMass_linear_identity {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (p : ℝ) :
    (n₀ : ℝ) * (p / zeroMassMLE n₀ n₁ - 1) +
      (n₁ : ℝ) * ((1 - p) / (1 - zeroMassMLE n₀ n₁) - 1) = 0 := by
  have hn₀_ne : (n₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn₀).ne'
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn₁).ne'
  rw [one_sub_zeroMassMLE (by omega), zeroMassMLE_def, Nat.cast_add]
  field_simp [hn₀_ne, hn₁_ne]
  ring

/-- Global optimality of `zeroMassMLE n₀ n₁` for the Bernoulli zero-mass log-likelihood over
`p ∈ (0, 1)` whenever `0 < n₀` and `0 < n₁`. -/
theorem zeroMassLogLik_le_zeroMassMLE {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    zeroMassLogLik n₀ n₁ p ≤ zeroMassLogLik n₀ n₁ (zeroMassMLE n₀ n₁) := by
  have hlog0 := Real.log_le_sub_one_of_pos (div_pos hp0 (zeroMassMLE_pos hn₀ n₁))
  have hlog1 := Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hp1) (sub_pos.mpr (zeroMassMLE_lt_one n₀ hn₁)))
  have hmul0 := mul_le_mul_of_nonneg_left hlog0 (Nat.cast_nonneg n₀)
  have hmul1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg n₁)
  linarith [zeroMassLogLik_sub_zeroMassMLE_eq hn₀ hn₁ hp0 hp1, zeroMass_linear_identity hn₀ hn₁ p]

/-- Strict global uniqueness of `zeroMassMLE n₀ n₁` for the Bernoulli zero-mass log-likelihood
over `p ∈ (0, 1)` whenever `0 < n₀` and `0 < n₁`. -/
theorem zeroMassLogLik_lt_zeroMassMLE_of_ne {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ zeroMassMLE n₀ n₁) :
    zeroMassLogLik n₀ n₁ p < zeroMassLogLik n₀ n₁ (zeroMassMLE n₀ n₁) := by
  have hlog0 := Real.log_lt_sub_one_of_pos (div_pos hp0 (zeroMassMLE_pos hn₀ n₁))
    (div_ne_one_of_ne hne)
  have hlog1 := Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hp1) (sub_pos.mpr (zeroMassMLE_lt_one n₀ hn₁)))
  have hmul0 := mul_lt_mul_of_pos_left hlog0 (Nat.cast_pos.mpr hn₀)
  have hmul1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg n₁)
  linarith [zeroMassLogLik_sub_zeroMassMLE_eq hn₀ hn₁ hp0 hp1, zeroMass_linear_identity hn₀ hn₁ p]

/-- For a nonnegative sample `sample : κ → ℝ`, `empiricalCdfOfFintype sample 0` equals
`zeroMassMLE` applied to the counts of zero and strictly positive observations. -/
theorem empiricalCdfOfFintype_zero_eq_zeroMassMLE {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} (hnonneg : ∀ k, 0 ≤ sample k) :
    (empiricalCdfOfFintype sample 0 : ℝ) =
      zeroMassMLE
        (Finset.univ.filter fun k ↦ sample k = 0).card
        (Finset.univ.filter fun k ↦ 0 < sample k).card := by
  classical
  have hcard_eq :
      (Finset.univ.filter fun k ↦ sample k = 0).card +
          (Finset.univ.filter fun k ↦ 0 < sample k).card =
        Fintype.card κ := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (eq_or_lt_of_le (hnonneg k)).imp_left Eq.symm
    · rw [Finset.disjoint_filter]
      intro k _ hk0 hkpos
      exact hkpos.ne' hk0
  have hsum :
      (∑ k : κ, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (sample k)) =
        ((Finset.univ.filter fun k ↦ sample k = 0).card : ℝ) := by
    have hpt :
        (fun k : κ ↦ (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (sample k)) =
          fun k ↦ if sample k = 0 then (1 : ℝ) else 0 := by
      ext k
      by_cases hk : sample k = 0
      · simp [hk]
      · simp [hk, not_le.mpr (lt_of_le_of_ne (hnonneg k) (Ne.symm hk))]
    simp [hpt]
  rw [empiricalCdfOfFintype_apply, hsum, zeroMassMLE_def, hcard_eq, inv_mul_eq_div]

end ZeroMassMLE

/-! ### Exponential Maximum Likelihood Estimation -/

section ExponentialMLE

/-- Exponential log-likelihood `∑ k, (log r - r * y k)` of rate `r` on observed positive dual
gains `y : κ → ℝ`. -/
def expLogLikelihood {κ : Type*} [Fintype κ] (y : κ → ℝ) (r : ℝ) : ℝ :=
  ∑ k, (Real.log r - r * y k)

/-- Unfolding identity for `expLogLikelihood`. -/
theorem expLogLikelihood_def {κ : Type*} [Fintype κ] (y : κ → ℝ) (r : ℝ) :
    expLogLikelihood y r = ∑ k, (Real.log r - r * y k) :=
  (rfl)

/-- For `0 < r` and `∀ k, 0 ≤ y k`, `expLogLikelihood y r` equals the sum of log-densities
`Real.log (exponentialPDFReal r (y k))`. -/
theorem sum_log_exponentialPDFReal_eq_expLogLikelihood {κ : Type*} [Fintype κ] {y : κ → ℝ}
    (hy : ∀ k, 0 ≤ y k) {r : ℝ} (hr : 0 < r) :
    (∑ k, Real.log (exponentialPDFReal r (y k))) = expLogLikelihood y r := by
  rw [expLogLikelihood_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpdf : exponentialPDFReal r (y k) = r * Real.exp (-(r * y k)) := by
    have h1 := congrArg ENNReal.toReal (exponentialPDF_of_nonneg (r := r) (hy k))
    rwa [exponentialPDF, ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr (y k)),
      ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _))] at h1
  rw [hpdf, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Maximum likelihood rate estimator `((∑ k, y k) / card κ)⁻¹` for an exponential distribution on
positive dual gains `y : κ → ℝ`. -/
def expMLERate {κ : Type*} [Fintype κ] (y : κ → ℝ) : ℝ :=
  ((∑ k, y k) / (Fintype.card κ : ℝ))⁻¹

/-- Unfolding identity for `expMLERate`. -/
theorem expMLERate_def {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    expMLERate y = ((∑ k, y k) / (Fintype.card κ : ℝ))⁻¹ :=
  (rfl)

private lemma expMLERate_pos_of_sum_pos {κ : Type*} [Fintype κ] [Nonempty κ] {z : κ → ℝ}
    (hsum : 0 < ∑ k, z k) : 0 < expMLERate z := by
  rw [expMLERate_def]
  exact inv_pos.mpr (div_pos hsum (Nat.cast_pos.mpr Fintype.card_pos))

/-- On a nonempty finite family of strictly positive dual gains, `expMLERate y` is strictly
positive. -/
theorem expMLERate_pos {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ} (hy : ∀ k, 0 < y k) :
    0 < expMLERate y :=
  expMLERate_pos_of_sum_pos (Finset.sum_pos (fun k _ ↦ hy k) Finset.univ_nonempty)

private lemma expLogLikelihood_sub_expMLERate_eq {κ : Type*} [Fintype κ] [Nonempty κ] {z : κ → ℝ}
    (hsum : 0 < ∑ k, z k) {r : ℝ} (hr : 0 < r) :
    expLogLikelihood z r - expLogLikelihood z (expMLERate z) =
      (Fintype.card κ : ℝ) * (Real.log (r / expMLERate z) - (r / expMLERate z - 1)) := by
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hr_hat_pos : 0 < expMLERate z := expMLERate_pos_of_sum_pos hsum
  have hsum_eq : ∑ k, z k = (Fintype.card κ : ℝ) / expMLERate z := by
    rw [expMLERate_def, inv_div, div_div_cancel₀ hcard_ne]
  have heval : ∀ u : ℝ,
      expLogLikelihood z u = (Fintype.card κ : ℝ) * Real.log u - u * ∑ k, z k := fun u ↦ by
    rw [expLogLikelihood_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [heval r, heval (expMLERate z), hsum_eq, mul_div_cancel₀ _ hr_hat_pos.ne',
    Real.log_div hr.ne' hr_hat_pos.ne']
  ring

private lemma expLogLikelihood_le_expMLERate_of_sum_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {z : κ → ℝ} (hsum : 0 < ∑ k, z k) {r : ℝ} (hr : 0 < r) :
    expLogLikelihood z r ≤ expLogLikelihood z (expMLERate z) := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (r / expMLERate z) ≤ r / expMLERate z - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr (expMLERate_pos_of_sum_pos hsum))
  have hdiff := expLogLikelihood_sub_expMLERate_eq hsum hr
  nlinarith

private lemma expLogLikelihood_lt_expMLERate_of_sum_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {z : κ → ℝ} (hsum : 0 < ∑ k, z k) {r : ℝ} (hr : 0 < r) (hne : r ≠ expMLERate z) :
    expLogLikelihood z r < expLogLikelihood z (expMLERate z) := by
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (r / expMLERate z) < r / expMLERate z - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hr (expMLERate_pos_of_sum_pos hsum))
      (div_ne_one_of_ne hne)
  have hdiff := expLogLikelihood_sub_expMLERate_eq hsum hr
  nlinarith

/-- Global optimality of `expMLERate y` for the exponential log-likelihood over all `0 < r`. -/
theorem expLogLikelihood_le_expMLERate {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) {r : ℝ} (hr : 0 < r) :
    expLogLikelihood y r ≤ expLogLikelihood y (expMLERate y) :=
  expLogLikelihood_le_expMLERate_of_sum_pos
    (Finset.sum_pos (fun k _ ↦ hy k) Finset.univ_nonempty) hr

/-- Strict global uniqueness of `expMLERate y` among all positive rates `0 < r`. -/
theorem expLogLikelihood_lt_expMLERate_of_ne {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) {r : ℝ} (hr : 0 < r) (hne : r ≠ expMLERate y) :
    expLogLikelihood y r < expLogLikelihood y (expMLERate y) :=
  expLogLikelihood_lt_expMLERate_of_sum_pos
    (Finset.sum_pos (fun k _ ↦ hy k) Finset.univ_nonempty) hr hne

end ExponentialMLE

/-! ### Pareto Maximum Likelihood Estimation -/

section ParetoMLE

/-- Pareto log-likelihood `∑ k, (log r + r * log t - (r + 1) * log (y k))` of threshold `t` and
shape `r` on positive dual gains `y : κ → ℝ`. -/
def paretoLogLikelihood {κ : Type*} [Fintype κ] (y : κ → ℝ) (t r : ℝ) : ℝ :=
  ∑ k, (Real.log r + r * Real.log t - (r + 1) * Real.log (y k))

/-- Unfolding identity for `paretoLogLikelihood`. -/
theorem paretoLogLikelihood_def {κ : Type*} [Fintype κ] (y : κ → ℝ) (t r : ℝ) :
    paretoLogLikelihood y t r =
      ∑ k, (Real.log r + r * Real.log t - (r + 1) * Real.log (y k)) :=
  (rfl)

/-- When `0 < t`, `0 < r`, and `∀ k, t ≤ y k`, `paretoLogLikelihood y t r` equals the sum of
log-densities `Real.log (paretoPDFReal t r (y k))`. -/
theorem sum_log_paretoPDFReal_eq_paretoLogLikelihood {κ : Type*} [Fintype κ] {y : κ → ℝ}
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hty : ∀ k, t ≤ y k) :
    (∑ k, Real.log (paretoPDFReal t r (y k))) = paretoLogLikelihood y t r := by
  rw [paretoLogLikelihood_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hy_pos : 0 < y k := ht.trans_le (hty k)
  have ht_pow_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht r
  have hy_pow_pos : 0 < (y k) ^ (-(r + 1)) := Real.rpow_pos_of_pos hy_pos (-(r + 1))
  rw [paretoPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd (hty k) h),
    Real.log_mul (mul_pos hr ht_pow_pos).ne' hy_pow_pos.ne',
    Real.log_mul hr.ne' ht_pow_pos.ne', Real.log_rpow ht, Real.log_rpow hy_pos]
  ring

/-- Maximum likelihood threshold estimator `min_k y_k` for a Pareto distribution fitted on a
nonempty finite sample `y : κ → ℝ`. -/
def paretoMLEThreshold {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty y

/-- Unfolding identity for `paretoMLEThreshold`. -/
theorem paretoMLEThreshold_def {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) :
    paretoMLEThreshold y = Finset.univ.inf' Finset.univ_nonempty y :=
  (rfl)

/-- Every observation `y k` is bounded below by `paretoMLEThreshold y`. -/
theorem paretoMLEThreshold_le {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) (k : κ) :
    paretoMLEThreshold y ≤ y k :=
  Finset.inf'_le y (Finset.mem_univ k)

/-- A threshold `t` is at most `paretoMLEThreshold y` if and only if `t ≤ y k` for every `k`. -/
@[simp, grind =]
theorem le_paretoMLEThreshold_iff {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ} {t : ℝ} :
    t ≤ paretoMLEThreshold y ↔ ∀ k, t ≤ y k := by
  rw [paretoMLEThreshold_def, Finset.le_inf'_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- On strictly positive dual gains, `paretoMLEThreshold y` is strictly positive. -/
theorem paretoMLEThreshold_pos {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) : 0 < paretoMLEThreshold y := by
  rw [paretoMLEThreshold_def, Finset.lt_inf'_iff]
  exact fun k _ ↦ hy k

/-- Maximum likelihood shape estimator `((∑ k, log (y k / paretoMLEThreshold y)) / card κ)⁻¹` for
a Pareto distribution fitted on positive dual gains `y : κ → ℝ`. -/
def paretoMLEShape {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) : ℝ :=
  ((∑ k, Real.log (y k / paretoMLEThreshold y)) / (Fintype.card κ : ℝ))⁻¹

/-- Unfolding identity for `paretoMLEShape`. -/
theorem paretoMLEShape_def {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) :
    paretoMLEShape y =
      ((∑ k, Real.log (y k / paretoMLEThreshold y)) / (Fintype.card κ : ℝ))⁻¹ :=
  (rfl)

private lemma paretoMLEShape_eq_expMLERate {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) :
    paretoMLEShape y = expMLERate (fun k ↦ Real.log (y k / paretoMLEThreshold y)) :=
  (rfl)

private lemma sum_log_div_paretoMLEThreshold_pos {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ < y k₂) :
    0 < ∑ k, Real.log (y k / paretoMLEThreshold y) := by
  have ht_pos : 0 < paretoMLEThreshold y := paretoMLEThreshold_pos hy
  obtain ⟨k₁, k₂, hk12⟩ := hvar
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₂, Finset.mem_univ k₂, ?_⟩
  · exact Real.log_nonneg ((one_le_div ht_pos).mpr (paretoMLEThreshold_le y k))
  · exact Real.log_pos
      ((one_lt_div ht_pos).mpr (lt_of_le_of_lt (paretoMLEThreshold_le y k₁) hk12))

/-- When positive dual gains take at least two distinct values (`∃ k₁ k₂, y k₁ < y k₂`),
`paretoMLEShape y` is strictly positive. -/
theorem paretoMLEShape_pos {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ < y k₂) : 0 < paretoMLEShape y := by
  rw [paretoMLEShape_eq_expMLERate]
  exact expMLERate_pos_of_sum_pos (sum_log_div_paretoMLEThreshold_pos hy hvar)

private lemma paretoLogLikelihood_threshold_eq {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (r : ℝ) :
    paretoLogLikelihood y (paretoMLEThreshold y) r =
      expLogLikelihood (fun k ↦ Real.log (y k / paretoMLEThreshold y)) r -
        ∑ k, Real.log (y k) := by
  have ht_pos : 0 < paretoMLEThreshold y := paretoMLEThreshold_pos hy
  rw [paretoLogLikelihood_def, expLogLikelihood_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.log_div (hy k).ne' ht_pos.ne']
  ring

/-- Global optimality of `(paretoMLEThreshold y, paretoMLEShape y)` for the Pareto log-likelihood
over all admissible `(t, r)` with `0 < t`, `∀ k, t ≤ y k`, and `0 < r`, for nonconstant `y`. -/
theorem paretoLogLikelihood_le_paretoMLE {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hvar : ∃ k₁ k₂, y k₁ < y k₂) {t r : ℝ} (ht : 0 < t) (hty : ∀ k, t ≤ y k) (hr : 0 < r) :
    paretoLogLikelihood y t r ≤
      paretoLogLikelihood y (paretoMLEThreshold y) (paretoMLEShape y) := by
  have hy : ∀ k, 0 < y k := fun k ↦ ht.trans_le (hty k)
  have hlog_t := Real.log_le_log ht (le_paretoMLEThreshold_iff.mpr hty)
  have hstep1 : paretoLogLikelihood y t r ≤ paretoLogLikelihood y (paretoMLEThreshold y) r := by
    rw [paretoLogLikelihood_def, paretoLogLikelihood_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [mul_le_mul_of_nonneg_left hlog_t hr.le]
  have hstep2 : paretoLogLikelihood y (paretoMLEThreshold y) r ≤
      paretoLogLikelihood y (paretoMLEThreshold y) (paretoMLEShape y) := by
    rw [paretoLogLikelihood_threshold_eq hy r,
      paretoLogLikelihood_threshold_eq hy (paretoMLEShape y), paretoMLEShape_eq_expMLERate]
    exact sub_le_sub_right (expLogLikelihood_le_expMLERate_of_sum_pos
      (sum_log_div_paretoMLEThreshold_pos hy hvar) hr) _
  exact hstep1.trans hstep2

/-- Strict global uniqueness of `(paretoMLEThreshold y, paretoMLEShape y)` over all `0 < t`,
`∀ k, t ≤ y k`, and `0 < r`. -/
theorem paretoLogLikelihood_lt_paretoMLE_of_ne {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hvar : ∃ k₁ k₂, y k₁ < y k₂) {t r : ℝ} (ht : 0 < t) (hty : ∀ k, t ≤ y k) (hr : 0 < r)
    (hne : (t, r) ≠ (paretoMLEThreshold y, paretoMLEShape y)) :
    paretoLogLikelihood y t r <
      paretoLogLikelihood y (paretoMLEThreshold y) (paretoMLEShape y) := by
  have hy : ∀ k, 0 < y k := fun k ↦ ht.trans_le (hty k)
  rcases (le_paretoMLEThreshold_iff.mpr hty).lt_or_eq with ht_lt | rfl
  · have hlog_lt := Real.log_lt_log ht ht_lt
    have hstep1 : paretoLogLikelihood y t r < paretoLogLikelihood y (paretoMLEThreshold y) r := by
      rw [paretoLogLikelihood_def, paretoLogLikelihood_def]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
      linarith [mul_lt_mul_of_pos_left hlog_lt hr]
    have hstep2 : paretoLogLikelihood y (paretoMLEThreshold y) r ≤
        paretoLogLikelihood y (paretoMLEThreshold y) (paretoMLEShape y) := by
      rw [paretoLogLikelihood_threshold_eq hy r,
        paretoLogLikelihood_threshold_eq hy (paretoMLEShape y), paretoMLEShape_eq_expMLERate]
      exact sub_le_sub_right (expLogLikelihood_le_expMLERate_of_sum_pos
        (sum_log_div_paretoMLEThreshold_pos hy hvar) hr) _
    exact hstep1.trans_le hstep2
  · have hr_ne : r ≠ paretoMLEShape y := fun hr_eq ↦ hne (Prod.ext rfl hr_eq)
    rw [paretoLogLikelihood_threshold_eq hy r,
      paretoLogLikelihood_threshold_eq hy (paretoMLEShape y), paretoMLEShape_eq_expMLERate]
    exact sub_lt_sub_right (expLogLikelihood_lt_expMLERate_of_sum_pos
      (sum_log_div_paretoMLEThreshold_pos hy hvar) hr hr_ne) _

end ParetoMLE

/-! ### Log-Normal Maximum Likelihood Estimation -/

section LogNormalMLE

/-- Log-normal log-likelihood
`∑ k, (-(1/2) * log (2 * π * v) - log (y k) - (log (y k) - m)^2 / (2 * v))` of log-mean `m`
and log-variance `v` on positive dual gains `y : κ → ℝ`. -/
def logNormalLogLikelihood {κ : Type*} [Fintype κ] (y : κ → ℝ) (m v : ℝ) : ℝ :=
  ∑ k, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - Real.log (y k) -
    (Real.log (y k) - m) ^ 2 / (2 * v))

/-- Unfolding identity for `logNormalLogLikelihood`. -/
theorem logNormalLogLikelihood_def {κ : Type*} [Fintype κ] (y : κ → ℝ) (m v : ℝ) :
    logNormalLogLikelihood y m v =
      ∑ k, (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - Real.log (y k) -
        (Real.log (y k) - m) ^ 2 / (2 * v)) :=
  (rfl)

/-- For `0 < v` and `∀ k, 0 < y k`, `logNormalLogLikelihood y m (v : ℝ)` equals the sum of
log-densities `Real.log (TauCeti.Probability.logNormalPDFReal m v (y k))`. -/
theorem sum_log_logNormalPDFReal_eq_logNormalLogLikelihood {κ : Type*} [Fintype κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (∑ k, Real.log (TauCeti.Probability.logNormalPDFReal m v (y k))) =
      logNormalLogLikelihood y m (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have h2pv_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hsqrt_pos : 0 < √(2 * Real.pi * (v : ℝ)) := Real.sqrt_pos.mpr h2pv_pos
  rw [logNormalLogLikelihood_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.logNormalPDFReal_of_pos (hy k) m v,
    Real.log_mul (inv_pos.mpr (mul_pos (hy k) hsqrt_pos)).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul (hy k).ne' hsqrt_pos.ne', Real.log_sqrt h2pv_pos.le,
    Real.log_exp]
  ring

/-- Maximum likelihood log-mean estimator `(∑ k, log (y k)) / card κ` on positive dual gains. -/
def logNormalMLEMean {κ : Type*} [Fintype κ] (y : κ → ℝ) : ℝ :=
  (∑ k, Real.log (y k)) / (Fintype.card κ : ℝ)

/-- Unfolding identity for `logNormalMLEMean`. -/
theorem logNormalMLEMean_def {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    logNormalMLEMean y = (∑ k, Real.log (y k)) / (Fintype.card κ : ℝ) :=
  (rfl)

/-- Maximum likelihood log-variance estimator `(∑ k, (log (y k) - logNormalMLEMean y)^2) / card κ`
on positive dual gains. -/
def logNormalMLEVar {κ : Type*} [Fintype κ] (y : κ → ℝ) : ℝ :=
  (∑ k, (Real.log (y k) - logNormalMLEMean y) ^ 2) / (Fintype.card κ : ℝ)

/-- Unfolding identity for `logNormalMLEVar`. -/
theorem logNormalMLEVar_def {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    logNormalMLEVar y =
      (∑ k, (Real.log (y k) - logNormalMLEMean y) ^ 2) / (Fintype.card κ : ℝ) :=
  (rfl)

/-- The log-normal variance estimator `logNormalMLEVar y` is nonnegative. -/
theorem logNormalMLEVar_nonneg {κ : Type*} [Fintype κ] (y : κ → ℝ) :
    0 ≤ logNormalMLEVar y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- When positive dual gains take at least two distinct values (`∃ k₁ k₂, y k₁ ≠ y k₂`),
`logNormalMLEVar y` is strictly positive. -/
theorem logNormalMLEVar_pos {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ ≠ y k₂) : 0 < logNormalMLEVar y := by
  obtain ⟨k₁, k₂, hne⟩ := hvar
  have hlog_ne : Real.log (y k₁) ≠ Real.log (y k₂) :=
    fun heq ↦ hne (Real.log_injOn_pos (hy k₁) (hy k₂) heq)
  have hex : ∃ k, Real.log (y k) - logNormalMLEMean y ≠ 0 := by
    by_cases h1 : Real.log (y k₁) = logNormalMLEMean y
    · exact ⟨k₂, sub_ne_zero.mpr fun h2 ↦ hlog_ne (h1.trans h2.symm)⟩
    · exact ⟨k₁, sub_ne_zero.mpr h1⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hsum_pos : 0 < ∑ k, (Real.log (y k) - logNormalMLEMean y) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  rw [logNormalMLEVar_def]
  exact div_pos hsum_pos (Nat.cast_pos.mpr Fintype.card_pos)

private lemma sum_sq_log_sub_eq {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) (m : ℝ) :
    ∑ k, (Real.log (y k) - m) ^ 2 =
      (Fintype.card κ : ℝ) * (logNormalMLEVar y + (m - logNormalMLEMean y) ^ 2) := by
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsum_log : ∑ k, Real.log (y k) = (Fintype.card κ : ℝ) * logNormalMLEMean y := by
    rw [logNormalMLEMean_def, mul_div_cancel₀ _ hcard_ne]
  have hsum_sq : ∑ k, (Real.log (y k) - logNormalMLEMean y) ^ 2 =
      (Fintype.card κ : ℝ) * logNormalMLEVar y := by
    rw [logNormalMLEVar_def, mul_div_cancel₀ _ hcard_ne]
  have hcenter : ∑ k, (Real.log (y k) - logNormalMLEMean y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_log,
      sub_self]
  have hexp : ∑ k, (Real.log (y k) - m) ^ 2 =
      ∑ k, ((Real.log (y k) - logNormalMLEMean y) ^ 2 +
        2 * (logNormalMLEMean y - m) * (Real.log (y k) - logNormalMLEMean y) +
        (m - logNormalMLEMean y) ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_sq]
  ring

private lemma logNormalLogLikelihood_sub_logNormalMLE_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    {y : κ → ℝ} (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ ≠ y k₂) (m : ℝ) {v : ℝ}
    (hv : 0 < v) :
    logNormalLogLikelihood y m v -
        logNormalLogLikelihood y (logNormalMLEMean y) (logNormalMLEVar y) =
      ((Fintype.card κ : ℝ) / 2) *
          (Real.log (logNormalMLEVar y / v) - (logNormalMLEVar y / v - 1)) -
        (Fintype.card κ : ℝ) * (m - logNormalMLEMean y) ^ 2 / (2 * v) := by
  have hv_hat : 0 < logNormalMLEVar y := logNormalMLEVar_pos hy hvar
  have h2pv_pos : 0 < 2 * Real.pi * v := by positivity
  have h2pv_hat_pos : 0 < 2 * Real.pi * logNormalMLEVar y := by positivity
  have heval : ∀ u w : ℝ, logNormalLogLikelihood y u w =
      -((Fintype.card κ : ℝ) / 2) * Real.log (2 * Real.pi * w) - ∑ k, Real.log (y k) -
        (Fintype.card κ : ℝ) *
          (logNormalMLEVar y + (u - logNormalMLEMean y) ^ 2) / (2 * w) := by
    intro u w
    rw [logNormalLogLikelihood_def, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, sum_sq_log_sub_eq y u]
    ring
  rw [heval m v, heval (logNormalMLEMean y) (logNormalMLEVar y), sub_self,
    zero_pow two_ne_zero, add_zero]
  have hlog_ratio : Real.log (2 * Real.pi * logNormalMLEVar y) - Real.log (2 * Real.pi * v) =
      Real.log (logNormalMLEVar y / v) := by
    rw [← Real.log_div h2pv_hat_pos.ne' h2pv_pos.ne']
    congr 1
    field_simp
  rw [← hlog_ratio]
  field_simp [hv.ne', hv_hat.ne']
  ring

/-- Global optimality of `(logNormalMLEMean y, logNormalMLEVar y)` for the log-normal
log-likelihood over all `m : ℝ` and `0 < v`, on nonconstant positive dual gains `y : κ → ℝ`. -/
theorem logNormalLogLikelihood_le_logNormalMLE {κ : Type*} [Fintype κ] [Nonempty κ] {y : κ → ℝ}
    (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ ≠ y k₂) (m : ℝ) {v : ℝ} (hv : 0 < v) :
    logNormalLogLikelihood y m v ≤
      logNormalLogLikelihood y (logNormalMLEMean y) (logNormalMLEVar y) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (logNormalMLEVar_pos hy hvar) hv)
  have hcard : 0 ≤ (Fintype.card κ : ℝ) / 2 := by positivity
  have h1 := mul_nonpos_of_nonneg_of_nonpos hcard (sub_nonpos.mpr hlog)
  have h2 : 0 ≤ (Fintype.card κ : ℝ) * (m - logNormalMLEMean y) ^ 2 / (2 * v) := by positivity
  linarith [logNormalLogLikelihood_sub_logNormalMLE_eq hy hvar m hv]

/-- Strict global uniqueness of `(logNormalMLEMean y, logNormalMLEVar y)` for the log-normal
log-likelihood over all `m : ℝ` and `0 < v`, on nonconstant positive dual gains `y : κ → ℝ`. -/
theorem logNormalLogLikelihood_lt_logNormalMLE_of_ne {κ : Type*} [Fintype κ] [Nonempty κ]
    {y : κ → ℝ} (hy : ∀ k, 0 < y k) (hvar : ∃ k₁ k₂, y k₁ ≠ y k₂) {m v : ℝ} (hv : 0 < v)
    (hne : (m, v) ≠ (logNormalMLEMean y, logNormalMLEVar y)) :
    logNormalLogLikelihood y m v <
      logNormalLogLikelihood y (logNormalMLEMean y) (logNormalMLEVar y) := by
  have hv_hat : 0 < logNormalMLEVar y := logNormalMLEVar_pos hy hvar
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff := logNormalLogLikelihood_sub_logNormalMLE_eq hy hvar m hv
  by_cases hv_eq : v = logNormalMLEVar y
  · have hm_ne : m ≠ logNormalMLEMean y := fun hm_eq ↦ hne (Prod.ext hm_eq hv_eq)
    have h1 : Real.log (logNormalMLEVar y / v) - (logNormalMLEVar y / v - 1) = 0 := by
      rw [hv_eq, div_self hv_hat.ne', Real.log_one, sub_self, sub_zero]
    have h2 : 0 < (Fintype.card κ : ℝ) * (m - logNormalMLEMean y) ^ 2 / (2 * v) :=
      div_pos (mul_pos hcard_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne))) (by positivity)
    rw [h1, mul_zero, zero_sub] at hdiff
    linarith
  · have hlog :=
      Real.log_lt_sub_one_of_pos (div_pos hv_hat hv) (div_ne_one_of_ne (Ne.symm hv_eq))
    have h1 := mul_neg_of_pos_of_neg (by positivity : 0 < (Fintype.card κ : ℝ) / 2)
      (sub_neg.mpr hlog)
    have h2 : 0 ≤ (Fintype.card κ : ℝ) * (m - logNormalMLEMean y) ^ 2 / (2 * v) := by positivity
    linarith

end LogNormalMLE

end Papers.arxiv_2312_07041
