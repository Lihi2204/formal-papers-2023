module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Fout, Bailey K. Fosdick, "Fr\'echet
   Covariance and MANOVA Tests for Random Objects in Multiple Metric Spaces", arXiv:2306.12066,
   https://arxiv.org/abs/2306.12066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2306_12066.Basic
public import Papers.arxiv_2306_12066.Covariance
public import TauCeti.MeasureTheory.Measure.FrechetMean.Empirical

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Consistency of Sample Fréchet Means and Sample Fréchet Covariance

This module formalizes Assumption A.1, consistency of sample Fréchet means on separable and Polish
metric spaces, and Theorem 1 (weak consistency of the sample Fréchet covariance, together with its
full `A + B + C` proof from Appendix D) of Fout and Fosdick (`arXiv:2306.12066`, `v1`).

## Main declarations

* `Papers.arxiv_2306_12066.samplePrefix`: finite prefix `(X 0 ω, …, X (n - 1) ω)` of a random
  object sequence, bridged to `TauCeti.Probability.empiricalMeasure` and
  `TauCeti.Probability.empiricalMeasureOfFintype`.
* `Papers.arxiv_2306_12066.HasWellSeparatedFrechetMean`: well-separated uniqueness condition on
  population Fréchet means, formulated with an explicit positive variance gap `δ > 0` to avoid the
  `sInf ∅ = 0` junk value on bounded metric spaces, and shown equivalent to the strict `sInf`
  inequality whenever the exterior `{ω | ε < dist ω μ}` is nonempty
  (`sInf_gt_of_hasWellSeparatedFrechetMean`, `hasWellSeparatedFrechetMean_iff_sInf_gt`), and
  automatic on compact metric spaces with a unique Fréchet mean
  (`hasWellSeparatedFrechetMean_of_compact_unique`).
* `Papers.arxiv_2306_12066.tendsto_sampleFrechetMean_ae_of_wellSeparated`,
  `Papers.arxiv_2306_12066.tendstoInMeasure_sampleFrechetMean_of_wellSeparated`,
  `Papers.arxiv_2306_12066.tendstoInMeasure_sampleFrechetMean_of_wellSeparated_polish`: almost
  sure and in-probability consistency of sample Fréchet means under `HasWellSeparatedFrechetMean`.
* `Papers.arxiv_2306_12066.tendstoInMeasure_sampleMean_of_bounded_iid`: weak law of large
  numbers for bounded pairwise independent identically distributed scalar sequences via
  second-moment sample-mean variance bounds and Chebyshev's inequality.
* `Papers.arxiv_2306_12066.covDecompA`, `Papers.arxiv_2306_12066.covDecompB`,
  `Papers.arxiv_2306_12066.covDecompC`,
  `Papers.arxiv_2306_12066.sampleFrechetCov_sub_frechetCov_eq`,
  `Papers.arxiv_2306_12066.tendstoInMeasure_sampleFrechetCov_of_consistent_means`: deterministic
  `A + B + C` decomposition, triangle-inequality bounds, and Slutsky reduction for sample Fréchet
  covariance.
* `Papers.arxiv_2306_12066.sampleFrechetCov_tendstoInMeasure`,
  `Papers.arxiv_2306_12066.sampleFrechetCov_tendstoInMeasure_of_polish`,
  `Papers.arxiv_2306_12066.sampleFrechetCovMatrix_entry_tendstoInMeasure`: weak consistency of
  sample Fréchet covariance and covariance-matrix entries under standard Lean axioms.

## Source correspondence

* Section 4 (`main.tex` lines 360–375): Assumption A.1 (line 363) and Theorem 1
  (`\label{thm:cov_consistency}`, lines 370–373).
* Appendix D (`main.tex` lines 957–988): complete `A + B + C` decomposition proof of Theorem 1.

## Formalization Notes

In Assumption A.1 (`main.tex` line 363), the strict inequality
$\inf_{d(\omega, \mu_s) > \epsilon} E[d^2(\omega, X_s)] > E[d^2(\mu_s, X_s)]$ relies on the
extended-real convention $\inf \emptyset = +\infty$ when $\epsilon$ exceeds the metric diameter of
a bounded space $\Omega_s$ (boundedness of both spaces is explicitly invoked in the proof on lines
985–986). `HasWellSeparatedFrechetMean` encodes this gap directly via `∃ δ > 0` for all `ε > 0`,
matching the strict `sInf` inequality whenever `{ω | ε < dist ω μ}` is nonempty while remaining
satisfiable on bounded metric spaces.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. Sample Prefixes and Well-Separated Fréchet Means -/

section SamplePrefixAndSeparation

/-- Finite prefix `(X 0 ω, …, X (n - 1) ω)` of an observation process `X : ℕ → Ω₀ → Ω` at outcome
`ω`. -/
def samplePrefix {Ω₀ Ω : Type*} (X : ℕ → Ω₀ → Ω) (n : ℕ) (ω : Ω₀) : Fin n → Ω :=
  fun i ↦ X i.1 ω

/-- Definitional unfolding of `samplePrefix`. -/
theorem samplePrefix_def {Ω₀ Ω : Type*} (X : ℕ → Ω₀ → Ω) (n : ℕ) (ω : Ω₀) :
    samplePrefix X n ω = fun i ↦ X i.1 ω := by
  rfl

/-- Coordinate evaluation of `samplePrefix`. -/
@[simp, grind =]
theorem samplePrefix_apply {Ω₀ Ω : Type*} (X : ℕ → Ω₀ → Ω) (n : ℕ) (ω : Ω₀) (i : Fin n) :
    samplePrefix X n ω i = X i.1 ω := by
  rfl

/-- `sampleEmpiricalMeasure` of the `(n + 1)`-sample prefix `samplePrefix X (n + 1) ω` coincides
with `TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n`. -/
theorem sampleEmpiricalMeasure_samplePrefix_succ {Ω₀ Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω₀ → Ω) (n : ℕ) (ω : Ω₀) :
    sampleEmpiricalMeasure (samplePrefix X (n + 1) ω) =
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure Ω) := by
  rw [sampleEmpiricalMeasure_eq_inv_smul_sum, TauCeti.Probability.empiricalMeasure_toMeasure,
    ← Finset.smul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (X i ω)) (n + 1)

/-- For a nonempty index `Fin n`, `sampleEmpiricalMeasure` agrees as a `Measure` with
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem sampleEmpiricalMeasure_eq_empiricalMeasureOfFintype {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [Nonempty (Fin n)] (X : Fin n → Ω) :
    sampleEmpiricalMeasure X = (TauCeti.Probability.empiricalMeasureOfFintype X : Measure Ω) := by
  rw [sampleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]

/-- Well-separated uniqueness of a population Fréchet mean `μ` of `P`: `μ` is the unique Fréchet
mean of `P`, and for every radius `ε > 0` there is a strict variance margin `δ > 0` separating `μ`
from all points at distance strictly greater than `ε`. Formulated with `∃ δ > 0` so that bounded
spaces remain non-vacuous when `{ω | ε < dist ω μ}` is empty. -/
def HasWellSeparatedFrechetMean {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Ω) : Prop :=
  IsFrechetMean P μ ∧
    (∀ ω : Ω, IsFrechetMean P ω → ω = μ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ω : Ω, ε < dist ω μ → frechetVariance P μ + δ ≤ frechetVariance P ω

/-- Definitional unfolding of `HasWellSeparatedFrechetMean`. -/
theorem hasWellSeparatedFrechetMean_def {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Ω) :
    HasWellSeparatedFrechetMean P μ =
      (IsFrechetMean P μ ∧
        (∀ ω : Ω, IsFrechetMean P ω → ω = μ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ ω : Ω, ε < dist ω μ → frechetVariance P μ + δ ≤ frechetVariance P ω) := by
  rfl

/-- Characterization of `HasWellSeparatedFrechetMean`. -/
@[simp, grind =]
theorem hasWellSeparatedFrechetMean_iff {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Ω} :
    HasWellSeparatedFrechetMean P μ ↔
      IsFrechetMean P μ ∧
        (∀ ω : Ω, IsFrechetMean P ω → ω = μ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ ω : Ω, ε < dist ω μ → frechetVariance P μ + δ ≤ frechetVariance P ω := by
  rfl

/-- Whenever the exterior `{ω | ε < dist ω μ}` is nonempty, `HasWellSeparatedFrechetMean P μ`
implies the strict infimum gap
`frechetVariance P μ < sInf ((frechetVariance P) '' {ω | ε < dist ω μ})`. -/
theorem sInf_gt_of_hasWellSeparatedFrechetMean {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Ω} (h : HasWellSeparatedFrechetMean P μ)
    {ε : ℝ} (hε : 0 < ε) (hne : {ω : Ω | ε < dist ω μ}.Nonempty) :
    frechetVariance P μ < sInf ((frechetVariance P) '' {ω : Ω | ε < dist ω μ}) := by
  obtain ⟨δ, hδ, hgap⟩ := h.2.2 ε hε
  have hle : frechetVariance P μ + δ ≤
      sInf ((frechetVariance P) '' {ω : Ω | ε < dist ω μ}) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact hgap ω hω
  linarith

/-- Equivalence between `HasWellSeparatedFrechetMean` and the strict `sInf` inequality guarded on
nonempty exteriors `{ω | ε < dist ω μ}`. -/
theorem hasWellSeparatedFrechetMean_iff_sInf_gt {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Ω} :
    HasWellSeparatedFrechetMean P μ ↔
      IsFrechetMean P μ ∧
        (∀ ω : Ω, IsFrechetMean P ω → ω = μ) ∧
        ∀ ε : ℝ, 0 < ε → {ω : Ω | ε < dist ω μ}.Nonempty →
          frechetVariance P μ < sInf ((frechetVariance P) '' {ω : Ω | ε < dist ω μ}) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun ε hε hne ↦ sInf_gt_of_hasWellSeparatedFrechetMean h hε hne⟩,
    fun ⟨hmean, huniq, hinf⟩ ↦ ⟨hmean, huniq, fun ε hε ↦ ?_⟩⟩
  rcases Set.eq_empty_or_nonempty {ω : Ω | ε < dist ω μ} with hemp | hne
  · refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    have hmem : ω ∈ ({ω : Ω | ε < dist ω μ} : Set Ω) := hω
    rw [hemp] at hmem
    exact False.elim hmem
  · have hlt := hinf ε hε hne
    have hbdd : BddBelow ((frechetVariance P) '' {ω : Ω | ε < dist ω μ}) :=
      ⟨0, by rintro _ ⟨ω, -, rfl⟩; exact frechetVariance_nonneg P ω⟩
    refine ⟨sInf ((frechetVariance P) '' {ω : Ω | ε < dist ω μ}) - frechetVariance P μ,
      sub_pos.mpr hlt, fun ω hω ↦ ?_⟩
    linarith [csInf_le hbdd ⟨ω, hω, rfl⟩]

/-- Any population Fréchet mean of `P` witnesses that `P` has finite quadratic moment and
integrable squared distances from every point. -/
theorem hasFiniteMoment_two_and_integrable_dist_sq_of_isFrechetMean {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω} (hμ : IsFrechetMean P μ) :
    TauCeti.HasFiniteMoment 2 P ∧ ∀ ω : Ω, Integrable (fun x ↦ dist ω x ^ 2) P := by
  have hrad_ne_top : TauCeti.frechetRadius 2 P μ ≠ ⊤ :=
    (TauCeti.isFrechetBarycenter_iff.mp (isFrechetMean_iff.mp hμ)).1
  have hmem : MemLp (fun y ↦ edist μ y) 2 P := by
    rw [memLp_iff, ← TauCeti.frechetRadius_def]
    exact hrad_ne_top.lt_top
  have hInt_μ : Integrable (fun x ↦ dist μ x ^ 2) P := by
    have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (continuous_const.edist continuous_id).measurable.aemeasurable
      (μ := P) (x := μ)
    have hlt_top : ∫⁻ y, ENNReal.ofReal (dist μ y ^ 2) ∂P < ⊤ := by
      have hcongr : ∫⁻ y, ENNReal.ofReal (dist μ y ^ 2) ∂P = TauCeti.frechetPower 2 P μ := by
        rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat]
        refine lintegral_congr fun y ↦ ?_
        rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
      rw [hcongr, ← hpow, ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg two_pos.le hrad_ne_top
    exact ⟨(stronglyMeasurable_dist_sq μ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr hlt_top⟩
  exact ⟨TauCeti.hasFiniteMoment_def.mpr ⟨μ, hmem⟩,
    fun ω ↦ integrable_dist_sq_of_one hInt_μ⟩

/-- Expresses `TauCeti.frechetRadius 2 P ω` as `ENNReal.ofReal √(frechetVariance P ω)` whenever
`dist ω · ^ 2` is integrable. -/
private theorem frechetRadius_two_eq_ofReal_sqrt_frechetVariance {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω} {ω : Ω}
    (hInt : Integrable (fun x ↦ dist ω x ^ 2) P) :
    TauCeti.frechetRadius 2 P ω = ENNReal.ofReal √(frechetVariance P ω) := by
  have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top (continuous_const.edist continuous_id).measurable.aemeasurable
    (μ := P) (x := ω)
  rw [ENNReal.toReal_ofNat, frechetPower_two_eq_ofReal_frechetVariance hInt] at hpow
  have hrad_ne_top : TauCeti.frechetRadius 2 P ω ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos two_pos] at hpow
    exact ENNReal.ofReal_ne_top hpow.symm
  have hsq : ((TauCeti.frechetRadius 2 P ω).toReal) ^ 2 = frechetVariance P ω := by
    have h1 : ENNReal.ofReal (((TauCeti.frechetRadius 2 P ω).toReal) ^ 2) =
        ENNReal.ofReal (frechetVariance P ω) := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.rpow_two,
        ENNReal.ofReal_toReal hrad_ne_top, hpow]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (frechetVariance_nonneg P ω)).mp h1
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hrad_ne_top]

/-- On a compact metric space, uniqueness of the population Fréchet mean of a probability measure
automatically implies `HasWellSeparatedFrechetMean` by continuity of `frechetVariance` and
compactness of exterior annuli `{ω | ε ≤ dist ω μ}`. -/
theorem hasWellSeparatedFrechetMean_of_compact_unique {Ω : Type*} [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Ω} (hmean : IsFrechetMean P μ)
    (huniq : ∀ ω : Ω, IsFrechetMean P ω → ω = μ) :
    HasWellSeparatedFrechetMean P μ := by
  have hInt := (hasFiniteMoment_two_and_integrable_dist_sq_of_isFrechetMean hmean).2
  have hrad_ne_top : TauCeti.frechetRadius 2 P μ ≠ ⊤ :=
    (TauCeti.isFrechetBarycenter_iff.mp (isFrechetMean_iff.mp hmean)).1
  have hcont_rad : Continuous (fun ω : Ω ↦ (TauCeti.frechetRadius 2 P ω).toReal) :=
    (TauCeti.lipschitzWith_one_toReal_frechetRadius one_le_two P hrad_ne_top).continuous
  have hvar_eq (ω : Ω) : frechetVariance P ω = ((TauCeti.frechetRadius 2 P ω).toReal) ^ 2 := by
    have hr := frechetRadius_two_eq_ofReal_sqrt_frechetVariance (hInt ω)
    have hto : (TauCeti.frechetRadius 2 P ω).toReal = √(frechetVariance P ω) := by
      rw [hr, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hto, Real.sq_sqrt (frechetVariance_nonneg P ω)]
  have hcont : Continuous (frechetVariance P) := by
    rw [funext hvar_eq]
    exact hcont_rad.pow 2
  refine ⟨hmean, huniq, fun ε hε ↦ ?_⟩
  let K : Set Ω := {ω : Ω | ε ≤ dist ω μ}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  rcases K.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun ω hω ↦ ?_⟩
    have hmem : ω ∈ K := hω.le
    rw [hemp] at hmem
    exact False.elim hmem
  · obtain ⟨ω₀, hω₀K, hmin⟩ := hK_closed.isCompact.exists_isMinOn hne hcont.continuousOn
    have hstrict : frechetVariance P μ < frechetVariance P ω₀ := by
      have hle : frechetVariance P μ ≤ frechetVariance P ω₀ :=
        (isFrechetMean_iff_integral_le (hInt μ)).mp hmean ω₀
      refine hle.lt_of_ne fun heq ↦ ?_
      have hω₀_mean : IsFrechetMean P ω₀ := by
        rw [isFrechetMean_iff_integral_le (hInt ω₀)]
        intro z
        rw [← heq]
        exact (isFrechetMean_iff_integral_le (hInt μ)).mp hmean z
      have hω₀_eq : ω₀ = μ := huniq ω₀ hω₀_mean
      have hdist : ε ≤ dist ω₀ μ := hω₀K
      rw [hω₀_eq, dist_self] at hdist
      linarith
    refine ⟨frechetVariance P ω₀ - frechetVariance P μ, sub_pos.mpr hstrict, fun ω hω ↦ ?_⟩
    have hmin_ω : frechetVariance P ω₀ ≤ frechetVariance P ω := hmin hω.le
    linarith

end SamplePrefixAndSeparation

/-! ### 2. Consistency of Sample Fréchet Means from Assumption A.1 -/

section SampleMeanConsistency

/-- Deterministic Wasserstein-$2$ stability bound: if `μ_hat` is a Fréchet mean of `ν`, then the
population quadratic Fréchet radius at `μ_hat` exceeds that at `μ` by at most `2 W₂(ν, P)`. -/
theorem frechetRadius_two_le_add_two_mul_wassersteinEDist {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ν P : Measure Ω} {μ_hat μ : Ω}
    (hhat : IsFrechetMean ν μ_hat) :
    TauCeti.frechetRadius 2 P μ_hat ≤
      TauCeti.frechetRadius 2 P μ + 2 * TauCeti.wassersteinEDist 2 ν P := by
  have hmin : TauCeti.frechetRadius 2 ν μ_hat ≤ TauCeti.frechetRadius 2 ν μ :=
    TauCeti.isFrechetMinimizer_iff.mp
      (TauCeti.isFrechetBarycenter_iff.mp (isFrechetMean_iff.mp hhat)).2 μ
  calc
    TauCeti.frechetRadius 2 P μ_hat
      ≤ TauCeti.frechetRadius 2 ν μ_hat + TauCeti.wassersteinEDist 2 ν P :=
        TauCeti.frechetRadius_le_add_wassersteinEDist' one_le_two ν P μ_hat
    _ ≤ (TauCeti.frechetRadius 2 P μ + TauCeti.wassersteinEDist 2 ν P) +
          TauCeti.wassersteinEDist 2 ν P := by
        gcongr
        exact hmin.trans (TauCeti.frechetRadius_le_add_wassersteinEDist one_le_two ν P μ)
    _ = TauCeti.frechetRadius 2 P μ + 2 * TauCeti.wassersteinEDist 2 ν P := by
        rw [add_assoc, ← two_mul]

/-- Quantitative modulus of continuity for Fréchet means under `HasWellSeparatedFrechetMean`:
for every `ε > 0`, there is `η > 0` such that any Fréchet mean `μ_hat` of a law `ν` within
`W₂(ν, P) < η` satisfies `dist μ_hat μ ≤ ε`. -/
theorem exists_wasserstein_modulus_of_wellSeparated {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {μ : Ω}
    (hsep : HasWellSeparatedFrechetMean P μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ν : Measure Ω) (μ_hat : Ω),
      IsFrechetMean ν μ_hat →
      TauCeti.wassersteinEDist 2 ν P < ENNReal.ofReal η →
      dist μ_hat μ ≤ ε := by
  have hInt := (hasFiniteMoment_two_and_integrable_dist_sq_of_isFrechetMean hsep.1).2
  obtain ⟨δ, hδ, hgap⟩ := hsep.2.2 ε hε
  have hvar_nonneg : 0 ≤ frechetVariance P μ := frechetVariance_nonneg P μ
  have hsqrt_lt : √(frechetVariance P μ) < √(frechetVariance P μ + δ) :=
    Real.sqrt_lt_sqrt hvar_nonneg (by linarith)
  refine ⟨(√(frechetVariance P μ + δ) - √(frechetVariance P μ)) / 2, by linarith,
    fun ν μ_hat hhat hW ↦ ?_⟩
  by_contra hdist
  rw [not_le] at hdist
  have hvar_ge : √(frechetVariance P μ + δ) ≤ √(frechetVariance P μ_hat) :=
    Real.sqrt_le_sqrt (hgap μ_hat hdist)
  have hstab := frechetRadius_two_le_add_two_mul_wassersteinEDist (P := P) (μ := μ) hhat
  rw [frechetRadius_two_eq_ofReal_sqrt_frechetVariance (hInt μ_hat),
    frechetRadius_two_eq_ofReal_sqrt_frechetVariance (hInt μ)] at hstab
  have hW_ne_top : TauCeti.wassersteinEDist 2 ν P ≠ ⊤ := hW.ne_top
  have hW_toReal : (TauCeti.wassersteinEDist 2 ν P).toReal <
      (√(frechetVariance P μ + δ) - √(frechetVariance P μ)) / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal hW
  have hstab_real : √(frechetVariance P μ_hat) ≤
      √(frechetVariance P μ) + 2 * (TauCeti.wassersteinEDist 2 ν P).toReal := by
    have hrhs : ENNReal.ofReal √(frechetVariance P μ) + 2 * TauCeti.wassersteinEDist 2 ν P =
        ENNReal.ofReal (√(frechetVariance P μ) +
          2 * (TauCeti.wassersteinEDist 2 ν P).toReal) := by
      rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hW_ne_top]
    rw [hrhs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hstab
    exact hstab
  linarith

/-- Almost sure consistency of sample Fréchet means on a separable pseudometric space under
`HasWellSeparatedFrechetMean`: for any i.i.d. sequence `X` and any (not necessarily measurable)
selector `μ_hat` of sample Fréchet means, `μ_hat n ω → μ` almost surely. -/
theorem tendsto_sampleFrechetMean_ae_of_wellSeparated {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace.SeparableSpace Ω] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ℕ → Ω₀ → Ω} {μ : Ω} {μ_hat : ℕ → Ω₀ → Ω}
    (hindep : iIndepFun X P₀)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P₀ P₀)
    (hsep : HasWellSeparatedFrechetMean (P₀.map (X 0)) μ)
    (hhat : ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X n ω) (μ_hat n ω)) :
    ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ μ_hat n ω) atTop (𝓝 μ) := by
  have hX0 : AEMeasurable (X 0) P₀ := (hident 0).aemeasurable_fst
  have _ : IsProbabilityMeasure (P₀.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0).mpr inferInstance
  let μ_law : ProbabilityMeasure Ω := ⟨P₀.map (X 0), inferInstance⟩
  have hmom : TauCeti.HasFiniteMoment 2 (μ_law : Measure Ω) :=
    (hasFiniteMoment_two_and_integrable_dist_sq_of_isFrechetMean hsep.1).1
  have hlaw (i : ℕ) : HasLaw (X i) (μ_law : Measure Ω) P₀ :=
    (hident i).symm.hasLaw (hasLaw_map hX0)
  have hW := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 2) two_ne_zero
    ENNReal.ofNat_ne_top hmom hindep hlaw
  filter_upwards [hW, hhat] with ω hωW hωhat
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := exists_wasserstein_modulus_of_wellSeparated hsep (half_pos hε)
  have hW_lt : ∀ᶠ n in atTop,
      TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure Ω)
        (P₀.map (X 0)) < ENNReal.ofReal η :=
    hωW.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have hhat_succ : ∀ᶠ n in atTop,
      IsSampleFrechetMean (samplePrefix X (n + 1) ω) (μ_hat (n + 1) ω) :=
    (tendsto_add_atTop_nat 1).eventually hωhat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hW_lt.and hhat_succ)
  refine ⟨N + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk : N ≤ k := by omega
  obtain ⟨hkW, hkhat⟩ := hN k hk
  rw [isSampleFrechetMean_iff, sampleEmpiricalMeasure_samplePrefix_succ] at hkhat
  have hle : dist (μ_hat (k + 1) ω) μ ≤ ε / 2 := hmod _ _ hkhat hkW
  linarith

/-- In-probability consistency of `AEMeasurable` sample Fréchet means on a separable pseudometric
space under `HasWellSeparatedFrechetMean`. -/
theorem tendstoInMeasure_sampleFrechetMean_of_wellSeparated {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace.SeparableSpace Ω] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {X : ℕ → Ω₀ → Ω} {μ : Ω} {μ_hat : ℕ → Ω₀ → Ω}
    (hindep : iIndepFun X P₀)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P₀ P₀)
    (hsep : HasWellSeparatedFrechetMean (P₀.map (X 0)) μ)
    (hhat : ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X n ω) (μ_hat n ω))
    (hmeas : ∀ n, AEMeasurable (μ_hat n) P₀) :
    TendstoInMeasure P₀ μ_hat atTop (fun _ ↦ μ) :=
  tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas n).aestronglyMeasurable)
    (tendsto_sampleFrechetMean_ae_of_wellSeparated hindep hident hsep hhat)

/-- In-probability consistency of arbitrary (not necessarily measurable) sample Fréchet means on a
Polish space under `HasWellSeparatedFrechetMean`, proved by outer-measure domination against the
Giry-measurable empirical Wasserstein-$2$ distance. -/
theorem tendstoInMeasure_sampleFrechetMean_of_wellSeparated_polish {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [PseudoMetricSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {X : ℕ → Ω₀ → Ω} {μ : Ω}
    {μ_hat : ℕ → Ω₀ → Ω}
    (hindep : iIndepFun X P₀)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P₀ P₀)
    (hsep : HasWellSeparatedFrechetMean (P₀.map (X 0)) μ)
    (hhat : ∀ᶠ n in atTop, ∀ᵐ ω ∂P₀, IsSampleFrechetMean (samplePrefix X n ω) (μ_hat n ω)) :
    TendstoInMeasure P₀ μ_hat atTop (fun _ ↦ μ) := by
  have hX0 : AEMeasurable (X 0) P₀ := (hident 0).aemeasurable_fst
  have _ : IsProbabilityMeasure (P₀.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0).mpr inferInstance
  let μ_law : ProbabilityMeasure Ω := ⟨P₀.map (X 0), inferInstance⟩
  have hmom : TauCeti.HasFiniteMoment 2 (μ_law : Measure Ω) :=
    (hasFiniteMoment_two_and_integrable_dist_sq_of_isFrechetMean hsep.1).1
  have hlaw (i : ℕ) : HasLaw (X i) (μ_law : Measure Ω) P₀ :=
    (hident i).symm.hasLaw (hasLaw_map hX0)
  let W : ℕ → Ω₀ → ℝ≥0∞ := fun n ω ↦
    TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure Ω) (μ_law : Measure Ω)
  let W_bdd : ℕ → Ω₀ → ℝ := fun n ω ↦ (min (W n ω) 1).toReal
  have hW_ae : ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ W n ω) atTop (𝓝 0) :=
    TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      hmom hindep hlaw
  have hW_meas (n : ℕ) : AEMeasurable (W n) P₀ := by
    have hpref_meas : AEMeasurable (fun ω ↦ samplePrefix X (n + 1) ω) P₀ :=
      aemeasurable_pi_iff.mpr fun i ↦ (hident i.1).aemeasurable_fst
    have hmap_meas : Measurable (fun x : Fin (n + 1) → Ω ↦
        TauCeti.wassersteinEDist 2
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure Ω) (μ_law : Measure Ω)) :=
      (TauCeti.measurable_wassersteinEDist 2).comp
        (TauCeti.Probability.measurable_empiricalMeasureOfFintype.prodMk
          (measurable_const (a := μ_law)))
    refine (hmap_meas.comp_aemeasurable' hpref_meas).congr (.of_forall fun ω ↦ ?_)
    dsimp only [W]
    rw [← sampleEmpiricalMeasure_eq_empiricalMeasureOfFintype,
      sampleEmpiricalMeasure_samplePrefix_succ]
  have hW_inMeas : TendstoInMeasure P₀ W_bdd atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((hW_meas n).min aemeasurable_const).ennreal_toReal).aestronglyMeasurable) ?_
    filter_upwards [hW_ae] with ω hω
    have hmin : Tendsto (fun n ↦ min (W n ω) 1) atTop (𝓝 0) := by
      simpa only [min_eq_left (zero_le : (0 : ℝ≥0∞) ≤ 1)] using
        hω.min (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmin
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hto
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := exists_wasserstein_modulus_of_wellSeparated hsep (half_pos hε)
  let η' : ℝ := min (η / 2) (1 / 2)
  have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
  have hW_prob := (tendstoInMeasure_iff_norm.mp hW_inMeas) η' hη'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hhat
  have hshift : Tendsto (fun m : ℕ ↦ P₀ {ω | η' ≤ ‖W_bdd (m - 1) ω - 0‖}) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
    exact hW_prob.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
    (.of_forall fun _ ↦ zero_le) ?_
  rw [eventually_atTop]
  refine ⟨N₀ + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  simp only [Nat.add_sub_cancel, sub_zero]
  have hnorm_eq (ω : Ω₀) : ‖W_bdd k ω‖ = W_bdd k ω :=
    Real.norm_of_nonneg ENNReal.toReal_nonneg
  simp_rw [hnorm_eq]
  have hnull : P₀ {ω | ¬ IsSampleFrechetMean (samplePrefix X (k + 1) ω) (μ_hat (k + 1) ω)} = 0 :=
    ae_iff.mp (hN₀ (k + 1) (by omega))
  have hsub_set : {ω | ε ≤ dist (μ_hat (k + 1) ω) μ} ⊆
      {ω | ¬ IsSampleFrechetMean (samplePrefix X (k + 1) ω) (μ_hat (k + 1) ω)} ∪
        {ω | η' ≤ W_bdd k ω} := by
    intro ω hω
    by_cases hmean_k : IsSampleFrechetMean (samplePrefix X (k + 1) ω) (μ_hat (k + 1) ω)
    · right
      by_contra hlt_set
      have hlt : (min (W k ω) 1).toReal < min (η / 2) (1 / 2) := not_le.mp hlt_set
      have hmin_ne_top : min (W k ω) 1 ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have hmin_lt_one : min (W k ω) 1 < 1 := by
        rw [← ENNReal.ofReal_toReal hmin_ne_top]
        exact ENNReal.ofReal_lt_one.mpr
          (by linarith [min_le_right (η / 2) (1 / 2 : ℝ)])
      have hWk_lt_one : W k ω < 1 := by
        by_contra hge1
        rw [not_lt] at hge1
        rw [min_eq_right hge1] at hmin_lt_one
        exact lt_irrefl _ hmin_lt_one
      have hW_lt : W k ω < ENNReal.ofReal η := by
        have hto_eq : (W k ω).toReal = (min (W k ω) 1).toReal := by
          rw [min_eq_left hWk_lt_one.le]
        rw [← ENNReal.ofReal_toReal hWk_lt_one.ne_top, hto_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr
          (by linarith [min_le_left (η / 2) (1 / 2 : ℝ)])
      rw [isSampleFrechetMean_iff, sampleEmpiricalMeasure_samplePrefix_succ] at hmean_k
      have hle : dist (μ_hat (k + 1) ω) μ ≤ ε / 2 := hmod _ _ hmean_k hW_lt
      have hge : ε ≤ dist (μ_hat (k + 1) ω) μ := hω
      linarith
    · exact Or.inl hmean_k
  calc
    P₀ {ω | ε ≤ dist (μ_hat (k + 1) ω) μ}
      ≤ P₀ ({ω | ¬ IsSampleFrechetMean (samplePrefix X (k + 1) ω) (μ_hat (k + 1) ω)} ∪
          {ω | η' ≤ W_bdd k ω}) := measure_mono hsub_set
    _ ≤ P₀ {ω | ¬ IsSampleFrechetMean (samplePrefix X (k + 1) ω) (μ_hat (k + 1) ω)} +
          P₀ {ω | η' ≤ W_bdd k ω} := measure_union_le _ _
    _ = P₀ {ω | η' ≤ W_bdd k ω} := by rw [hnull, zero_add]

end SampleMeanConsistency

/-! ### 3. Bounded Weak Law of Large Numbers and `A + B + C` Covariance Decomposition -/

section BoundedWLLNAndDecomposition

/-- Weak law of large numbers for bounded pairwise independent identically distributed real random
variables, proved via second-moment sample-mean variance reduction and Chebyshev's inequality. -/
theorem tendstoInMeasure_sampleMean_of_bounded_iid {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : ℕ → Ω₀ → ℝ} {C : ℝ}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P₀] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P₀ P₀)
    (hbdd : ∀ᵐ ω ∂P₀, |Z 0 ω| ≤ C) :
    TendstoInMeasure P₀ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z i.1 ω) atTop
      (fun _ ↦ ∫ ω, Z 0 ω ∂P₀) := by
  obtain ⟨ω₀, hω₀⟩ := hbdd.exists
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans hω₀
  have hbdd_all (i : ℕ) : ∀ᵐ ω ∂P₀, ‖Z i ω‖ ≤ C := by
    have hmeas_set : MeasurableSet {x : ℝ | |x| ≤ C} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    simpa only [Real.norm_eq_abs] using (hident i).symm.ae_snd hmeas_set hbdd
  have hMemLp (i : ℕ) : MemLp (Z i) 2 P₀ :=
    MemLp.of_bound (hident i).aemeasurable_fst.aestronglyMeasurable C (hbdd_all i)
  set c : ℝ := ∫ ω, Z 0 ω ∂P₀
  have hc_abs : |c| ≤ C := by
    calc
      |c| = ‖∫ ω, Z 0 ω ∂P₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖Z 0 ω‖ ∂P₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C ∂P₀ :=
          integral_mono_ae ((hMemLp 0).integrable one_le_two).norm (integrable_const C)
            (hbdd_all 0)
      _ = C := by simp
  have hvar_le (i : ℕ) : ∫ ω, ‖Z i ω - c‖ ^ 2 ∂P₀ ≤ (2 * C) ^ 2 := by
    have hsub_lp : MemLp (fun ω ↦ Z i ω - c) 2 P₀ := (hMemLp i).sub (memLp_const c)
    have hint_sq : Integrable (fun ω ↦ ‖Z i ω - c‖ ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).mp hsub_lp
    have hae_le : ∀ᵐ ω ∂P₀, ‖Z i ω - c‖ ^ 2 ≤ (2 * C) ^ 2 := by
      filter_upwards [hbdd_all i] with ω hω
      have h1 : ‖Z i ω - c‖ ≤ 2 * C := by
        calc
          ‖Z i ω - c‖ ≤ ‖Z i ω‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add hω (by simpa only [Real.norm_eq_abs] using hc_abs)
          _ = 2 * C := (two_mul C).symm
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      ∫ ω, ‖Z i ω - c‖ ^ 2 ∂P₀ ≤ ∫ _ω, (2 * C) ^ 2 ∂P₀ :=
        integral_mono_ae hint_sq (integrable_const _) hae_le
      _ = (2 * C) ^ 2 := by simp
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((2 * C) ^ 2 / (n : ℝ)) / ε ^ 2))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((2 * C) ^ 2 / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have h0_inv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((2 * C) ^ 2 / ε ^ 2)
      rw [mul_zero] at h0_inv
      exact h0_inv
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((2 * C) ^ 2 / ε ^ 2) * (n : ℝ)⁻¹))
        atTop (𝓝 0) := by
      have h0' := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rw [ENNReal.ofReal_zero] at h0'
      exact h0'
    refine h0.congr fun n ↦ ?_
    congr 1
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  rw [eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let W : Fin n → Ω₀ → ℝ := fun i ω ↦ Z i.1 ω
  have hW_lp (i : Fin n) : MemLp (W i) 2 P₀ := hMemLp i.1
  have hW_mean (i : Fin n) : P₀[W i] = c := (hident i.1).integral_eq
  have hW_indep : Pairwise fun i j : Fin n ↦ W i ⟂ᵢ[P₀] W j :=
    fun _ _ hij ↦ hindep (Fin.val_ne_of_ne hij)
  have hmean_eq (ω : Ω₀) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, Z i.1 ω = TauCeti.finiteMean ℝ (W · ω) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
  have hmean_lp : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (W · ω) - c) 2 P₀ := by
    have hmean_lp0 : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (W · ω)) 2 P₀ := by
      have heq : (fun ω ↦ TauCeti.finiteMean ℝ (W · ω)) =
          (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, W i ω := by
        ext ω
        simp [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun i _ ↦ hW_lp i).const_smul ((n : ℝ)⁻¹)
    exact hmean_lp0.sub (memLp_const c)
  have hint_err : Integrable (fun ω ↦ ‖TauCeti.finiteMean ℝ (W · ω) - c‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hmean_lp.aestronglyMeasurable).mp hmean_lp
  have hmse : ∫ ω, ‖TauCeti.finiteMean ℝ (W · ω) - c‖ ^ 2 ∂P₀ ≤ (2 * C) ^ 2 / (n : ℝ) := by
    simpa only [Fintype.card_fin] using
      TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hW_lp hW_mean hW_indep
        (fun i ↦ hvar_le i.1)
  simp_rw [hmean_eq]
  calc
    P₀ {ω | ε ≤ ‖TauCeti.finiteMean ℝ (W · ω) - c‖}
      ≤ ENNReal.ofReal ((∫ ω, ‖TauCeti.finiteMean ℝ (W · ω) - c‖ ^ 2 ∂P₀) / ε ^ 2) :=
        TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_err hε
    _ ≤ ENNReal.ofReal (((2 * C) ^ 2 / (n : ℝ)) / ε ^ 2) := by
        gcongr

/-- Continuous-mapping step for metric distance to a fixed center: if `μ_hat n →_p μ`, then
`dist (μ_hat n ω) μ →_p 0`. -/
theorem tendstoInMeasure_dist_const {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω]
    {P₀ : Measure Ω₀} {μ_hat : ℕ → Ω₀ → Ω} {μ : Ω}
    (h : TendstoInMeasure P₀ μ_hat atTop (fun _ ↦ μ)) :
    TendstoInMeasure P₀ (fun n ω ↦ dist (μ_hat n ω) μ) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_norm]
  rw [tendstoInMeasure_iff_dist] at h
  intro ε hε
  simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using h ε hε

/-- First term `A` of the sample Fréchet covariance error decomposition:
$A = \frac{1}{n} \sum_{i=1}^n (d(X_{1i}, \hat{\mu}_1) - d(X_{1i}, \mu_1))
(d(X_{2i}, \hat{\mu}_2) - d(X_{2i}, \mu_2))$. -/
def covDecompA {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ}
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)

/-- Definitional unfolding of `covDecompA`. -/
theorem covDecompA_def {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ}
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) :
    covDecompA X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂) := by
  rfl

/-- Second term `B` of the sample Fréchet covariance error decomposition:
$B = \frac{1}{n} \sum_{i=1}^n \left(d(X_{1i}, \hat{\mu}_1) d(X_{2i}, \mu_2) +
d(X_{1i}, \mu_1) d(X_{2i}, \hat{\mu}_2) - 2 d(X_{1i}, \mu_1) d(X_{2i}, \mu_2)\right)$. -/
def covDecompB {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ}
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (dist (X₁ i) μ_hat₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist (X₂ i) μ_hat₂ -
      2 * dist (X₁ i) μ₁ * dist (X₂ i) μ₂)

/-- Definitional unfolding of `covDecompB`. -/
theorem covDecompB_def {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ}
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) :
    covDecompB X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (dist (X₁ i) μ_hat₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist (X₂ i) μ_hat₂ -
          2 * dist (X₁ i) μ₁ * dist (X₂ i) μ₂) := by
  rfl

/-- Third term `C` of the sample Fréchet covariance error decomposition:
$C = \frac{1}{n} \sum_{i=1}^n d(X_{1i}, \mu_1) d(X_{2i}, \mu_2) - E[d(X_1, \mu_1) d(X_2, \mu_2)]$.
-/
def covDecompC {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁]
    [PseudoMetricSpace Ω₂] {n : ℕ} (P₀ : Measure Ω₀) (Y₁ : Ω₀ → Ω₁) (Y₂ : Ω₀ → Ω₂)
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ₁ * dist (X₂ i) μ₂) -
    frechetCov P₀ Y₁ Y₂ μ₁ μ₂

/-- Definitional unfolding of `covDecompC`. -/
theorem covDecompC_def {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁]
    [PseudoMetricSpace Ω₂] {n : ℕ} (P₀ : Measure Ω₀) (Y₁ : Ω₀ → Ω₁) (Y₂ : Ω₀ → Ω₂)
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ : Ω₁) (μ₂ : Ω₂) :
    covDecompC P₀ Y₁ Y₂ X₁ X₂ μ₁ μ₂ =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, dist (X₁ i) μ₁ * dist (X₂ i) μ₂) -
        frechetCov P₀ Y₁ Y₂ μ₁ μ₂ := by
  rfl

/-- Exact algebraic decomposition `sampleFrechetCov - frechetCov = A + B + C`. -/
theorem sampleFrechetCov_sub_frechetCov_eq {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ} (P₀ : Measure Ω₀) (Y₁ : Ω₀ → Ω₁)
    (Y₂ : Ω₀ → Ω₂) (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) :
    sampleFrechetCov X₁ X₂ μ_hat₁ μ_hat₂ - frechetCov P₀ Y₁ Y₂ μ₁ μ₂ =
      covDecompA X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂ +
        covDecompB X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂ +
        covDecompC P₀ Y₁ Y₂ X₁ X₂ μ₁ μ₂ := by
  rw [sampleFrechetCov_def, covDecompA_def, covDecompB_def, covDecompC_def]
  have hsum : ∑ i : Fin n, dist (X₁ i) μ_hat₁ * dist (X₂ i) μ_hat₂ =
      (∑ i : Fin n, (dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) *
          (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)) +
        (∑ i : Fin n, (dist (X₁ i) μ_hat₁ * dist (X₂ i) μ₂ +
          dist (X₁ i) μ₁ * dist (X₂ i) μ_hat₂ -
          2 * dist (X₁ i) μ₁ * dist (X₂ i) μ₂)) +
        ∑ i : Fin n, dist (X₁ i) μ₁ * dist (X₂ i) μ₂ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Reverse-triangle inequality bound on `|A|`:
`|covDecompA X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂| ≤ dist μ_hat₁ μ₁ * dist μ_hat₂ μ₂`. -/
theorem abs_covDecompA_le {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {n : ℕ}
    (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) :
    |covDecompA X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂| ≤ dist μ_hat₁ μ₁ * dist μ_hat₂ μ₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [covDecompA_def, Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact mul_nonneg dist_nonneg dist_nonneg
  · rw [covDecompA_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hterm (i : Fin n) :
        |(dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)| ≤
          dist μ_hat₁ μ₁ * dist μ_hat₂ μ₂ := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) dist_nonneg
      · simpa only [dist_comm (X₁ i)] using abs_dist_sub_le μ_hat₁ μ₁ (X₁ i)
      · simpa only [dist_comm (X₂ i)] using abs_dist_sub_le μ_hat₂ μ₂ (X₂ i)
    calc
      (n : ℝ)⁻¹ * |∑ i : Fin n,
          (dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            |(dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, dist μ_hat₁ μ₁ * dist μ_hat₂ μ₂ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = dist μ_hat₁ μ₁ * dist μ_hat₂ μ₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Reverse-triangle inequality bound on `|B|` in empirical-sum form:
$|B| \le \frac{1}{n} \sum_{i=1}^n (d(\hat{\mu}_1, \mu_1) d(X_{2i}, \mu_2) +
d(X_{1i}, \mu_1) d(\hat{\mu}_2, \mu_2))$. -/
theorem abs_covDecompB_le_sum {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂]
    {n : ℕ} (X₁ : Fin n → Ω₁) (X₂ : Fin n → Ω₂) (μ₁ μ_hat₁ : Ω₁) (μ₂ μ_hat₂ : Ω₂) :
    |covDecompB X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (dist μ_hat₁ μ₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist μ_hat₂ μ₂) := by
  rw [covDecompB_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hrew : dist (X₁ i) μ_hat₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist (X₂ i) μ_hat₂ -
      2 * dist (X₁ i) μ₁ * dist (X₂ i) μ₂ =
      (dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * dist (X₂ i) μ₂ +
        dist (X₁ i) μ₁ * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂) := by
    ring
  rw [hrew]
  calc
    |(dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * dist (X₂ i) μ₂ +
        dist (X₁ i) μ₁ * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)|
      ≤ |(dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁) * dist (X₂ i) μ₂| +
          |dist (X₁ i) μ₁ * (dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂)| := abs_add_le _ _
    _ = |dist (X₁ i) μ_hat₁ - dist (X₁ i) μ₁| * dist (X₂ i) μ₂ +
          dist (X₁ i) μ₁ * |dist (X₂ i) μ_hat₂ - dist (X₂ i) μ₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    _ ≤ dist μ_hat₁ μ₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist μ_hat₂ μ₂ := by
        gcongr
        · simpa only [dist_comm (X₁ i)] using abs_dist_sub_le μ_hat₁ μ₁ (X₁ i)
        · simpa only [dist_comm (X₂ i)] using abs_dist_sub_le μ_hat₂ μ₂ (X₂ i)

/-- Uniform metric-diameter bound on `|B|`: if `dist (X₁ i) μ₁ ≤ D₁` and `dist (X₂ i) μ₂ ≤ D₂`,
then `|B| ≤ dist μ_hat₁ μ₁ * D₂ + D₁ * dist μ_hat₂ μ₂`. -/
theorem abs_covDecompB_le_of_dist_le {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁]
    [PseudoMetricSpace Ω₂] {n : ℕ} {X₁ : Fin n → Ω₁} {X₂ : Fin n → Ω₂} {μ₁ μ_hat₁ : Ω₁}
    {μ₂ μ_hat₂ : Ω₂} {D₁ D₂ : ℝ} (hD₁_nonneg : 0 ≤ D₁) (hD₂_nonneg : 0 ≤ D₂)
    (hD₁ : ∀ i, dist (X₁ i) μ₁ ≤ D₁) (hD₂ : ∀ i, dist (X₂ i) μ₂ ≤ D₂) :
    |covDecompB X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂| ≤
      dist μ_hat₁ μ₁ * D₂ + D₁ * dist μ_hat₂ μ₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [covDecompB_def, Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    positivity
  · refine (abs_covDecompB_le_sum X₁ X₂ μ₁ μ_hat₁ μ₂ μ_hat₂).trans ?_
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (dist μ_hat₁ μ₁ * dist (X₂ i) μ₂ + dist (X₁ i) μ₁ * dist μ_hat₂ μ₂)
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (dist μ_hat₁ μ₁ * D₂ + D₁ * dist μ_hat₂ μ₂) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          · exact mul_le_mul_of_nonneg_left (hD₂ i) dist_nonneg
          · exact mul_le_mul_of_nonneg_right (hD₁ i) dist_nonneg
      _ = dist μ_hat₁ μ₁ * D₂ + D₁ * dist μ_hat₂ μ₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Slutsky addition in probability on a seminormed group without measurability requirements. -/
private theorem tendstoInMeasure_add {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [SeminormedAddCommGroup E] {P₀ : Measure Ω₀} {f₁ f₂ : ℕ → Ω₀ → E} {g₁ g₂ : Ω₀ → E}
    (h₁ : TendstoInMeasure P₀ f₁ atTop g₁) (h₂ : TendstoInMeasure P₀ f₂ atTop g₂) :
    TendstoInMeasure P₀ (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto
      (fun n ↦ P₀ {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} + P₀ {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖})
      atTop (𝓝 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hnot
    have htri : ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖ ≤
        ‖f₁ n ω - g₁ ω‖ + ‖f₂ n ω - g₂ ω‖ := by
      simpa only [add_sub_add_comm] using norm_add_le (f₁ n ω - g₁ ω) (f₂ n ω - g₂ ω)
    have hge : ε ≤ ‖(f₁ n ω + f₂ n ω) - (g₁ ω + g₂ ω)‖ := hω
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- In-probability convergence `A n →_p 0` whenever `μ_hat₁ →_p μ₁` and `μ_hat₂ →_p μ₂`. -/
theorem tendstoInMeasure_covDecompA {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {P₀ : Measure Ω₀}
    (X₁ : ℕ → Ω₀ → Ω₁) (X₂ : ℕ → Ω₀ → Ω₂) {μ₁ : Ω₁} {μ₂ : Ω₂}
    {μ_hat₁ : ℕ → Ω₀ → Ω₁} {μ_hat₂ : ℕ → Ω₀ → Ω₂}
    (h₁ : TendstoInMeasure P₀ μ_hat₁ atTop (fun _ ↦ μ₁))
    (h₂ : TendstoInMeasure P₀ μ_hat₂ atTop (fun _ ↦ μ₂)) :
    TendstoInMeasure P₀
      (fun n ω ↦ covDecompA (samplePrefix X₁ n ω) (samplePrefix X₂ n ω) μ₁ (μ_hat₁ n ω)
        μ₂ (μ_hat₂ n ω))
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist] at h₁ h₂
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε
  have hsum : Tendsto
      (fun n ↦ P₀ {ω | √ε ≤ dist (μ_hat₁ n ω) μ₁} + P₀ {ω | √ε ≤ dist (μ_hat₂ n ω) μ₂})
      atTop (𝓝 0) := by
    simpa using (h₁ √ε hsqrt_pos).add (h₂ √ε hsqrt_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖covDecompA (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω) - 0‖} ⊆
      {ω | √ε ≤ dist (μ_hat₁ n ω) μ₁} ∪ {ω | √ε ≤ dist (μ_hat₂ n ω) μ₂} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hnot
    have hbound := abs_covDecompA_le (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
      μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω)
    have hprod_lt : dist (μ_hat₁ n ω) μ₁ * dist (μ_hat₂ n ω) μ₂ < √ε * √ε :=
      mul_lt_mul'' hnot.1 hnot.2 dist_nonneg dist_nonneg
    rw [Real.mul_self_sqrt hε.le] at hprod_lt
    have hge : ε ≤ ‖covDecompA (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω) - 0‖ := hω
    rw [sub_zero, Real.norm_eq_abs] at hge
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- In-probability convergence `B n →_p 0` on bounded metric spaces whenever `μ_hat₁ →_p μ₁` and
`μ_hat₂ →_p μ₂`. -/
theorem tendstoInMeasure_covDecompB {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] {P₀ : Measure Ω₀}
    (hbdd₁ : Bornology.IsBounded (Set.univ : Set Ω₁))
    (hbdd₂ : Bornology.IsBounded (Set.univ : Set Ω₂))
    (X₁ : ℕ → Ω₀ → Ω₁) (X₂ : ℕ → Ω₀ → Ω₂) {μ₁ : Ω₁} {μ₂ : Ω₂}
    {μ_hat₁ : ℕ → Ω₀ → Ω₁} {μ_hat₂ : ℕ → Ω₀ → Ω₂}
    (h₁ : TendstoInMeasure P₀ μ_hat₁ atTop (fun _ ↦ μ₁))
    (h₂ : TendstoInMeasure P₀ μ_hat₂ atTop (fun _ ↦ μ₂)) :
    TendstoInMeasure P₀
      (fun n ω ↦ covDecompB (samplePrefix X₁ n ω) (samplePrefix X₂ n ω) μ₁ (μ_hat₁ n ω)
        μ₂ (μ_hat₂ n ω))
      atTop (fun _ ↦ 0) := by
  obtain ⟨C₁, hC₁⟩ := Metric.boundedSpace_iff.mp (Bornology.isBounded_univ.mp hbdd₁)
  obtain ⟨C₂, hC₂⟩ := Metric.boundedSpace_iff.mp (Bornology.isBounded_univ.mp hbdd₂)
  let M : ℝ := max (max C₁ C₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁_le : C₁ ≤ M := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have hC₂_le : C₂ ≤ M := (le_max_right C₁ C₂).trans (le_max_left _ _)
  rw [tendstoInMeasure_iff_dist] at h₁ h₂
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hη : 0 < ε / (2 * M) := div_pos hε (by positivity)
  have hsum : Tendsto
      (fun n ↦ P₀ {ω | ε / (2 * M) ≤ dist (μ_hat₁ n ω) μ₁} +
        P₀ {ω | ε / (2 * M) ≤ dist (μ_hat₂ n ω) μ₂})
      atTop (𝓝 0) := by
    simpa using (h₁ (ε / (2 * M)) hη).add (h₂ (ε / (2 * M)) hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖covDecompB (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω) - 0‖} ⊆
      {ω | ε / (2 * M) ≤ dist (μ_hat₁ n ω) μ₁} ∪
        {ω | ε / (2 * M) ≤ dist (μ_hat₂ n ω) μ₂} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hnot
    have hbound := abs_covDecompB_le_of_dist_le
      (X₁ := samplePrefix X₁ n ω) (X₂ := samplePrefix X₂ n ω)
      (μ₁ := μ₁) (μ_hat₁ := μ_hat₁ n ω) (μ₂ := μ₂) (μ_hat₂ := μ_hat₂ n ω)
      (D₁ := M) (D₂ := M) hM_pos.le hM_pos.le
      (fun i ↦ (hC₁ _ _).trans hC₁_le) (fun i ↦ (hC₂ _ _).trans hC₂_le)
    have hlt : dist (μ_hat₁ n ω) μ₁ * M + M * dist (μ_hat₂ n ω) μ₂ < ε := by
      have h1 : dist (μ_hat₁ n ω) μ₁ * M < (ε / (2 * M)) * M :=
        mul_lt_mul_of_pos_right hnot.1 hM_pos
      have h2 : M * dist (μ_hat₂ n ω) μ₂ < M * (ε / (2 * M)) :=
        mul_lt_mul_of_pos_left hnot.2 hM_pos
      have hhalf : (ε / (2 * M)) * M + M * (ε / (2 * M)) = ε := by
        field_simp [hM_pos.ne']
        ring
      linarith
    have hge : ε ≤ ‖covDecompB (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω) - 0‖ := hω
    rw [sub_zero, Real.norm_eq_abs] at hge
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- In-probability convergence `C n →_p 0` for bounded i.i.d. pairs `(X₁ i, X₂ i)` via the bounded
weak law of large numbers. -/
theorem tendstoInMeasure_covDecompC {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    [PseudoMetricSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (hbdd₁ : Bornology.IsBounded (Set.univ : Set Ω₁))
    (hbdd₂ : Bornology.IsBounded (Set.univ : Set Ω₂))
    {X₁ : ℕ → Ω₀ → Ω₁} {X₂ : ℕ → Ω₀ → Ω₂} (μ₁ : Ω₁) (μ₂ : Ω₂)
    (hindep : iIndepFun (fun i ω ↦ (X₁ i ω, X₂ i ω)) P₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X₁ i ω, X₂ i ω)) (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) P₀ P₀) :
    TendstoInMeasure P₀
      (fun n ω ↦ covDecompC P₀ (X₁ 0) (X₂ 0) (samplePrefix X₁ n ω) (samplePrefix X₂ n ω) μ₁ μ₂)
      atTop (fun _ ↦ 0) := by
  obtain ⟨C₁, hC₁⟩ := Metric.boundedSpace_iff.mp (Bornology.isBounded_univ.mp hbdd₁)
  obtain ⟨C₂, hC₂⟩ := Metric.boundedSpace_iff.mp (Bornology.isBounded_univ.mp hbdd₂)
  let D₁ : ℝ := max C₁ 0
  let D₂ : ℝ := max C₂ 0
  let φ : Ω₁ × Ω₂ → ℝ := fun p ↦ dist p.1 μ₁ * dist p.2 μ₂
  have hφ : Measurable φ :=
    (((continuous_id.dist continuous_const).measurable).comp measurable_fst).mul
      (((continuous_id.dist continuous_const).measurable).comp measurable_snd)
  let Z : ℕ → Ω₀ → ℝ := fun i ω ↦ dist (X₁ i ω) μ₁ * dist (X₂ i ω) μ₂
  have hZ_indep : Pairwise fun i j ↦ Z i ⟂ᵢ[P₀] Z j :=
    fun _ _ hij ↦ (hindep.indepFun hij).comp hφ hφ
  have hZ_ident (i : ℕ) : IdentDistrib (Z i) (Z 0) P₀ P₀ := (hident i).comp hφ
  have hZ_bdd : ∀ᵐ ω ∂P₀, |Z 0 ω| ≤ D₁ * D₂ := by
    refine .of_forall fun ω ↦ ?_
    dsimp only [Z]
    rw [abs_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul ((hC₁ _ _).trans (le_max_left _ _)) ((hC₂ _ _).trans (le_max_left _ _))
      dist_nonneg (le_max_right _ _)
  have hwlln := tendstoInMeasure_sampleMean_of_bounded_iid hZ_indep hZ_ident hZ_bdd
  rw [tendstoInMeasure_iff_norm] at hwlln ⊢
  intro ε hε
  simpa only [covDecompC_def, samplePrefix_apply, frechetCov_def, sub_zero] using hwlln ε hε

/-- Master reduction for sample Fréchet covariance consistency: on bounded metric spaces, for any
i.i.d. pair sequence `(X₁, X₂)` and any sample center estimators `μ_hat₁ →_p μ₁` and
`μ_hat₂ →_p μ₂`, the sample Fréchet covariance converges in probability to the population Fréchet
covariance. -/
theorem tendstoInMeasure_sampleFrechetCov_of_consistent_means {Ω₀ Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₀] [PseudoMetricSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    [PseudoMetricSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (hbdd₁ : Bornology.IsBounded (Set.univ : Set Ω₁))
    (hbdd₂ : Bornology.IsBounded (Set.univ : Set Ω₂))
    {X₁ : ℕ → Ω₀ → Ω₁} {X₂ : ℕ → Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂}
    {μ_hat₁ : ℕ → Ω₀ → Ω₁} {μ_hat₂ : ℕ → Ω₀ → Ω₂}
    (hindep : iIndepFun (fun i ω ↦ (X₁ i ω, X₂ i ω)) P₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X₁ i ω, X₂ i ω)) (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) P₀ P₀)
    (hcons₁ : TendstoInMeasure P₀ μ_hat₁ atTop (fun _ ↦ μ₁))
    (hcons₂ : TendstoInMeasure P₀ μ_hat₂ atTop (fun _ ↦ μ₂)) :
    TendstoInMeasure P₀
      (fun n ω ↦ sampleFrechetCov (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        (μ_hat₁ n ω) (μ_hat₂ n ω))
      atTop (fun _ ↦ frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂) := by
  have hA := tendstoInMeasure_covDecompA X₁ X₂ hcons₁ hcons₂
  have hB := tendstoInMeasure_covDecompB hbdd₁ hbdd₂ X₁ X₂ hcons₁ hcons₂
  have hC := tendstoInMeasure_covDecompC hbdd₁ hbdd₂ μ₁ μ₂ hindep hident
  have hABC := tendstoInMeasure_add (tendstoInMeasure_add hA hB) hC
  rw [tendstoInMeasure_iff_norm] at hABC ⊢
  intro ε hε
  refine (hABC ε hε).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, add_zero, sub_zero,
    sampleFrechetCov_sub_frechetCov_eq P₀ (X₁ 0) (X₂ 0) (samplePrefix X₁ n ω)
      (samplePrefix X₂ n ω) μ₁ (μ_hat₁ n ω) μ₂ (μ_hat₂ n ω)]

end BoundedWLLNAndDecomposition

/-! ### 4. Main Consistency Theorems for Sample Fréchet Covariance -/

section MainConsistencyTheorem

/-- **Weak consistency of sample Fréchet covariance** on bounded separable metric spaces: if
`(X₁ i, X₂ i)` are i.i.d. random object pairs whose marginals satisfy
`HasWellSeparatedFrechetMean` around `(μ₁, μ₂)` and `(μ_hat₁, μ_hat₂)` are `AEMeasurable` sample
Fréchet means, then `sampleFrechetCov` converges in probability to `frechetCov`. -/
theorem sampleFrechetCov_tendstoInMeasure {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁]
    [TopologicalSpace.SeparableSpace Ω₁]
    [PseudoMetricSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    [TopologicalSpace.SeparableSpace Ω₂]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (hbdd₁ : Bornology.IsBounded (Set.univ : Set Ω₁))
    (hbdd₂ : Bornology.IsBounded (Set.univ : Set Ω₂))
    {X₁ : ℕ → Ω₀ → Ω₁} {X₂ : ℕ → Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂}
    {μ_hat₁ : ℕ → Ω₀ → Ω₁} {μ_hat₂ : ℕ → Ω₀ → Ω₂}
    (hindep : iIndepFun (fun i ω ↦ (X₁ i ω, X₂ i ω)) P₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X₁ i ω, X₂ i ω)) (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) P₀ P₀)
    (hsep₁ : HasWellSeparatedFrechetMean (P₀.map (X₁ 0)) μ₁)
    (hsep₂ : HasWellSeparatedFrechetMean (P₀.map (X₂ 0)) μ₂)
    (hhat₁ : ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X₁ n ω) (μ_hat₁ n ω))
    (hhat₂ : ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop, IsSampleFrechetMean (samplePrefix X₂ n ω) (μ_hat₂ n ω))
    (hmeas₁ : ∀ n, AEMeasurable (μ_hat₁ n) P₀)
    (hmeas₂ : ∀ n, AEMeasurable (μ_hat₂ n) P₀) :
    TendstoInMeasure P₀
      (fun n ω ↦ sampleFrechetCov (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        (μ_hat₁ n ω) (μ_hat₂ n ω))
      atTop (fun _ ↦ frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂) := by
  have hindep₁ : iIndepFun X₁ P₀ :=
    ProbabilityTheory.Kernel.iIndepFun.comp hindep (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindep₂ : iIndepFun X₂ P₀ :=
    ProbabilityTheory.Kernel.iIndepFun.comp hindep (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hident₁ (i : ℕ) : IdentDistrib (X₁ i) (X₁ 0) P₀ P₀ := (hident i).comp measurable_fst
  have hident₂ (i : ℕ) : IdentDistrib (X₂ i) (X₂ 0) P₀ P₀ := (hident i).comp measurable_snd
  exact tendstoInMeasure_sampleFrechetCov_of_consistent_means hbdd₁ hbdd₂ hindep hident
    (tendstoInMeasure_sampleFrechetMean_of_wellSeparated hindep₁ hident₁ hsep₁ hhat₁ hmeas₁)
    (tendstoInMeasure_sampleFrechetMean_of_wellSeparated hindep₂ hident₂ hsep₂ hhat₂ hmeas₂)

/-- **Weak consistency of sample Fréchet covariance** on bounded Polish spaces without assuming
measurability of the sample Fréchet mean selectors `(μ_hat₁, μ_hat₂)`. -/
theorem sampleFrechetCov_tendstoInMeasure_of_polish {Ω₀ Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace Ω₁] [PolishSpace Ω₁] [MeasurableSpace Ω₁] [BorelSpace Ω₁]
    [PseudoMetricSpace Ω₂] [PolishSpace Ω₂] [MeasurableSpace Ω₂] [BorelSpace Ω₂]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (hbdd₁ : Bornology.IsBounded (Set.univ : Set Ω₁))
    (hbdd₂ : Bornology.IsBounded (Set.univ : Set Ω₂))
    {X₁ : ℕ → Ω₀ → Ω₁} {X₂ : ℕ → Ω₀ → Ω₂} {μ₁ : Ω₁} {μ₂ : Ω₂}
    {μ_hat₁ : ℕ → Ω₀ → Ω₁} {μ_hat₂ : ℕ → Ω₀ → Ω₂}
    (hindep : iIndepFun (fun i ω ↦ (X₁ i ω, X₂ i ω)) P₀)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (X₁ i ω, X₂ i ω)) (fun ω ↦ (X₁ 0 ω, X₂ 0 ω)) P₀ P₀)
    (hsep₁ : HasWellSeparatedFrechetMean (P₀.map (X₁ 0)) μ₁)
    (hsep₂ : HasWellSeparatedFrechetMean (P₀.map (X₂ 0)) μ₂)
    (hhat₁ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P₀, IsSampleFrechetMean (samplePrefix X₁ n ω) (μ_hat₁ n ω))
    (hhat₂ : ∀ᶠ n in atTop, ∀ᵐ ω ∂P₀, IsSampleFrechetMean (samplePrefix X₂ n ω) (μ_hat₂ n ω)) :
    TendstoInMeasure P₀
      (fun n ω ↦ sampleFrechetCov (samplePrefix X₁ n ω) (samplePrefix X₂ n ω)
        (μ_hat₁ n ω) (μ_hat₂ n ω))
      atTop (fun _ ↦ frechetCov P₀ (X₁ 0) (X₂ 0) μ₁ μ₂) := by
  have hindep₁ : iIndepFun X₁ P₀ :=
    ProbabilityTheory.Kernel.iIndepFun.comp hindep (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hindep₂ : iIndepFun X₂ P₀ :=
    ProbabilityTheory.Kernel.iIndepFun.comp hindep (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hident₁ (i : ℕ) : IdentDistrib (X₁ i) (X₁ 0) P₀ P₀ := (hident i).comp measurable_fst
  have hident₂ (i : ℕ) : IdentDistrib (X₂ i) (X₂ 0) P₀ P₀ := (hident i).comp measurable_snd
  exact tendstoInMeasure_sampleFrechetCov_of_consistent_means hbdd₁ hbdd₂ hindep hident
    (tendstoInMeasure_sampleFrechetMean_of_wellSeparated_polish hindep₁ hident₁ hsep₁ hhat₁)
    (tendstoInMeasure_sampleFrechetMean_of_wellSeparated_polish hindep₂ hident₂ hsep₂ hhat₂)

/-- Entrywise weak consistency of the multi-space sample Fréchet covariance matrix
`sampleFrechetCovMatrix` across an `S`-indexed family of bounded separable metric spaces. -/
theorem sampleFrechetCovMatrix_entry_tendstoInMeasure {Ω₀ S : Type*} [MeasurableSpace Ω₀]
    {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] [∀ s, MeasurableSpace (Ω s)]
    [∀ s, OpensMeasurableSpace (Ω s)] [∀ s, TopologicalSpace.SeparableSpace (Ω s)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (hbdd : ∀ s, Bornology.IsBounded (Set.univ : Set (Ω s)))
    {X : ℕ → ∀ s, Ω₀ → Ω s} {μ : ∀ s, Ω s} {μ_hat : ℕ → ∀ s, Ω₀ → Ω s}
    (hindep : iIndepFun (fun i ω s ↦ X i s ω) P₀)
    (hident : ∀ i, IdentDistrib (fun ω s ↦ X i s ω) (fun ω s ↦ X 0 s ω) P₀ P₀)
    (hsep : ∀ s, HasWellSeparatedFrechetMean (P₀.map (X 0 s)) (μ s))
    (hhat : ∀ s, ∀ᵐ ω ∂P₀, ∀ᶠ n in atTop,
      IsSampleFrechetMean (samplePrefix (fun i ↦ X i s) n ω) (μ_hat n s ω))
    (hmeas : ∀ s n, AEMeasurable (μ_hat n s) P₀) (s s' : S) :
    TendstoInMeasure P₀
      (fun n ω ↦
        sampleFrechetCovMatrix (fun r ↦ samplePrefix (fun i ↦ X i r) n ω)
          (fun r ↦ μ_hat n r ω) s s')
      atTop (fun _ ↦ frechetCovMatrix P₀ (X 0) μ s s') := by
  have hproj : Measurable (fun f : (∀ r : S, Ω r) ↦ (f s, f s')) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply s')
  have hindep_pair : iIndepFun (fun i ω ↦ (X i s ω, X i s' ω)) P₀ :=
    ProbabilityTheory.Kernel.iIndepFun.comp hindep (fun _ ↦ fun f ↦ (f s, f s')) (fun _ ↦ hproj)
  have hident_pair (i : ℕ) :
      IdentDistrib (fun ω ↦ (X i s ω, X i s' ω)) (fun ω ↦ (X 0 s ω, X 0 s' ω)) P₀ P₀ :=
    (hident i).comp hproj
  simpa only [sampleFrechetCovMatrix_apply, frechetCovMatrix_apply] using
    sampleFrechetCov_tendstoInMeasure (hbdd s) (hbdd s') hindep_pair hident_pair
      (hsep s) (hsep s') (hhat s) (hhat s') (hmeas s) (hmeas s')

end MainConsistencyTheorem

end Papers.arxiv_2306_12066
