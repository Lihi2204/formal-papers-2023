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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.Distributions.AtomMixture
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Zero-Inflated Dual Gain Distributions and Admissible Candidate Families

This module formalizes the zero-inflated dual gain distribution model and the classification of
candidate continuous distribution families from Section 5 of Mexi, Shamsi, Besançon, and Le Bodic
(`arXiv:2312.07041v1`).

To capture both frequent zero dual gains (when branching leaves the linear-programming optimum on
the current optimal face) and strictly positive dual gains capable of exceeding the incumbent
maximum `gMax`, dual gains are modeled by zero-inflated mixtures
`P[G ≤ g] = p₀ + (1 - p₀) F_D(g; θ)` combining a point mass of weight `p₀ ∈ [0, 1]` at `0` with a
continuous distribution `D` supported on `[0, ∞)`.

## Main declarations

- `Papers.arxiv_2312_07041.zeroInflatedGainLaw`: mixed continuous-discrete law
  `μ.atomMixture 0 p₀` placing weight `p₀` at `0` and weight `1 - p₀` on `μ`, with cumulative
  distribution formulas `cdf_zeroInflatedGainLaw`, `cdf_zeroInflatedGainLaw_of_nonneg`, and
  `cdf_zeroInflatedGainLaw_of_neg`.
- `Papers.arxiv_2312_07041.zeroInflatedGainLaw_Iio_zero`, `zeroInflatedGainLaw_singleton_zero`,
  `zeroInflatedGainLaw_real_singleton_zero`, `zeroInflatedGainLaw_singleton_of_ne_zero`,
  `continuousAt_cdf_zeroInflatedGainLaw_of_ne_zero`: support on `[0, ∞)`, exact zero-atom weight
  `p₀`, absence of nonzero atoms, and continuity of the cumulative distribution function away from
  `0`.
- `Papers.arxiv_2312_07041.measureReal_Ici_eq_one_sub_cdf_of_singleton_zero`,
  `measureReal_Iio_eq_cdf_of_singleton_zero`, `measureReal_Ico_eq_cdf_sub_cdf_of_singleton_zero`:
  interval probability formulas in terms of `cdf` at atomless endpoints.
- `Papers.arxiv_2312_07041.IsAdmissibleGainLaw`, `measureReal_Ioi_pos_iff_cdf_lt_one`,
  `isAdmissibleGainLaw_iff_cdf_lt_one`, `isAdmissibleGainLaw_zeroInflatedGainLaw`: modeling
  requirements (zero probability on negative gains, arbitrary mass at `0` with `p₀ < 1`, and
  strictly positive tail probability above `gMax`).
- `Papers.arxiv_2312_07041.mixedExpLaw`, `cdf_mixedExpLaw_of_nonneg`,
  `isAdmissibleGainLaw_mixedExpLaw`: zero-inflated exponential dual gain law.
- `Papers.arxiv_2312_07041.mixedParetoLaw`, `cdf_paretoMeasure_lt_one`,
  `cdf_mixedParetoLaw_of_nonneg`, `isAdmissibleGainLaw_mixedParetoLaw`: unbounded upper tail of
  the Pareto law and admissibility of the zero-inflated Pareto dual gain law.
- `Papers.arxiv_2312_07041.mixedLogNormalLaw`, `cdf_mixedLogNormalLaw_of_nonneg`,
  `cdf_mixedLogNormalLaw_of_neg`, `isAdmissibleGainLaw_mixedLogNormalLaw`: zero-inflated
  log-normal dual gain law.
- `Papers.arxiv_2312_07041.not_isAdmissibleGainLaw_uniformMeasure`,
  `not_isAdmissibleGainLaw_empiricalMeasureOfFintype`, `not_isAdmissibleGainLaw_gaussianReal`:
  formal refutations of `IsAdmissibleGainLaw` for the uniform law on `(0, gMax]`, the empirical
  distribution of observed gains, and any nondegenerate Gaussian law.

## Source correspondence

Corresponds to `arXiv:2312.07041v1`, Section 5 (`\label{sec:distribfitting}`, "The Geometric Mean
of Dual Gains Follows a Mixed Distribution"):
- Mixed continuous-discrete cumulative distribution equation `P[G ≤ g] = p₀ + (1 - p₀) F_D(g; θ)`
  and zero-atom structure: `zeroInflatedGainLaw`, `cdf_zeroInflatedGainLaw`,
  `cdf_zeroInflatedGainLaw_of_nonneg`, `cdf_zeroInflatedGainLaw_of_neg`,
  `zeroInflatedGainLaw_real_singleton_zero`.
- Three modeling requirements (zero negative-gain mass, permissible atom at `0`, positive tail
  beyond `gMax`) and candidate family classification (mixed exponential, mixed Pareto, and mixed
  log-normal admissible; uniform, empirical, and normal rejected): `IsAdmissibleGainLaw`,
  `isAdmissibleGainLaw_zeroInflatedGainLaw`, `isAdmissibleGainLaw_mixedExpLaw`,
  `isAdmissibleGainLaw_mixedParetoLaw`, `isAdmissibleGainLaw_mixedLogNormalLaw`,
  `not_isAdmissibleGainLaw_uniformMeasure`, `not_isAdmissibleGainLaw_empiricalMeasureOfFintype`,
  `not_isAdmissibleGainLaw_gaussianReal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Zero-Inflated Continuous-Discrete Gain Distributions -/

section ZeroInflatedGainLaw

/-- Zero-inflated dual gain distribution mixing a Dirac point mass of weight `p₀` at `0` with a
base measure `μ` weighted by `1 - p₀`. -/
def zeroInflatedGainLaw (μ : Measure ℝ) (p₀ : unitInterval) : Measure ℝ :=
  μ.atomMixture 0 p₀

/-- Unfolding identity expressing `zeroInflatedGainLaw μ p₀` as `μ.atomMixture 0 p₀`. -/
theorem zeroInflatedGainLaw_def (μ : Measure ℝ) (p₀ : unitInterval) :
    zeroInflatedGainLaw μ p₀ = μ.atomMixture 0 p₀ :=
  (rfl)

/-- A zero-inflated mixture of a probability measure is a probability measure. -/
instance isProbabilityMeasure_zeroInflatedGainLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p₀ : unitInterval) : IsProbabilityMeasure (zeroInflatedGainLaw μ p₀) := by
  rw [zeroInflatedGainLaw_def]
  infer_instance

/-- Zero inflation with atom weight `0` recovers the base measure `μ`. -/
@[simp, grind =]
theorem zeroInflatedGainLaw_zero (μ : Measure ℝ) :
    zeroInflatedGainLaw μ 0 = μ := by
  rw [zeroInflatedGainLaw_def, Measure.atomMixture_zero]

/-- Zero inflation with atom weight `1` yields the pure Dirac point mass at `0`. -/
@[simp, grind =]
theorem zeroInflatedGainLaw_one (μ : Measure ℝ) :
    zeroInflatedGainLaw μ 1 = Measure.dirac 0 := by
  rw [zeroInflatedGainLaw_def, Measure.atomMixture_one]

/-- Cumulative distribution function of `zeroInflatedGainLaw μ p₀` at an arbitrary threshold
`g ∈ ℝ`. -/
@[simp, grind =]
theorem cdf_zeroInflatedGainLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (p₀ : unitInterval)
    (g : ℝ) :
    cdf (zeroInflatedGainLaw μ p₀) g =
      (p₀ : ℝ) * (if 0 ≤ g then 1 else 0) + (1 - (p₀ : ℝ)) * cdf μ g := by
  rw [zeroInflatedGainLaw_def, μ.cdf_atomMixture 0 p₀ g]

/-- On nonnegative thresholds `0 ≤ g`, the cumulative distribution function of
`zeroInflatedGainLaw μ p₀` satisfies `P[G ≤ g] = p₀ + (1 - p₀) F_μ(g)`. -/
theorem cdf_zeroInflatedGainLaw_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p₀ : unitInterval) {g : ℝ} (hg : 0 ≤ g) :
    cdf (zeroInflatedGainLaw μ p₀) g = (p₀ : ℝ) + (1 - (p₀ : ℝ)) * cdf μ g := by
  rw [cdf_zeroInflatedGainLaw, ite_eq_left_iff.mpr (fun h ↦ absurd hg h), mul_one]

/-- If the base probability measure `μ` assigns zero mass to `(-∞, 0)`, then the cumulative
distribution function of `zeroInflatedGainLaw μ p₀` vanishes for all `g < 0`. -/
theorem cdf_zeroInflatedGainLaw_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (p₀ : unitInterval) {g : ℝ} (hg : g < 0) :
    cdf (zeroInflatedGainLaw μ p₀) g = 0 := by
  rw [zeroInflatedGainLaw_def]
  exact μ.cdf_atomMixture_of_lt 0 hμ p₀ hg

/-- If `μ` assigns zero measure to negative reals, then `zeroInflatedGainLaw μ p₀` also assigns
zero measure to negative reals. -/
theorem zeroInflatedGainLaw_Iio_zero (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0)
    (p₀ : unitInterval) :
    zeroInflatedGainLaw μ p₀ (Set.Iio 0) = 0 := by
  rw [zeroInflatedGainLaw_def, Measure.atomMixture_apply _ _ _ measurableSet_Iio]
  simp [hμ]

/-- When `μ` has null singletons, `zeroInflatedGainLaw μ p₀` assigns exact `ℝ≥0∞` mass
`ENNReal.ofReal p₀` to `{0}`. -/
@[simp, grind =]
theorem zeroInflatedGainLaw_singleton_zero (μ : Measure ℝ) [NullSingletonClass μ]
    (p₀ : unitInterval) :
    zeroInflatedGainLaw μ p₀ {0} = ENNReal.ofReal (p₀ : ℝ) := by
  rw [zeroInflatedGainLaw_def, Measure.atomMixture_singleton, measure_singleton, mul_zero,
    add_zero]

/-- When `μ` has null singletons, `zeroInflatedGainLaw μ p₀` assigns exact real mass `p₀` to
`{0}`. -/
@[simp, grind =]
theorem zeroInflatedGainLaw_real_singleton_zero (μ : Measure ℝ) [NullSingletonClass μ]
    (p₀ : unitInterval) :
    (zeroInflatedGainLaw μ p₀).real {0} = (p₀ : ℝ) := by
  rw [measureReal_def, zeroInflatedGainLaw_singleton_zero,
    ENNReal.toReal_ofReal (unitInterval.nonneg p₀)]

/-- When `μ` has null singletons, `zeroInflatedGainLaw μ p₀` has no atoms at any nonzero point
`x ≠ 0`. -/
theorem zeroInflatedGainLaw_singleton_of_ne_zero (μ : Measure ℝ) [NullSingletonClass μ]
    (p₀ : unitInterval) {x : ℝ} (hx : x ≠ 0) :
    zeroInflatedGainLaw μ p₀ {x} = 0 := by
  rw [zeroInflatedGainLaw_def, Measure.atomMixture_singleton_of_ne μ hx.symm p₀,
    measure_singleton, mul_zero]

/-- For an atomless base probability measure `μ`, the cumulative distribution function of
`zeroInflatedGainLaw μ p₀` is continuous at every nonzero point `x ≠ 0`. -/
theorem continuousAt_cdf_zeroInflatedGainLaw_of_ne_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (p₀ : unitInterval) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (cdf (zeroInflatedGainLaw μ p₀)) x :=
  (Measure.continuousAt_cdf_iff _ x).mpr (zeroInflatedGainLaw_singleton_of_ne_zero μ p₀ hx)

/-- If a real probability measure `ν` has no atom at `a`, then
`ν.real (Set.Ici a) = 1 - cdf ν a`. -/
theorem measureReal_Ici_eq_one_sub_cdf_of_singleton_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : ν {a} = 0) :
    ν.real (Set.Ici a) = 1 - cdf ν a := by
  rw [← measureReal_congr (Ioi_ae_eq_Ici' ha), ν.measureReal_Ioi_eq_one_sub_cdf a]

/-- If a real probability measure `ν` has no atom at `b`, then `ν.real (Set.Iio b) = cdf ν b`. -/
theorem measureReal_Iio_eq_cdf_of_singleton_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {b : ℝ} (hb : ν {b} = 0) :
    ν.real (Set.Iio b) = cdf ν b := by
  rw [measureReal_congr (Iio_ae_eq_Iic' hb), ← cdf_eq_real]

/-- If a real probability measure `ν` has no atoms at endpoints `a ≤ b`, then
`ν.real (Set.Ico a b) = cdf ν b - cdf ν a`. -/
theorem measureReal_Ico_eq_cdf_sub_cdf_of_singleton_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (ha : ν {a} = 0) (hb : ν {b} = 0) :
    ν.real (Set.Ico a b) = cdf ν b - cdf ν a := by
  rw [measureReal_congr (Ico_ae_eq_Ioc' ha hb), ν.measureReal_Ioc_eq_cdf_sub hab]

end ZeroInflatedGainLaw

/-! ### Admissible Dual Gain Distributions and Candidate Families -/

section CandidateDistributions

/-- A dual gain distribution `ν` is admissible at incumbent maximum gain `gMax` if it assigns
zero measure to negative gains `(-∞, 0)` and strictly positive real probability to `(gMax, ∞)`
(while allowing an arbitrary point mass at `0`). -/
def IsAdmissibleGainLaw (ν : Measure ℝ) (gMax : ℝ) : Prop :=
  ν (Set.Iio 0) = 0 ∧ 0 < ν.real (Set.Ioi gMax)

/-- Unfolding identity for `IsAdmissibleGainLaw`. -/
theorem isAdmissibleGainLaw_def (ν : Measure ℝ) (gMax : ℝ) :
    IsAdmissibleGainLaw ν gMax = (ν (Set.Iio 0) = 0 ∧ 0 < ν.real (Set.Ioi gMax)) :=
  (rfl)

/-- Equivalence characterization of `IsAdmissibleGainLaw`. -/
@[simp, grind =]
theorem isAdmissibleGainLaw_iff {ν : Measure ℝ} {gMax : ℝ} :
    IsAdmissibleGainLaw ν gMax ↔ ν (Set.Iio 0) = 0 ∧ 0 < ν.real (Set.Ioi gMax) :=
  Iff.rfl

/-- For a real probability measure `ν`, the upper tail `(gMax, ∞)` has positive real mass if and
only if `cdf ν gMax < 1`. -/
theorem measureReal_Ioi_pos_iff_cdf_lt_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (gMax : ℝ) :
    0 < ν.real (Set.Ioi gMax) ↔ cdf ν gMax < 1 := by
  rw [ν.measureReal_Ioi_eq_one_sub_cdf, sub_pos]

/-- Characterization of `IsAdmissibleGainLaw` for probability measures in terms of
`cdf ν gMax < 1`. -/
theorem isAdmissibleGainLaw_iff_cdf_lt_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (gMax : ℝ) :
    IsAdmissibleGainLaw ν gMax ↔ ν (Set.Iio 0) = 0 ∧ cdf ν gMax < 1 := by
  rw [isAdmissibleGainLaw_iff, measureReal_Ioi_pos_iff_cdf_lt_one]

/-- Any probability measure `μ` supported on `[0, ∞)` with `cdf μ gMax < 1` remains admissible
under zero inflation for every atom weight `p₀ ∈ [0, 1)` (including strictly positive mass at
`0`). -/
theorem isAdmissibleGainLaw_zeroInflatedGainLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {gMax : ℝ} (hcdf : cdf μ gMax < 1) {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) < 1) :
    IsAdmissibleGainLaw (zeroInflatedGainLaw μ p₀) gMax := by
  rw [isAdmissibleGainLaw_iff_cdf_lt_one]
  refine ⟨zeroInflatedGainLaw_Iio_zero μ hμ p₀, ?_⟩
  rw [cdf_zeroInflatedGainLaw]
  have hp₀_nonneg : 0 ≤ (p₀ : ℝ) := unitInterval.nonneg p₀
  have h1p₀_pos : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr hp₀
  have hmul : (1 - (p₀ : ℝ)) * cdf μ gMax < 1 - (p₀ : ℝ) :=
    mul_lt_of_lt_one_right h1p₀_pos hcdf
  split_ifs <;> linarith

/-! #### Mixed Exponential Distribution -/

/-- Zero-inflated exponential dual gain distribution mixing weight `p₀` at `0` with an
exponential law of rate `r`. -/
def mixedExpLaw (r : ℝ) (p₀ : unitInterval) : Measure ℝ :=
  zeroInflatedGainLaw (expMeasure r) p₀

/-- Unfolding identity for `mixedExpLaw`. -/
theorem mixedExpLaw_def (r : ℝ) (p₀ : unitInterval) :
    mixedExpLaw r p₀ = zeroInflatedGainLaw (expMeasure r) p₀ :=
  (rfl)

/-- With zero atom weight `0`, `mixedExpLaw r 0` reduces to `expMeasure r`. -/
@[simp, grind =]
theorem mixedExpLaw_zero (r : ℝ) : mixedExpLaw r 0 = expMeasure r := by
  rw [mixedExpLaw_def, zeroInflatedGainLaw_zero]

/-- With unit atom weight `1`, `mixedExpLaw r 1` reduces to the Dirac mass at `0`. -/
@[simp, grind =]
theorem mixedExpLaw_one (r : ℝ) : mixedExpLaw r 1 = Measure.dirac 0 := by
  rw [mixedExpLaw_def, zeroInflatedGainLaw_one]

/-- For positive rate `0 < r`, `mixedExpLaw r p₀` is a probability measure. -/
theorem isProbabilityMeasure_mixedExpLaw {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) :
    IsProbabilityMeasure (mixedExpLaw r p₀) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [mixedExpLaw_def]
  infer_instance

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hx0 ↦ hx.not_gt hx0)

/-- The mixed exponential law assigns zero measure to negative gains for every rate `r`. -/
@[simp, grind =]
theorem mixedExpLaw_Iio_zero (r : ℝ) (p₀ : unitInterval) :
    mixedExpLaw r p₀ (Set.Iio 0) = 0 := by
  rw [mixedExpLaw_def]
  exact zeroInflatedGainLaw_Iio_zero (expMeasure r) (expMeasure_Iio_zero r) p₀

/-- The mixed exponential law assigns exact real mass `p₀` to `{0}`. -/
@[simp, grind =]
theorem mixedExpLaw_real_singleton_zero (r : ℝ) (p₀ : unitInterval) :
    (mixedExpLaw r p₀).real {0} = (p₀ : ℝ) := by
  rw [mixedExpLaw_def, zeroInflatedGainLaw_real_singleton_zero]

/-- Away from `0`, the mixed exponential law has no atoms. -/
theorem mixedExpLaw_singleton_of_ne_zero (r : ℝ) (p₀ : unitInterval) {x : ℝ} (hx : x ≠ 0) :
    mixedExpLaw r p₀ {x} = 0 := by
  rw [mixedExpLaw_def]
  exact zeroInflatedGainLaw_singleton_of_ne_zero (expMeasure r) p₀ hx

/-- Closed-form cumulative distribution function of `mixedExpLaw r p₀` for `0 < r` and
`0 ≤ g`. -/
theorem cdf_mixedExpLaw_of_nonneg {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) {g : ℝ}
    (hg : 0 ≤ g) :
    cdf (mixedExpLaw r p₀) g = (p₀ : ℝ) + (1 - (p₀ : ℝ)) * (1 - Real.exp (-(r * g))) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [mixedExpLaw_def, cdf_zeroInflatedGainLaw_of_nonneg _ p₀ hg, cdf_expMeasure_eq hr g,
    ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]

/-- For `0 < r` and `g < 0`, the cumulative distribution function of `mixedExpLaw r p₀`
vanishes. -/
theorem cdf_mixedExpLaw_of_neg {r : ℝ} (hr : 0 < r) (p₀ : unitInterval) {g : ℝ} (hg : g < 0) :
    cdf (mixedExpLaw r p₀) g = 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [mixedExpLaw_def]
  exact cdf_zeroInflatedGainLaw_of_neg (expMeasure r) (expMeasure_Iio_zero r) p₀ hg

/-- Every mixed exponential law with `0 < r` and `(p₀ : ℝ) < 1` satisfies `IsAdmissibleGainLaw`
at every finite threshold `gMax`. -/
theorem isAdmissibleGainLaw_mixedExpLaw {r : ℝ} (hr : 0 < r) {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) < 1) (gMax : ℝ) :
    IsAdmissibleGainLaw (mixedExpLaw r p₀) gMax := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [mixedExpLaw_def]
  exact isAdmissibleGainLaw_zeroInflatedGainLaw (expMeasure r) (expMeasure_Iio_zero r)
    (TauCeti.Probability.cdf_expMeasure_lt_one hr gMax) hp₀

/-! #### Mixed Pareto Distribution -/

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (paretoMeasure t r) := by
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  infer_instance

/-- A nondegenerate Pareto law (`0 < t`, `0 < r`) has cumulative distribution function strictly
below `1` at every finite threshold `x`. -/
theorem cdf_paretoMeasure_lt_one {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    cdf (paretoMeasure t r) x < 1 := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hr x]
  split_ifs with hx
  · exact zero_lt_one
  · have htx : t ≤ x := not_lt.mp hx
    have hx_pos : 0 < x := ht.trans_le htx
    have hpow_pos : 0 < (t / x) ^ r := Real.rpow_pos_of_pos (div_pos ht hx_pos) r
    linarith

/-- Zero-inflated Pareto dual gain distribution mixing weight `p₀` at `0` with a Pareto law of
threshold `t` and shape `r`. -/
def mixedParetoLaw (t r : ℝ) (p₀ : unitInterval) : Measure ℝ :=
  zeroInflatedGainLaw (paretoMeasure t r) p₀

/-- Unfolding identity for `mixedParetoLaw`. -/
theorem mixedParetoLaw_def (t r : ℝ) (p₀ : unitInterval) :
    mixedParetoLaw t r p₀ = zeroInflatedGainLaw (paretoMeasure t r) p₀ :=
  (rfl)

/-- With zero atom weight `0`, `mixedParetoLaw t r 0` reduces to `paretoMeasure t r`. -/
@[simp, grind =]
theorem mixedParetoLaw_zero (t r : ℝ) : mixedParetoLaw t r 0 = paretoMeasure t r := by
  rw [mixedParetoLaw_def, zeroInflatedGainLaw_zero]

/-- With unit atom weight `1`, `mixedParetoLaw t r 1` reduces to the Dirac mass at `0`. -/
@[simp, grind =]
theorem mixedParetoLaw_one (t r : ℝ) : mixedParetoLaw t r 1 = Measure.dirac 0 := by
  rw [mixedParetoLaw_def, zeroInflatedGainLaw_one]

/-- For `0 < t` and `0 < r`, `mixedParetoLaw t r p₀` is a probability measure. -/
theorem isProbabilityMeasure_mixedParetoLaw {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p₀ : unitInterval) :
    IsProbabilityMeasure (mixedParetoLaw t r p₀) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [mixedParetoLaw_def]
  infer_instance

private lemma paretoMeasure_Iio_zero {t : ℝ} (ht : 0 < t) (r : ℝ) :
    paretoMeasure t r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici t r).mono fun _ hx hx0 ↦
      (ht.trans_le hx).not_gt hx0)

/-- For positive threshold `0 < t`, `mixedParetoLaw t r p₀` assigns zero measure to negative
gains. -/
theorem mixedParetoLaw_Iio_zero {t : ℝ} (ht : 0 < t) (r : ℝ) (p₀ : unitInterval) :
    mixedParetoLaw t r p₀ (Set.Iio 0) = 0 := by
  rw [mixedParetoLaw_def]
  exact zeroInflatedGainLaw_Iio_zero (paretoMeasure t r) (paretoMeasure_Iio_zero ht r) p₀

/-- The mixed Pareto law assigns exact real mass `p₀` to `{0}`. -/
@[simp, grind =]
theorem mixedParetoLaw_real_singleton_zero (t r : ℝ) (p₀ : unitInterval) :
    (mixedParetoLaw t r p₀).real {0} = (p₀ : ℝ) := by
  have _ : NullSingletonClass (paretoMeasure t r) := nullSingletonClass_paretoMeasure t r
  rw [mixedParetoLaw_def, zeroInflatedGainLaw_real_singleton_zero]

/-- Away from `0`, the mixed Pareto law has no atoms. -/
theorem mixedParetoLaw_singleton_of_ne_zero (t r : ℝ) (p₀ : unitInterval) {x : ℝ} (hx : x ≠ 0) :
    mixedParetoLaw t r p₀ {x} = 0 := by
  have _ : NullSingletonClass (paretoMeasure t r) := nullSingletonClass_paretoMeasure t r
  rw [mixedParetoLaw_def]
  exact zeroInflatedGainLaw_singleton_of_ne_zero (paretoMeasure t r) p₀ hx

/-- Closed-form cumulative distribution function of `mixedParetoLaw t r p₀` for `0 < t`, `0 < r`,
and `0 ≤ g`. -/
theorem cdf_mixedParetoLaw_of_nonneg {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (p₀ : unitInterval)
    {g : ℝ} (hg : 0 ≤ g) :
    cdf (mixedParetoLaw t r p₀) g =
      if g < t then (p₀ : ℝ) else (p₀ : ℝ) + (1 - (p₀ : ℝ)) * (1 - (t / g) ^ r) := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [mixedParetoLaw_def, cdf_zeroInflatedGainLaw_of_nonneg _ p₀ hg,
    TauCeti.Probability.cdf_paretoMeasure_eq ht hr g]
  split_ifs <;> ring

/-- For `0 < t`, `0 < r`, and `g < 0`, the cumulative distribution function of
`mixedParetoLaw t r p₀` vanishes. -/
theorem cdf_mixedParetoLaw_of_neg {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (p₀ : unitInterval)
    {g : ℝ} (hg : g < 0) :
    cdf (mixedParetoLaw t r p₀) g = 0 := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [mixedParetoLaw_def]
  exact cdf_zeroInflatedGainLaw_of_neg (paretoMeasure t r) (paretoMeasure_Iio_zero ht r) p₀ hg

/-- Every mixed Pareto law with `0 < t`, `0 < r`, and `(p₀ : ℝ) < 1` satisfies
`IsAdmissibleGainLaw` at every finite threshold `gMax`. -/
theorem isAdmissibleGainLaw_mixedParetoLaw {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {p₀ : unitInterval} (hp₀ : (p₀ : ℝ) < 1) (gMax : ℝ) :
    IsAdmissibleGainLaw (mixedParetoLaw t r p₀) gMax := by
  have _ : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [mixedParetoLaw_def]
  exact isAdmissibleGainLaw_zeroInflatedGainLaw (paretoMeasure t r) (paretoMeasure_Iio_zero ht r)
    (cdf_paretoMeasure_lt_one ht hr gMax) hp₀

/-! #### Mixed Log-Normal Distribution -/

private lemma nullSingletonClass_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass (TauCeti.Probability.logNormalMeasure m v) := by
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv]
  infer_instance

private lemma logNormalMeasure_Iio_zero (m : ℝ) (v : ℝ≥0) :
    TauCeti.Probability.logNormalMeasure m v (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (TauCeti.Probability.logNormalMeasure_Iic_zero m v)

/-- Zero-inflated log-normal dual gain distribution mixing weight `p₀` at `0` with a log-normal
law of log-mean `m` and log-variance `v`. -/
def mixedLogNormalLaw (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) : Measure ℝ :=
  zeroInflatedGainLaw (TauCeti.Probability.logNormalMeasure m v) p₀

/-- Unfolding identity for `mixedLogNormalLaw`. -/
theorem mixedLogNormalLaw_def (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) :
    mixedLogNormalLaw m v p₀ =
      zeroInflatedGainLaw (TauCeti.Probability.logNormalMeasure m v) p₀ :=
  (rfl)

/-- With zero atom weight `0`, `mixedLogNormalLaw m v 0` reduces to `logNormalMeasure m v`. -/
@[simp, grind =]
theorem mixedLogNormalLaw_zero (m : ℝ) (v : ℝ≥0) :
    mixedLogNormalLaw m v 0 = TauCeti.Probability.logNormalMeasure m v := by
  rw [mixedLogNormalLaw_def, zeroInflatedGainLaw_zero]

/-- With unit atom weight `1`, `mixedLogNormalLaw m v 1` reduces to the Dirac mass at `0`. -/
@[simp, grind =]
theorem mixedLogNormalLaw_one (m : ℝ) (v : ℝ≥0) :
    mixedLogNormalLaw m v 1 = Measure.dirac 0 := by
  rw [mixedLogNormalLaw_def, zeroInflatedGainLaw_one]

/-- Every mixed log-normal law `mixedLogNormalLaw m v p₀` is a probability measure. -/
theorem isProbabilityMeasure_mixedLogNormalLaw (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) :
    IsProbabilityMeasure (mixedLogNormalLaw m v p₀) := by
  rw [mixedLogNormalLaw_def]
  infer_instance

/-- The mixed log-normal law assigns zero measure to negative gains for all `m` and `v`. -/
@[simp, grind =]
theorem mixedLogNormalLaw_Iio_zero (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) :
    mixedLogNormalLaw m v p₀ (Set.Iio 0) = 0 := by
  rw [mixedLogNormalLaw_def]
  exact zeroInflatedGainLaw_Iio_zero (TauCeti.Probability.logNormalMeasure m v)
    (logNormalMeasure_Iio_zero m v) p₀

/-- For nondegenerate log-variance `v ≠ 0`, `mixedLogNormalLaw m v p₀` assigns exact real mass
`p₀` to `{0}`. -/
theorem mixedLogNormalLaw_real_singleton_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (p₀ : unitInterval) :
    (mixedLogNormalLaw m v p₀).real {0} = (p₀ : ℝ) := by
  have _ : NullSingletonClass (TauCeti.Probability.logNormalMeasure m v) :=
    nullSingletonClass_logNormalMeasure m hv
  rw [mixedLogNormalLaw_def, zeroInflatedGainLaw_real_singleton_zero]

/-- For nondegenerate log-variance `v ≠ 0`, `mixedLogNormalLaw m v p₀` has no atoms away from
`0`. -/
theorem mixedLogNormalLaw_singleton_of_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (p₀ : unitInterval) {x : ℝ} (hx : x ≠ 0) :
    mixedLogNormalLaw m v p₀ {x} = 0 := by
  have _ : NullSingletonClass (TauCeti.Probability.logNormalMeasure m v) :=
    nullSingletonClass_logNormalMeasure m hv
  rw [mixedLogNormalLaw_def]
  exact zeroInflatedGainLaw_singleton_of_ne_zero (TauCeti.Probability.logNormalMeasure m v) p₀ hx

/-- Closed-form cumulative distribution function of `mixedLogNormalLaw m v p₀` for `v ≠ 0` and
`0 ≤ g`. -/
theorem cdf_mixedLogNormalLaw_of_nonneg (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : unitInterval)
    {g : ℝ} (hg : 0 ≤ g) :
    cdf (mixedLogNormalLaw m v p₀) g =
      if g = 0 then (p₀ : ℝ)
      else (p₀ : ℝ) + (1 - (p₀ : ℝ)) *
        ((1 + TauCeti.Real.erf ((Real.log g - m) / √(2 * (v : ℝ)))) / 2) := by
  rw [mixedLogNormalLaw_def, cdf_zeroInflatedGainLaw_of_nonneg _ p₀ hg,
    TauCeti.Probability.cdf_logNormalMeasure_eq m hv g]
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · have hpos : ¬ g ≤ 0 := not_le.mpr (lt_of_le_of_ne hg (Ne.symm hg0))
    rw [ite_eq_right hpos, ite_eq_right hg0]

/-- Closed-form cumulative distribution function of `mixedLogNormalLaw m v p₀` for `v ≠ 0` and
`0 < g`. -/
theorem cdf_mixedLogNormalLaw_of_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : unitInterval)
    {g : ℝ} (hg : 0 < g) :
    cdf (mixedLogNormalLaw m v p₀) g =
      (p₀ : ℝ) + (1 - (p₀ : ℝ)) *
        ((1 + TauCeti.Real.erf ((Real.log g - m) / √(2 * (v : ℝ)))) / 2) := by
  rw [cdf_mixedLogNormalLaw_of_nonneg m hv p₀ hg.le, ite_eq_right hg.ne']

/-- For `g < 0`, the cumulative distribution function of `mixedLogNormalLaw m v p₀` vanishes. -/
theorem cdf_mixedLogNormalLaw_of_neg (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) {g : ℝ} (hg : g < 0) :
    cdf (mixedLogNormalLaw m v p₀) g = 0 := by
  rw [mixedLogNormalLaw_def]
  exact cdf_zeroInflatedGainLaw_of_neg (TauCeti.Probability.logNormalMeasure m v)
    (logNormalMeasure_Iio_zero m v) p₀ hg

/-- Every mixed log-normal law with `v ≠ 0` and `(p₀ : ℝ) < 1` satisfies `IsAdmissibleGainLaw`
at every finite threshold `gMax`. -/
theorem isAdmissibleGainLaw_mixedLogNormalLaw (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p₀ : unitInterval}
    (hp₀ : (p₀ : ℝ) < 1) (gMax : ℝ) :
    IsAdmissibleGainLaw (mixedLogNormalLaw m v p₀) gMax := by
  rw [mixedLogNormalLaw_def]
  exact isAdmissibleGainLaw_zeroInflatedGainLaw (TauCeti.Probability.logNormalMeasure m v)
    (logNormalMeasure_Iio_zero m v)
    (TauCeti.Probability.cdf_logNormalMeasure_lt_one m hv gMax) hp₀

/-! #### Control and Rejected Distributions (Uniform, Empirical, Normal) -/

/-- For `0 < gMax`, the uniform law on `(0, gMax]` reaches cumulative probability `1` at
`gMax`. -/
theorem cdf_uniformMeasure_zero_self {gMax : ℝ} (hg : 0 < gMax) :
    cdf (TauCeti.Probability.uniformMeasure 0 gMax) gMax = 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure hg gMax,
    ite_eq_right_iff.mpr (fun h ↦ absurd hg (not_lt.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]

/-- For `0 < gMax`, the uniform distribution on `(0, gMax]` fails `IsAdmissibleGainLaw` at `gMax`
because it assigns zero probability to gains strictly exceeding `gMax`. -/
theorem not_isAdmissibleGainLaw_uniformMeasure {gMax : ℝ} (hg : 0 < gMax) :
    ¬ IsAdmissibleGainLaw (TauCeti.Probability.uniformMeasure 0 gMax) gMax := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 gMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hg
  rw [isAdmissibleGainLaw_iff_cdf_lt_one, cdf_uniformMeasure_zero_self hg]
  simp

/-- If all observed gains satisfy `sample k ≤ gMax`, then the empirical distribution of `sample`
has cumulative distribution function `1` at `gMax`. -/
theorem cdf_empiricalMeasureOfFintype_eq_one_of_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} {gMax : ℝ} (hsample : ∀ k, sample k ≤ gMax) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) gMax = 1 := by
  apply Measure.cdf_eq_one_of_ae_le
  rw [ae_iff]
  have hset : {y : ℝ | ¬ y ≤ gMax} = Set.Ioi gMax := by
    ext y
    simp
  rw [hset, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Ioi]
  have hsum : (∑ k : κ, (Set.Ioi gMax).indicator (1 : ℝ → ℝ≥0∞) (sample k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (not_lt.mpr (hsample k)) _
  rw [hsum, mul_zero]

/-- The empirical distribution of observed gains bounded above by `gMax` fails
`IsAdmissibleGainLaw` at `gMax`, since it puts zero probability above `gMax`. -/
theorem not_isAdmissibleGainLaw_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} {gMax : ℝ} (hsample : ∀ k, sample k ≤ gMax) :
    ¬ IsAdmissibleGainLaw
      (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) gMax := by
  rw [isAdmissibleGainLaw_iff_cdf_lt_one, cdf_empiricalMeasureOfFintype_eq_one_of_le hsample]
  simp

/-- Every nondegenerate real Gaussian law (`v ≠ 0`) assigns nonzero measure to negative gains
`(-∞, 0)`. -/
theorem gaussianReal_Iio_zero_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Set.Iio 0) ≠ 0 := fun h0 ↦
  (TauCeti.Probability.cdf_gaussianReal_pos m hv (-1)).ne'
    (Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (gaussianReal m v) h0 neg_one_lt_zero)

/-- Every nondegenerate real Gaussian law (`v ≠ 0`) fails `IsAdmissibleGainLaw` because its
support contains negative gains. -/
theorem not_isAdmissibleGainLaw_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (gMax : ℝ) :
    ¬ IsAdmissibleGainLaw (gaussianReal m v) gMax := fun h ↦
  gaussianReal_Iio_zero_ne_zero m hv h.1

end CandidateDistributions

end Papers.arxiv_2312_07041
