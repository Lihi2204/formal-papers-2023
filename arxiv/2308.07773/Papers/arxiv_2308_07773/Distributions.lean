module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Gumbel.Reflection
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Population and Earthquake Time Distribution Models

This module formalizes the probability distribution models, log-density transformation,
Kolmogorov--Smirnov asymptotic tail series, and reflected Gumbel to Weibull transformation from
Kossovsky and Lawton, *A Mathematical Analysis of Benford's Law and its Generalization*
(`arXiv:2308.07773v1`).

## Main definitions

* `Papers.arxiv_2308_07773.normalDensity`: the normal density on `ℝ` with mean `μ` and standard
  deviation `σ`.
* `Papers.arxiv_2308_07773.logPushforwardDensity`: the logarithmic density transformation
  `p(x) = q(e^x) e^x` sending a density `q` on `(0, ∞)` to the density of `ln X` on `ℝ`.
* `Papers.arxiv_2308_07773.ksAsymptoticTail`: the Kolmogorov--Smirnov Brownian-bridge asymptotic
  tail series `2 ∑_{k=1}^∞ (-1)^{k-1} e^{-2 k^2 x^2}`.
* `Papers.arxiv_2308_07773.reflectedGumbelDensity` and
  `Papers.arxiv_2308_07773.reflectedGumbelMeasure`: the reflected Gumbel density
  `β⁻¹ exp(z - e^z)` with `z = (x + μ) / β` and the corresponding reflected Gumbel law
  `(TauCeti.Probability.gumbelMeasure μ β).neg`.

## Main results

* `Papers.arxiv_2308_07773.normalDensity_eq_gaussianPDFReal`,
  `Papers.arxiv_2308_07773.logPushforwardDensity_logNormalPDFReal`, and
  `Papers.arxiv_2308_07773.map_log_logNormalMeasure`: bridges between `normalDensity`,
  `ProbabilityTheory.gaussianPDFReal`, `TauCeti.Probability.logNormalPDFReal`, and the measure
  pushforward of `TauCeti.Probability.logNormalMeasure` under `Real.log`.
* `Papers.arxiv_2308_07773.map_log_withDensity_Ioi`,
  `Papers.arxiv_2308_07773.tendsto_prob_log_Ico_div`, and
  `Papers.arxiv_2308_07773.tendsto_logPushforwardDensity_Ico_div`: measure-level pushforward
  under `Real.log` and difference-quotient derivative limits for the logarithmic density
  transformation.
* `Papers.arxiv_2308_07773.summable_ksAsymptoticTail_term` and
  `Papers.arxiv_2308_07773.ksAsymptoticTail_first_term_bound`: summability and alternating-series
  two-sided bounds for the Kolmogorov--Smirnov tail series.
* `Papers.arxiv_2308_07773.reflectedGumbelDensity_eq_gumbelPDFReal_neg`,
  `Papers.arxiv_2308_07773.reflectedGumbelMeasure_eq_withDensity`,
  `Papers.arxiv_2308_07773.integral_reflectedGumbelDensity_eq_one`,
  `Papers.arxiv_2308_07773.variance_id_reflectedGumbelMeasure`,
  `Papers.arxiv_2308_07773.stdDev_id_reflectedGumbelMeasure`,
  `Papers.arxiv_2308_07773.integral_id_reflectedGumbelMeasure`,
  `Papers.arxiv_2308_07773.integral_id_reflectedGumbelMeasure_neg_loc`, and
  `Papers.arxiv_2308_07773.counterexample_reflectedGumbel_mean_sign`: canonical carrier bridges,
  normalization, variance `π^2 β^2 / 6`, standard deviation `π β / √6`, mean `-μ - β γ`, and
  sign-discrepancy counterexample at `μ = 1, β = 1`.
* `Papers.arxiv_2308_07773.reflectedGumbelDensity_eq_logPushforward_weibullPDFReal` and
  `Papers.arxiv_2308_07773.map_exp_reflectedGumbelMeasure_eq_weibullMeasure`: a log-reflected
  Gumbel variable has the Weibull distribution with shape `k = 1 / β` and scale `λ = e^{-μ}`.

## Source correspondence

* Section 4, Equation (15): `normalDensity`,
  `normalDensity_def`, `normalDensity_eq_gaussianPDFReal`, `logPushforwardDensity_logNormalPDFReal`,
  `map_log_logNormalMeasure`.
* Section 4, Equations (16)--(18):
  `ksAsymptoticTail`, `ksAsymptoticTail_def`, `summable_ksAsymptoticTail_term`,
  `ksAsymptoticTail_first_term_bound`.
* Section 5, Equation (20) (`\label{refGumbel}`, lines 499--506): `reflectedGumbelDensity`,
  `reflectedGumbelDensity_def`, `reflectedGumbelMeasure`, `reflectedGumbelMeasure_def`,
  `reflectedGumbelDensity_eq_gumbelPDFReal_neg`, `reflectedGumbelMeasure_eq_withDensity`,
  `integral_reflectedGumbelDensity_eq_one`, `variance_id_reflectedGumbelMeasure`,
  `stdDev_id_reflectedGumbelMeasure`, `integral_id_reflectedGumbelMeasure`,
  `integral_id_reflectedGumbelMeasure_neg_loc`, `counterexample_reflectedGumbel_mean_sign`.
* Section 5, First Lemma (lines 536--545):
  `reflectedGumbelDensity_eq_logPushforward_weibullPDFReal`,
  `map_exp_reflectedGumbelMeasure_eq_weibullMeasure`.
* Section 6, Equation (24) (`\label{p}`, lines 585--589):
  `logPushforwardDensity`, `logPushforwardDensity_def`, `map_log_withDensity_Ioi`,
  `integral_Ico_logPushforwardDensity_eq`, `tendsto_prob_log_Ico_div`,
  `tendsto_logPushforwardDensity_Ico_div`.

## Implementation notes

All proofs in this module are unconditionally verified under standard Lean axioms by reusing the
Gaussian, log-normal, Gumbel, and Weibull theories from `Mathlib` and `TauCeti`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07773

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 4 & Log-Density Transformation -/

/-- The normal probability density function with mean `μ` and standard deviation `σ > 0`, extended
by zero when `σ ≤ 0`. -/
def normalDensity (μ σ x : ℝ) : ℝ :=
  if 0 < σ then (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * ((x - μ) / σ) ^ 2) else 0

/-- Definitional unfolding of `normalDensity`. -/
theorem normalDensity_def (μ σ x : ℝ) :
    normalDensity μ σ x =
      if 0 < σ then (σ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * ((x - μ) / σ) ^ 2) else 0 := by
  rfl

/-- For positive standard deviation `σ`, `normalDensity μ σ` agrees with the canonical Gaussian
density `ProbabilityTheory.gaussianPDFReal` with variance `σ^2`. -/
@[simp]
theorem normalDensity_eq_gaussianPDFReal {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalDensity μ σ x = ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  have hdef : ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) :=
    congrFun (ProbabilityTheory.gaussianPDFReal_def μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) x
  refine Eq.trans ?_ hdef.symm
  rw [normalDensity, ite_eq_left hσ]
  have hsqrt : √(2 * Real.pi * σ ^ 2) = σ * √(2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsqrt]
  congr 2
  field_simp [hσ.ne']

/-- The logarithmic pushforward density transformation sending a density `q : ℝ → ℝ` on `(0, ∞)` to
the density `x ↦ q (e^x) e^x` of `ln X` on `ℝ`. -/
def logPushforwardDensity (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  q (Real.exp x) * Real.exp x

/-- Definitional unfolding of `logPushforwardDensity`. -/
theorem logPushforwardDensity_def (q : ℝ → ℝ) (x : ℝ) :
    logPushforwardDensity q x = q (Real.exp x) * Real.exp x := by
  rfl

/-- Applying the logarithmic pushforward density transformation to the log-normal density with
parameters `μ` and `σ^2` recovers `normalDensity μ σ`. -/
theorem logPushforwardDensity_logNormalPDFReal {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    logPushforwardDensity (TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      normalDensity μ σ x := by
  have h1 : TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Real.exp x) =
      (Real.exp x)⁻¹ * normalDensity μ σ x := by
    refine (TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal
      (Real.exp_pos x) μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)).trans ?_
    refine (congrArg ((Real.exp x)⁻¹ *
      ProbabilityTheory.gaussianPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ·)
      (Real.log_exp x)).trans ?_
    exact congrArg ((Real.exp x)⁻¹ * ·) (normalDensity_eq_gaussianPDFReal hσ x).symm
  refine (congrArg (· * Real.exp x) h1).trans ?_
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero x), one_mul]

/-- The pushforward of the log-normal probability measure under `Real.log` is the Gaussian law
`ProbabilityTheory.gaussianReal μ v`. -/
theorem map_log_logNormalMeasure {μ : ℝ} {v : ℝ≥0} :
    (TauCeti.Probability.logNormalMeasure μ v).map Real.log =
      ProbabilityTheory.gaussianReal μ v := by
  rw [TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_map Real.measurable_log Real.measurable_exp]
  have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [hcomp, Measure.map_id]

/-- Measure-level logarithmic pushforward identity: for any measurable function `q : ℝ → ℝ` that is
nonnegative on `(0, ∞)`, pushing `(volume.restrict (Set.Ioi 0)).withDensity (ENNReal.ofReal ∘ q)`
forward along `Real.log` yields `volume.withDensity (ENNReal.ofReal ∘ logPushforwardDensity q)`. -/
theorem map_log_withDensity_Ioi {q : ℝ → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ u > 0, 0 ≤ q u) :
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (q u))).map
        Real.log =
      volume.withDensity (fun x ↦ ENNReal.ofReal (logPushforwardDensity q x)) := by
  have hlog_meas : Measurable (fun x ↦ ENNReal.ofReal (logPushforwardDensity q x)) :=
    ((hq_meas.comp Real.measurable_exp).mul Real.measurable_exp).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply Real.measurable_log hs,
    ← lintegral_indicator_one (Real.measurable_log hs),
    lintegral_withDensity_eq_lintegral_mul _ hq_meas.ennreal_ofReal
      (measurable_one.indicator (Real.measurable_log hs)),
    ← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ hlog_meas (measurable_one.indicator hs)]
  have hmap := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Set.univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun u ↦ ENNReal.ofReal (q u) * (Real.log ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) u)
  rw [Set.image_univ, Real.range_exp, Measure.restrict_univ] at hmap
  simp only [Pi.mul_apply]
  rw [hmap]
  refine lintegral_congr fun x ↦ ?_
  have hind : (Real.log ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) (Real.exp x) = s.indicator 1 x := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem (by simpa [Real.log_exp] using hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (by simpa [Real.log_exp] using hx), Set.indicator_of_notMem hx]
  rw [hind, abs_of_pos (Real.exp_pos x), ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp x)),
    ← ENNReal.ofReal_mul (hq_nn (Real.exp x) (Real.exp_pos x)), logPushforwardDensity_def]

/-- Change of variables for the logarithmic density on half-open intervals: the integral of
`logPushforwardDensity q` over `[x, x + Δx)` equals the integral of `q` over
`[e^x, e^x e^{Δx})`. -/
theorem integral_Ico_logPushforwardDensity_eq (q : ℝ → ℝ) (x Δx : ℝ) :
    (∫ t in Set.Ico x (x + Δx), logPushforwardDensity q t) =
      ∫ u in Set.Ico (Real.exp x) (Real.exp x * Real.exp Δx), q u := by
  have himage : Real.exp '' Set.Ico x (x + Δx) =
      Set.Ico (Real.exp x) (Real.exp x * Real.exp Δx) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨Real.exp_le_exp.mpr ht1, by rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr ht2⟩
    · rintro ⟨hu1, hu2⟩
      have hu_pos : 0 < u := (Real.exp_pos x).trans_le hu1
      refine ⟨Real.log u, ⟨?_, ?_⟩, Real.exp_log hu_pos⟩
      · rw [← Real.exp_le_exp, Real.exp_log hu_pos]
        exact hu1
      · rw [← Real.exp_lt_exp, Real.exp_log hu_pos, Real.exp_add]
        exact hu2
  rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ico
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn q]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, logPushforwardDensity, mul_comm]

/-- Difference-quotient derivative limit for the logarithmic density transformation: if `q` is
locally integrable and continuous at `e^x`, then `(∫ u in [e^x, e^x e^{Δx}), q u) / Δx` tends to
`q(e^x) e^x` as `Δx → 0⁺`. -/
theorem tendsto_prob_log_Ico_div {q : ℝ → ℝ} {x : ℝ}
    (hq_int : ∀ a b, IntegrableOn q (Set.Icc a b)) (hq_cont : ContinuousAt q (Real.exp x)) :
    Filter.Tendsto
      (fun Δx : ℝ ↦ (∫ u in Set.Ico (Real.exp x) (Real.exp x * Real.exp Δx), q u) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q (Real.exp x) * Real.exp x)) := by
  set b := Real.exp x
  have hmeas : StronglyMeasurableAtFilter q (𝓝 b) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hq_int (b - 1) (b + 1)).aestronglyMeasurable
      (Icc_mem_nhds (by linarith) (by linarith))
  have hFTC : HasDerivAt (fun u ↦ ∫ t in b..u, q t) (q b) (b * Real.exp 0) := by
    simpa using intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas hq_cont
  have hexp : HasDerivAt (fun Δx : ℝ ↦ b * Real.exp Δx) b 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul b
  have hcomp := HasDerivAt.comp (0 : ℝ) hFTC hexp
  have hslope := hcomp.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx hΔx
  have hle : b ≤ b * Real.exp Δx :=
    le_mul_of_one_le_right (Real.exp_pos x).le (Real.one_le_exp (Set.mem_Ioi.mp hΔx).le)
  simp only [Function.comp_apply, zero_add, Real.exp_zero, mul_one,
    intervalIntegral.integral_same, sub_zero, smul_eq_mul, inv_mul_eq_div,
    intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ico_eq_integral_Ioc]

/-- Matching log-integral difference-quotient limit: under the same hypotheses on `q`,
`(∫ t in [x, x + Δx), logPushforwardDensity q t) / Δx` tends to `q(e^x) e^x` as `Δx → 0⁺`. -/
theorem tendsto_logPushforwardDensity_Ico_div {q : ℝ → ℝ} {x : ℝ}
    (hq_int : ∀ a b, IntegrableOn q (Set.Icc a b)) (hq_cont : ContinuousAt q (Real.exp x)) :
    Filter.Tendsto
      (fun Δx : ℝ ↦ (∫ t in Set.Ico x (x + Δx), logPushforwardDensity q t) / Δx)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q (Real.exp x) * Real.exp x)) := by
  refine (tendsto_prob_log_Ico_div hq_int hq_cont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δx _
  rw [integral_Ico_logPushforwardDensity_eq q x Δx]

/-! ### Kolmogorov--Smirnov Asymptotic Tail Series -/

/-- The Kolmogorov--Smirnov Brownian-bridge asymptotic tail series
`2 ∑_{k=0}^∞ (-1)^k exp(-2 (k + 1)^2 x^2) = 2 ∑_{k=1}^∞ (-1)^{k-1} exp(-2 k^2 x^2)`. -/
def ksAsymptoticTail (x : ℝ) : ℝ :=
  2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)

/-- Definitional unfolding of `ksAsymptoticTail`. -/
theorem ksAsymptoticTail_def (x : ℝ) :
    ksAsymptoticTail x =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2) := by
  rfl

private lemma summable_ks_abs_term {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦ Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-2 * x ^ 2) := (Real.exp_pos _).le
  have hr1 : Real.exp (-2 * x ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hx])
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1))
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  nlinarith [sq_pos_of_pos hx]

/-- For every `x > 0`, the alternating terms of the Kolmogorov--Smirnov asymptotic tail series are
summable. -/
theorem summable_ksAsymptoticTail_term {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) :=
  (summable_ks_abs_term hx).alternating

/-- Two-sided first-term alternating-series bounds for the Kolmogorov--Smirnov asymptotic tail
series at `x > 0`:
`2 * (exp (-2 x^2) - exp (-8 x^2)) ≤ ksAsymptoticTail x ≤ 2 * exp (-2 x^2)`. -/
theorem ksAsymptoticTail_first_term_bound {x : ℝ} (hx : 0 < x) :
    2 * (Real.exp (-2 * x ^ 2) - Real.exp (-8 * x ^ 2)) ≤ ksAsymptoticTail x ∧
      ksAsymptoticTail x ≤ 2 * Real.exp (-2 * x ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * a k
  have ha_anti : Antitone a := by
    intro m n hmn
    apply Real.exp_le_exp.mpr
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    have hsq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos hmn' 2
    nlinarith [sq_pos_of_pos hx]
  have hf_sum : Summable f := summable_ksAsymptoticTail_term hx
  have ha0 : a 0 = Real.exp (-2 * x ^ 2) := by
    dsimp [a]
    ring_nf
  have ha1 : a 1 = Real.exp (-8 * x ^ 2) := by
    dsimp [a]
    ring_nf
  have hfe : Summable (fun k ↦ f (2 * k)) :=
    hf_sum.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hfo : Summable (fun k ↦ f (2 * k + 1)) :=
    hf_sum.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have hpair_term0 : ∀ k, f (2 * k) + f (2 * k + 1) = a (2 * k) - a (2 * k + 1) := fun k ↦ by
    dsimp [f]
    rw [pow_add, Even.neg_pow (even_two_mul k), one_pow]
    ring
  have hpair0 : ∑' k, f k = ∑' k, (a (2 * k) - a (2 * k + 1)) := by
    rw [← tsum_even_add_odd hfe hfo, ← hfe.tsum_add hfo]
    exact tsum_congr hpair_term0
  have hpair0_sum : Summable (fun k ↦ a (2 * k) - a (2 * k + 1)) :=
    (hfe.add hfo).congr hpair_term0
  have hlow : a 0 - a 1 ≤ ∑' k, f k := by
    rw [hpair0, hpair0_sum.tsum_eq_zero_add]
    simp only [mul_zero, zero_add, le_add_iff_nonneg_right]
    exact tsum_nonneg fun k ↦ sub_nonneg.mpr (ha_anti (Nat.le_succ _))
  have hf1_sum : Summable (fun k ↦ f (k + 1)) := (summable_nat_add_iff 1).mpr hf_sum
  have hf1e : Summable (fun k ↦ f (2 * k + 1)) := hfo
  have hf1o : Summable (fun k ↦ f (2 * k + 1 + 1)) :=
    hf1_sum.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have hpair1 : ∑' k, f (k + 1) = ∑' k, (a (2 * k + 2) - a (2 * k + 1)) := by
    rw [← tsum_even_add_odd hf1e hf1o, ← hf1e.tsum_add hf1o]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]
    have hev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    rw [pow_add (-1 : ℝ) (2 * k) 1, Even.neg_pow (even_two_mul k),
      show 2 * k + 1 + 1 = 2 * k + 2 by ring, Even.neg_pow hev, one_pow, one_pow]
    ring
  have hhigh : ∑' k, f k ≤ a 0 := by
    rw [hf_sum.tsum_eq_zero_add, hpair1]
    have hf0 : f 0 = a 0 := by simp [f]
    rw [hf0]
    have hnonpos : ∑' k, (a (2 * k + 2) - a (2 * k + 1)) ≤ 0 :=
      tsum_nonpos fun k ↦ sub_nonpos.mpr (ha_anti (by omega))
    linarith
  rw [ksAsymptoticTail, ← ha0, ← ha1]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 5: Reflected Gumbel Distribution & Weibull Transformation -/

/-- The reflected Gumbel density `p(x) = β⁻¹ exp(z - e^z)` with `z = (x + μ) / β` for `β > 0`,
extended by zero when `β ≤ 0`. -/
def reflectedGumbelDensity (μ β x : ℝ) : ℝ :=
  if 0 < β then β⁻¹ * Real.exp ((x + μ) / β - Real.exp ((x + μ) / β)) else 0

/-- Definitional unfolding of `reflectedGumbelDensity`. -/
theorem reflectedGumbelDensity_def (μ β x : ℝ) :
    reflectedGumbelDensity μ β x =
      if 0 < β then β⁻¹ * Real.exp ((x + μ) / β - Real.exp ((x + μ) / β)) else 0 := by
  rfl

/-- The reflected Gumbel probability measure `(TauCeti.Probability.gumbelMeasure μ β).neg`. -/
def reflectedGumbelMeasure (μ β : ℝ) : Measure ℝ :=
  (TauCeti.Probability.gumbelMeasure μ β).neg

/-- Definitional unfolding of `reflectedGumbelMeasure`. -/
theorem reflectedGumbelMeasure_def (μ β : ℝ) :
    reflectedGumbelMeasure μ β = (TauCeti.Probability.gumbelMeasure μ β).neg := by
  rfl

/-- The reflected Gumbel density is the canonical `TauCeti.Probability.gumbelPDFReal` evaluated at
`-x`. -/
theorem reflectedGumbelDensity_eq_gumbelPDFReal_neg (μ β x : ℝ) :
    reflectedGumbelDensity μ β x = TauCeti.Probability.gumbelPDFReal μ β (-x) := by
  by_cases hβ : 0 < β
  · rw [reflectedGumbelDensity, ite_eq_left hβ, TauCeti.Probability.gumbelPDFReal_of_pos hβ]
    have hz : -((-x - μ) / β) = (x + μ) / β := by ring
    rw [hz, ← Real.exp_add, ← sub_eq_add_neg]
    ring
  · rw [reflectedGumbelDensity, ite_eq_right hβ,
      TauCeti.Probability.gumbelPDFReal_of_nonpos (le_of_not_gt hβ)]

/-- The reflected Gumbel measure is Lebesgue measure weighted by `reflectedGumbelDensity`. -/
theorem reflectedGumbelMeasure_eq_withDensity (μ β : ℝ) :
    reflectedGumbelMeasure μ β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (reflectedGumbelDensity μ β x)) := by
  have hneg : reflectedGumbelMeasure μ β =
      (TauCeti.Probability.gumbelMeasure μ β).map (fun x ↦ 0 + (-1 : ℝ) * x) := by
    rw [reflectedGumbelMeasure, Measure.neg_def]
    congr 1
    ext x
    ring
  rw [hneg, TauCeti.Probability.gumbelMeasure_eq_withDensity,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (-1 : ℝ) ≠ 0)]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [TauCeti.Probability.affineDensity_apply, abs_neg, abs_one, inv_one,
    ENNReal.ofReal_one, one_mul, sub_zero, div_neg, div_one,
    TauCeti.Probability.gumbelPDF_eq_ofReal, reflectedGumbelDensity_eq_gumbelPDFReal_neg]

/-- For positive scale `β > 0`, the reflected Gumbel density integrates to `1` over `ℝ`. -/
theorem integral_reflectedGumbelDensity_eq_one {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∫ x, reflectedGumbelDensity μ β x = 1 := by
  have hmeas : Measurable (reflectedGumbelDensity μ β) := by
    have hfun : reflectedGumbelDensity μ β =
        fun x ↦ TauCeti.Probability.gumbelPDFReal μ β (-x) :=
      funext (reflectedGumbelDensity_eq_gumbelPDFReal_neg μ β)
    rw [hfun]
    exact (TauCeti.Probability.measurable_gumbelPDFReal μ β).comp measurable_neg
  have hnn : ∀ x, 0 ≤ reflectedGumbelDensity μ β x := fun x ↦ by
    rw [reflectedGumbelDensity_eq_gumbelPDFReal_neg]
    exact TauCeti.Probability.gumbelPDFReal_nonneg μ β (-x)
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure μ β) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hβ μ
  have : IsProbabilityMeasure (reflectedGumbelMeasure μ β) := by
    rw [reflectedGumbelMeasure, Measure.neg_def]
    infer_instance
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(reflectedGumbelMeasure μ β) = 1 := by
    rw [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [reflectedGumbelMeasure_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable (.of_forall hnn)] at h1
  simpa only [smul_eq_mul, mul_one] using h1

/-- The variance of the reflected Gumbel law with scale `β > 0` is `π^2 β^2 / 6` (corresponding to
standard deviation `π β / √6`). -/
theorem variance_id_reflectedGumbelMeasure {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ProbabilityTheory.variance id (reflectedGumbelMeasure μ β) = Real.pi ^ 2 * β ^ 2 / 6 := by
  rw [reflectedGumbelMeasure, Measure.neg_def,
    ProbabilityTheory.variance_id_map measurable_neg.aemeasurable]
  change ProbabilityTheory.variance (-id) (TauCeti.Probability.gumbelMeasure μ β) = _
  rw [ProbabilityTheory.variance_neg, TauCeti.Probability.variance_id_gumbelMeasure hβ μ]

/-- The standard deviation of the reflected Gumbel law with scale `β > 0` is `π β / √6`. -/
theorem stdDev_id_reflectedGumbelMeasure {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    √(ProbabilityTheory.variance id (reflectedGumbelMeasure μ β)) = Real.pi * β / √6 := by
  rw [variance_id_reflectedGumbelMeasure hβ μ, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hβ.le]

/-- The mean of the reflected Gumbel law with density `β⁻¹ exp(z - e^z)`, `z = (x + μ) / β`, is
`-μ - β γ`, where `γ` is the Euler--Mascheroni constant. -/
theorem integral_id_reflectedGumbelMeasure {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∫ x, x ∂(reflectedGumbelMeasure μ β) = -μ - β * Real.eulerMascheroniConstant := by
  rw [reflectedGumbelMeasure, Measure.neg_def,
    MeasureTheory.integral_map (f := fun x ↦ x) measurable_neg.aemeasurable
      measurable_id.aestronglyMeasurable,
    MeasureTheory.integral_neg, TauCeti.Probability.integral_id_gumbelMeasure hβ μ]
  ring

/-- With reflected location parameter `-μ` (corresponding to `z = (x - μ) / β`), the mean of the
reflected Gumbel law is `μ - β γ`. -/
theorem integral_id_reflectedGumbelMeasure_neg_loc {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    ∫ x, x ∂(reflectedGumbelMeasure (-μ) β) = μ - β * Real.eulerMascheroniConstant := by
  rw [integral_id_reflectedGumbelMeasure hβ (-μ), neg_neg]

/-- Sign-discrepancy counterexample for the reflected Gumbel mean: at `μ = 1` and `β = 1`, the scale
is positive while the actual mean `-1 - γ` differs from `1 - γ`. -/
theorem counterexample_reflectedGumbel_mean_sign :
    (0 : ℝ) < 1 ∧
      (∫ x, x ∂(reflectedGumbelMeasure 1 1)) ≠ 1 - 1 * Real.eulerMascheroniConstant := by
  refine ⟨zero_lt_one, ?_⟩
  rw [integral_id_reflectedGumbelMeasure zero_lt_one 1]
  linarith

/-- The reflected Gumbel density with parameters `μ` and `β > 0` equals the logarithmic pushforward
density `q(e^x) e^x` of the Weibull density `q` with shape `k = 1 / β` and scale `λ = e^{-μ}`. -/
theorem reflectedGumbelDensity_eq_logPushforward_weibullPDFReal {μ β : ℝ} (hβ : 0 < β) (x : ℝ) :
    reflectedGumbelDensity μ β x =
      logPushforwardDensity (TauCeti.Probability.weibullPDFReal (1 / β) (Real.exp (-μ))) x := by
  have hk : 0 < 1 / β := one_div_pos.mpr hβ
  have hlam : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
  have hx : 0 < Real.exp x := Real.exp_pos x
  rw [reflectedGumbelDensity, ite_eq_left hβ, logPushforwardDensity,
    TauCeti.Probability.weibullPDFReal_of_pos hk hlam hx]
  have hquot : Real.exp x / Real.exp (-μ) = Real.exp (x + μ) := by
    rw [← Real.exp_sub, sub_neg_eq_add]
  have hrpow1 : (Real.exp (x + μ)) ^ (1 / β) = Real.exp ((x + μ) / β) := by
    rw [← Real.exp_mul, mul_one_div]
  have hrpow2 : (Real.exp (x + μ)) ^ (1 / β - 1) = Real.exp ((x + μ) / β - (x + μ)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hquot, hrpow1, hrpow2, div_eq_mul_inv (1 / β), Real.exp_neg, inv_inv, one_div]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Pushing forward the reflected Gumbel law with parameters `μ` and `β > 0` along `Real.exp`
yields the Weibull law with shape `k = 1 / β` and scale `λ = e^{-μ}`. -/
theorem map_exp_reflectedGumbelMeasure_eq_weibullMeasure {μ β : ℝ} (hβ : 0 < β) :
    (reflectedGumbelMeasure μ β).map Real.exp =
      TauCeti.Probability.weibullMeasure (1 / β) (Real.exp (-μ)) := by
  have hweight : (fun x : ℝ ↦ ENNReal.ofReal (reflectedGumbelDensity μ β x)) =
      fun x ↦ ENNReal.ofReal |Real.exp x| *
        TauCeti.Probability.weibullPDF (1 / β) (Real.exp (-μ)) (Real.exp x) := by
    ext x
    rw [reflectedGumbelDensity_eq_logPushforward_weibullPDFReal hβ, logPushforwardDensity,
      abs_of_pos (Real.exp_pos x), TauCeti.Probability.weibullPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (Real.exp_pos x).le, mul_comm]
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (s := Set.univ) (φ := Real.exp) (φ' := Real.exp)
    (f := TauCeti.Probability.weibullPDF (1 / β) (Real.exp (-μ))) MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
  rw [Measure.restrict_univ, Set.image_univ, Real.range_exp] at hmap
  rw [reflectedGumbelMeasure_eq_withDensity, hweight, hmap,
    TauCeti.Probability.weibullMeasure_def, ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : 0 < y
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy,
      TauCeti.Probability.weibullPDF_of_nonpos (le_of_not_gt hy)]

end Papers.arxiv_2308_07773
