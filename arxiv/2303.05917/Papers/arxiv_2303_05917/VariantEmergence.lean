module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Holleran, Susan E. Martonosi,
   Michael Veatch, "International Vaccine Allocation: An Optimization Framework",
   arXiv:2303.05917 (v3), https://arxiv.org/abs/2303.05917v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_05917.CompartmentalODE

import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Variant Emergence, Gamma Mutation Risk, Sigmoid Dominance, and Lagged Infection Rates

Formalizes Section 3.2, Equations,
and Figure 4 of Holleran, Martonosi, and Veatch
(`arXiv:2303.05917v3`, `sn-article-ARXIV-2024_08_20_SIM.tex`).

## Main declarations

- `Papers.arxiv_2303_05917.cumNondonorInfectious`,
  `Papers.arxiv_2303_05917.firstVariantDay`,
  `Papers.arxiv_2303_05917.areaCumInfectious`,
  `Papers.arxiv_2303_05917.emergenceArea`: cumulative unvaccinated nondonor infectious
  person-days `I_cum(t)`, threshold day `t^* = min {t ∈ ℕ : I_cum(t) ≥ μ}`, per-area cumulative
  infectious counts, and deterministic emergence area `m` maximizing nondonor cumulative
  infections at `t^*`.
- `Papers.arxiv_2303_05917.mutationGammaMeasure`,
  `Papers.arxiv_2303_05917.mutationGammaCDF`,
  `Papers.arxiv_2303_05917.mutationGammaMeasure_eq_sum_exp`,
  `Papers.arxiv_2303_05917.integral_id_mutationGammaMeasure`,
  `Papers.arxiv_2303_05917.variance_id_mutationGammaMeasure`,
  `Papers.arxiv_2303_05917.cv_mutationGammaMeasure`: Gamma mutation law parameterized by mean
  `μ` and coefficient of variation `CV`, realized as the sum of `κ` independent `Exp(1 / c)`
  inter-mutation intervals (`μ = κ c`, `CV = 1 / √κ`), with exact mean, variance, and `CV`.
- `Papers.arxiv_2303_05917.variantDayProb`,
  `Papers.arxiv_2303_05917.variantDayProb_eq_measure_Ioc`,
  `Papers.arxiv_2303_05917.sum_variantDayProb_eq`: emergence day probability mass
  `P(Y = t) = F(I_cum(t)) - F(I_cum(t - 1))`, its identification with the Gamma interval
  probability `P(I_cum(t - 1) < X ≤ I_cum(t))`, nonnegativity, and telescoping sum.
- `Papers.arxiv_2303_05917.condVariantProp`,
  `Papers.arxiv_2303_05917.expectedVariantProp`: conditional logistic sigmoid
  `φ(t | Y = s) = 1 / (1 + 99^(-(t - (s + T_D)) / T_D))` (achieving `1%` at emergence `t = s`,
  `50%` at dominance `t = s + T_D`, and converging to `1` as `t → ∞`) and expected variant
  proportion `φ(t) = ∑_{s=1}^t φ(t | Y = s) P(Y = s)`, with bounds, time-monotonicity, causal
  dependence on `s ≤ t`, and monotonicity in `I_cum` via Abel summation by parts.
- `Papers.arxiv_2303_05917.detVariantProp`,
  `Papers.arxiv_2303_05917.detNominalInfectionRate`: deterministic `CV = 0` step-function
  special case jumping from `α_0` to `α_0 + Δα` at `t^*`.
- `Papers.arxiv_2303_05917.nominalInfectionRate`,
  `Papers.arxiv_2303_05917.areaInfectionRate`: average nominal infection rate
  `α(t) = α_0 + Δα φ(t)` and spatially lagged area rates `β_m(t) = α(t) χ_m`,
  `β_a(t) = α(max(t - L, 0)) χ_a` (`a ≠ m`), together with baseline donor bounds `[0.6, 1.2]`.

## Source correspondence

- Equation: `cumNondonorInfectious`, `cumNondonorInfectious_succ`,
  `monotone_cumNondonorInfectious`, `cumNondonorInfectious_congr`.
- Section 3.2 Gamma mutation model: `mutationGammaMeasure`,
  `mutationGammaCDF`, `isProbabilityMeasure_mutationGammaMeasure`,
  `mutationGammaMeasure_eq_sum_exp`, `integral_id_mutationGammaMeasure`,
  `variance_id_mutationGammaMeasure`, `cv_mutationGammaMeasure`, `mutationGammaCDF_nonneg`,
  `mutationGammaCDF_le_one`, `monotone_mutationGammaCDF`,
  `mutationGammaMeasure_eq_epidemicRates`.
- Equation: `variantDayProb`, `variantDayProb_zero`, `variantDayProb_succ`,
  `variantDayProb_eq_measure_Ioc`, `variantDayProb_nonneg`, `sum_variantDayProb_eq`.
- Equation & emergence area `m`: `firstVariantDay`, `firstVariantDay_spec`,
  `firstVariantDay_min`, `areaCumInfectious`, `emergenceArea`, `emergenceArea_nondonor`,
  `areaCumInfectious_le_emergenceArea`.
- Equations: `condVariantProp`, `condVariantProp_of_gt`,
  `condVariantProp_self`, `condVariantProp_dominance`, `condVariantProp_pos_of_le`,
  `condVariantProp_lt_one`, `condVariantProp_nonneg`, `condVariantProp_le_one`,
  `condVariantProp_mono_t`, `condVariantProp_anti_s`, `tendsto_condVariantProp_atTop`,
  `expectedVariantProp`, `expectedVariantProp_zero`, `expectedVariantProp_congr`,
  `expectedVariantProp_bounds`, `expectedVariantProp_le_one`, `monotone_expectedVariantProp`,
  `expectedVariantProp_mono_Icum`.
- Deterministic `CV = 0` special case: `detVariantProp`,
  `detNominalInfectionRate`, `detNominalInfectionRate_lt`, `detNominalInfectionRate_ge`.
- Equations & Figure 4:
  `nominalInfectionRate`, `nominalInfectionRate_zero`, `nominalInfectionRate_bounds`,
  `monotone_nominalInfectionRate`, `nominalInfectionRate_congr`,
  `nominalInfectionRate_mono_Icum`, `areaInfectionRate`, `areaInfectionRate_zero`,
  `areaInfectionRate_eq_m`, `areaInfectionRate_ne_m`, `areaInfectionRate_other_pre_lag`,
  `areaInfectionRate_bounds`, `monotone_areaInfectionRate`, `areaInfectionRate_congr`,
  `areaInfectionRate_mono_Icum`, `baseline_donor_areaInfectionRate_bounds`.
-/

public section

namespace Papers.arxiv_2303_05917

/-! ### Cumulative nondonor infections, threshold day, and emergence area -/

/-- Cumulative unvaccinated infectious person-days `I_cum(t)` summed across all nondonor areas
from day `0` through day `t`. -/
def cumNondonorInfectious {A : Type*} [Fintype A] (isDonor : A → Prop) [DecidablePred isDonor]
    (I : A → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ a : A with ¬ isDonor a, ∑ s ∈ Finset.range (t + 1), I a s

lemma cumNondonorInfectious_def {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (t : ℕ) :
    cumNondonorInfectious isDonor I t =
      ∑ a : A with ¬ isDonor a, ∑ s ∈ Finset.range (t + 1), I a s := by rfl

/-- Step recurrence `I_cum(t + 1) = I_cum(t) + ∑_{a ∉ D} I_a(t + 1)`. -/
@[simp] theorem cumNondonorInfectious_succ {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (t : ℕ) :
    cumNondonorInfectious isDonor I (t + 1) =
      cumNondonorInfectious isDonor I t + ∑ a : A with ¬ isDonor a, I a (t + 1) := by
  simp only [cumNondonorInfectious_def, Finset.sum_range_succ, Finset.sum_add_distrib]

/-- Nonnegative daily infectious counts in nondonor areas induce a monotonically non-decreasing
cumulative count `I_cum`. -/
theorem monotone_cumNondonorInfectious {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] {I : A → ℕ → ℝ} (hI : ∀ a t, ¬ isDonor a → 0 ≤ I a t) :
    Monotone (cumNondonorInfectious isDonor I) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [cumNondonorInfectious_succ]
  have hnonneg : 0 ≤ ∑ a : A with ¬ isDonor a, I a (t + 1) :=
    Finset.sum_nonneg fun a ha ↦ hI a (t + 1) (Finset.mem_filter.mp ha).2
  linarith

/-- Causal dependence: `cumNondonorInfectious` on day `t` depends only on daily nondonor
infectious counts `I a s` for `s ≤ t`. -/
theorem cumNondonorInfectious_congr {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] {I₁ I₂ : A → ℕ → ℝ} {t : ℕ}
    (h : ∀ a, ¬ isDonor a → ∀ s ≤ t, I₁ a s = I₂ a s) :
    cumNondonorInfectious isDonor I₁ t = cumNondonorInfectious isDonor I₂ t := by
  simp only [cumNondonorInfectious_def]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  exact h a (Finset.mem_filter.mp ha).2 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))

/-- First day `t^* = min {t ∈ ℕ : I_cum(t) ≥ μ}` at which cumulative nondonor infectious
person-days reach the mean emergence threshold `μ`. -/
noncomputable def firstVariantDay {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (μ : ℝ)
    (hreach : ∃ t : ℕ, μ ≤ cumNondonorInfectious isDonor I t) : ℕ :=
  Nat.find hreach

lemma firstVariantDay_def {A : Type*} [Fintype A] (isDonor : A → Prop) [DecidablePred isDonor]
    (I : A → ℕ → ℝ) (μ : ℝ) (hreach : ∃ t : ℕ, μ ≤ cumNondonorInfectious isDonor I t) :
    firstVariantDay isDonor I μ hreach = Nat.find hreach := by rfl

/-- At `t^* = firstVariantDay`, cumulative nondonor infections satisfy `μ ≤ I_cum(t^*)`. -/
theorem firstVariantDay_spec {A : Type*} [Fintype A] (isDonor : A → Prop) [DecidablePred isDonor]
    (I : A → ℕ → ℝ) (μ : ℝ) (hreach : ∃ t : ℕ, μ ≤ cumNondonorInfectious isDonor I t) :
    μ ≤ cumNondonorInfectious isDonor I (firstVariantDay isDonor I μ hreach) := by
  rw [firstVariantDay_def]
  exact Nat.find_spec hreach

/-- For every day `s < t^*`, cumulative nondonor infections are strictly below `μ`. -/
theorem firstVariantDay_min {A : Type*} [Fintype A] (isDonor : A → Prop) [DecidablePred isDonor]
    (I : A → ℕ → ℝ) (μ : ℝ) (hreach : ∃ t : ℕ, μ ≤ cumNondonorInfectious isDonor I t)
    {s : ℕ} (hs : s < firstVariantDay isDonor I μ hreach) :
    cumNondonorInfectious isDonor I s < μ := by
  rw [firstVariantDay_def] at hs
  exact not_le.mp (Nat.find_min hreach hs)

/-- Cumulative unvaccinated infectious person-days `∑_{s=0}^t I_a(s)` in a single area `a` up to
day `t`. -/
def areaCumInfectious {A : Type*} (I : A → ℕ → ℝ) (a : A) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (t + 1), I a s

lemma areaCumInfectious_def {A : Type*} (I : A → ℕ → ℝ) (a : A) (t : ℕ) :
    areaCumInfectious I a t = ∑ s ∈ Finset.range (t + 1), I a s := by rfl

/-- Deterministic emergence area `m` among nondonor areas maximizing cumulative unvaccinated
infections up to threshold day `t^*`. -/
noncomputable def emergenceArea {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (tStar : ℕ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) : A :=
  (Finset.exists_max_image (Finset.univ.filter fun a ↦ ¬ isDonor a)
    (fun a ↦ areaCumInfectious I a tStar) hnd).choose

lemma emergenceArea_def {A : Type*} [Fintype A] (isDonor : A → Prop) [DecidablePred isDonor]
    (I : A → ℕ → ℝ) (tStar : ℕ) (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) :
    emergenceArea isDonor I tStar hnd =
      (Finset.exists_max_image (Finset.univ.filter fun a ↦ ¬ isDonor a)
        (fun a ↦ areaCumInfectious I a tStar) hnd).choose := by rfl

/-- The emergence area `m` is a nondonor area. -/
theorem emergenceArea_nondonor {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (tStar : ℕ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) :
    ¬ isDonor (emergenceArea isDonor I tStar hnd) := by
  rw [emergenceArea_def]
  exact (Finset.mem_filter.mp
    (Finset.exists_max_image (Finset.univ.filter fun a ↦ ¬ isDonor a)
      (fun a ↦ areaCumInfectious I a tStar) hnd).choose_spec.1).2

/-- The emergence area `m` maximizes cumulative unvaccinated infections up to `t^*` over all
nondonor areas. -/
theorem areaCumInfectious_le_emergenceArea {A : Type*} [Fintype A] (isDonor : A → Prop)
    [DecidablePred isDonor] (I : A → ℕ → ℝ) (tStar : ℕ)
    (hnd : (Finset.univ.filter fun a ↦ ¬ isDonor a).Nonempty) {a : A} (ha : ¬ isDonor a) :
    areaCumInfectious I a tStar ≤
      areaCumInfectious I (emergenceArea isDonor I tStar hnd) tStar := by
  rw [emergenceArea_def]
  exact (Finset.exists_max_image (Finset.univ.filter fun a ↦ ¬ isDonor a)
    (fun a ↦ areaCumInfectious I a tStar) hnd).choose_spec.2 a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-! ### Gamma mutation distribution parameterized by mean `μ` and `CV` -/

/-- Gamma probability measure for the random cumulative infectious person-days `X` until variant
emergence, parameterized by mean `μ` and coefficient of variation `cv` (shape `1 / cv^2`,
rate `1 / (μ * cv^2)`). -/
noncomputable def mutationGammaMeasure (μ cv : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gammaMeasure (1 / cv ^ 2) (1 / (μ * cv ^ 2))

lemma mutationGammaMeasure_def (μ cv : ℝ) :
    mutationGammaMeasure μ cv =
      ProbabilityTheory.gammaMeasure (1 / cv ^ 2) (1 / (μ * cv ^ 2)) := by rfl

/-- Compatibility of `mutationGammaMeasure` with the `EpidemicRates` shape and rate accessors. -/
theorem mutationGammaMeasure_eq_epidemicRates (q : EpidemicRates) :
    mutationGammaMeasure q.μ q.cv =
      ProbabilityTheory.gammaMeasure q.gammaShape q.gammaRate := by
  rw [mutationGammaMeasure_def, EpidemicRates.gammaShape_def, EpidemicRates.gammaRate_def]

/-- Cumulative distribution function `F(x) = P(X ≤ x)` of `mutationGammaMeasure μ cv`. -/
noncomputable def mutationGammaCDF (μ cv : ℝ) : ℝ → ℝ :=
  fun x ↦ ProbabilityTheory.cdf (mutationGammaMeasure μ cv) x

lemma mutationGammaCDF_def (μ cv : ℝ) :
    mutationGammaCDF μ cv = fun x ↦ ProbabilityTheory.cdf (mutationGammaMeasure μ cv) x := by rfl

@[simp] lemma mutationGammaCDF_apply (μ cv x : ℝ) :
    mutationGammaCDF μ cv x = ProbabilityTheory.cdf (mutationGammaMeasure μ cv) x := by rfl

/-- `mutationGammaMeasure μ cv` is a probability measure for all positive `μ` and `cv`. -/
theorem isProbabilityMeasure_mutationGammaMeasure {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    MeasureTheory.IsProbabilityMeasure (mutationGammaMeasure μ cv) := by
  rw [mutationGammaMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)

private lemma expMeasure_eq_gammaMeasure_one (r : ℝ) :
    ProbabilityTheory.expMeasure r = ProbabilityTheory.gammaMeasure 1 r := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  have hfun : ProbabilityTheory.exponentialPDF r =
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 r x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.exponentialPDF_of_nonneg hx,
        TauCeti.Probability.gammaPDFReal_of_nonneg hx]
      simp [Real.Gamma_one]
    · have hlt : x < 0 := lt_of_not_ge hx
      rw [ProbabilityTheory.exponentialPDF_of_neg hlt]
      have hgam : ProbabilityTheory.gammaPDFReal 1 r x = 0 := by
        simp [ProbabilityTheory.gammaPDFReal, hx]
      simp [hgam]
  rw [hfun]

private lemma map_sum_pi_expMeasure_eq_gammaMeasure {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) :
    (MeasureTheory.Measure.pi fun _ : Fin κ ↦ ProbabilityTheory.expMeasure r).map
        (fun z ↦ ∑ j : Fin κ, z j) =
      ProbabilityTheory.gammaMeasure (κ : ℝ) r := by
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  induction κ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hsum : (fun z : Fin 1 → ℝ ↦ ∑ j : Fin 1, z j) = fun z ↦ z 0 := by
        ext z
        simp
      rw [hsum, (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 ↦ ProbabilityTheory.expMeasure r) 0).map_eq,
        Nat.cast_one, expMeasure_eq_gammaMeasure_one r]
    | succ m =>
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 2) ↦ ProbabilityTheory.expMeasure r) 0
      have hcomp : (fun z : Fin (m + 2) → ℝ ↦ ∑ j : Fin (m + 2), z j) =
          (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            (Prod.map id (fun w : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), w j)) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0) := by
        ext z
        simp [Fin.sum_univ_succ, Fin.tail]
      have hmeas_sum : Measurable (fun w : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), w j) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have hmeas_pmap : Measurable
          (Prod.map (id : ℝ → ℝ) (fun w : Fin (m + 1) → ℝ ↦ ∑ j : Fin (m + 1), w j)) :=
        measurable_id.prodMap hmeas_sum
      rw [hcomp, ← MeasureTheory.Measure.map_map (by fun_prop) (hmeas_pmap.comp (by fun_prop)),
        ← MeasureTheory.Measure.map_map hmeas_pmap (by fun_prop), hmp.map_eq,
        ← MeasureTheory.Measure.map_prod_map _ _ measurable_id hmeas_sum,
        MeasureTheory.Measure.map_id, ih (Nat.succ_pos m), expMeasure_eq_gammaMeasure_one r]
      change (ProbabilityTheory.gammaMeasure 1 r).conv
          (ProbabilityTheory.gammaMeasure ((m + 1 : ℕ) : ℝ) r) =
        ProbabilityTheory.gammaMeasure ((m + 2 : ℕ) : ℝ) r
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure zero_lt_one
        (Nat.cast_pos.mpr (Nat.succ_pos m)) hr]
      congr 1
      push_cast
      ring

/-- Sequential independent mutation realization: the sum of `κ` independent `Exp(1 / c)` random
variables (each with mean `c > 0`) follows `mutationGammaMeasure (κ * c) (1 / √κ)`. -/
theorem mutationGammaMeasure_eq_sum_exp {κ : ℕ} (hκ : 0 < κ) {c : ℝ} (hc : 0 < c) :
    (MeasureTheory.Measure.pi fun _ : Fin κ ↦ ProbabilityTheory.expMeasure (1 / c)).map
        (fun z ↦ ∑ j : Fin κ, z j) =
      mutationGammaMeasure ((κ : ℝ) * c) (1 / Real.sqrt κ) := by
  rw [mutationGammaMeasure_def, map_sum_pi_expMeasure_eq_gammaMeasure hκ (one_div_pos.mpr hc)]
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hsq : (1 / Real.sqrt (κ : ℝ)) ^ 2 = 1 / (κ : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hκ_pos.le]
  rw [hsq]
  congr 1
  · field_simp
  · field_simp

/-- The mean of `mutationGammaMeasure μ cv` is `μ`. -/
theorem integral_id_mutationGammaMeasure {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    ∫ x, x ∂mutationGammaMeasure μ cv = μ := by
  rw [mutationGammaMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by positivity)]
  field_simp

/-- The variance of `mutationGammaMeasure μ cv` is `(μ * cv)^2`. -/
theorem variance_id_mutationGammaMeasure {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    ProbabilityTheory.variance id (mutationGammaMeasure μ cv) = (μ * cv) ^ 2 := by
  rw [mutationGammaMeasure_def,
    TauCeti.Probability.variance_id_gammaMeasure (by positivity) (by positivity)]
  field_simp

/-- The coefficient of variation `√Var(X) / E[X]` of `mutationGammaMeasure μ cv` equals `cv`. -/
theorem cv_mutationGammaMeasure {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv) :
    Real.sqrt (ProbabilityTheory.variance id (mutationGammaMeasure μ cv)) /
        (∫ x, x ∂mutationGammaMeasure μ cv) =
      cv := by
  rw [variance_id_mutationGammaMeasure hμ hcv, integral_id_mutationGammaMeasure hμ hcv,
    Real.sqrt_sq (mul_nonneg hμ.le hcv.le)]
  exact mul_div_cancel_left₀ cv hμ.ne'

/-- `mutationGammaCDF μ cv` is everywhere nonnegative. -/
theorem mutationGammaCDF_nonneg (μ cv x : ℝ) : 0 ≤ mutationGammaCDF μ cv x := by
  rw [mutationGammaCDF_apply]
  exact ProbabilityTheory.cdf_nonneg _ x

/-- `mutationGammaCDF μ cv` is everywhere bounded above by `1`. -/
theorem mutationGammaCDF_le_one (μ cv x : ℝ) : mutationGammaCDF μ cv x ≤ 1 := by
  rw [mutationGammaCDF_apply]
  exact ProbabilityTheory.cdf_le_one _ x

/-- `mutationGammaCDF μ cv` is monotonically non-decreasing. -/
theorem monotone_mutationGammaCDF (μ cv : ℝ) : Monotone (mutationGammaCDF μ cv) := by
  intro x y hxy
  simp only [mutationGammaCDF_apply]
  exact ProbabilityTheory.monotone_cdf _ hxy

/-! ### Variant emergence day probability `P(Y = t)` -/

/-- Daily variant emergence probability `P(Y = t) = F(I_cum(t)) - F(I_cum(t - 1))` for `t ≥ 1`,
and `0` at `t = 0`. -/
def variantDayProb (F : ℝ → ℝ) (Icum : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else F (Icum t) - F (Icum (t - 1))

lemma variantDayProb_def (F : ℝ → ℝ) (Icum : ℕ → ℝ) (t : ℕ) :
    variantDayProb F Icum t = if t = 0 then 0 else F (Icum t) - F (Icum (t - 1)) := by rfl

/-- At day `0`, `variantDayProb` is `0`. -/
@[simp] theorem variantDayProb_zero (F : ℝ → ℝ) (Icum : ℕ → ℝ) :
    variantDayProb F Icum 0 = 0 := by
  simp [variantDayProb_def]

/-- For every `t : ℕ`, `variantDayProb` on day `t + 1` equals `F(I_cum(t + 1)) - F(I_cum(t))`. -/
@[simp] theorem variantDayProb_succ (F : ℝ → ℝ) (Icum : ℕ → ℝ) (t : ℕ) :
    variantDayProb F Icum (t + 1) = F (Icum (t + 1)) - F (Icum t) := by
  simp [variantDayProb_def]

/-- For the Gamma mutation distribution (`0 < μ`, `0 < cv`), on any day `t ≥ 1` with
`I_cum(t - 1) ≤ I_cum(t)`, `variantDayProb` equals the exact interval probability
`P(I_cum(t - 1) < X ≤ I_cum(t))`. -/
theorem variantDayProb_eq_measure_Ioc {μ cv : ℝ} (hμ : 0 < μ) (hcv : 0 < cv)
    {Icum : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t) (hle : Icum (t - 1) ≤ Icum t) :
    variantDayProb (mutationGammaCDF μ cv) Icum t =
      (mutationGammaMeasure μ cv).real (Set.Ioc (Icum (t - 1)) (Icum t)) := by
  have ht0 : t ≠ 0 := by omega
  have : MeasureTheory.IsProbabilityMeasure (mutationGammaMeasure μ cv) :=
    isProbabilityMeasure_mutationGammaMeasure hμ hcv
  rw [variantDayProb_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (ht0 h)),
    mutationGammaCDF_apply, mutationGammaCDF_apply,
    ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  have hsub : Set.Iic (Icum (t - 1)) ⊆ Set.Iic (Icum t) := Set.Iic_subset_Iic.mpr hle
  have hdiff : Set.Iic (Icum t) \ Set.Iic (Icum (t - 1)) =
      Set.Ioc (Icum (t - 1)) (Icum t) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  rw [← hdiff, MeasureTheory.measureReal_sdiff hsub measurableSet_Iic]

/-- When `F` and `Icum` are monotonically non-decreasing, `variantDayProb F Icum t` is
nonnegative for every day `t`. -/
theorem variantDayProb_nonneg {F : ℝ → ℝ} (hF : Monotone F) {Icum : ℕ → ℝ} (hI : Monotone Icum)
    (t : ℕ) :
    0 ≤ variantDayProb F Icum t := by
  rw [variantDayProb_def]
  split_ifs with h
  · exact le_rfl
  · exact sub_nonneg.mpr (hF (hI (Nat.sub_le t 1)))

/-- Telescoping sum of daily emergence probabilities over days `1, ..., t`. -/
theorem sum_variantDayProb_eq (F : ℝ → ℝ) (Icum : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, variantDayProb F Icum s = F (Icum t) - F (Icum 0) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, variantDayProb_succ]
    ring

/-! ### Conditional logistic sigmoid `φ(t | Y = s)` and expected variant proportion `φ(t)` -/

/-- Conditional variant share `φ(t | Y = s) = 1 / (1 + 99^(-(t - (s + T_D)) / T_D))` for
`s ≤ t`, and `0` before emergence (`t < s`). -/
noncomputable def condVariantProp (TD : ℕ) (t s : ℕ) : ℝ :=
  if s ≤ t then 1 / (1 + (99 : ℝ) ^ (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)))) else 0

lemma condVariantProp_def (TD : ℕ) (t s : ℕ) :
    condVariantProp TD t s =
      if s ≤ t then 1 / (1 + (99 : ℝ) ^ (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))))
      else 0 := by rfl

/-- Before emergence (`t < s`), the conditional variant proportion vanishes. -/
theorem condVariantProp_of_gt (TD : ℕ) {t s : ℕ} (h : t < s) :
    condVariantProp TD t s = 0 := by
  rw [condVariantProp_def]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le_of_gt h) hle)

/-- At emergence (`t = s`), the variant accounts for `1%` (`1 / 100`) of new cases. -/
theorem condVariantProp_self {TD : ℕ} (hTD : 0 < TD) (s : ℕ) :
    condVariantProp TD s s = 1 / 100 := by
  have hTD' : (TD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTD.ne'
  rw [condVariantProp_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
  have hexp : -(((s : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)) = 1 := by
    field_simp
    ring
  rw [hexp, Real.rpow_one]
  norm_num

/-- At dominance time (`t = s + T_D`), the variant accounts for `50%` (`1 / 2`) of new cases. -/
theorem condVariantProp_dominance {TD : ℕ} (hTD : 0 < TD) (s : ℕ) :
    condVariantProp TD (s + TD) s = 1 / 2 := by
  have hTD' : (TD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTD.ne'
  rw [condVariantProp_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_right s TD)))]
  have hexp : -((((s + TD : ℕ) : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)) = 0 := by
    push_cast
    field_simp
    ring
  rw [hexp, Real.rpow_zero]
  norm_num

/-- For `s ≤ t`, the conditional variant proportion is strictly positive. -/
theorem condVariantProp_pos_of_le (TD : ℕ) {t s : ℕ} (h : s ≤ t) :
    0 < condVariantProp TD t s := by
  rw [condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
  have hpow : (0 : ℝ) < (99 : ℝ) ^ (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  exact div_pos one_pos (by linarith)

/-- For all `T_D, t, s`, the conditional variant proportion is strictly less than `1`. -/
theorem condVariantProp_lt_one (TD t s : ℕ) : condVariantProp TD t s < 1 := by
  rw [condVariantProp_def]
  split_ifs with h
  · have hpow : (0 : ℝ) < (99 : ℝ) ^ (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact (div_lt_one (by linarith)).mpr (by linarith)
  · exact zero_lt_one

/-- For all `T_D, t, s`, the conditional variant proportion is nonnegative. -/
theorem condVariantProp_nonneg (TD t s : ℕ) : 0 ≤ condVariantProp TD t s := by
  by_cases h : s ≤ t
  · exact (condVariantProp_pos_of_le TD h).le
  · rw [condVariantProp_of_gt TD (lt_of_not_ge h)]

/-- For all `T_D, t, s`, the conditional variant proportion is at most `1`. -/
theorem condVariantProp_le_one (TD t s : ℕ) : condVariantProp TD t s ≤ 1 :=
  (condVariantProp_lt_one TD t s).le

/-- When `0 < T_D`, `φ(t | Y = s)` is monotonically non-decreasing in day `t`. -/
theorem condVariantProp_mono_t {TD : ℕ} (hTD : 0 < TD) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (s : ℕ) :
    condVariantProp TD t₁ s ≤ condVariantProp TD t₂ s := by
  by_cases h1 : s ≤ t₁
  · have h2 : s ≤ t₂ := h1.trans ht
    rw [condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
      condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2))]
    have hTD_pos : (0 : ℝ) < (TD : ℝ) := Nat.cast_pos.mpr hTD
    have ht_cast : (t₁ : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr ht
    have hexp : -(((t₂ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)) ≤
        -(((t₁ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)) :=
      neg_le_neg (div_le_div_of_nonneg_right (by linarith) hTD_pos.le)
    have hpow : (99 : ℝ) ^ (-(((t₂ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))) ≤
        (99 : ℝ) ^ (-(((t₁ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hden2 : (0 : ℝ) < 1 + (99 : ℝ) ^ (-(((t₂ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))) := by
      have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 99)
        (-(((t₂ : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)))
      linarith
    exact one_div_le_one_div_of_le hden2 (by linarith)
  · rw [condVariantProp_of_gt TD (lt_of_not_ge h1)]
    exact condVariantProp_nonneg TD t₂ s

/-- When `0 < T_D`, earlier variant emergence yields a larger conditional variant proportion on
day `t`: for `s₁ ≤ s₂ ≤ t`, `φ(t | Y = s₂) ≤ φ(t | Y = s₁)`. -/
theorem condVariantProp_anti_s {TD : ℕ} (hTD : 0 < TD) {t s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h2 : s₂ ≤ t) :
    condVariantProp TD t s₂ ≤ condVariantProp TD t s₁ := by
  have h1 : s₁ ≤ t := hs.trans h2
  rw [condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)),
    condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1))]
  have hTD_pos : (0 : ℝ) < (TD : ℝ) := Nat.cast_pos.mpr hTD
  have hs_cast : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
  have hexp : -(((t : ℝ) - ((s₁ : ℝ) + (TD : ℝ))) / (TD : ℝ)) ≤
      -(((t : ℝ) - ((s₂ : ℝ) + (TD : ℝ))) / (TD : ℝ)) :=
    neg_le_neg (div_le_div_of_nonneg_right (by linarith) hTD_pos.le)
  have hpow : (99 : ℝ) ^ (-(((t : ℝ) - ((s₁ : ℝ) + (TD : ℝ))) / (TD : ℝ))) ≤
      (99 : ℝ) ^ (-(((t : ℝ) - ((s₂ : ℝ) + (TD : ℝ))) / (TD : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hden1 : (0 : ℝ) < 1 + (99 : ℝ) ^ (-(((t : ℝ) - ((s₁ : ℝ) + (TD : ℝ))) / (TD : ℝ))) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 99)
      (-(((t : ℝ) - ((s₁ : ℝ) + (TD : ℝ))) / (TD : ℝ)))
    linarith
  exact one_div_le_one_div_of_le hden1 (by linarith)

/-- Asymptotic dominance: as `t → ∞` with `0 < T_D`, the conditional variant proportion
`φ(t | Y = s)` converges to `1`. -/
theorem tendsto_condVariantProp_atTop {TD : ℕ} (hTD : 0 < TD) (s : ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ condVariantProp TD t s) Filter.atTop (nhds 1) := by
  have hTD_pos : (0 : ℝ) < (TD : ℝ) := Nat.cast_pos.mpr hTD
  have hev : (fun t : ℕ ↦ condVariantProp TD t s) =ᶠ[Filter.atTop]
      fun t : ℕ ↦ 1 / (1 + Real.exp (Real.log 99 *
        (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))))) := by
    filter_upwards [Filter.eventually_ge_atTop s] with t ht
    rw [condVariantProp_def, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ht)),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 99)]
  rw [Filter.tendsto_congr' hev]
  have hnat : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hsub : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) - ((s : ℝ) + (TD : ℝ)))
      Filter.atTop Filter.atTop :=
    hnat.atTop_add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hTD_pos hsub
  have hneg : Filter.Tendsto (fun t : ℕ ↦ -(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)))
      Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hdiv
  have hlog : 0 < Real.log (99 : ℝ) := Real.log_pos (by norm_num)
  have hmul : Filter.Tendsto
      (fun t : ℕ ↦ Real.log 99 * (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))))
      Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hlog hneg
  have hexp : Filter.Tendsto
      (fun t : ℕ ↦ Real.exp (Real.log 99 * (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hden : Filter.Tendsto
      (fun t : ℕ ↦ 1 + Real.exp (Real.log 99 * (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ)))))
      Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hinv : Filter.Tendsto
      (fun t : ℕ ↦ 1 / (1 + Real.exp (Real.log 99 *
        (-(((t : ℝ) - ((s : ℝ) + (TD : ℝ))) / (TD : ℝ))))))
      Filter.atTop (nhds (1 / (1 + 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa only [add_zero, div_one] using hinv

/-- Expected variant proportion `φ(t) = ∑_{s=1}^t φ(t | Y = s) P(Y = s)` on day `t`. -/
noncomputable def expectedVariantProp (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, condVariantProp TD t s * variantDayProb F Icum s

lemma expectedVariantProp_def (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ) (t : ℕ) :
    expectedVariantProp F TD Icum t =
      ∑ s ∈ Finset.Icc 1 t, condVariantProp TD t s * variantDayProb F Icum s := by rfl

/-- At day `0`, the expected variant proportion is `0`. -/
@[simp] theorem expectedVariantProp_zero (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ) :
    expectedVariantProp F TD Icum 0 = 0 := by
  simp [expectedVariantProp_def]

/-- Causal dependence: `expectedVariantProp` on day `t` depends only on `Icum s` for `s ≤ t`. -/
theorem expectedVariantProp_congr (F : ℝ → ℝ) (TD : ℕ) {Icum₁ Icum₂ : ℕ → ℝ} {t : ℕ}
    (h : ∀ s ≤ t, Icum₁ s = Icum₂ s) :
    expectedVariantProp F TD Icum₁ t = expectedVariantProp F TD Icum₂ t := by
  simp only [expectedVariantProp_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
  have hs1_le : s - 1 ≤ t := (Nat.sub_le s 1).trans hs_le
  simp only [variantDayProb_def, h s hs_le, h (s - 1) hs1_le]

/-- Bounds on expected variant proportion: for monotone `F` and monotone `Icum`,
`0 ≤ φ(t) ≤ F(I_cum(t)) - F(I_cum(0))`. -/
theorem expectedVariantProp_bounds {F : ℝ → ℝ} (hF : Monotone F) (TD : ℕ)
    {Icum : ℕ → ℝ} (hI : Monotone Icum) (t : ℕ) :
    0 ≤ expectedVariantProp F TD Icum t ∧
      expectedVariantProp F TD Icum t ≤ F (Icum t) - F (Icum 0) := by
  rw [expectedVariantProp_def]
  constructor
  · exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (condVariantProp_nonneg TD t s) (variantDayProb_nonneg hF hI s)
  · calc ∑ s ∈ Finset.Icc 1 t, condVariantProp TD t s * variantDayProb F Icum s
        ≤ ∑ s ∈ Finset.Icc 1 t, 1 * variantDayProb F Icum s :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_right (condVariantProp_le_one TD t s)
              (variantDayProb_nonneg hF hI s)
      _ = ∑ s ∈ Finset.Icc 1 t, variantDayProb F Icum s := by simp
      _ = F (Icum t) - F (Icum 0) := sum_variantDayProb_eq F Icum t

/-- For any monotone `[0, 1]`-valued CDF `F` and monotone `Icum`, the expected variant proportion
is bounded above by `1`. -/
theorem expectedVariantProp_le_one {F : ℝ → ℝ} (hF : Monotone F)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (TD : ℕ) {Icum : ℕ → ℝ} (hI : Monotone Icum) (t : ℕ) :
    expectedVariantProp F TD Icum t ≤ 1 := by
  have hhi := (expectedVariantProp_bounds hF TD hI t).2
  have h0 := (hFb (Icum 0)).1
  have h1 := (hFb (Icum t)).2
  linarith

/-- Time-monotonicity of `expectedVariantProp`: for `0 < T_D`, monotone `F`, and monotone `Icum`,
`φ(t)` is monotonically non-decreasing in day `t`. -/
theorem monotone_expectedVariantProp {F : ℝ → ℝ} (hF : Monotone F) {TD : ℕ} (hTD : 0 < TD)
    {Icum : ℕ → ℝ} (hI : Monotone Icum) :
    Monotone (expectedVariantProp F TD Icum) := by
  intro t₁ t₂ ht
  simp only [expectedVariantProp_def]
  calc ∑ s ∈ Finset.Icc 1 t₁, condVariantProp TD t₁ s * variantDayProb F Icum s
      ≤ ∑ s ∈ Finset.Icc 1 t₁, condVariantProp TD t₂ s * variantDayProb F Icum s :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (condVariantProp_mono_t hTD ht s)
            (variantDayProb_nonneg hF hI s)
    _ ≤ ∑ s ∈ Finset.Icc 1 t₂, condVariantProp TD t₂ s * variantDayProb F Icum s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht) fun s _ _ ↦
          mul_nonneg (condVariantProp_nonneg TD t₂ s) (variantDayProb_nonneg hF hI s)

/-- Abel summation by parts for weighted sums against first differences `variantDayProb`. -/
private lemma sum_mul_variantDayProb_eq_abel (w : ℕ → ℝ) (F : ℝ → ℝ) (Icum : ℕ → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, w s * variantDayProb F Icum s =
      w t * F (Icum t) +
        ∑ s ∈ Finset.Icc 1 (t - 1), (w s - w (s + 1)) * F (Icum s) -
          w 1 * F (Icum 0) := by
  induction t with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, variantDayProb_succ,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0 + 1 - 1), Finset.sum_empty]
      ring
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih (by omega), variantDayProb_succ]
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, hsub2, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring

/-- Monotonicity in cumulative nondonor infections (via Abel summation by parts): if `0 < T_D`,
`F` is monotone, `Icum₁ 0 = Icum₂ 0`, and `Icum₁ s ≤ Icum₂ s` for all `s ≤ t`, then
`expectedVariantProp F TD Icum₁ t ≤ expectedVariantProp F TD Icum₂ t`. -/
theorem expectedVariantProp_mono_Icum {F : ℝ → ℝ} (hF : Monotone F) {TD : ℕ} (hTD : 0 < TD)
    {Icum₁ Icum₂ : ℕ → ℝ} {t : ℕ} (h0 : Icum₁ 0 = Icum₂ 0)
    (hle : ∀ s ≤ t, Icum₁ s ≤ Icum₂ s) :
    expectedVariantProp F TD Icum₁ t ≤ expectedVariantProp F TD Icum₂ t := by
  cases t with
  | zero => simp
  | succ n =>
    simp only [expectedVariantProp_def]
    rw [sum_mul_variantDayProb_eq_abel _ F Icum₁ (by omega),
      sum_mul_variantDayProb_eq_abel _ F Icum₂ (by omega), h0]
    have hterm : condVariantProp TD (n + 1) (n + 1) * F (Icum₁ (n + 1)) ≤
        condVariantProp TD (n + 1) (n + 1) * F (Icum₂ (n + 1)) :=
      mul_le_mul_of_nonneg_left (hF (hle (n + 1) le_rfl))
        (condVariantProp_nonneg TD (n + 1) (n + 1))
    have hsum : ∑ s ∈ Finset.Icc 1 (n + 1 - 1),
          (condVariantProp TD (n + 1) s - condVariantProp TD (n + 1) (s + 1)) * F (Icum₁ s) ≤
        ∑ s ∈ Finset.Icc 1 (n + 1 - 1),
          (condVariantProp TD (n + 1) s - condVariantProp TD (n + 1) (s + 1)) * F (Icum₂ s) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_hi : s ≤ n := by
        have := (Finset.mem_Icc.mp hs).2
        omega
      have hw : 0 ≤ condVariantProp TD (n + 1) s - condVariantProp TD (n + 1) (s + 1) :=
        sub_nonneg.mpr (condVariantProp_anti_s hTD (Nat.le_succ s) (by omega))
      exact mul_le_mul_of_nonneg_left (hF (hle s (by omega))) hw
    linarith

/-! ### Deterministic `CV = 0` special case -/

/-- Deterministic (`CV = 0`) step-function variant proportion: `0` for `t < t^*` and `1` for
`t ≥ t^*`. -/
def detVariantProp (tStar t : ℕ) : ℝ :=
  if t < tStar then 0 else 1

lemma detVariantProp_def (tStar t : ℕ) :
    detVariantProp tStar t = if t < tStar then 0 else 1 := by rfl

/-- Before the deterministic emergence day `t^*`, `detVariantProp` is `0`. -/
theorem detVariantProp_lt {tStar t : ℕ} (ht : t < tStar) : detVariantProp tStar t = 0 := by
  rw [detVariantProp_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

/-- From the deterministic emergence day `t^*` onward, `detVariantProp` is `1`. -/
theorem detVariantProp_ge {tStar t : ℕ} (ht : tStar ≤ t) : detVariantProp tStar t = 1 := by
  rw [detVariantProp_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt_of_ge ht) h)

/-- Deterministic (`CV = 0`) nominal infection rate `α_0 + Δα * detVariantProp t^* t`. -/
def detNominalInfectionRate (α0 Δα : ℝ) (tStar t : ℕ) : ℝ :=
  α0 + Δα * detVariantProp tStar t

lemma detNominalInfectionRate_def (α0 Δα : ℝ) (tStar t : ℕ) :
    detNominalInfectionRate α0 Δα tStar t = α0 + Δα * detVariantProp tStar t := by rfl

/-- Before `t^*`, the deterministic nominal infection rate equals the baseline rate `α_0`. -/
theorem detNominalInfectionRate_lt (α0 Δα : ℝ) {tStar t : ℕ} (ht : t < tStar) :
    detNominalInfectionRate α0 Δα tStar t = α0 := by
  rw [detNominalInfectionRate_def, detVariantProp_lt ht]
  ring

/-- From `t^*` onward, the deterministic nominal infection rate equals `α_0 + Δα`. -/
theorem detNominalInfectionRate_ge (α0 Δα : ℝ) {tStar t : ℕ} (ht : tStar ≤ t) :
    detNominalInfectionRate α0 Δα tStar t = α0 + Δα := by
  rw [detNominalInfectionRate_def, detVariantProp_ge ht]
  ring

/-! ### Nominal and spatially lagged area infection rates `α(t)` and `β_a(t)` -/

/-- Average nominal infection rate `α(t) = α_0 + Δα * φ(t)` in the emergence area. -/
noncomputable def nominalInfectionRate (α0 Δα : ℝ) (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  α0 + Δα * expectedVariantProp F TD Icum t

lemma nominalInfectionRate_def (α0 Δα : ℝ) (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ) (t : ℕ) :
    nominalInfectionRate α0 Δα F TD Icum t = α0 + Δα * expectedVariantProp F TD Icum t := by rfl

/-- On day `0`, the nominal infection rate equals the baseline rate `α_0`. -/
@[simp] theorem nominalInfectionRate_zero (α0 Δα : ℝ) (F : ℝ → ℝ) (TD : ℕ) (Icum : ℕ → ℝ) :
    nominalInfectionRate α0 Δα F TD Icum 0 = α0 := by
  simp [nominalInfectionRate_def]

/-- For `0 ≤ Δα`, monotone `[0, 1]`-valued `F`, and monotone `Icum`, the nominal infection rate
`α(t)` lies in `[α_0, α_0 + Δα]`. -/
theorem nominalInfectionRate_bounds {α0 Δα : ℝ} (hΔα : 0 ≤ Δα) {F : ℝ → ℝ} (hF : Monotone F)
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (TD : ℕ) {Icum : ℕ → ℝ} (hI : Monotone Icum) (t : ℕ) :
    α0 ≤ nominalInfectionRate α0 Δα F TD Icum t ∧
      nominalInfectionRate α0 Δα F TD Icum t ≤ α0 + Δα := by
  rw [nominalInfectionRate_def]
  have h0 := (expectedVariantProp_bounds hF TD hI t).1
  have h1 := expectedVariantProp_le_one hF hFb TD hI t
  exact ⟨by nlinarith, by nlinarith⟩

/-- Time-monotonicity of `nominalInfectionRate`. -/
theorem monotone_nominalInfectionRate {α0 Δα : ℝ} (hΔα : 0 ≤ Δα) {F : ℝ → ℝ} (hF : Monotone F)
    {TD : ℕ} (hTD : 0 < TD) {Icum : ℕ → ℝ} (hI : Monotone Icum) :
    Monotone (nominalInfectionRate α0 Δα F TD Icum) := by
  intro t₁ t₂ ht
  simp only [nominalInfectionRate_def]
  have hφ := monotone_expectedVariantProp hF hTD hI ht
  nlinarith

/-- Causal dependence: `nominalInfectionRate` on day `t` depends only on `Icum s` for `s ≤ t`. -/
theorem nominalInfectionRate_congr (α0 Δα : ℝ) (F : ℝ → ℝ) (TD : ℕ) {Icum₁ Icum₂ : ℕ → ℝ}
    {t : ℕ} (h : ∀ s ≤ t, Icum₁ s = Icum₂ s) :
    nominalInfectionRate α0 Δα F TD Icum₁ t = nominalInfectionRate α0 Δα F TD Icum₂ t := by
  simp only [nominalInfectionRate_def, expectedVariantProp_congr F TD h]

/-- Increasing cumulative nondonor infections (`Icum₁ s ≤ Icum₂ s` for all `s ≤ t`, with
`Icum₁ 0 = Icum₂ 0`) increases (or keeps equal) the nominal infection rate `α(t)`. -/
theorem nominalInfectionRate_mono_Icum {α0 Δα : ℝ} (hΔα : 0 ≤ Δα) {F : ℝ → ℝ} (hF : Monotone F)
    {TD : ℕ} (hTD : 0 < TD) {Icum₁ Icum₂ : ℕ → ℝ} {t : ℕ} (h0 : Icum₁ 0 = Icum₂ 0)
    (hle : ∀ s ≤ t, Icum₁ s ≤ Icum₂ s) :
    nominalInfectionRate α0 Δα F TD Icum₁ t ≤ nominalInfectionRate α0 Δα F TD Icum₂ t := by
  simp only [nominalInfectionRate_def]
  have hφ := expectedVariantProp_mono_Icum hF hTD h0 hle
  nlinarith

/-- Time-varying area infection rate `β_a(t)` including area multiplier `χ_a` and spatial lag
`L`: `β_m(t) = α(t) χ_m` in the emergence area `m`, and `β_a(t) = α(max(t - L, 0)) χ_a` in every
other area `a ≠ m`. -/
noncomputable def areaInfectionRate {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ)
    (TD L : ℕ) (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) (a : A) (t : ℕ) : ℝ :=
  if a = m then nominalInfectionRate α0 Δα F TD Icum t * χ m
  else nominalInfectionRate α0 Δα F TD Icum (t - L) * χ a

lemma areaInfectionRate_def {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ) (TD L : ℕ)
    (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) (a : A) (t : ℕ) :
    areaInfectionRate α0 Δα F TD L χ m Icum a t =
      if a = m then nominalInfectionRate α0 Δα F TD Icum t * χ m
      else nominalInfectionRate α0 Δα F TD Icum (t - L) * χ a := by rfl

/-- On day `0`, every area `a` (whether emergence or non-emergence) has infection rate
`α_0 * χ_a`. -/
@[simp] theorem areaInfectionRate_zero {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ)
    (TD L : ℕ) (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) (a : A) :
    areaInfectionRate α0 Δα F TD L χ m Icum a 0 = α0 * χ a := by
  rw [areaInfectionRate_def]
  split_ifs with h
  · subst h
    simp
  · simp

/-- In the emergence area `m`, `β_m(t) = α(t) * χ_m`. -/
theorem areaInfectionRate_eq_m {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ) (TD L : ℕ)
    (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) (t : ℕ) :
    areaInfectionRate α0 Δα F TD L χ m Icum m t =
      nominalInfectionRate α0 Δα F TD Icum t * χ m := by
  rw [areaInfectionRate_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- In any non-emergence area `a ≠ m`, `β_a(t) = α(t - L) * χ_a`. -/
theorem areaInfectionRate_ne_m {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ) (TD L : ℕ)
    (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) {a : A} (ha : a ≠ m) (t : ℕ) :
    areaInfectionRate α0 Δα F TD L χ m Icum a t =
      nominalInfectionRate α0 Δα F TD Icum (t - L) * χ a := by
  rw [areaInfectionRate_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)

/-- During the initial spatial lag window `t ≤ L`, every non-emergence area `a ≠ m` experiences
its baseline infection rate `α_0 * χ_a`. -/
theorem areaInfectionRate_other_pre_lag {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ)
    (TD L : ℕ) (χ : A → ℝ) (m : A) (Icum : ℕ → ℝ) {a : A} (ha : a ≠ m) {t : ℕ} (ht : t ≤ L) :
    areaInfectionRate α0 Δα F TD L χ m Icum a t = α0 * χ a := by
  rw [areaInfectionRate_ne_m α0 Δα F TD L χ m Icum ha t, Nat.sub_eq_zero_of_le ht,
    nominalInfectionRate_zero]

/-- For `0 ≤ Δα`, monotone `[0, 1]`-valued `F`, monotone `Icum`, and `0 ≤ χ_a`, every area's
infection rate `β_a(t)` lies in `[α_0 * χ_a, (α_0 + Δα) * χ_a]`. -/
theorem areaInfectionRate_bounds {A : Type*} [DecidableEq A] {α0 Δα : ℝ} (hΔα : 0 ≤ Δα)
    {F : ℝ → ℝ} (hF : Monotone F) (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (TD L : ℕ)
    {χ : A → ℝ} {a : A} (hχ : 0 ≤ χ a) (m : A) {Icum : ℕ → ℝ} (hI : Monotone Icum) (t : ℕ) :
    α0 * χ a ≤ areaInfectionRate α0 Δα F TD L χ m Icum a t ∧
      areaInfectionRate α0 Δα F TD L χ m Icum a t ≤ (α0 + Δα) * χ a := by
  by_cases ham : a = m
  · subst ham
    rw [areaInfectionRate_eq_m]
    obtain ⟨hlo, hhi⟩ := nominalInfectionRate_bounds hΔα hF hFb TD hI t
    exact ⟨mul_le_mul_of_nonneg_right hlo hχ, mul_le_mul_of_nonneg_right hhi hχ⟩
  · rw [areaInfectionRate_ne_m α0 Δα F TD L χ m Icum ham t]
    obtain ⟨hlo, hhi⟩ := nominalInfectionRate_bounds hΔα hF hFb TD hI (t - L)
    exact ⟨mul_le_mul_of_nonneg_right hlo hχ, mul_le_mul_of_nonneg_right hhi hχ⟩

/-- Time-monotonicity of `areaInfectionRate`: for `0 ≤ Δα`, monotone `F`, `0 < T_D`, monotone
`Icum`, and `0 ≤ χ_a`, `β_a(t)` is monotonically non-decreasing in day `t`. -/
theorem monotone_areaInfectionRate {A : Type*} [DecidableEq A] {α0 Δα : ℝ} (hΔα : 0 ≤ Δα)
    {F : ℝ → ℝ} (hF : Monotone F) {TD : ℕ} (hTD : 0 < TD) (L : ℕ) {χ : A → ℝ} {a : A}
    (hχ : 0 ≤ χ a) (m : A) {Icum : ℕ → ℝ} (hI : Monotone Icum) :
    Monotone (areaInfectionRate α0 Δα F TD L χ m Icum a) := by
  intro t₁ t₂ ht
  by_cases ham : a = m
  · subst ham
    rw [areaInfectionRate_eq_m, areaInfectionRate_eq_m]
    exact mul_le_mul_of_nonneg_right (monotone_nominalInfectionRate hΔα hF hTD hI ht) hχ
  · rw [areaInfectionRate_ne_m α0 Δα F TD L χ m Icum ham t₁,
      areaInfectionRate_ne_m α0 Δα F TD L χ m Icum ham t₂]
    exact mul_le_mul_of_nonneg_right
      (monotone_nominalInfectionRate hΔα hF hTD hI (Nat.sub_le_sub_right ht L)) hχ

/-- Causal dependence: `areaInfectionRate` on day `t` depends only on `Icum s` for `s ≤ t`. -/
theorem areaInfectionRate_congr {A : Type*} [DecidableEq A] (α0 Δα : ℝ) (F : ℝ → ℝ) (TD L : ℕ)
    (χ : A → ℝ) (m : A) {Icum₁ Icum₂ : ℕ → ℝ} (a : A) {t : ℕ}
    (h : ∀ s ≤ t, Icum₁ s = Icum₂ s) :
    areaInfectionRate α0 Δα F TD L χ m Icum₁ a t =
      areaInfectionRate α0 Δα F TD L χ m Icum₂ a t := by
  by_cases ham : a = m
  · subst ham
    rw [areaInfectionRate_eq_m, areaInfectionRate_eq_m,
      nominalInfectionRate_congr α0 Δα F TD h]
  · rw [areaInfectionRate_ne_m α0 Δα F TD L χ m Icum₁ ham t,
      areaInfectionRate_ne_m α0 Δα F TD L χ m Icum₂ ham t,
      nominalInfectionRate_congr α0 Δα F TD fun s hs ↦ h s (hs.trans (Nat.sub_le t L))]

/-- Increasing cumulative nondonor infections (`Icum₁ s ≤ Icum₂ s` for all `s ≤ t`, with
`Icum₁ 0 = Icum₂ 0`) increases (or keeps equal) `β_a(t)` in every area `a`. -/
theorem areaInfectionRate_mono_Icum {A : Type*} [DecidableEq A] {α0 Δα : ℝ} (hΔα : 0 ≤ Δα)
    {F : ℝ → ℝ} (hF : Monotone F) {TD : ℕ} (hTD : 0 < TD) (L : ℕ) {χ : A → ℝ} {a : A}
    (hχ : 0 ≤ χ a) (m : A) {Icum₁ Icum₂ : ℕ → ℝ} {t : ℕ} (h0 : Icum₁ 0 = Icum₂ 0)
    (hle : ∀ s ≤ t, Icum₁ s ≤ Icum₂ s) :
    areaInfectionRate α0 Δα F TD L χ m Icum₁ a t ≤
      areaInfectionRate α0 Δα F TD L χ m Icum₂ a t := by
  by_cases ham : a = m
  · subst ham
    rw [areaInfectionRate_eq_m, areaInfectionRate_eq_m]
    exact mul_le_mul_of_nonneg_right (nominalInfectionRate_mono_Icum hΔα hF hTD h0 hle) hχ
  · rw [areaInfectionRate_ne_m α0 Δα F TD L χ m Icum₁ ham t,
      areaInfectionRate_ne_m α0 Δα F TD L χ m Icum₂ ham t]
    exact mul_le_mul_of_nonneg_right
      (nominalInfectionRate_mono_Icum hΔα hF hTD h0 fun s hs ↦ hle s (hs.trans (Nat.sub_le t L)))
      hχ

/-- Under baseline epidemic parameters (`α_0 = 0.6`, `Δα = 0.6`, `μ = 45000`, `CV = 1/3`,
`L = 15`, `T_D = 25`) and unit area multiplier `χ_a = 1`, the donor transmission rate lies in
`[0.6, 1.2]` for every day `t`. -/
theorem baseline_donor_areaInfectionRate_bounds {A : Type*} [DecidableEq A] {χ : A → ℝ}
    {a : A} (hχ : χ a = baselineDonorArea.χ) (m : A) {Icum : ℕ → ℝ} (hI : Monotone Icum)
    (t : ℕ) :
    (0.6 : ℝ) ≤ areaInfectionRate baselineEpidemicRates.α0 baselineEpidemicRates.Δα
        (mutationGammaCDF baselineEpidemicRates.μ baselineEpidemicRates.cv)
        baselineEpidemicRates.TD baselineEpidemicRates.L χ m Icum a t ∧
      areaInfectionRate baselineEpidemicRates.α0 baselineEpidemicRates.Δα
        (mutationGammaCDF baselineEpidemicRates.μ baselineEpidemicRates.cv)
        baselineEpidemicRates.TD baselineEpidemicRates.L χ m Icum a t ≤ 1.2 := by
  have hχ_eq : χ a = 1 := by simp [hχ, baselineDonorArea_def]
  have hα0 : baselineEpidemicRates.α0 = 0.6 := by simp [baselineEpidemicRates_def]
  have hΔα : baselineEpidemicRates.Δα = 0.6 := by simp [baselineEpidemicRates_def]
  have hb := areaInfectionRate_bounds
    (α0 := baselineEpidemicRates.α0) (Δα := baselineEpidemicRates.Δα)
    (a := a) (χ := χ)
    (by rw [hΔα]; norm_num)
    (monotone_mutationGammaCDF baselineEpidemicRates.μ baselineEpidemicRates.cv)
    (fun x ↦ ⟨mutationGammaCDF_nonneg _ _ x, mutationGammaCDF_le_one _ _ x⟩)
    baselineEpidemicRates.TD baselineEpidemicRates.L (by rw [hχ_eq]; norm_num) m hI t
  rw [hχ_eq] at hb
  rw [hα0, hΔα] at hb ⊢
  refine ⟨?_, ?_⟩ <;> linarith [hb.1, hb.2]

end Papers.arxiv_2303_05917
