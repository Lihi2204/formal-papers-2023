module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Bouteggui, Fatiha Merazka, Gunes
   Karabulut Kurt, "Effective Capacity Analysis of H-ARQ Assisted Cooperative Communication
   Systems", arXiv:2304.13503 (v1), https://arxiv.org/abs/2304.13503. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2304.13503/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Hypoexponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Cdf
import TauCeti.Probability.Distributions.Hypoexponential.Operations
import TauCeti.Probability.Distributions.Hypoexponential.PDF
import TauCeti.Probability.Distributions.Hypoexponential.PartialFractions

/-!
# Rayleigh Fading Outage Analysis and Erlang Convolutions for HARQ-RR

This module formalizes the Rayleigh flat-fading outage probability analysis for Strategy I (ARQ)
and Strategy II (HARQ with repetition redundancy, HARQ-RR), together with the Erlang and
two-Erlang sum density and cumulative distribution formulas proved under standard Lean axioms.

## Main declarations
- `rayleighOutageProb`, `rayleighOutageProb_eq`, `measureReal_le_logb_of_hasLaw_expMeasure`,
  `rayleighOutageProb_symmetric`, `erratum_ou_arq_counterexample`,
  `erratum_ou_arq_symmetric_counterexample`: ARQ outage probability over Rayleigh fading.
- `erlangPDF`, `erlangCDF`, `hasLaw_sum_iid_exp_gammaMeasure`, `erlangPDF_eq_gammaPDFReal`,
  `erlangCDF_eq_cdf_gammaMeasure`, `erlangCDF_eq_integral`: Erlang density and CDF.
- `twoErlangBranchPDF`, `twoErlangSumPDF`, `twoErlangBranchCDF`, `twoErlangSumCDF`,
  `twoErlangSumPDF_eq_twoIndex_sum`, `twoErlangSumCDF_eq_twoIndex_sum`,
  `twoErlangSumPDF_eq_convolution`, `twoErlangSumCDF_eq_cdf_conv`,
  `twoErlangSumCDF_eq_integral`, `hasLaw_add_erlang`, `measureReal_add_le_twoErlangSumCDF`,
  `measureReal_sum_iid_exp_add_le_twoErlangSumCDF`: two-Erlang sum density, CDF, and law.
- `harqRRSingleLinkOutage`, `harqRRSingleLinkOutage_eq_prob`, `harqRRSingleLinkOutage_one`,
  `harqRRTwoLinkOutage`, `harqRRTwoLinkOutage_eq_prob`, `harqRRSingleLinkOutage_symmetric`,
  `harqRRTwoLinkOutage_symmetric_prob`: HARQ-RR single-link and two-link outage probabilities.

## Source correspondence
- Section IV-A (`\label{Ou_ARQ}`): Strategy I ARQ Rayleigh outage probability.
- Section IV-B (`\label{Lemma1}`, `\label{Lem1}`–`\label{Lem5}`, `\label{HARQRR}`,
  `\label{Farss1}`, `\label{Farss2}`) and Appendix A (`\label{App2}`, eq. `6`): Erlang and
  two-Erlang sum PDF/CDF and HARQ-RR outage probabilities.

## Formalization notes
- In `\label{Ou_ARQ}`, the source writes `Q_{sd} = 1 - e^{\Theta_{sd}}` without a minus sign in
  the exponent (`erratum_ou_arq_counterexample` witnesses `< 0`); the repaired expression is
  `1 - \exp(-\Theta_{sd})`.
- Following `\label{Ou_ARQ}`, for symmetric channels with rate parameter `1/\delta`, the source
  writes `Q_{uv} = (2^R - 1)/(\Gamma \delta)`, which exceeds `1` when `2^R - 1 > \Gamma \delta`
  (`erratum_ou_arq_symmetric_counterexample`); the exact outage probability is
  `1 - \exp(-(2^R - 1)/(\Gamma \delta))` (`rayleighOutageProb_symmetric`).
- In the display for `Q_{srd,k_1;k_2}` in Section IV-B, the source prints `\gamma(j, t\mu_i)`
  with unbound `t` instead of `\gamma(j, \Theta\mu_i)`; `harqRRTwoLinkOutage` evaluates at
  `\Theta = 2^R - 1`.
-/

public section

namespace Papers.arxiv_2304_13503

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Convolution

/-! ### Strategy I: Rayleigh Fading ARQ Outage Probability -/

/-- Repaired Rayleigh flat-fading ARQ single-link outage probability
`1 - exp(-(2 ^ R - 1) / (Γ * δsq))` for average SNR `Γ`, channel gain variance `δsq`,
and target rate `R`. -/
noncomputable def rayleighOutageProb (Γ δsq R : ℝ) : ℝ :=
  1 - Real.exp (-((2 ^ R - 1) / (Γ * δsq)))

/-- Defining formula for `rayleighOutageProb`. -/
theorem rayleighOutageProb_def (Γ δsq R : ℝ) :
    rayleighOutageProb Γ δsq R = 1 - Real.exp (-((2 ^ R - 1) / (Γ * δsq))) := by
  unfold rayleighOutageProb; rfl

/-- At zero target rate `R = 0`, the Rayleigh ARQ outage probability vanishes. -/
@[simp]
theorem rayleighOutageProb_zero_rate (Γ δsq : ℝ) :
    rayleighOutageProb Γ δsq 0 = 0 := by
  simp [rayleighOutageProb]

/-- For positive SNR `Γ`, positive channel variance `δsq`, and nonnegative rate `R`,
the Rayleigh ARQ outage probability is nonnegative. -/
theorem rayleighOutageProb_nonneg {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 ≤ R) :
    0 ≤ rayleighOutageProb Γ δsq R := by
  rw [rayleighOutageProb_def, sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  exact div_nonneg (sub_nonneg.2 (Real.one_le_rpow (by norm_num) hR)) (mul_pos hΓ hδ).le

/-- The Rayleigh ARQ outage probability is strictly less than `1`. -/
theorem rayleighOutageProb_lt_one (Γ δsq R : ℝ) :
    rayleighOutageProb Γ δsq R < 1 := by
  rw [rayleighOutageProb_def]
  linarith [Real.exp_pos (-((2 ^ R - 1) / (Γ * δsq)))]

private theorem logb_two_one_add_mul_le_iff {Γ R g : ℝ} (hΓ : 0 < Γ) (hg : 0 < g) :
    Real.logb 2 (1 + Γ * g) ≤ R ↔ g ≤ (2 ^ R - 1) / Γ := by
  have hpos : 0 < 1 + Γ * g := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, le_div_iff₀ hΓ]
  constructor <;> intro h <;> linarith

/-- Under `ProbabilityTheory.expMeasure (1 / δsq)`, the Rayleigh ARQ outage event
`{g | Real.logb 2 (1 + Γ * g) ≤ R}` has probability `rayleighOutageProb Γ δsq R`. -/
theorem rayleighOutageProb_eq {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 ≤ R) :
    (expMeasure (1 / δsq)).real {g | Real.logb 2 (1 + Γ * g) ≤ R} =
      rayleighOutageProb Γ δsq R := by
  have hrate : 0 < 1 / δsq := one_div_pos.2 hδ
  have : IsProbabilityMeasure (expMeasure (1 / δsq)) := isProbabilityMeasure_expMeasure hrate
  have hae : {g | Real.logb 2 (1 + Γ * g) ≤ R} =ᵐ[expMeasure (1 / δsq)]
      Iic ((2 ^ R - 1) / Γ) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / δsq)] with g hg
    exact logb_two_one_add_mul_le_iff hΓ hg
  have hnonneg : 0 ≤ (2 ^ R - 1) / Γ :=
    div_nonneg (sub_nonneg.2 (Real.one_le_rpow (by norm_num) hR)) hΓ.le
  rw [measureReal_congr hae, ← cdf_eq_real, cdf_expMeasure_eq hrate,
    ite_eq_left_iff.mpr (fun h ↦ (h hnonneg).elim), rayleighOutageProb_def]
  congr 2; field_simp

/-- General probability-space version of `rayleighOutageProb_eq` for a Rayleigh channel gain
`g` distributed according to `ProbabilityTheory.expMeasure (1 / δsq)`. -/
theorem measureReal_le_logb_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 ≤ R)
    (hg : HasLaw g (expMeasure (1 / δsq)) P) :
    P.real {ω | Real.logb 2 (1 + Γ * g ω) ≤ R} = rayleighOutageProb Γ δsq R := by
  have hmeas : MeasurableSet {x : ℝ | Real.logb 2 (1 + Γ * x) ≤ R} :=
    measurableSet_le (((measurable_const.mul measurable_id).const_add 1).log.div_const _)
      measurable_const
  have hmap : P (g ⁻¹' {x | Real.logb 2 (1 + Γ * x) ≤ R}) =
      expMeasure (1 / δsq) {x | Real.logb 2 (1 + Γ * x) ≤ R} := by
    rw [← hg.map_eq, Measure.map_apply_of_aemeasurable hg.aemeasurable hmeas]
  change P.real (g ⁻¹' {x | Real.logb 2 (1 + Γ * x) ≤ R}) = _
  rw [measureReal_def, hmap, ← measureReal_def, rayleighOutageProb_eq hΓ hδ hR]

/-- Symmetric-channel Rayleigh ARQ outage probability when every channel gain is exponential
with rate parameter `1 / δ` and SNR `Γ`. -/
theorem rayleighOutageProb_symmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} {Γ δ R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (hg : HasLaw g (expMeasure (1 / δ)) P) :
    P.real {ω | Real.logb 2 (1 + Γ * g ω) ≤ R} =
      1 - Real.exp (-((2 ^ R - 1) / (Γ * δ))) := by
  rw [measureReal_le_logb_of_hasLaw_expMeasure hΓ hδ hR hg, rayleighOutageProb_def]

/-- Counterexample showing that the unnegated exponent formula `1 - exp((2 ^ R - 1) / (Γ * δsq))`
is strictly negative at `R = 1, Γ = 1, δsq = 1`, whereas `rayleighOutageProb 1 1 1 ∈ (0, 1)`. -/
theorem erratum_ou_arq_counterexample :
    1 - Real.exp ((2 ^ (1 : ℝ) - 1) / (1 * 1)) < 0 ∧
      0 < rayleighOutageProb 1 1 1 ∧ rayleighOutageProb 1 1 1 < 1 := by
  refine ⟨by norm_num, ?_, rayleighOutageProb_lt_one 1 1 1⟩
  rw [rayleighOutageProb_def]; norm_num

/-- Counterexample showing that the linear symmetric approximation `(2 ^ R - 1) / (Γ * δ)`
strictly exceeds `1` at `R = 2, Γ = 1, δ = 1`, whereas `rayleighOutageProb 1 1 2 ∈ (0, 1)`. -/
theorem erratum_ou_arq_symmetric_counterexample :
    1 < ((2 : ℝ) ^ (2 : ℝ) - 1) / (1 * 1) ∧
      0 < rayleighOutageProb 1 1 2 ∧ rayleighOutageProb 1 1 2 < 1 := by
  refine ⟨by norm_num, ?_, rayleighOutageProb_lt_one 1 1 2⟩
  rw [rayleighOutageProb_def]; norm_num

/-! ### Erlang Distribution (`Lem1`, `Lem2`, `Lem3`) -/

/-- Probability density function of the Erlang distribution `Erl(k, μ)` supported on `(0, ∞)`. -/
noncomputable def erlangPDF (k : ℕ) (μ t : ℝ) : ℝ :=
  if 0 < t then
    μ ^ k * t ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-μ * t)
  else 0

/-- Defining formula for `erlangPDF`. -/
theorem erlangPDF_def (k : ℕ) (μ t : ℝ) :
    erlangPDF k μ t =
      if 0 < t then
        μ ^ k * t ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-μ * t)
      else 0 := by
  unfold erlangPDF; rfl

/-- Evaluation of `erlangPDF` for positive `t`. -/
@[simp]
theorem erlangPDF_of_pos {k : ℕ} {μ t : ℝ} (ht : 0 < t) :
    erlangPDF k μ t = μ ^ k * t ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-μ * t) :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- `erlangPDF` vanishes for nonpositive `t`. -/
@[simp]
theorem erlangPDF_of_nonpos {k : ℕ} {μ t : ℝ} (ht : t ≤ 0) :
    erlangPDF k μ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.2 ht h).elim

/-- `erlangPDF` is nonnegative whenever `0 ≤ μ`. -/
theorem erlangPDF_nonneg {k : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    0 ≤ erlangPDF k μ t := by
  by_cases ht : 0 < t
  · rw [erlangPDF_of_pos ht]; positivity
  · rw [erlangPDF_of_nonpos (not_lt.1 ht)]

/-- Cumulative distribution function of the Erlang distribution `Erl(k, μ)` written in terms
of the lower incomplete gamma function `TauCeti.lowerIncompleteGamma`. -/
noncomputable def erlangCDF (k : ℕ) (μ t : ℝ) : ℝ :=
  ((k - 1).factorial : ℝ)⁻¹ * TauCeti.lowerIncompleteGamma (k : ℝ) (t * μ)

/-- Defining formula for `erlangCDF`. -/
theorem erlangCDF_def (k : ℕ) (μ t : ℝ) :
    erlangCDF k μ t =
      ((k - 1).factorial : ℝ)⁻¹ * TauCeti.lowerIncompleteGamma (k : ℝ) (t * μ) := by
  unfold erlangCDF; rfl

/-- For nonnegative rate `μ` and nonpositive argument `t`, `erlangCDF k μ t = 0`. -/
@[simp]
theorem erlangCDF_of_nonpos {k : ℕ} {μ t : ℝ} (hμ : 0 ≤ μ) (ht : t ≤ 0) :
    erlangCDF k μ t = 0 := by
  rw [erlangCDF_def, TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _
    (mul_nonpos_of_nonpos_of_nonneg ht hμ), mul_zero]

/-- The sum of `k` independent exponential random variables with common rate `μ > 0`
has law `ProbabilityTheory.gammaMeasure (k : ℝ) μ`. -/
theorem hasLaw_sum_iid_exp_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) {X : Fin k → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (expMeasure μ) P) :
    HasLaw (fun ω ↦ ∑ j, X j ω) (gammaMeasure (k : ℝ) μ) P := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsum := hindep.hasLaw_sum_hypoexponentialMeasure hX
  rwa [TauCeti.Probability.hypoexponentialMeasure_const hμ, Fintype.card_fin] at hsum

/-- On `(0, ∞)`, `erlangPDF k μ` agrees pointwise with `ProbabilityTheory.gammaPDFReal k μ`. -/
theorem erlangPDF_eq_gammaPDFReal {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    erlangPDF k μ t = gammaPDFReal (k : ℝ) μ t := by
  rw [erlangPDF_of_pos ht, TauCeti.Probability.gammaPDFReal_nat_eq hk ht.le, neg_mul]; ring

/-- `erlangPDF k μ` agrees Lebesgue-almost everywhere on `ℝ` with
`ProbabilityTheory.gammaPDFReal k μ`. -/
theorem erlangPDF_ae_eq_gammaPDFReal {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    erlangPDF k μ =ᵐ[volume] gammaPDFReal (k : ℝ) μ := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
  rcases ht.lt_or_gt with ht | ht
  · rw [erlangPDF_of_nonpos ht.le]
    simp [ProbabilityTheory.gammaPDFReal, not_le.2 ht]
  · exact erlangPDF_eq_gammaPDFReal hk μ ht

/-- `erlangCDF k μ t` equals `ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure k μ) t`
for every `t : ℝ`. -/
theorem erlangCDF_eq_cdf_gammaMeasure {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    erlangCDF k μ t = cdf (gammaMeasure (k : ℝ) μ) t := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hksub : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hk).symm
  rw [TauCeti.Probability.cdf_gammaMeasure_eq hkpos hμ, TauCeti.regularizedGamma_eq_div,
    erlangCDF_def, mul_comm t μ, div_eq_mul_inv, mul_comm]
  congr 2
  rw [hksub, Real.Gamma_nat_eq_factorial]

private theorem setIntegral_Iic_eq_Ioc {f : ℝ → ℝ} (hint : Integrable f)
    (hzero : ∀ᵐ x ∂volume, x ≤ 0 → f x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Iic t, f x = ∫ x in Ioc 0 t, f x := by
  rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hint.integrableOn hint.integrableOn, setIntegral_eq_zero_of_ae_eq_zero hzero, zero_add]

/-- For `0 ≤ t`, `erlangCDF k μ t` equals the integral of `erlangPDF k μ` over `0..t`. -/
theorem erlangCDF_eq_integral {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    erlangCDF k μ t = ∫ x in (0 : ℝ)..t, erlangPDF k μ x := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [erlangCDF_eq_cdf_gammaMeasure hk hμ, cdf_gammaMeasure_eq_integral hkpos hμ,
    setIntegral_Iic_eq_Ioc (TauCeti.Probability.integrable_gammaPDFReal hkpos hμ) _ ht,
    intervalIntegral.integral_of_le ht]
  · exact setIntegral_congr_ae measurableSet_Ioc
      ((erlangPDF_ae_eq_gammaPDFReal hk μ).symm.mono fun x hx _ ↦ hx)
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hne hx
    simp [ProbabilityTheory.gammaPDFReal, not_le.2 (lt_of_le_of_ne hx hne)]

/-! ### Sum of Two Independent Erlang Random Variables -/

/-- Single-pole contribution in the probability density function of the sum of two independent
Erlang random variables with parameters `(k₁, μ₁)` and `(k₂, μ₂)`. -/
noncomputable def twoErlangBranchPDF (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) : ℝ :=
  μ₁ ^ k₁ * μ₂ ^ k₂ * Real.exp (-μ₁ * t) *
    ∑ j ∈ Finset.Icc 1 k₁,
      ((-1 : ℝ) ^ (k₁ - j) / ((j - 1).factorial : ℝ)) * t ^ (j - 1) *
        (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j)

/-- Defining formula for `twoErlangBranchPDF`. -/
theorem twoErlangBranchPDF_def (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) :
    twoErlangBranchPDF k₁ μ₁ k₂ μ₂ t =
      μ₁ ^ k₁ * μ₂ ^ k₂ * Real.exp (-μ₁ * t) *
        ∑ j ∈ Finset.Icc 1 k₁,
          ((-1 : ℝ) ^ (k₁ - j) / ((j - 1).factorial : ℝ)) * t ^ (j - 1) *
            (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j) := by
  unfold twoErlangBranchPDF; rfl

/-- Probability density function of the sum `Y₁ + Y₂` of two independent Erlang random variables
`Y₁ ~ Erl(k₁, μ₁)` and `Y₂ ~ Erl(k₂, μ₂)` with distinct rates `μ₁ ≠ μ₂`, supported on `(0, ∞)`. -/
noncomputable def twoErlangSumPDF (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) : ℝ :=
  if 0 < t then
    twoErlangBranchPDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchPDF k₂ μ₂ k₁ μ₁ t
  else 0

/-- Defining formula for `twoErlangSumPDF`. -/
theorem twoErlangSumPDF_def (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) :
    twoErlangSumPDF k₁ μ₁ k₂ μ₂ t =
      if 0 < t then
        twoErlangBranchPDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchPDF k₂ μ₂ k₁ μ₁ t
      else 0 := by
  unfold twoErlangSumPDF; rfl

/-- Evaluation of `twoErlangSumPDF` for positive `t`. -/
@[simp]
theorem twoErlangSumPDF_of_pos {k₁ : ℕ} {μ₁ : ℝ} {k₂ : ℕ} {μ₂ t : ℝ} (ht : 0 < t) :
    twoErlangSumPDF k₁ μ₁ k₂ μ₂ t =
      twoErlangBranchPDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchPDF k₂ μ₂ k₁ μ₁ t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- `twoErlangSumPDF` vanishes for nonpositive `t`. -/
@[simp]
theorem twoErlangSumPDF_of_nonpos {k₁ : ℕ} {μ₁ : ℝ} {k₂ : ℕ} {μ₂ t : ℝ} (ht : t ≤ 0) :
    twoErlangSumPDF k₁ μ₁ k₂ μ₂ t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.2 ht h).elim

/-- Single-pole contribution in the cumulative distribution function of the sum of two
independent Erlang random variables with parameters `(k₁, μ₁)` and `(k₂, μ₂)`. -/
noncomputable def twoErlangBranchCDF (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) : ℝ :=
  μ₁ ^ k₁ * μ₂ ^ k₂ *
    ∑ j ∈ Finset.Icc 1 k₁,
      ((-1 : ℝ) ^ (k₁ - j) / ((j - 1).factorial : ℝ)) *
        (μ₁ ^ j)⁻¹ * TauCeti.lowerIncompleteGamma (j : ℝ) (t * μ₁) *
        (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j)

/-- Defining formula for `twoErlangBranchCDF`. -/
theorem twoErlangBranchCDF_def (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) :
    twoErlangBranchCDF k₁ μ₁ k₂ μ₂ t =
      μ₁ ^ k₁ * μ₂ ^ k₂ *
        ∑ j ∈ Finset.Icc 1 k₁,
          ((-1 : ℝ) ^ (k₁ - j) / ((j - 1).factorial : ℝ)) *
            (μ₁ ^ j)⁻¹ * TauCeti.lowerIncompleteGamma (j : ℝ) (t * μ₁) *
            (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j) := by
  unfold twoErlangBranchCDF; rfl

/-- Cumulative distribution function of the sum `Y₁ + Y₂` of two independent Erlang random
variables `Y₁ ~ Erl(k₁, μ₁)` and `Y₂ ~ Erl(k₂, μ₂)` with distinct rates `μ₁ ≠ μ₂`. -/
noncomputable def twoErlangSumCDF (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) : ℝ :=
  twoErlangBranchCDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchCDF k₂ μ₂ k₁ μ₁ t

/-- Defining formula for `twoErlangSumCDF`. -/
theorem twoErlangSumCDF_def (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) :
    twoErlangSumCDF k₁ μ₁ k₂ μ₂ t =
      twoErlangBranchCDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchCDF k₂ μ₂ k₁ μ₁ t := by
  unfold twoErlangSumCDF; rfl

/-- For nonnegative rates `μ₁, μ₂` and nonpositive `t`, `twoErlangSumCDF k₁ μ₁ k₂ μ₂ t = 0`. -/
@[simp]
theorem twoErlangSumCDF_of_nonpos {k₁ : ℕ} {μ₁ : ℝ} {k₂ : ℕ} {μ₂ t : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (ht : t ≤ 0) :
    twoErlangSumCDF k₁ μ₁ k₂ μ₂ t = 0 := by
  have h1 : ∀ j : ℕ, TauCeti.lowerIncompleteGamma (j : ℝ) (t * μ₁) = 0 := fun j ↦
    TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonpos_of_nonneg ht hμ₁)
  have h2 : ∀ j : ℕ, TauCeti.lowerIncompleteGamma (j : ℝ) (t * μ₂) = 0 := fun j ↦
    TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonpos_of_nonneg ht hμ₂)
  simp [twoErlangSumCDF, twoErlangBranchCDF, h1, h2]

private theorem twoIndexPartitionWeight_zero (k₁ k₂ : ℕ) (μ₁ μ₂ : ℝ) {j : ℕ} (hj : j ≤ k₁) :
    (∑ n ∈ (Finset.range (k₁ - j + 1) ×ˢ Finset.range (k₁ - j + 1)).filter
        (fun n : ℕ × ℕ ↦ n.1 + n.2 = k₁ - j ∧ n.1 = 0),
      ∏ l ∈ Finset.univ.erase (0 : Fin 2),
        (Nat.choose ((if l = 0 then k₁ else k₂) + (if l = 0 then n.1 else n.2) - 1)
          (if l = 0 then n.1 else n.2) : ℝ) *
          ((if l = 0 then μ₁ else μ₂) ^ (if l = 0 then k₁ else k₂) /
            ((if l = 0 then μ₁ else μ₂) - μ₁) ^
              ((if l = 0 then k₁ else k₂) + (if l = 0 then n.1 else n.2)))) =
      μ₂ ^ k₂ * (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j) := by
  have hfilter :
      (Finset.range (k₁ - j + 1) ×ˢ Finset.range (k₁ - j + 1)).filter
        (fun n : ℕ × ℕ ↦ n.1 + n.2 = k₁ - j ∧ n.1 = 0) = {(0, k₁ - j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [hfilter, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    Finset.sum_singleton, Finset.prod_singleton]
  simp only [one_ne_zero, ↓reduceIte]
  rw [show k₂ + (k₁ - j) - 1 = k₁ + k₂ - j - 1 by omega, show k₂ + (k₁ - j) = k₁ + k₂ - j by omega]
  ring

private theorem twoIndexPartitionWeight_one (k₁ k₂ : ℕ) (μ₁ μ₂ : ℝ) {j : ℕ} (hj : j ≤ k₂) :
    (∑ n ∈ (Finset.range (k₂ - j + 1) ×ˢ Finset.range (k₂ - j + 1)).filter
        (fun n : ℕ × ℕ ↦ n.1 + n.2 = k₂ - j ∧ n.2 = 0),
      ∏ l ∈ Finset.univ.erase (1 : Fin 2),
        (Nat.choose ((if l = 0 then k₁ else k₂) + (if l = 0 then n.1 else n.2) - 1)
          (if l = 0 then n.1 else n.2) : ℝ) *
          ((if l = 0 then μ₁ else μ₂) ^ (if l = 0 then k₁ else k₂) /
            ((if l = 0 then μ₁ else μ₂) - μ₂) ^
              ((if l = 0 then k₁ else k₂) + (if l = 0 then n.1 else n.2)))) =
      μ₁ ^ k₁ * (Nat.choose (k₂ + k₁ - j - 1) (k₂ - j) : ℝ) / (μ₁ - μ₂) ^ (k₂ + k₁ - j) := by
  have hfilter :
      (Finset.range (k₂ - j + 1) ×ˢ Finset.range (k₂ - j + 1)).filter
        (fun n : ℕ × ℕ ↦ n.1 + n.2 = k₂ - j ∧ n.2 = 0) = {(k₂ - j, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [hfilter, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.sum_singleton, Finset.prod_singleton]
  simp only [↓reduceIte]
  rw [show k₁ + (k₂ - j) - 1 = k₂ + k₁ - j - 1 by omega, show k₁ + (k₂ - j) = k₂ + k₁ - j by omega]
  ring

/-- Equivalence between `twoErlangSumPDF` for `t > 0` and the two-index partition-sum
representation over `i ∈ Fin 2` and `(n₁, n₂)` with `n₁ + n₂ = k_i - j` and `n_i = 0`. -/
theorem twoErlangSumPDF_eq_twoIndex_sum (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    let k : Fin 2 → ℕ := fun i ↦ if i = 0 then k₁ else k₂
    let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then μ₁ else μ₂
    twoErlangSumPDF k₁ μ₁ k₂ μ₂ t =
      ∑ i : Fin 2, μ i ^ k i * Real.exp (-μ i * t) *
        ∑ j ∈ Finset.Icc 1 (k i),
          ((-1 : ℝ) ^ (k i - j) / ((j - 1).factorial : ℝ)) * t ^ (j - 1) *
            ∑ n ∈ (Finset.range (k i - j + 1) ×ˢ Finset.range (k i - j + 1)).filter
                (fun n : ℕ × ℕ ↦ n.1 + n.2 = k i - j ∧ (if i = 0 then n.1 else n.2) = 0),
              ∏ l ∈ Finset.univ.erase i,
                (Nat.choose (k l + (if l = 0 then n.1 else n.2) - 1)
                  (if l = 0 then n.1 else n.2) : ℝ) *
                  (μ l ^ k l / (μ l - μ i) ^ (k l + (if l = 0 then n.1 else n.2))) := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [twoErlangSumPDF_of_pos ht, Fin.sum_univ_two, twoErlangBranchPDF_def, twoErlangBranchPDF_def]
  congr 1
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, twoIndexPartitionWeight_zero k₁ k₂ μ₁ μ₂ (Finset.mem_Icc.1 hj).2]
    ring
  · simp only [h10, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, twoIndexPartitionWeight_one k₁ k₂ μ₁ μ₂ (Finset.mem_Icc.1 hj).2]
    ring

/-- Equivalence between `twoErlangSumCDF` and the two-index partition-sum representation
over `i ∈ Fin 2` and `(n₁, n₂)` with `n₁ + n₂ = k_i - j` and `n_i = 0`. -/
theorem twoErlangSumCDF_eq_twoIndex_sum (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ t : ℝ) :
    let k : Fin 2 → ℕ := fun i ↦ if i = 0 then k₁ else k₂
    let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then μ₁ else μ₂
    twoErlangSumCDF k₁ μ₁ k₂ μ₂ t =
      ∑ i : Fin 2, μ i ^ k i *
        ∑ j ∈ Finset.Icc 1 (k i),
          ((-1 : ℝ) ^ (k i - j) / ((j - 1).factorial : ℝ)) *
            (μ i ^ j)⁻¹ * TauCeti.lowerIncompleteGamma (j : ℝ) (t * μ i) *
            ∑ n ∈ (Finset.range (k i - j + 1) ×ˢ Finset.range (k i - j + 1)).filter
                (fun n : ℕ × ℕ ↦ n.1 + n.2 = k i - j ∧ (if i = 0 then n.1 else n.2) = 0),
              ∏ l ∈ Finset.univ.erase i,
                (Nat.choose (k l + (if l = 0 then n.1 else n.2) - 1)
                  (if l = 0 then n.1 else n.2) : ℝ) *
                  (μ l ^ k l / (μ l - μ i) ^ (k l + (if l = 0 then n.1 else n.2))) := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [twoErlangSumCDF_def, Fin.sum_univ_two, twoErlangBranchCDF_def, twoErlangBranchCDF_def]
  congr 1
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, twoIndexPartitionWeight_zero k₁ k₂ μ₁ μ₂ (Finset.mem_Icc.1 hj).2]
    ring
  · simp only [h10, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum, twoIndexPartitionWeight_one k₁ k₂ μ₁ μ₂ (Finset.mem_Icc.1 hj).2]
    ring

private def twoErlangRates (k₁ k₂ : ℕ) (μ₁ μ₂ : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ :=
  Sum.elim (fun _ ↦ μ₁) (fun _ ↦ μ₂)

private theorem twoErlangRates_pos (k₁ k₂ : ℕ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ i, 0 < twoErlangRates k₁ k₂ μ₁ μ₂ i
  | Sum.inl _ => hμ₁
  | Sum.inr _ => hμ₂

private theorem image_twoErlangRates {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (μ₁ μ₂ : ℝ) :
    Finset.univ.image (twoErlangRates k₁ k₂ μ₁ μ₂) = {μ₁, μ₂} := by
  ext ρ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i | j, rfl⟩ <;> simp [twoErlangRates]
  · rintro (rfl | rfl)
    · exact ⟨Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁⟩, rfl⟩
    · exact ⟨Sum.inr ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₂⟩, rfl⟩

private theorem filter_twoErlangRates_eq_left {k₁ k₂ : ℕ} {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    (Finset.univ.filter fun i : Fin k₁ ⊕ Fin k₂ ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i = μ₁) =
      Finset.univ.map Function.Embedding.inl := by
  ext (i | j) <;> rw [Finset.mem_filter, Finset.mem_map] <;> simp [twoErlangRates, hne.symm]

private theorem filter_twoErlangRates_eq_right {k₁ k₂ : ℕ} {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    (Finset.univ.filter fun i : Fin k₁ ⊕ Fin k₂ ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i = μ₂) =
      Finset.univ.map Function.Embedding.inr := by
  ext (i | j) <;> rw [Finset.mem_filter, Finset.mem_map] <;> simp [twoErlangRates, hne]

private theorem card_filter_twoErlangRates_left {k₁ k₂ : ℕ} {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    Finset.card (Finset.univ.filter fun i ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i = μ₁) = k₁ := by
  rw [filter_twoErlangRates_eq_left hne, Finset.card_map, Finset.card_fin]

private theorem card_filter_twoErlangRates_right {k₁ k₂ : ℕ} {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) :
    Finset.card (Finset.univ.filter fun i ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i = μ₂) = k₂ := by
  rw [filter_twoErlangRates_eq_right hne, Finset.card_map, Finset.card_fin]

private theorem prod_twoErlangRates (k₁ k₂ : ℕ) (μ₁ μ₂ : ℝ) :
    ∏ i, twoErlangRates k₁ k₂ μ₁ μ₂ i = μ₁ ^ k₁ * μ₂ ^ k₂ := by
  rw [Fintype.prod_sum_type]; simp [twoErlangRates]

private theorem prod_filter_ne_twoErlangRates_left {k₁ k₂ : ℕ} {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (z : ℝ) :
    (∏ i ∈ Finset.univ.filter fun i ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i ≠ μ₁,
      (z + twoErlangRates k₁ k₂ μ₁ μ₂ i)) = (z + μ₂) ^ k₂ := by
  have hset : (Finset.univ.filter fun i : Fin k₁ ⊕ Fin k₂ ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i ≠ μ₁) =
      Finset.univ.map Function.Embedding.inr := by
    ext (i | j) <;> rw [Finset.mem_filter, Finset.mem_map] <;> simp [twoErlangRates, hne.symm]
  rw [hset, Finset.prod_map]; simp [twoErlangRates]

private theorem iteratedDeriv_const_div_add_pow {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (c a : ℝ) :
    ∀ (m : ℕ) {x : ℝ}, x + a ≠ 0 →
      iteratedDeriv m (fun z ↦ c / (z + a) ^ k₂) x =
        c * (-1 : ℝ) ^ m * (((k₂ + m - 1).factorial : ℝ) / ((k₂ - 1).factorial : ℝ)) /
          (x + a) ^ (k₂ + m)
  | 0, x, _ => by
    have hfac : ((k₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only [iteratedDeriv_zero, pow_zero, mul_one, Nat.add_zero]
    rw [div_self hfac, mul_one]
  | m + 1, x, hx => by
    rw [iteratedDeriv_succ]
    set C : ℝ := c * (-1 : ℝ) ^ m * (((k₂ + m - 1).factorial : ℝ) / ((k₂ - 1).factorial : ℝ))
    set N : ℕ := k₂ + m
    have hN : 1 ≤ N := le_trans hk₂ (Nat.le_add_right k₂ m)
    have hcongr : iteratedDeriv m (fun z ↦ c / (z + a) ^ k₂) =ᶠ[nhds x]
        fun z ↦ C * ((z + a) ^ N)⁻¹ := by
      have hopen : IsOpen {z : ℝ | z + a ≠ 0} := isOpen_ne.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds hx] with z hz
      rw [iteratedDeriv_const_div_add_pow hk₂ c a m hz, div_eq_mul_inv]
    rw [hcongr.deriv_eq]
    have hd1 : HasDerivAt (fun z ↦ z + a) 1 x := (hasDerivAt_id x).add_const a
    have hd2 : HasDerivAt (fun z ↦ (z + a) ^ N) ((N : ℝ) * (x + a) ^ (N - 1)) x := by
      simpa using hd1.fun_pow N
    have hd3 : HasDerivAt (fun z ↦ ((z + a) ^ N)⁻¹)
        (-((N : ℝ) * (x + a) ^ (N - 1)) / ((x + a) ^ N) ^ 2) x :=
      hd2.inv (pow_ne_zero N hx)
    rw [(hd3.const_mul C).deriv]
    have hpow : ((x + a) ^ N) ^ 2 = (x + a) ^ (N - 1) * (x + a) ^ (N + 1) := by
      calc ((x + a) ^ N) ^ 2 = (x + a) ^ (N + N) := by ring
        _ = (x + a) ^ (N - 1 + (N + 1)) := by congr 1; omega
        _ = (x + a) ^ (N - 1) * (x + a) ^ (N + 1) := pow_add _ _ _
    have hfac_step : ((k₂ + m - 1).factorial : ℝ) * (N : ℝ) =
        ((k₂ + (m + 1) - 1).factorial : ℝ) := by
      have hidx : k₂ + (m + 1) - 1 = (k₂ + m - 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ, Nat.cast_mul, mul_comm]; congr 1; norm_cast
    have hpow_ne : (x + a) ^ (N - 1) ≠ 0 := pow_ne_zero _ hx
    have hpow1_ne : (x + a) ^ (N + 1) ≠ 0 := pow_ne_zero _ hx
    have hfac0 : ((k₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hpow]; dsimp only [C]
    have hrat :
        c * (-1 : ℝ) ^ m * (((k₂ + m - 1).factorial : ℝ) / ((k₂ - 1).factorial : ℝ)) *
          (-((N : ℝ) * (x + a) ^ (N - 1)) / ((x + a) ^ (N - 1) * (x + a) ^ (N + 1))) =
        c * ((-1 : ℝ) ^ m * (-1)) *
          (((k₂ + m - 1).factorial : ℝ) * (N : ℝ) / ((k₂ - 1).factorial : ℝ)) /
          (x + a) ^ (N + 1) := by field_simp
    rw [hrat, pow_succ, hfac_step]; congr 2

private theorem hypoexponentialCoeff_twoErlangRates_left {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {j : ℕ} (hj : j ∈ Finset.Icc 1 k₁) :
    TauCeti.Probability.hypoexponentialCoeff (twoErlangRates k₁ k₂ μ₁ μ₂) μ₁ j =
      μ₁ ^ k₁ * μ₂ ^ k₂ * (-1 : ℝ) ^ (k₁ - j) *
        (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) / (μ₂ - μ₁) ^ (k₁ + k₂ - j) := by
  have hj_le : j ≤ k₁ := (Finset.mem_Icc.1 hj).2
  rw [TauCeti.Probability.hypoexponentialCoeff_def, card_filter_twoErlangRates_left hne]
  have hfn : (fun z ↦ (∏ i, twoErlangRates k₁ k₂ μ₁ μ₂ i) /
      ∏ i ∈ Finset.univ.filter fun i ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i ≠ μ₁,
        (z + twoErlangRates k₁ k₂ μ₁ μ₂ i)) =
      fun z ↦ (μ₁ ^ k₁ * μ₂ ^ k₂) / (z + μ₂) ^ k₂ := by
    ext z; rw [prod_twoErlangRates, prod_filter_ne_twoErlangRates_left hne]
  have hne_pt : -μ₁ + μ₂ ≠ 0 := by intro h; apply hne; linarith
  rw [hfn, iteratedDeriv_const_div_add_pow hk₂ _ _ (k₁ - j) hne_pt]
  have hsub : -μ₁ + μ₂ = μ₂ - μ₁ := by ring
  have hpow_idx : k₂ + (k₁ - j) = k₁ + k₂ - j := by omega
  have hchoose_le : k₁ - j ≤ k₁ + k₂ - j - 1 := by omega
  have hchoose_sub : k₁ + k₂ - j - 1 - (k₁ - j) = k₂ - 1 := by omega
  have hchoose : (Nat.choose (k₁ + k₂ - j - 1) (k₁ - j) : ℝ) =
      ((k₂ + (k₁ - j) - 1).factorial : ℝ) /
        (((k₁ - j).factorial : ℝ) * ((k₂ - 1).factorial : ℝ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hchoose_le, hchoose_sub]
    have hdvd : (k₁ - j).factorial * (k₂ - 1).factorial ∣ (k₁ + k₂ - j - 1).factorial := by
      simpa [hchoose_sub] using Nat.factorial_mul_factorial_dvd_factorial hchoose_le
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 (Nat.mul_ne_zero
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))), Nat.cast_mul]
    congr 3; omega
  have hsub_ne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hfac1 : ((k₁ - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hfac2 : ((k₂ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hidx : k₁ + k₂ - j - 1 = k₂ + (k₁ - j) - 1 := by omega
  rw [hsub, hpow_idx, hchoose, hidx]; field_simp

private theorem hypoexponentialCoeff_twoErlangRates_right {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {j : ℕ} (hj : j ∈ Finset.Icc 1 k₂) :
    TauCeti.Probability.hypoexponentialCoeff (twoErlangRates k₁ k₂ μ₁ μ₂) μ₂ j =
      μ₂ ^ k₂ * μ₁ ^ k₁ * (-1 : ℝ) ^ (k₂ - j) *
        (Nat.choose (k₂ + k₁ - j - 1) (k₂ - j) : ℝ) / (μ₁ - μ₂) ^ (k₂ + k₁ - j) := by
  have heq : TauCeti.Probability.hypoexponentialCoeff (twoErlangRates k₁ k₂ μ₁ μ₂) μ₂ j =
      TauCeti.Probability.hypoexponentialCoeff (twoErlangRates k₂ k₁ μ₂ μ₁) μ₂ j := by
    rw [TauCeti.Probability.hypoexponentialCoeff_def,
      TauCeti.Probability.hypoexponentialCoeff_def,
      card_filter_twoErlangRates_right hne, card_filter_twoErlangRates_left hne.symm]
    congr 2; ext z
    have hp1 : ∏ i, twoErlangRates k₁ k₂ μ₁ μ₂ i = ∏ i, twoErlangRates k₂ k₁ μ₂ μ₁ i := by
      rw [prod_twoErlangRates, prod_twoErlangRates, mul_comm]
    have hp2 :
        (∏ i ∈ Finset.univ.filter fun i ↦ twoErlangRates k₁ k₂ μ₁ μ₂ i ≠ μ₂,
          (z + twoErlangRates k₁ k₂ μ₁ μ₂ i)) =
        (∏ i ∈ Finset.univ.filter fun i ↦ twoErlangRates k₂ k₁ μ₂ μ₁ i ≠ μ₂,
          (z + twoErlangRates k₂ k₁ μ₂ μ₁ i)) := by
      have hs1 : (Finset.univ.filter fun i : Fin k₁ ⊕ Fin k₂ ↦
          twoErlangRates k₁ k₂ μ₁ μ₂ i ≠ μ₂) = Finset.univ.map Function.Embedding.inl := by
        ext (i | j) <;> rw [Finset.mem_filter, Finset.mem_map] <;> simp [twoErlangRates, hne]
      rw [hs1, Finset.prod_map, prod_filter_ne_twoErlangRates_left hne.symm]; simp [twoErlangRates]
    rw [hp1, hp2]
  rw [heq]; exact hypoexponentialCoeff_twoErlangRates_left hk₁ hne.symm hj

private theorem hypoexponentialMeasure_twoErlangRates {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    TauCeti.Probability.hypoexponentialMeasure (twoErlangRates k₁ k₂ μ₁ μ₂) =
      gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂ := by
  have : Nonempty (Fin k₁) := Fin.pos_iff_nonempty.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have : Nonempty (Fin k₂) := Fin.pos_iff_nonempty.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₂)
  rw [twoErlangRates, ← TauCeti.Probability.hypoexponentialMeasure_conv_hypoexponentialMeasure,
    TauCeti.Probability.hypoexponentialMeasure_const hμ₁,
    TauCeti.Probability.hypoexponentialMeasure_const hμ₂,
    Fintype.card_fin, Fintype.card_fin]

private theorem hypoexponentialPDFReal_twoErlangRates_eq {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) (t : ℝ) :
    TauCeti.Probability.hypoexponentialPDFReal (twoErlangRates k₁ k₂ μ₁ μ₂) t =
      twoErlangSumPDF k₁ μ₁ k₂ μ₂ t := by
  by_cases ht : 0 < t
  · rw [TauCeti.Probability.hypoexponentialPDFReal_of_pos (twoErlangRates_pos k₁ k₂ hμ₁ hμ₂) ht,
      twoErlangSumPDF_of_pos ht, image_twoErlangRates hk₁ hk₂, Finset.sum_pair hne]
    have hsub1 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hne.symm
    have hsub2 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.2 hne
    rw [card_filter_twoErlangRates_left hne, card_filter_twoErlangRates_right hne]
    congr 1
    · rw [twoErlangBranchPDF_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [hypoexponentialCoeff_twoErlangRates_left hk₂ hne hj]; field_simp
    · rw [twoErlangBranchPDF_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [hypoexponentialCoeff_twoErlangRates_right hk₁ hne hj]; field_simp
  · have ht' : t ≤ 0 := not_lt.1 ht
    rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ ht', twoErlangSumPDF_of_nonpos ht']

private theorem erlangPDF_le_rate {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    erlangPDF k μ x ≤ μ := by
  by_cases hx : 0 < x
  · rw [erlangPDF_of_pos hx]
    have hpow : (μ * x) ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ Real.exp (μ * x) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hμ.le hx.le) k
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.2 (Nat.sub_lt hk Nat.zero_lt_one)
      exact (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans hsum
    have hexp_mul : Real.exp (μ * x) * Real.exp (-μ * x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpow_k : μ ^ k = μ * μ ^ (k - 1) := by
      have hksub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hksub, pow_succ']
    calc
      μ ^ k * x ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-μ * x) =
          μ * ((μ * x) ^ (k - 1) / ((k - 1).factorial : ℝ)) * Real.exp (-μ * x) := by
        rw [hpow_k, mul_pow]; ring
      _ ≤ μ * Real.exp (μ * x) * Real.exp (-μ * x) := by gcongr
      _ = μ := by rw [mul_assoc, hexp_mul, mul_one]
  · rw [erlangPDF_of_nonpos (not_lt.1 hx)]; exact hμ.le

private theorem integrable_erlangPDF {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (erlangPDF k μ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  exact (TauCeti.Probability.integrable_gammaPDFReal hkpos hμ).congr
    (erlangPDF_ae_eq_gammaPDFReal hk μ).symm

private theorem measurable_erlangPDF (k : ℕ) (μ : ℝ) :
    Measurable (erlangPDF k μ) := by
  unfold erlangPDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem continuousOn_twoErlangSumPDF (k₁ : ℕ) (μ₁ : ℝ) (k₂ : ℕ) (μ₂ : ℝ) :
    ContinuousOn (twoErlangSumPDF k₁ μ₁ k₂ μ₂) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun t ↦
      twoErlangBranchPDF k₁ μ₁ k₂ μ₂ t + twoErlangBranchPDF k₂ μ₂ k₁ μ₁ t) ?_ ?_
  · unfold twoErlangBranchPDF
    fun_prop
  · intro t ht
    exact twoErlangSumPDF_of_pos ht

/-- The closed-form cumulative distribution `twoErlangSumCDF k₁ μ₁ k₂ μ₂ t` equals the
cumulative distribution function of the convolution
`ProbabilityTheory.gammaMeasure k₁ μ₁ ∗ ProbabilityTheory.gammaMeasure k₂ μ₂`. -/
theorem twoErlangSumCDF_eq_cdf_conv {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) (t : ℝ) :
    twoErlangSumCDF k₁ μ₁ k₂ μ₂ t =
      cdf (gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂) t := by
  have : Nonempty (Fin k₁ ⊕ Fin k₂) :=
    Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁⟩ |> Nonempty.intro
  have hsub1 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hsub2 : μ₁ - μ₂ ≠ 0 := sub_ne_zero.2 hne
  rw [← hypoexponentialMeasure_twoErlangRates hk₁ hk₂ hμ₁ hμ₂,
    TauCeti.Probability.cdf_hypoexponentialMeasure_eq_sum_regularizedGamma
      (twoErlangRates_pos k₁ k₂ hμ₁ hμ₂),
    image_twoErlangRates hk₁ hk₂, Finset.sum_pair hne,
    card_filter_twoErlangRates_left hne, card_filter_twoErlangRates_right hne,
    twoErlangSumCDF_def]
  congr 1
  · rw [twoErlangBranchCDF_def, Finset.mul_sum (s := Finset.Icc 1 k₁)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjsub : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1).symm
    have hfac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hypoexponentialCoeff_twoErlangRates_left hk₂ hne hj, TauCeti.regularizedGamma_eq_div,
      hjsub, Real.Gamma_nat_eq_factorial, mul_comm μ₁ t]; field_simp
  · rw [twoErlangBranchCDF_def, Finset.mul_sum (s := Finset.Icc 1 k₂)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjsub : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1).symm
    have hfac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hypoexponentialCoeff_twoErlangRates_right hk₁ hne hj,
      TauCeti.regularizedGamma_eq_div, hjsub, Real.Gamma_nat_eq_factorial, mul_comm μ₂ t]
    field_simp

/-- For `0 ≤ t`, `twoErlangSumCDF k₁ μ₁ k₂ μ₂ t` equals the integral of `twoErlangSumPDF`
over `0..t`. -/
theorem twoErlangSumCDF_eq_integral {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ t : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) (ht : 0 ≤ t) :
    twoErlangSumCDF k₁ μ₁ k₂ μ₂ t = ∫ x in (0 : ℝ)..t, twoErlangSumPDF k₁ μ₁ k₂ μ₂ x := by
  have : Nonempty (Fin k₁ ⊕ Fin k₂) :=
    Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁⟩ |> Nonempty.intro
  have hr := twoErlangRates_pos k₁ k₂ hμ₁ hμ₂
  let pdf := TauCeti.Probability.hypoexponentialPDFReal (twoErlangRates k₁ k₂ μ₁ μ₂)
  rw [twoErlangSumCDF_eq_cdf_conv hk₁ hk₂ hμ₁ hμ₂ hne,
    ← hypoexponentialMeasure_twoErlangRates hk₁ hk₂ hμ₁ hμ₂,
    TauCeti.Probability.cdf_hypoexponentialMeasure_eq_integral hr]
  have hint : Integrable pdf := by
    refine ⟨(TauCeti.Probability.measurable_hypoexponentialPDFReal _).aestronglyMeasurable, ?_⟩
    have heq : (fun x ↦ ‖pdf x‖ₑ) =
        TauCeti.Probability.hypoexponentialPDF (twoErlangRates k₁ k₂ μ₁ μ₂) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ x),
        TauCeti.Probability.hypoexponentialPDF_eq_ofReal]
    rw [hasFiniteIntegral_def, heq, TauCeti.Probability.lintegral_hypoexponentialPDF_eq_one hr]
    exact ENNReal.one_lt_top
  rw [setIntegral_Iic_eq_Ioc hint (Filter.Eventually.of_forall fun x hx ↦
      TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hx) ht,
    ← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_congr fun x _ ↦
    hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne x

/-- The convolution of `ProbabilityTheory.gammaMeasure k₁ μ₁` and
`ProbabilityTheory.gammaMeasure k₂ μ₂` has Lebesgue density `twoErlangSumPDF k₁ μ₁ k₂ μ₂`
for distinct positive rates `μ₁ ≠ μ₂`. -/
theorem conv_gammaMeasure_eq_withDensity_twoErlangSumPDF {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) :
    gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂ =
      volume.withDensity fun t ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ t) := by
  have : Nonempty (Fin k₁ ⊕ Fin k₂) :=
    Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁⟩ |> Nonempty.intro
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₂)
  have : IsProbabilityMeasure (gammaMeasure (k₁ : ℝ) μ₁) :=
    isProbabilityMeasure_gammaMeasure hk₁pos hμ₁
  have : IsProbabilityMeasure (gammaMeasure (k₂ : ℝ) μ₂) :=
    isProbabilityMeasure_gammaMeasure hk₂pos hμ₂
  have hr := twoErlangRates_pos k₁ k₂ hμ₁ hμ₂
  have hcongr : (fun t ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ t)) =
      TauCeti.Probability.hypoexponentialPDF (twoErlangRates k₁ k₂ μ₁ μ₂) := by
    ext s
    rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
      hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne s]
  have : IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ t)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcongr,
        TauCeti.Probability.lintegral_hypoexponentialPDF_eq_one hr]⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [← twoErlangSumCDF_eq_cdf_conv hk₁ hk₂ hμ₁ hμ₂ hne t, cdf_eq_real, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · have hnonneg : ∀ x, 0 ≤ twoErlangSumPDF k₁ μ₁ k₂ μ₂ x := fun x ↦ by
      rw [← hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne x]
      exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ x
    have hmeas : Measurable (twoErlangSumPDF k₁ μ₁ k₂ μ₂) := by
      have heq : twoErlangSumPDF k₁ μ₁ k₂ μ₂ =
          TauCeti.Probability.hypoexponentialPDFReal (twoErlangRates k₁ k₂ μ₁ μ₂) :=
        funext fun x ↦ (hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne x).symm
      rw [heq]
      exact TauCeti.Probability.measurable_hypoexponentialPDFReal _
    have hint : Integrable (twoErlangSumPDF k₁ μ₁ k₂ μ₂) := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      have heq : (fun x ↦ ‖twoErlangSumPDF k₁ μ₁ k₂ μ₂ x‖ₑ) =
          TauCeti.Probability.hypoexponentialPDF (twoErlangRates k₁ k₂ μ₁ μ₂) := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg x), ← hcongr]
      rw [hasFiniteIntegral_def, heq, TauCeti.Probability.lintegral_hypoexponentialPDF_eq_one hr]
      exact ENNReal.one_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Filter.Eventually.of_forall hnonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦ hnonneg x),
      setIntegral_Iic_eq_Ioc hint (Filter.Eventually.of_forall fun x hx ↦
        twoErlangSumPDF_of_nonpos hx) ht,
      ← intervalIntegral.integral_of_le ht,
      ← twoErlangSumCDF_eq_integral hk₁ hk₂ hμ₁ hμ₂ hne ht]
  · have ht' : t ≤ 0 := (not_le.1 ht).le
    have hzero : ∫⁻ x in Iic t, ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ x) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [twoErlangSumPDF_of_nonpos (hx.trans ht'), ENNReal.ofReal_zero], lintegral_zero]
    rw [hzero, ENNReal.toReal_zero, twoErlangSumCDF_of_nonpos hμ₁.le hμ₂.le ht']

/-- For distinct positive rates `μ₁ ≠ μ₂` and `t > 0`, `twoErlangSumPDF k₁ μ₁ k₂ μ₂ t` equals
the convolution integral `∫ x in (0 : ℝ)..t, erlangPDF k₁ μ₁ x * erlangPDF k₂ μ₂ (t - x)`. -/
theorem twoErlangSumPDF_eq_convolution {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ t : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂) (ht : 0 < t) :
    twoErlangSumPDF k₁ μ₁ k₂ μ₂ t =
      ∫ x in (0 : ℝ)..t, erlangPDF k₁ μ₁ x * erlangPDF k₂ μ₂ (t - x) := by
  have : Nonempty (Fin k₁ ⊕ Fin k₂) :=
    Sum.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁⟩ |> Nonempty.intro
  have hr := twoErlangRates_pos k₁ k₂ hμ₁ hμ₂
  have hconv_exists : ∀ s : ℝ,
      ConvolutionExistsAt (erlangPDF k₁ μ₁) (erlangPDF k₂ μ₂) s
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
    intro s
    refine ((integrable_erlangPDF hk₂ hμ₂).comp_sub_left s |>.const_mul μ₁).mono'
      ((measurable_erlangPDF k₁ μ₁).mul ((measurable_erlangPDF k₂ μ₂).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (erlangPDF_nonneg hμ₁.le x), abs_of_nonneg (erlangPDF_nonneg hμ₂.le (s - x))]
    exact mul_le_mul_of_nonneg_right (erlangPDF_le_rate hk₁ hμ₁ x) (erlangPDF_nonneg hμ₂.le _)
  have hwd1 : gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂ =
      volume.withDensity (fun s ↦ ENNReal.ofReal
        ((erlangPDF k₁ μ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF k₂ μ₂) s)) := by
    have hgamma_wd : ∀ (k : ℕ) (hk : 1 ≤ k) (μ : ℝ),
        gammaMeasure (k : ℝ) μ = volume.withDensity (fun x ↦ ENNReal.ofReal (erlangPDF k μ x)) := by
      intro k hk μ
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
      exact withDensity_congr_ae
        ((erlangPDF_ae_eq_gammaPDFReal hk μ).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hgamma_wd k₁ hk₁ μ₁, hgamma_wd k₂ hk₂ μ₂]
    exact MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
      (measurable_erlangPDF k₁ μ₁) (measurable_erlangPDF k₂ μ₂)
      (erlangPDF_nonneg hμ₁.le) (erlangPDF_nonneg hμ₂.le) (Filter.Eventually.of_forall hconv_exists)
  have hwd2 := conv_gammaMeasure_eq_withDensity_twoErlangSumPDF hk₁ hk₂ hμ₁ hμ₂ hne
  have hcongr : (fun s ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ s)) =
      TauCeti.Probability.hypoexponentialPDF (twoErlangRates k₁ k₂ μ₁ μ₂) := by
    ext s
    rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
      hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne s]
  have hlt : ∫⁻ s, ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ s) ≠ ∞ := by
    rw [hcongr, TauCeti.Probability.lintegral_hypoexponentialPDF_eq_one hr]
    exact ENNReal.one_ne_top
  have haemeas₁ : AEMeasurable (fun s ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ s)) volume :=
    hcongr ▸ (TauCeti.Probability.measurable_hypoexponentialPDF _).aemeasurable
  have haemeas₂ : AEMeasurable (fun s ↦ ENNReal.ofReal
      ((erlangPDF k₁ μ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF k₂ μ₂) s)) volume :=
    ((measurable_erlangPDF k₁ μ₁).aestronglyMeasurable.convolution
      (ContinuousLinearMap.mul ℝ ℝ)
      (measurable_erlangPDF k₂ μ₂).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hae_enn := (withDensity_eq_iff haemeas₁ haemeas₂ hlt).1 (hwd2.symm.trans hwd1)
  have hae : twoErlangSumPDF k₁ μ₁ k₂ μ₂ =ᵐ[volume]
      (erlangPDF k₁ μ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF k₂ μ₂) := by
    filter_upwards [hae_enn] with s hs
    have hnonneg1 : 0 ≤ twoErlangSumPDF k₁ μ₁ k₂ μ₂ s := by
      rw [← hypoexponentialPDFReal_twoErlangRates_eq hk₁ hk₂ hμ₁ hμ₂ hne s]
      exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ s
    have hnonneg2 :
        0 ≤ (erlangPDF k₁ μ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF k₂ μ₂) s :=
      integral_nonneg fun x ↦
        mul_nonneg (erlangPDF_nonneg hμ₁.le x) (erlangPDF_nonneg hμ₂.le (s - x))
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).1 hs
  have hconv_eq : ∀ s : ℝ, 0 < s →
      (erlangPDF k₁ μ₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] erlangPDF k₂ μ₂) s =
        ∫ x in (0 : ℝ)..s, erlangPDF k₁ μ₁ x * erlangPDF k₂ μ₂ (s - x) := by
    intro s hs
    rw [convolution_def, intervalIntegral.integral_of_le hs.le,
      ← integral_indicator measurableSet_Ioc]
    simp_rw [ContinuousLinearMap.mul_apply']
    congr 1; ext x
    by_cases hx : x ∈ Ioc 0 s
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rcases not_and_or.1 hx with hx0 | hxs
      · simp [erlangPDF_of_nonpos (not_lt.1 hx0)]
      · simp [erlangPDF_of_nonpos (sub_nonpos.2 (not_le.1 hxs).le)]
  let coeff : ℕ → ℝ := fun m ↦
    μ₁ ^ k₁ / ((k₁ - 1).factorial : ℝ) * (μ₂ ^ k₂ / ((k₂ - 1).factorial : ℝ)) *
      ((k₂ - 1).choose m : ℝ) * (-1 : ℝ) ^ (k₂ - 1 - m)
  let baseInt : ℕ → ℝ → ℝ := fun m s ↦
    ∫ x in (0 : ℝ)..s,
      x ^ (k₁ - 1) * Real.exp (-μ₁ * x) * (x ^ (k₂ - 1 - m) * Real.exp (μ₂ * x))
  let smoothConv : ℝ → ℝ := fun s ↦
    ∫ x in (0 : ℝ)..s,
      (μ₁ ^ k₁ * x ^ (k₁ - 1) / ((k₁ - 1).factorial : ℝ) * Real.exp (-μ₁ * x)) *
        (μ₂ ^ k₂ * (s - x) ^ (k₂ - 1) / ((k₂ - 1).factorial : ℝ) * Real.exp (-μ₂ * (s - x)))
  have hsplit : ∀ s : ℝ, smoothConv s =
      ∑ m ∈ Finset.range k₂, coeff m * (s ^ m * Real.exp (-μ₂ * s)) * baseInt m s := by
    intro s
    have hk2 : k₂ - 1 + 1 = k₂ := Nat.sub_add_cancel hk₂
    dsimp only [smoothConv]
    have hterm : ∀ x : ℝ,
        (μ₁ ^ k₁ * x ^ (k₁ - 1) / ((k₁ - 1).factorial : ℝ) * Real.exp (-μ₁ * x)) *
          (μ₂ ^ k₂ * (s - x) ^ (k₂ - 1) / ((k₂ - 1).factorial : ℝ) *
            Real.exp (-μ₂ * (s - x))) =
        ∑ m ∈ Finset.range k₂,
          (coeff m * (s ^ m * Real.exp (-μ₂ * s))) *
            (x ^ (k₁ - 1) * Real.exp (-μ₁ * x) * (x ^ (k₂ - 1 - m) * Real.exp (μ₂ * x))) := by
      intro x
      rw [sub_eq_add_neg, add_pow, hk2,
        show -μ₂ * (s + -x) = -μ₂ * s + μ₂ * x by ring, Real.exp_add]
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, coeff]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [neg_pow]; ring
    simp_rw [hterm]
    suffices hsum : ∀ S : Finset ℕ,
        (∫ x in (0 : ℝ)..s, ∑ m ∈ S, (coeff m * (s ^ m * Real.exp (-μ₂ * s))) *
          (x ^ (k₁ - 1) * Real.exp (-μ₁ * x) * (x ^ (k₂ - 1 - m) * Real.exp (μ₂ * x)))) =
        ∑ m ∈ S, coeff m * (s ^ m * Real.exp (-μ₂ * s)) * baseInt m s from hsum _
    intro S
    refine Finset.induction_on S (by simp) fun a S ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 s)
      ((by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable 0 s),
      intervalIntegral.integral_const_mul, ih]
  have hsmooth_cont : Continuous smoothConv := by
    rw [show smoothConv = fun s ↦ ∑ m ∈ Finset.range k₂,
      coeff m * (s ^ m * Real.exp (-μ₂ * s)) * baseInt m s from funext hsplit]
    suffices hcont : ∀ S : Finset ℕ,
        Continuous fun s ↦ ∑ m ∈ S, coeff m * (s ^ m * Real.exp (-μ₂ * s)) * baseInt m s from
      hcont _
    intro S
    refine Finset.induction_on S (by simp only [Finset.sum_empty]; exact continuous_const)
      fun a S ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (Continuous.mul (by fun_prop) (intervalIntegral.continuous_primitive
      (fun u v ↦ (by fun_prop : Continuous fun x : ℝ ↦ _).intervalIntegrable u v) 0)) ih
  have hsmooth_eq : ∀ s : ℝ, 0 < s →
      (∫ x in (0 : ℝ)..s, erlangPDF k₁ μ₁ x * erlangPDF k₂ μ₂ (s - x)) = smoothConv s := by
    intro s hs
    dsimp only [smoothConv]
    rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(volume : Measure ℝ).ae_ne s] with x hne_s hx
    rw [erlangPDF_of_pos hx.1, erlangPDF_of_pos (sub_pos.2 (lt_of_le_of_ne hx.2 hne_s))]
  have hae_Ioi : (twoErlangSumPDF k₁ μ₁ k₂ μ₂) =ᵐ[volume.restrict (Ioi 0)] smoothConv := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with s hs_ae hs_pos
    rw [hs_ae, hconv_eq s hs_pos, hsmooth_eq s hs_pos]
  rw [MeasureTheory.Measure.eqOn_open_of_ae_eq hae_Ioi isOpen_Ioi
    (continuousOn_twoErlangSumPDF k₁ μ₁ k₂ μ₂) hsmooth_cont.continuousOn ht, hsmooth_eq t ht]

private theorem measureReal_le_of_hasLaw_gammaMeasure_conv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {Y₁ Y₂ : Ω → ℝ}
    (hZ : HasLaw (Y₁ + Y₂) (gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂) P) (t : ℝ) :
    P.real {ω | Y₁ ω + Y₂ ω ≤ t} =
      cdf (gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂) t := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₂)
  have : IsProbabilityMeasure (gammaMeasure (k₁ : ℝ) μ₁) :=
    isProbabilityMeasure_gammaMeasure hk₁pos hμ₁
  have : IsProbabilityMeasure (gammaMeasure (k₂ : ℝ) μ₂) :=
    isProbabilityMeasure_gammaMeasure hk₂pos hμ₂
  have hmap : P ((Y₁ + Y₂) ⁻¹' Iic t) =
      (gammaMeasure (k₁ : ℝ) μ₁ ∗ gammaMeasure (k₂ : ℝ) μ₂) (Iic t) := by
    rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
  change P.real ((Y₁ + Y₂) ⁻¹' Iic t) = _
  rw [measureReal_def, hmap, ← measureReal_def, ← cdf_eq_real]

/-- The sum `Y₁ + Y₂` of two independent Erlang random variables `Y₁ ~ Erl(k₁, μ₁)` and
`Y₂ ~ Erl(k₂, μ₂)` with distinct positive rates `μ₁ ≠ μ₂` has Lebesgue density
`twoErlangSumPDF k₁ μ₁ k₂ μ₂`. -/
theorem hasLaw_add_erlang {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hne : μ₁ ≠ μ₂) {Y₁ Y₂ : Ω → ℝ} (hindep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gammaMeasure (k₁ : ℝ) μ₁) P)
    (hY₂ : HasLaw Y₂ (gammaMeasure (k₂ : ℝ) μ₂) P) :
    HasLaw (fun ω ↦ Y₁ ω + Y₂ ω)
      (volume.withDensity fun t ↦ ENNReal.ofReal (twoErlangSumPDF k₁ μ₁ k₂ μ₂ t)) P := by
  rw [← conv_gammaMeasure_eq_withDensity_twoErlangSumPDF hk₁ hk₂ hμ₁ hμ₂ hne]
  exact hindep.hasLaw_add hY₁ hY₂

/-- For independent Erlang random variables `Y₁ ~ Erl(k₁, μ₁)` and `Y₂ ~ Erl(k₂, μ₂)` with
distinct positive rates `μ₁ ≠ μ₂`,
`P.real {ω | Y₁ ω + Y₂ ω ≤ t} = twoErlangSumCDF k₁ μ₁ k₂ μ₂ t`. -/
theorem measureReal_add_le_twoErlangSumCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hne : μ₁ ≠ μ₂) {Y₁ Y₂ : Ω → ℝ} (hindep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (gammaMeasure (k₁ : ℝ) μ₁) P)
    (hY₂ : HasLaw Y₂ (gammaMeasure (k₂ : ℝ) μ₂) P) (t : ℝ) :
    P.real {ω | Y₁ ω + Y₂ ω ≤ t} = twoErlangSumCDF k₁ μ₁ k₂ μ₂ t := by
  rw [measureReal_le_of_hasLaw_gammaMeasure_conv hk₁ hk₂ hμ₁ hμ₂ (hindep.hasLaw_add hY₁ hY₂) t,
    ← twoErlangSumCDF_eq_cdf_conv hk₁ hk₂ hμ₁ hμ₂ hne t]

/-- Combined probability-space law for `Z = ∑ i, X₁ i + ∑ j, X₂ j`, where `X₁` and `X₂` are
families of i.i.d. exponential random variables with distinct positive rates `μ₁ ≠ μ₂`. -/
theorem measureReal_sum_iid_exp_add_le_twoErlangSumCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂)
    {X₁ : Fin k₁ → Ω → ℝ} {X₂ : Fin k₂ → Ω → ℝ}
    (hindep₁ : iIndepFun X₁ P) (hX₁ : ∀ i, HasLaw (X₁ i) (expMeasure μ₁) P)
    (hindep₂ : iIndepFun X₂ P) (hX₂ : ∀ j, HasLaw (X₂ j) (expMeasure μ₂) P)
    (hindep_pair : IndepFun (fun ω ↦ ∑ i, X₁ i ω) (fun ω ↦ ∑ j, X₂ j ω) P) (t : ℝ) :
    P.real {ω | (∑ i, X₁ i ω) + (∑ j, X₂ j ω) ≤ t} = twoErlangSumCDF k₁ μ₁ k₂ μ₂ t :=
  measureReal_add_le_twoErlangSumCDF hk₁ hk₂ hμ₁ hμ₂ hne hindep_pair
    (hasLaw_sum_iid_exp_gammaMeasure hk₁ hμ₁ hindep₁ hX₁)
    (hasLaw_sum_iid_exp_gammaMeasure hk₂ hμ₂ hindep₂ hX₂) t

/-! ### Strategy II: HARQ-RR Outage Probabilities -/

/-- Single-link HARQ-RR outage probability after `k₁` transmissions over a Rayleigh fading
channel with average SNR `Γ`, channel gain variance `δsq`, and target rate `R`. -/
noncomputable def harqRRSingleLinkOutage (k₁ : ℕ) (Γ δsq R : ℝ) : ℝ :=
  erlangCDF k₁ (1 / (Γ * δsq)) (2 ^ R - 1)

/-- Defining formula for `harqRRSingleLinkOutage`. -/
theorem harqRRSingleLinkOutage_def (k₁ : ℕ) (Γ δsq R : ℝ) :
    harqRRSingleLinkOutage k₁ Γ δsq R = erlangCDF k₁ (1 / (Γ * δsq)) (2 ^ R - 1) := by
  unfold harqRRSingleLinkOutage; rfl

/-- Characterization of `harqRRSingleLinkOutage` via `ProbabilityTheory.cdf` of
`ProbabilityTheory.gammaMeasure`. -/
theorem harqRRSingleLinkOutage_eq_cdf_gammaMeasure {k₁ : ℕ} (hk₁ : 1 ≤ k₁)
    {Γ δsq : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (R : ℝ) :
    harqRRSingleLinkOutage k₁ Γ δsq R =
      cdf (gammaMeasure (k₁ : ℝ) (1 / (Γ * δsq))) (2 ^ R - 1) :=
  erlangCDF_eq_cdf_gammaMeasure hk₁ (one_div_pos.2 (mul_pos hΓ hδ)) (2 ^ R - 1)

private theorem hasLaw_sum_scaled_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {Γ δsq : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq)
    {g : Fin k → Ω → ℝ} (hindep : iIndepFun g P)
    (hg : ∀ i, HasLaw (g i) (expMeasure (1 / δsq)) P) :
    HasLaw (fun ω ↦ ∑ i, Γ * g i ω) (gammaMeasure (k : ℝ) (1 / (Γ * δsq))) P := by
  have hscaled : ∀ i, HasLaw (fun ω ↦ Γ * g i ω) (expMeasure (1 / (Γ * δsq))) P := by
    intro i
    have hmap : HasLaw (fun ω ↦ Γ * g i ω) ((expMeasure (1 / δsq)).map (Γ * ·)) P :=
      HasLaw.fun_comp ⟨(measurable_const.mul measurable_id).aemeasurable, rfl⟩ (hg i)
    rw [TauCeti.Probability.expMeasure_map_const_mul hΓ] at hmap
    rwa [show (1 / δsq) / Γ = 1 / (Γ * δsq) by field_simp] at hmap
  exact hasLaw_sum_iid_exp_gammaMeasure hk (one_div_pos.2 (mul_pos hΓ hδ))
    (hindep.comp (fun _ x ↦ Γ * x) fun _ ↦ measurable_const.mul measurable_id) hscaled

private theorem ae_logb_add_sum_le_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) {Γ₁ Γ₂ δ₁ δ₂ R : ℝ} (hΓ₁ : 0 < Γ₁) (hΓ₂ : 0 < Γ₂)
    {g₁ : Fin k₁ → Ω → ℝ} {g₂ : Fin k₂ → Ω → ℝ}
    (hg₁ : ∀ i, HasLaw (g₁ i) (expMeasure (1 / δ₁)) P)
    (hg₂ : ∀ j, HasLaw (g₂ j) (expMeasure (1 / δ₂)) P) :
    {ω | Real.logb 2 (1 + ∑ i, Γ₁ * g₁ i ω + ∑ j, Γ₂ * g₂ j ω) ≤ R} =ᵐ[P]
      {ω | (∑ i, Γ₁ * g₁ i ω) + (∑ j, Γ₂ * g₂ j ω) ≤ (2 : ℝ) ^ R - 1} := by
  have : Nonempty (Fin k₁) := Fin.pos_iff_nonempty.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  filter_upwards [Filter.eventually_all.2 fun i ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hg₁ i),
    Filter.eventually_all.2 fun j ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hg₂ j)] with ω hω₁ hω₂
  have hpos₁ : 0 < ∑ i, Γ₁ * g₁ i ω :=
    Finset.sum_pos (fun i _ ↦ mul_pos hΓ₁ (hω₁ i)) Finset.univ_nonempty
  have hnonneg₂ : 0 ≤ ∑ j, Γ₂ * g₂ j ω :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg hΓ₂.le (hω₂ j).le
  have h1pos : 0 < 1 + ∑ i, Γ₁ * g₁ i ω + ∑ j, Γ₂ * g₂ j ω := by linarith
  rw [Real.logb_le_iff_le_rpow (by norm_num) h1pos]
  constructor <;> intro h <;> linarith

/-- Single-link HARQ-RR outage probability equals the probability that the accumulated SNR
`∑ i, Γ * g i` over `k₁` i.i.d. Rayleigh fading blocks fails to support rate `R`. -/
theorem harqRRSingleLinkOutage_eq_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq)
    {g : Fin k₁ → Ω → ℝ} (hindep : iIndepFun g P)
    (hg : ∀ i, HasLaw (g i) (expMeasure (1 / δsq)) P) :
    P.real {ω | Real.logb 2 (1 + ∑ i, Γ * g i ω) ≤ R} =
      harqRRSingleLinkOutage k₁ Γ δsq R := by
  have hae := ae_logb_add_sum_le_iff (k₂ := 0) (δ₂ := δsq) (R := R) (g₂ := fun _ _ ↦ 0)
    hk₁ hΓ hΓ hg fun j ↦ Fin.elim0 j
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hae
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hrate : 0 < 1 / (Γ * δsq) := one_div_pos.2 (mul_pos hΓ hδ)
  rw [measureReal_congr hae,
    TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure hk₁pos hrate
      (hasLaw_sum_scaled_exp hk₁ hΓ hδ hindep hg),
    ← TauCeti.Probability.cdf_gammaMeasure_eq hk₁pos hrate,
    ← harqRRSingleLinkOutage_eq_cdf_gammaMeasure hk₁ hΓ hδ R]

/-- For a single transmission `k₁ = 1`, `harqRRSingleLinkOutage` reduces to the single-transmission
Rayleigh outage probability `rayleighOutageProb`. -/
theorem harqRRSingleLinkOutage_one {Γ δsq R : ℝ} (hΓ : 0 < Γ) (hδ : 0 < δsq) (hR : 0 ≤ R) :
    harqRRSingleLinkOutage 1 Γ δsq R = rayleighOutageProb Γ δsq R := by
  have hx : 0 ≤ (2 ^ R - 1) * (1 / (Γ * δsq)) :=
    mul_nonneg (sub_nonneg.2 (Real.one_le_rpow (by norm_num) hR))
      (one_div_nonneg.2 (mul_pos hΓ hδ).le)
  rw [harqRRSingleLinkOutage_def, erlangCDF_def, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, TauCeti.lowerIncompleteGamma_one hx, rayleighOutageProb_def]
  congr 2; ring

/-- Combined source-relay HARQ-RR outage probability after `k₁` source transmissions and `k₂`
relay transmissions over independent Rayleigh fading links with average SNRs `Γsd, Γrd`,
channel variances `δsdSq, δrdSq`, and target rate `R`. -/
noncomputable def harqRRTwoLinkOutage (k₁ : ℕ) (Γsd δsdSq : ℝ) (k₂ : ℕ) (Γrd δrdSq R : ℝ) : ℝ :=
  twoErlangSumCDF k₁ (1 / (Γsd * δsdSq)) k₂ (1 / (Γrd * δrdSq)) (2 ^ R - 1)

/-- Defining formula for `harqRRTwoLinkOutage`. -/
theorem harqRRTwoLinkOutage_def (k₁ : ℕ) (Γsd δsdSq : ℝ) (k₂ : ℕ) (Γrd δrdSq R : ℝ) :
    harqRRTwoLinkOutage k₁ Γsd δsdSq k₂ Γrd δrdSq R =
      twoErlangSumCDF k₁ (1 / (Γsd * δsdSq)) k₂ (1 / (Γrd * δrdSq)) (2 ^ R - 1) := by
  unfold harqRRTwoLinkOutage; rfl

/-- Characterization of `harqRRTwoLinkOutage` via `ProbabilityTheory.cdf` of the convolution
of two gamma measures. -/
theorem harqRRTwoLinkOutage_eq_cdf_conv {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq : ℝ} (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq) (R : ℝ) :
    harqRRTwoLinkOutage k₁ Γsd δsdSq k₂ Γrd δrdSq R =
      cdf (gammaMeasure (k₁ : ℝ) (1 / (Γsd * δsdSq)) ∗
        gammaMeasure (k₂ : ℝ) (1 / (Γrd * δrdSq))) (2 ^ R - 1) :=
  twoErlangSumCDF_eq_cdf_conv hk₁ hk₂ (one_div_pos.2 (mul_pos hΓsd hδsd))
    (one_div_pos.2 (mul_pos hΓrd hδrd)) (by rwa [one_div, one_div, ne_eq, inv_inj]) (2 ^ R - 1)

/-- Combined source-relay HARQ-RR outage probability equals the probability that the sum of
accumulated source and relay SNRs fails to support rate `R`. -/
theorem harqRRTwoLinkOutage_eq_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Γsd δsdSq Γrd δrdSq R : ℝ} (hΓsd : 0 < Γsd) (hδsd : 0 < δsdSq)
    (hΓrd : 0 < Γrd) (hδrd : 0 < δrdSq) (hne : Γsd * δsdSq ≠ Γrd * δrdSq)
    {gsd : Fin k₁ → Ω → ℝ} {grd : Fin k₂ → Ω → ℝ}
    (hsd_indep : iIndepFun gsd P) (hsd_law : ∀ i, HasLaw (gsd i) (expMeasure (1 / δsdSq)) P)
    (hrd_indep : iIndepFun grd P) (hrd_law : ∀ j, HasLaw (grd j) (expMeasure (1 / δrdSq)) P)
    (hindep_pair : IndepFun (fun ω ↦ ∑ i, Γsd * gsd i ω) (fun ω ↦ ∑ j, Γrd * grd j ω) P) :
    P.real {ω | Real.logb 2 (1 + ∑ i, Γsd * gsd i ω + ∑ j, Γrd * grd j ω) ≤ R} =
      harqRRTwoLinkOutage k₁ Γsd δsdSq k₂ Γrd δrdSq R := by
  rw [measureReal_congr (ae_logb_add_sum_le_iff hk₁ hΓsd hΓrd hsd_law hrd_law),
    harqRRTwoLinkOutage_def]
  exact measureReal_add_le_twoErlangSumCDF hk₁ hk₂
    (one_div_pos.2 (mul_pos hΓsd hδsd)) (one_div_pos.2 (mul_pos hΓrd hδrd))
    (by rwa [one_div, one_div, ne_eq, inv_inj])
    hindep_pair (hasLaw_sum_scaled_exp hk₁ hΓsd hδsd hsd_indep hsd_law)
    (hasLaw_sum_scaled_exp hk₂ hΓrd hδrd hrd_indep hrd_law) ((2 : ℝ) ^ R - 1)

/-- Symmetric-channel specialization of `harqRRSingleLinkOutage` with common transmit power `P`,
noise variance `N`, and channel parameter `1 / δsq`. -/
theorem harqRRSingleLinkOutage_symmetric (k₁ : ℕ) {P N δsq : ℝ}
    (hP : 0 < P) (hN : 0 < N) (hδ : 0 < δsq) (R : ℝ) :
    harqRRSingleLinkOutage k₁ (P / N) δsq R =
      ((k₁ - 1).factorial : ℝ)⁻¹ *
        TauCeti.lowerIncompleteGamma (k₁ : ℝ) (N * (2 ^ R - 1) / (P * δsq)) := by
  rw [harqRRSingleLinkOutage_def, erlangCDF_def]; congr 2; field_simp

/-- Convolution of two gamma measures with equal rate `μ > 0` has cumulative distribution
`erlangCDF (k₁ + k₂) μ`. -/
theorem cdf_gammaMeasure_conv_same_rate {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    cdf (gammaMeasure (k₁ : ℝ) μ ∗ gammaMeasure (k₂ : ℝ) μ) t =
      erlangCDF (k₁ + k₂) μ t := by
  have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₁)
  have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₂)
  rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure hk₁pos hk₂pos hμ,
    ← Nat.cast_add, ← erlangCDF_eq_cdf_gammaMeasure (Nat.le_add_right_of_le hk₁) hμ t]

/-- Symmetric-channel specialization of the combined source-relay HARQ-RR outage probability
with common transmit power `P`, noise variance `N`, and channel parameter `1 / δsq`. -/
theorem harqRRTwoLinkOutage_symmetric_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {Ptx N δsq R : ℝ} (hPtx : 0 < Ptx) (hN : 0 < N) (hδ : 0 < δsq)
    {gsd : Fin k₁ → Ω → ℝ} {grd : Fin k₂ → Ω → ℝ}
    (hsd_indep : iIndepFun gsd P) (hsd_law : ∀ i, HasLaw (gsd i) (expMeasure (1 / δsq)) P)
    (hrd_indep : iIndepFun grd P) (hrd_law : ∀ j, HasLaw (grd j) (expMeasure (1 / δsq)) P)
    (hindep_pair : IndepFun (fun ω ↦ ∑ i, (Ptx / N) * gsd i ω)
      (fun ω ↦ ∑ j, (Ptx / N) * grd j ω) P) :
    P.real {ω | Real.logb 2 (1 + ∑ i, (Ptx / N) * gsd i ω + ∑ j, (Ptx / N) * grd j ω) ≤ R} =
      ((k₁ + k₂ - 1).factorial : ℝ)⁻¹ *
        TauCeti.lowerIncompleteGamma ((k₁ + k₂ : ℕ) : ℝ) (N * (2 ^ R - 1) / (Ptx * δsq)) := by
  have hΓ : 0 < Ptx / N := div_pos hPtx hN
  have hrate : 0 < 1 / ((Ptx / N) * δsq) := one_div_pos.2 (mul_pos hΓ hδ)
  rw [measureReal_congr (ae_logb_add_sum_le_iff hk₁ hΓ hΓ hsd_law hrd_law),
    measureReal_le_of_hasLaw_gammaMeasure_conv hk₁ hk₂ hrate hrate
      (hindep_pair.hasLaw_add (hasLaw_sum_scaled_exp hk₁ hΓ hδ hsd_indep hsd_law)
        (hasLaw_sum_scaled_exp hk₂ hΓ hδ hrd_indep hrd_law)) ((2 : ℝ) ^ R - 1),
    cdf_gammaMeasure_conv_same_rate hk₁ hk₂ hrate ((2 : ℝ) ^ R - 1), erlangCDF_def]
  congr 2; field_simp

end Papers.arxiv_2304_13503
