/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_06148.Distributions

import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Single-Factor Default Model and Vasicek–Binomial Mixture

Formalizes the Gaussian single-factor log-return model, asset-correlation variance and
covariance identities, single-obligor default probability, multi-obligor default count
distribution (`\eqref{bin_dist_s}`, `\eqref{dist_bin_s1}`, `\eqref{main_ineq}`), Vasicek
mixture representation, and cumulative distribution properties of $\tilde{F}_{a,b,\varrho}$
(`\eqref{dist_f}`) from Section 2.2 of Andrius Grigutis, *Probabilistic Overview of
Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche*
(`arXiv:2303.06148v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_06148.logReturn_factor_hasLaw`,
  `Papers.arxiv_2303_06148.standardizedFactor_algebra`,
  `Papers.arxiv_2303_06148.standardizedFactor_variance_eq_one`,
  `Papers.arxiv_2303_06148.standardizedFactor_cov_systematic`:
  Gaussian law, algebraic standardization, unit variance, and systematic-factor covariance
  of the single-factor log-return model (`\eqref{log_r_rand}`, `\eqref{rho}`).
- `Papers.arxiv_2303_06148.defaultIndicator_prob`,
  `Papers.arxiv_2303_06148.defaultCount`,
  `Papers.arxiv_2303_06148.defaultCount_prob_eq`,
  `Papers.arxiv_2303_06148.defaultCount_prob_le`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_integral_vasicekMeasure`:
  single-obligor default probability (`\eqref{D}`), portfolio default count PMF and CDF
  (`\eqref{bin_dist_s}`, `\eqref{dist_bin_s1}`, `\eqref{main_ineq}`), and integration against
  the Vasicek measure.
- `Papers.arxiv_2303_06148.plutoTaschePDCDF_pos`,
  `Papers.arxiv_2303_06148.plutoTaschePDCDF_lt_one`,
  `Papers.arxiv_2303_06148.strictMonoOn_plutoTaschePDCDF`,
  `Papers.arxiv_2303_06148.continuousOn_plutoTaschePDCDF`,
  `Papers.arxiv_2303_06148.tendsto_plutoTaschePDCDF_zero`,
  `Papers.arxiv_2303_06148.tendsto_plutoTaschePDCDF_one`:
  positivity, upper bound, strict monotonicity, continuity, and boundary limits of the
  transformed Pluto–Tasche cumulative distribution function `\eqref{dist_f}`.
- `Papers.arxiv_2303_06148.exists_factorModel_witness`:
  non-vacuity witness instantiating the systematic and idiosyncratic standard normal factor
  variables on a canonical probability space.

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 2.2 (`\label{sub2}`, lines 252–351): `logReturn_factor_hasLaw`,
  `standardizedFactor_algebra`, `standardizedFactor_variance_eq_one`,
  `standardizedFactor_cov_systematic`, `defaultIndicator_prob`, `defaultCount`,
  `defaultCount_prob_eq`, `defaultCount_prob_le`,
  `vasicekBinomialCDF_eq_integral_vasicekMeasure`, and the CDF properties of
  `plutoTaschePDCDF`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_06148

/-! ### Gaussian Single-Factor Log-Return Standardization and Moments -/

/-- Distribution of the linear Gaussian factor log-return $r_{\log} = \beta S + \xi$ for
independent $S \sim \mathcal{N}(\mu_1, \sigma_1^2)$ and $\xi \sim \mathcal{N}(\mu_2, \sigma_2^2)$
(`Section 2.2`). -/
theorem logReturn_factor_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S ξ : Ω → ℝ} (hIndep : IndepFun S ξ P) {μ₁ σ₁ μ₂ σ₂ : ℝ} (β : ℝ)
    (hS : HasLaw S (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hξ : HasLaw ξ (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw (fun ω ↦ β * S ω + ξ ω)
      (gaussianReal (β * μ₁ + μ₂) ⟨(β * σ₁) ^ 2 + σ₂ ^ 2, by positivity⟩) P := by
  have h1 : HasLaw (fun ω ↦ β * S ω)
      (gaussianReal (β * μ₁) (⟨β ^ 2, sq_nonneg β⟩ * ⟨σ₁ ^ 2, sq_nonneg σ₁⟩)) P :=
    gaussianReal_const_mul hS β
  have hIndep' : IndepFun (fun ω ↦ β * S ω) ξ P :=
    hIndep.comp (measurable_const.mul measurable_id) measurable_id
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hIndep' h1 hξ
  refine ⟨h1.aemeasurable.add hξ.aemeasurable, hsum.trans ?_⟩
  congr 1
  ext
  change β ^ 2 * σ₁ ^ 2 + σ₂ ^ 2 = (β * σ₁) ^ 2 + σ₂ ^ 2
  ring

/-- Exact algebraic standardization identity expressing $(r_{\log} - \mathbb{E} r_{\log}) /
\sigma_{r_{\log}}$ in terms of the standardized factors $(S - \mu_1)/\sigma_1$,
$(\xi - \mu_2)/\sigma_2$, and asset correlation $\varrho$ (`Section 2.2`). -/
theorem standardizedFactor_algebra {rLog s ξ μ₁ μ₂ β σ₁ σ₂ : ℝ}
    (hβ : 0 ≤ β) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hr : rLog = β * s + ξ) :
    (rLog - (β * μ₁ + μ₂)) / √((β * σ₁) ^ 2 + σ₂ ^ 2) =
      √(assetCorrelation β σ₁ σ₂) * ((s - μ₁) / σ₁) +
        √(1 - assetCorrelation β σ₁ σ₂) * ((ξ - μ₂) / σ₂) := by
  have hden_pos : 0 < (β * σ₁) ^ 2 + σ₂ ^ 2 := by positivity
  have hsqrt_den : √((β * σ₁) ^ 2 + σ₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have h1m : 1 - assetCorrelation β σ₁ σ₂ = σ₂ ^ 2 / ((β * σ₁) ^ 2 + σ₂ ^ 2) := by
    rw [assetCorrelation_def]
    field_simp [hden_pos.ne']
    ring
  rw [h1m, assetCorrelation_def, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg hβ hσ₁.le), Real.sqrt_sq hσ₂.le, hr]
  field_simp [hσ₁.ne', hσ₂.ne', hsqrt_den]
  ring

/-- Unit variance $\operatorname{Var}(\sqrt{\varrho}\tilde{S} + \sqrt{1-\varrho}\tilde{\xi}) = 1$
for independent standard normal factors (`Section 2.2`). -/
theorem standardizedFactor_variance_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S ξ : Ω → ℝ} (hIndep : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Var[fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω; P] = 1 := by
  have hZ := standardizedFactor_hasLaw hIndep hS hξ hρ0 hρ1
  rw [hZ.variance_eq, variance_id_gaussianReal]
  simp

/-- Covariance with the systematic factor:
$\operatorname{cov}(\sqrt{\varrho}\tilde{S} + \sqrt{1-\varrho}\tilde{\xi}, \tilde{S}) =
\sqrt{\varrho}$ (`Section 2.2`). -/
theorem standardizedFactor_cov_systematic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S ξ : Ω → ℝ} (hIndep : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    cov[fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω, S; P] = √ρ := by
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  have hZ := standardizedFactor_hasLaw hIndep hS hξ hρ0 hρ1
  have hMemS : MemLp S 2 P := hS.memLp_comp (memLp_id_gaussianReal 2)
  have hMemξ : MemLp ξ 2 P := hξ.memLp_comp (memLp_id_gaussianReal 2)
  have hMemZ : MemLp (fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω) 2 P :=
    hZ.memLp_comp (memLp_id_gaussianReal 2)
  have hIntS : Integrable S P := hMemS.integrable one_le_two
  have hIntξ : Integrable ξ P := hMemξ.integrable one_le_two
  rw [covariance_eq_sub hMemZ hMemS]
  have hEZ : P[fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω] = 0 := by
    rw [hZ.integral_eq, integral_id_gaussianReal]
  have hES : P[S] = 0 := by
    rw [hS.integral_eq, integral_id_gaussianReal]
  have hSqS : ∫ ω, S ω * S ω ∂P = 1 := by
    have hv := variance_eq_sub hMemS
    rw [hS.variance_eq, variance_id_gaussianReal, hES] at hv
    simp only [Pi.pow_apply, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hv
    have hsq : (fun ω ↦ S ω ^ 2) = fun ω ↦ S ω * S ω := funext fun ω ↦ sq (S ω)
    rw [hsq] at hv
    exact hv.symm
  have hCross : ∫ ω, ξ ω * S ω ∂P = 0 := by
    rw [hIndep.symm.integral_fun_mul_eq_mul_integral hIntξ.aestronglyMeasurable
      hIntS.aestronglyMeasurable, hξ.integral_eq, hS.integral_eq, integral_id_gaussianReal]
    ring
  have hprod_eq : (fun ω ↦ (√ρ * S ω + √(1 - ρ) * ξ ω) * S ω) =
      fun ω ↦ √ρ * (S ω * S ω) + √(1 - ρ) * (ξ ω * S ω) := by
    ext ω
    ring
  have hI1 : Integrable (fun ω ↦ √ρ * (S ω * S ω)) P :=
    (hMemS.integrable_mul hMemS).const_mul _
  have hI2 : Integrable (fun ω ↦ √(1 - ρ) * (ξ ω * S ω)) P :=
    (hMemξ.integrable_mul hMemS).const_mul _
  rw [hEZ, hES, zero_mul, sub_zero]
  change ∫ ω, (√ρ * S ω + √(1 - ρ) * ξ ω) * S ω ∂P = √ρ
  rw [hprod_eq, integral_add hI1 hI2, integral_const_mul, integral_const_mul, hSqS, hCross]
  ring

/-! ### Default Indicator and Multi-Obligor Portfolio Default Count -/

/-- Unconditional default probability $\mathbb{P}(\sqrt{\varrho}\tilde{S} +
\sqrt{1-\varrho}\tilde{\xi} < \Phi^{-1}(p)) = p$ (`\eqref{D}`). -/
theorem defaultIndicator_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S ξ : Ω → ℝ} (hIndep : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    P.real {ω | √ρ * S ω + √(1 - ρ) * ξ ω < stdNormInvCDF p} = p := by
  have hZ := standardizedFactor_hasLaw hIndep hS hξ hρ0 hρ1
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hpre : {ω | √ρ * S ω + √(1 - ρ) * ξ ω < stdNormInvCDF p} =
      (fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω) ⁻¹' Iio (stdNormInvCDF p) := rfl
  rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio,
    hZ.map_eq, ← Measure.real, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    ← stdNormCDF_apply, stdNormCDF_stdNormInvCDF hp0 hp1]

/-- Number of defaulting obligors $\mathcal{D} = \sum_{j=1}^n \mathbf{1}_{\{\sqrt{\varrho} S +
\sqrt{1-\varrho} \xi_j < \Phi^{-1}(p)\}}$ (`Section 2.2`). -/
noncomputable def defaultCount {Ω : Type*} (n : ℕ) (p ρ : ℝ) (S : Ω → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) : ℕ :=
  ∑ j : Fin n, if √ρ * S ω + √(1 - ρ) * ξ j ω < stdNormInvCDF p then 1 else 0

/-- Definitional unfolding of `defaultCount`. -/
theorem defaultCount_def {Ω : Type*} (n : ℕ) (p ρ : ℝ) (S : Ω → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    defaultCount n p ρ S ξ ω =
      ∑ j : Fin n, if √ρ * S ω + √(1 - ρ) * ξ j ω < stdNormInvCDF p then 1 else 0 := by rfl

/-- Pointwise evaluation of `defaultCount`. -/
@[simp, grind =]
theorem defaultCount_apply {Ω : Type*} (n : ℕ) (p ρ : ℝ) (S : Ω → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) :
    defaultCount n p ρ S ξ ω =
      ∑ j : Fin n, if √ρ * S ω + √(1 - ρ) * ξ j ω < stdNormInvCDF p then 1 else 0 := by rfl

private lemma sqrt_one_sub_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 < √(1 - ρ) :=
  Real.sqrt_pos.mpr
    (sub_pos.mpr (lt_of_le_of_lt ((le_abs_self ρ).trans_eq (abs_of_nonneg hρ0)) hρ1))

private lemma measurable_vasicekTransform (p ρ : ℝ) : Measurable (vasicekTransform p ρ) := by
  have heq : vasicekTransform p ρ =
      fun x ↦ stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ)) :=
    funext fun x ↦ vasicekTransform_apply p ρ x
  rw [heq]
  exact continuous_stdNormCDF.measurable.comp (by fun_prop)

private lemma continuous_binomPMF (n i : ℕ) : Continuous (binomPMF n i) := by
  have heq : binomPMF n i = fun p ↦ (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) :=
    funext fun p ↦ binomPMF_apply n i p
  rw [heq]
  fun_prop

private lemma continuous_binomCDF (n k : ℕ) : Continuous (binomCDF n k) := by
  have heq : binomCDF n k = fun p ↦ ∑ i ∈ Finset.range (k + 1), binomPMF n i p :=
    funext fun p ↦ binomCDF_apply n k p
  rw [heq]
  have hterm : ∀ i ∈ Finset.range (k + 1), Continuous (binomPMF n i) :=
    fun i _ ↦ continuous_binomPMF n i
  fun_prop

private lemma section_defaultCount_measure {n i : ℕ} {p ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x : ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      {y : Fin n → ℝ |
        (∑ j : Fin n, if √ρ * x + √(1 - ρ) * y j < stdNormInvCDF p then 1 else 0) = i} =
      ENNReal.ofReal (binomPMF n i (vasicekTransform p ρ x)) := by
  let P_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  set c : ℝ := (stdNormInvCDF p - √ρ * x) / √(1 - ρ)
  let q : unitInterval :=
    ⟨stdNormCDF c, ⟨(stdNormCDF_pos c).le, (stdNormCDF_lt_one c).le⟩⟩
  let g : ℝ → ℕ := fun z ↦ if z < c then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hg_law : HasLaw g (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 q) (gaussianReal 0 1) := by
    refine ⟨hg_meas.aemeasurable, Measure.ext_of_singleton fun m ↦ ?_⟩
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [Measure.map_apply hg_meas (measurableSet_singleton m),
      ProbabilityTheory.bernoulliMeasure_apply q (measurableSet_singleton m)]
    rcases eq_or_ne m 1 with rfl | hm1
    · have hpre : g ⁻¹' {1} = Iio c := by
        ext z
        simp [g]
      rw [hpre, measure_congr Iio_ae_eq_Iic, ← ofReal_measureReal, ← cdf_eq_real,
        ← stdNormCDF_apply]
      simp only [mem_singleton_iff, ↓reduceIte, zero_ne_one]
      exact ENNReal.ofReal_eq_coe_nnreal q.2.1
    · rcases eq_or_ne m 0 with rfl | hm0
      · have hpre : g ⁻¹' {0} = (Iio c)ᶜ := by
          ext z
          simp [g]
        have h1 : (gaussianReal 0 1) (Iio c) = ENNReal.ofReal (stdNormCDF c) := by
          rw [measure_congr Iio_ae_eq_Iic, ← ofReal_measureReal, ← cdf_eq_real, ← stdNormCDF_apply]
        rw [hpre, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, h1]
        simp only [mem_singleton_iff, one_ne_zero, ↓reduceIte]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q.2.1]
        exact ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)
      · have hpre : g ⁻¹' {m} = ∅ := by
          ext z
          simp only [g, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          split_ifs <;> omega
        rw [hpre, measure_empty]
        simp [hm1.symm, hm0.symm]
  have hX_indep : iIndepFun (fun (j : Fin n) (y : Fin n → ℝ) ↦ g (y j)) P_pi :=
    iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
  have hX_law : ∀ j : Fin n,
      HasLaw (fun y : Fin n → ℝ ↦ g (y j)) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 q) P_pi :=
    fun j ↦ hg_law.comp (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).hasLaw
  have hbin := sum_bernoulli_hasLaw_binomial hX_indep hX_law
  have h1m : 0 < √(1 - ρ) := sqrt_one_sub_pos hρ0 hρ1
  have hset :
      {y : Fin n → ℝ |
        (∑ j : Fin n, if √ρ * x + √(1 - ρ) * y j < stdNormInvCDF p then 1 else 0) = i} =
      (fun y : Fin n → ℝ ↦ ∑ j : Fin n, g (y j)) ⁻¹' {i} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, g, c]
    suffices hsum :
        (∑ j : Fin n, if √ρ * x + √(1 - ρ) * y j < stdNormInvCDF p then 1 else 0) =
          ∑ j : Fin n, if y j < (stdNormInvCDF p - √ρ * x) / √(1 - ρ) then 1 else 0 by
      rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : √ρ * x + √(1 - ρ) * y j < stdNormInvCDF p ↔
        y j < (stdNormInvCDF p - √ρ * x) / √(1 - ρ) := by
      rw [lt_div_iff₀' h1m]
      constructor <;> intro h <;> linarith
    simp only [propext hiff]
  rw [hset, ← Measure.map_apply_of_aemeasurable hbin.aemeasurable (measurableSet_singleton i),
    hbin.map_eq, ← binomPMF_eq_binomial_singleton n i q, vasicekTransform_apply]

/-- Exact probability mass function $\mathbb{P}(\mathcal{D} = i)$ of the Vasicek–binomial
portfolio default count (`\eqref{bin_dist_s}`, `\eqref{dist_bin_s1}`). -/
theorem defaultCount_prob_eq {n i : ℕ} {p ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {ξ : Fin n → Ω → ℝ}
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' S ξ) P) :
    P.real {ω | defaultCount n p ρ S ξ ω = i} = vasicekBinomialPMF n i p ρ := by
  let W : Option (Fin n) → Ω → ℝ := Option.elim' S ξ
  have hW_law : ∀ u : Option (Fin n), HasLaw (W u) (gaussianReal 0 1) P := by
    intro u
    cases u with
    | none => exact hS
    | some j => exact hξ j
  have hW_aem : AEMeasurable (fun ω u ↦ W u ω) P :=
    AEMeasurable.of_eval fun u ↦ (hW_law u).aemeasurable
  have hW_pi : P.map (fun ω u ↦ W u ω) = Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1 := by
    rw [hIndep.map_fun_eq_pi_map fun u ↦ (hW_law u).aemeasurable]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp [fun u ↦ (hW_law u).map_eq]
  have hprod_law : P.map (fun ω ↦ (S ω, fun j ↦ ξ j ω)) =
      (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    let e : (Option (Fin n) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      { toFun := fun f ↦ (f none, fun j ↦ f (some j))
        invFun := fun q ↦ Option.elim' q.1 q.2
        left_inv := fun f ↦ by ext u; cases u <;> rfl
        right_inv := fun q ↦ by cases q; rfl
        measurable_toFun := (measurable_pi_apply none).prodMk
          (Measurable.of_eval fun j ↦ measurable_pi_apply (some j))
        measurable_invFun := Measurable.of_eval fun u ↦ by
          cases u with
          | none => exact measurable_fst
          | some j => exact (measurable_pi_apply j).comp measurable_snd }
    have hmap_e : P.map (fun ω ↦ (S ω, fun j ↦ ξ j ω)) = (P.map (fun ω u ↦ W u ω)).map e := by
      have hcomp : (fun ω ↦ (S ω, fun j ↦ ξ j ω)) = e ∘ (fun ω u ↦ W u ω) := rfl
      rw [hcomp, ← e.measurable.aemeasurable.map_map_of_aemeasurable hW_aem]
    have hpi_symm : (Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).map e.symm := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply e.symm.measurable (.univ_pi hs)]
      have hpre : e.symm ⁻¹' Set.pi Set.univ s =
          s none ×ˢ Set.pi Set.univ (fun j ↦ s (some j)) := by
        ext q
        simp [e, Option.forall]
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option]
    rw [hmap_e, hW_pi, hpi_symm, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm,
      Measure.map_id]
  let f : ℝ × (Fin n → ℝ) → ℕ := fun q ↦
    ∑ j : Fin n, if √ρ * q.1 + √(1 - ρ) * q.2 j < stdNormInvCDF p then 1 else 0
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt ((measurable_const.mul measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))) measurable_const
  let E : Set (ℝ × (Fin n → ℝ)) := f ⁻¹' {i}
  have hE_meas : MeasurableSet E := hf_meas (measurableSet_singleton i)
  have hpre : {ω | defaultCount n p ρ S ξ ω = i} = (fun ω ↦ (S ω, fun j ↦ ξ j ω)) ⁻¹' E := rfl
  have hSξ_aem : AEMeasurable (fun ω ↦ (S ω, fun j ↦ ξ j ω)) P :=
    hS.aemeasurable.prodMk (AEMeasurable.of_eval fun j ↦ (hξ j).aemeasurable)
  have hmeas_g : Measurable (fun x ↦ binomPMF n i (vasicekTransform p ρ x)) :=
    (continuous_binomPMF n i).measurable.comp (measurable_vasicekTransform p ρ)
  have hnonneg_g : ∀ x, 0 ≤ binomPMF n i (vasicekTransform p ρ x) := by
    intro x
    rw [binomPMF_apply, vasicekTransform_apply]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (stdNormCDF_pos _).le _))
      (pow_nonneg (sub_nonneg.mpr (stdNormCDF_lt_one _).le) _)
  rw [vasicekBinomialPMF_def]
  simp_rw [stdNormPDF_apply]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hnonneg_g x))
      ((measurable_gaussianPDFReal 0 1).mul hmeas_g).aestronglyMeasurable,
    hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hSξ_aem hE_meas,
    hprod_law, Measure.prod_apply hE_meas]
  simp_rw [show ∀ x : ℝ, (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) (Prod.mk x ⁻¹' E) =
      ENNReal.ofReal (binomPMF n i (vasicekTransform p ρ x)) from
    fun x ↦ section_defaultCount_measure hρ0 hρ1 x]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      hmeas_g.ennreal_ofReal]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  rfl

private lemma integrable_stdNormPDF_mul_binomPMF (n i : ℕ) (p ρ : ℝ) :
    Integrable (fun x ↦ stdNormPDF x * binomPMF n i (vasicekTransform p ρ x)) := by
  have hmeas : Measurable (fun x ↦ binomPMF n i (vasicekTransform p ρ x)) :=
    (continuous_binomPMF n i).measurable.comp (measurable_vasicekTransform p ρ)
  have hbound : ∀ x : ℝ, ‖binomPMF n i (vasicekTransform p ρ x)‖ ≤ (n.choose i : ℝ) := by
    intro x
    have h0 : 0 ≤ stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ)) := (stdNormCDF_pos _).le
    have h1 : stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ)) ≤ 1 := (stdNormCDF_lt_one _).le
    have hnonneg : 0 ≤ binomPMF n i (vasicekTransform p ρ x) := by
      rw [binomPMF_apply, vasicekTransform_apply]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 i))
        (pow_nonneg (sub_nonneg.mpr h1) (n - i))
    rw [Real.norm_of_nonneg hnonneg, binomPMF_apply, vasicekTransform_apply]
    calc
      (n.choose i : ℝ) *
          (stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ))) ^ i *
          (1 - stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ))) ^ (n - i)
        ≤ (n.choose i : ℝ) * 1 ^ i * 1 ^ (n - i) := by gcongr; linarith
      _ = (n.choose i : ℝ) := by simp
  have hstd : Integrable stdNormPDF := by
    simpa only [stdNormPDF_def] using integrable_gaussianPDFReal 0 1
  exact (hstd.bdd_mul hmeas.aestronglyMeasurable (ae_of_all _ hbound)).congr
    (ae_of_all _ fun x ↦ mul_comm _ _)

private lemma sum_integral_eq_integral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∑ i ∈ s, ∫ x, f i x) = ∫ x, ∑ i ∈ s, f i x := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i)) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        have h1 : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
          funext fun x ↦ Finset.sum_insert ha
        rw [h1]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
        ← integral_add (hf a (Finset.mem_insert_self a s))
          (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      simp_rw [Finset.sum_insert ha]

/-- Cumulative distribution function $\mathbb{P}(\mathcal{D} \le k) =
\mathrm{vasicekBinomialCDF}\ n\ k\ p\ \varrho$ of the portfolio default count
(`\eqref{main_ineq}`). -/
theorem defaultCount_prob_le {n k : ℕ} {p ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} {ξ : Fin n → Ω → ℝ}
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (Option.elim' S ξ) P) :
    P.real {ω | defaultCount n p ρ S ξ ω ≤ k} = vasicekBinomialCDF n k p ρ := by
  let S' : Ω → ℝ := hS.aemeasurable.mk S
  let ξ' : Fin n → Ω → ℝ := fun j ↦ (hξ j).aemeasurable.mk (ξ j)
  have hSS' : S =ᵐ[P] S' := hS.aemeasurable.ae_eq_mk
  have hξξ' : ∀ j, ξ j =ᵐ[P] ξ' j := fun j ↦ (hξ j).aemeasurable.ae_eq_mk
  have hdc_ae : defaultCount n p ρ S ξ =ᵐ[P] defaultCount n p ρ S' ξ' := by
    filter_upwards [hSS', ae_all_iff.mpr hξξ'] with ω h1 h2
    simp only [defaultCount_apply, h1, h2]
  have hdc_meas : Measurable (defaultCount n p ρ S' ξ') := by
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt ((measurable_const.mul (hS.aemeasurable.measurable_mk)).add
      (measurable_const.mul ((hξ j).aemeasurable.measurable_mk))) measurable_const
  have hle_ae : {ω | defaultCount n p ρ S ξ ω ≤ k} =ᵐ[P]
      {ω | defaultCount n p ρ S' ξ' ω ≤ k} := by
    filter_upwards [hdc_ae] with ω hω
    simp only [hω]
  have heq_ae : ∀ i : ℕ, {ω | defaultCount n p ρ S ξ ω = i} =ᵐ[P]
      {ω | defaultCount n p ρ S' ξ' ω = i} := by
    intro i
    filter_upwards [hdc_ae] with ω hω
    simp only [hω]
  have hunion : {ω | defaultCount n p ρ S' ξ' ω ≤ k} =
      ⋃ i ∈ Finset.range (k + 1), {ω | defaultCount n p ρ S' ξ' ω = i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hi, h⟩ ↦ h ▸ hi⟩
  have hrhs : vasicekBinomialCDF n k p ρ =
      ∑ i ∈ Finset.range (k + 1), vasicekBinomialPMF n i p ρ := by
    rw [vasicekBinomialCDF_def]
    simp_rw [vasicekBinomialPMF_def]
    rw [sum_integral_eq_integral_sum _ _ fun i _ ↦ integrable_stdNormPDF_mul_binomPMF n i p ρ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [vasicekBinomialCondCDF_apply, binomCDF_apply, Finset.mul_sum]
  rw [measureReal_congr hle_ae, hunion,
    measureReal_biUnion_finset (s := Finset.range (k + 1))
      (f := fun i ↦ {ω | defaultCount n p ρ S' ξ' ω = i})
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [mem_ofPred_eq] at h1 h2
        exact hij (h1.symm.trans h2))
      (fun i _ ↦ hdc_meas (measurableSet_singleton i)),
    hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← measureReal_congr (heq_ae i), defaultCount_prob_eq hρ0 hρ1 hS hξ hIndep]

/-- Integral representation of `vasicekBinomialCDF` against the Vasicek pushforward measure
(`Section 2.2`). -/
theorem vasicekBinomialCDF_eq_integral_vasicekMeasure (n k : ℕ) (p ρ : ℝ) :
    vasicekBinomialCDF n k p ρ = ∫ q, binomCDF n k q ∂(vasicekMeasure p ρ) := by
  rw [vasicekMeasure_def,
    integral_map (measurable_vasicekTransform p ρ).aemeasurable
      (continuous_binomCDF n k).aestronglyMeasurable,
    integral_gaussianReal_eq_integral_smul one_ne_zero, vasicekBinomialCDF_def]
  simp only [stdNormPDF_apply, vasicekBinomialCondCDF_apply, smul_eq_mul]

/-! ### Cumulative Distribution Properties of $\tilde{F}_{a,b,\varrho}$ (`\eqref{dist_f}`) -/

/-- Strict positivity `0 < plutoTaschePDCDF a b ρ p` for `a > 0` and `b > 0` (`\eqref{dist_f}`). -/
theorem plutoTaschePDCDF_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ p : ℝ) :
    0 < plutoTaschePDCDF a b ρ p := by
  rw [plutoTaschePDCDF_def]
  linarith [plutoTascheMixCDF_lt_one ha hb ρ (-stdNormInvCDF p / √(1 - ρ))]

/-- Strict upper bound `plutoTaschePDCDF a b ρ p < 1` for `a > 0` and `b > 0`
(`\eqref{dist_f}`). -/
theorem plutoTaschePDCDF_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ p : ℝ) :
    plutoTaschePDCDF a b ρ p < 1 := by
  rw [plutoTaschePDCDF_def]
  linarith [plutoTascheMixCDF_pos ha hb ρ (-stdNormInvCDF p / √(1 - ρ))]

private lemma strictMonoOn_stdNormInvCDF : StrictMonoOn stdNormInvCDF (Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  by_contra hle
  push Not at hle
  have hcdf := strictMono_stdNormCDF.monotone hle
  rw [stdNormCDF_stdNormInvCDF hp₁.1 hp₁.2, stdNormCDF_stdNormInvCDF hp₂.1 hp₂.2] at hcdf
  linarith

/-- Strict monotonicity of `p ↦ plutoTaschePDCDF a b ρ p` on `(0, 1)` (`\eqref{dist_f}`). -/
theorem strictMonoOn_plutoTaschePDCDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    StrictMonoOn (plutoTaschePDCDF a b ρ) (Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  have h1m : 0 < √(1 - ρ) := sqrt_one_sub_pos hρ0 hρ1
  have hq : stdNormInvCDF p₁ < stdNormInvCDF p₂ := strictMonoOn_stdNormInvCDF hp₁ hp₂ hp
  have harg : -stdNormInvCDF p₂ / √(1 - ρ) < -stdNormInvCDF p₁ / √(1 - ρ) :=
    div_lt_div_of_pos_right (neg_lt_neg hq) h1m
  rw [plutoTaschePDCDF_def, plutoTaschePDCDF_def]
  linarith [strictMono_plutoTascheMixCDF ha hb ρ harg]

private lemma continuousOn_stdNormInvCDF : ContinuousOn stdNormInvCDF (Ioo (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro u₀ hu₀ ε hε
  set x₀ : ℝ := stdNormInvCDF u₀
  set a : ℝ := stdNormCDF (x₀ - ε)
  set b : ℝ := stdNormCDF (x₀ + ε)
  have ha_lt : a < u₀ := by
    rw [← stdNormCDF_stdNormInvCDF hu₀.1 hu₀.2]
    exact strictMono_stdNormCDF (by linarith)
  have hu₀_lt : u₀ < b := by
    rw [← stdNormCDF_stdNormInvCDF hu₀.1 hu₀.2]
    exact strictMono_stdNormCDF (by linarith)
  refine ⟨min (u₀ - a) (b - u₀), lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hu₀_lt),
    fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hmin := lt_min_iff.mp hdist.2
  have hneg_min : -(u₀ - a) < u - u₀ := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hdist.1
  have hau : stdNormCDF (x₀ - ε) < stdNormCDF (stdNormInvCDF u) := by
    rw [stdNormCDF_stdNormInvCDF hu.1 hu.2]
    linarith
  have hub : stdNormCDF (stdNormInvCDF u) < stdNormCDF (x₀ + ε) := by
    rw [stdNormCDF_stdNormInvCDF hu.1 hu.2]
    linarith [hmin.2]
  have hlo : x₀ - ε < stdNormInvCDF u := strictMono_stdNormCDF.lt_iff_lt.mp hau
  have hhi : stdNormInvCDF u < x₀ + ε := strictMono_stdNormCDF.lt_iff_lt.mp hub
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `p ↦ plutoTaschePDCDF a b ρ p` on `(0, 1)` (`\eqref{dist_f}`). -/
theorem continuousOn_plutoTaschePDCDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ContinuousOn (plutoTaschePDCDF a b ρ) (Ioo 0 1) := by
  have h1m : 0 < √(1 - ρ) := sqrt_one_sub_pos hρ0 hρ1
  have heq : plutoTaschePDCDF a b ρ =
      fun p ↦ 1 - plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ)) :=
    funext fun p ↦ plutoTaschePDCDF_def a b ρ p
  rw [heq]
  refine continuousOn_const.sub ((continuous_plutoTascheMixCDF ha hb ρ).comp_continuousOn ?_)
  exact continuousOn_stdNormInvCDF.neg.div_const (√(1 - ρ))

private lemma tendsto_stdNormInvCDF_nhdsGT_zero :
    Filter.Tendsto stdNormInvCDF (𝓝[>] 0) Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  have hε : 0 < stdNormCDF B := stdNormCDF_pos B
  filter_upwards [Ioo_mem_nhdsGT hε] with p hp
  by_contra hlt
  push Not at hlt
  have hcdf := strictMono_stdNormCDF.monotone hlt.le
  rw [stdNormCDF_stdNormInvCDF hp.1 (hp.2.trans (stdNormCDF_lt_one B))] at hcdf
  linarith [hp.2]

private lemma tendsto_stdNormInvCDF_nhdsLT_one :
    Filter.Tendsto stdNormInvCDF (𝓝[<] 1) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hδ : stdNormCDF B < 1 := stdNormCDF_lt_one B
  filter_upwards [Ioo_mem_nhdsLT hδ] with p hp
  by_contra hlt
  push Not at hlt
  have hcdf := strictMono_stdNormCDF.monotone hlt.le
  rw [stdNormCDF_stdNormInvCDF ((stdNormCDF_pos B).trans hp.1) hp.2] at hcdf
  linarith [hp.1]

/-- Right-hand limit $\lim_{p \to 0^+} \tilde{F}_{a,b,\varrho}(p) = 0$ (`\eqref{dist_f}`). -/
theorem tendsto_plutoTaschePDCDF_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (plutoTaschePDCDF a b ρ) (𝓝[>] 0) (𝓝 0) := by
  have h1m : 0 < √(1 - ρ) := sqrt_one_sub_pos hρ0 hρ1
  have hneg : Filter.Tendsto (fun p ↦ -stdNormInvCDF p) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp tendsto_stdNormInvCDF_nhdsGT_zero
  have harg : Filter.Tendsto (fun p ↦ -stdNormInvCDF p / √(1 - ρ)) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.atTop_div_const h1m hneg
  have hmix : Filter.Tendsto
      (fun p ↦ plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ))) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_plutoTascheMixCDF_atTop ha hb ρ).comp harg
  have heq : plutoTaschePDCDF a b ρ =
      fun p ↦ 1 - plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ)) :=
    funext fun p ↦ plutoTaschePDCDF_def a b ρ p
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmix

/-- Left-hand limit $\lim_{p \to 1^-} \tilde{F}_{a,b,\varrho}(p) = 1$ (`\eqref{dist_f}`). -/
theorem tendsto_plutoTaschePDCDF_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (plutoTaschePDCDF a b ρ) (𝓝[<] 1) (𝓝 1) := by
  have h1m : 0 < √(1 - ρ) := sqrt_one_sub_pos hρ0 hρ1
  have hneg : Filter.Tendsto (fun p ↦ -stdNormInvCDF p) (𝓝[<] 1) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp tendsto_stdNormInvCDF_nhdsLT_one
  have harg : Filter.Tendsto (fun p ↦ -stdNormInvCDF p / √(1 - ρ)) (𝓝[<] 1) Filter.atBot :=
    Filter.Tendsto.atBot_div_const h1m hneg
  have hmix : Filter.Tendsto
      (fun p ↦ plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ))) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_plutoTascheMixCDF_atBot ha hb ρ).comp harg
  have heq : plutoTaschePDCDF a b ρ =
      fun p ↦ 1 - plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ)) :=
    funext fun p ↦ plutoTaschePDCDF_def a b ρ p
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmix

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing that the Gaussian single-factor portfolio assumptions (`S` and
`ξ_1, …, ξ_n` mutually independent standard normal random variables) are jointly satisfiable
on a canonical product probability space. -/
theorem exists_factorModel_witness (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : Ω → ℝ) (ξ : Fin n → Ω → ℝ),
      HasLaw S (gaussianReal 0 1) P ∧
      (∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) ∧
      iIndepFun (Option.elim' S ξ) P := by
  let Ω := Option (Fin n) → ℝ
  let P : Measure Ω := Measure.pi fun _ : Option (Fin n) ↦ gaussianReal 0 1
  let S : Ω → ℝ := fun ω ↦ ω none
  let ξ : Fin n → Ω → ℝ := fun j ω ↦ ω (some j)
  refine ⟨Ω, inferInstance, P, inferInstance, S, ξ, ?_, ?_, ?_⟩
  · exact (measurePreserving_eval (fun _ : Option (Fin n) ↦ gaussianReal 0 1) none).hasLaw
  · intro j
    exact (measurePreserving_eval (fun _ : Option (Fin n) ↦ gaussianReal 0 1) (some j)).hasLaw
  · have heq : Option.elim' S ξ = fun (u : Option (Fin n)) (ω : Ω) ↦ ω u := by
      ext u ω
      cases u <;> rfl
    rw [heq]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id

end Papers.arxiv_2303_06148
