module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carole Bernard, Jinghui Chen,
   Ludger Rüschendorf, Steven Vanduffel, "Coskewness under dependence uncertainty",
   arXiv:2303.17266, https://arxiv.org/abs/2303.17266. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17266.Coskewness
public import Papers.arxiv_2303_17266.ProductBounds
public import Papers.arxiv_2303_17266.SymmetricBounds
public import Papers.arxiv_2303_17266.SymmetricExamples
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Moments
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile

/-!
# Explicit Coskewness Risk Bounds for Symmetric Marginal Families (`arxiv_2303_17266`)

Formalization of the explicit symmetric marginal calculations and Table 1
(Section 4.1) of Carole Bernard, Jinghui Chen, Ludger Rüschendorf,
and Steven Vanduffel, *Coskewness under dependence uncertainty* (`arXiv:2303.17266`):

- Uniform marginals `U[aᵢ, bᵢ]`: `± 3√3 / 4`;
- Normal marginals `N(μᵢ, σᵢ²)`: `± 2√(2π) / π`;
- Laplace marginals `Laplace(μᵢ, bᵢ)`: `± 3√2 / 2`;
- Student's `t` marginals `Student(ν)` (`ν > 3`):
  `± 4(ν - 2)√((ν - 2)π) Γ((ν + 1)/2) / ((3 - 4ν + ν²)π Γ(ν/2))`.

## Main declarations

- `Papers.arxiv_2303_17266.maxCoskewness_eq_integral_abs_cube_of_standardized_eq`,
  `Papers.arxiv_2303_17266.minCoskewness_eq_neg_integral_abs_cube_of_standardized_eq`:
  reduction of `maxCoskewness` and `minCoskewness` to `∫ x, |x| ^ 3 ∂H` when all three
  marginals standardize to a common symmetric measure `H`.
- `Papers.arxiv_2303_17266.maxCoskewness_uniform`,
  `Papers.arxiv_2303_17266.minCoskewness_uniform`:
  Table 1 for Uniform marginals `U[aᵢ, bᵢ]`.
- `Papers.arxiv_2303_17266.maxCoskewness_gaussian`,
  `Papers.arxiv_2303_17266.minCoskewness_gaussian`:
  Table 1 for Normal marginals `N(μᵢ, vᵢ)`.
- `Papers.arxiv_2303_17266.maxCoskewness_laplace`,
  `Papers.arxiv_2303_17266.minCoskewness_laplace`:
  Table 1 for Laplace marginals `Laplace(μᵢ, bᵢ)`.
- `Papers.arxiv_2303_17266.maxCoskewness_studentT`,
  `Papers.arxiv_2303_17266.minCoskewness_studentT`:
  Table 1 for Student's `t` marginals `Student(ν)` (`ν > 3`).

## Source correspondence

- Section 4.1 (Table 1, lines 518–551):
  `Papers.arxiv_2303_17266.maxCoskewness_uniform`,
  `Papers.arxiv_2303_17266.minCoskewness_uniform`,
  `Papers.arxiv_2303_17266.maxCoskewness_gaussian`,
  `Papers.arxiv_2303_17266.minCoskewness_gaussian`,
  `Papers.arxiv_2303_17266.maxCoskewness_laplace`,
  `Papers.arxiv_2303_17266.minCoskewness_laplace`,
  `Papers.arxiv_2303_17266.maxCoskewness_studentT`,
  `Papers.arxiv_2303_17266.minCoskewness_studentT`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17266

/-! ### 1. General Reduction to the Standardized Third Absolute Moment -/

private lemma isProbabilityMeasure_map_tbl {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma intervalIntegral_quantile_abs_cube_eq (H : Measure ℝ) [IsProbabilityMeasure H] :
    (∫ u in (0 : ℝ)..1, ∏ _ : Fin 3, ((H.map (|·|)).quantile u)) =
      ∫ x : ℝ, |x| ^ 3 ∂H := by
  let G : Measure ℝ := H.map (|·|)
  have _ : IsProbabilityMeasure G := isProbabilityMeasure_map_tbl measurable_norm
  have hprod : (fun u : ℝ ↦ ∏ _ : Fin 3, G.quantile u) = fun u : ℝ ↦ (G.quantile u) ^ 3 := by
    ext u
    simp only [Fin.prod_univ_three, pow_three, mul_assoc]
  rw [hprod, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  change (∫ x : ℝ in Set.Ioo (0 : ℝ) 1, (fun y : ℝ ↦ y ^ 3) (G.quantile x)) = _
  rw [← integral_map (f := fun y : ℝ ↦ y ^ 3) G.measurable_quantile.aemeasurable (by fun_prop),
    G.measurePreserving_quantile.map_eq]
  dsimp only [G]
  rw [integral_map (f := fun y : ℝ ↦ y ^ 3)
    (by fun_prop : Measurable (fun x : ℝ ↦ |x|)).aemeasurable (by fun_prop)]

/-- When all three marginals `F i` have positive variance and standardize to a common symmetric
measure `H` with finite third moment, `maxCoskewness F = ∫ x, |x| ^ 3 ∂H`. -/
theorem maxCoskewness_eq_integral_abs_cube_of_standardized_eq (F : Fin 3 → Measure ℝ)
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i))
    (H : Measure ℝ) [IsProbabilityMeasure H] (hsymH : H.IsNegInvariant) (hLpH : MemLp id 3 H)
    (hstd : ∀ i, standardizedMeasure (F i) = H) :
    maxCoskewness F = ∫ x : ℝ, |x| ^ 3 ∂H := by
  rw [maxCoskewness_eq_maxExpectedProduct_standardized F hvar]
  have hFeq : (fun i : Fin 3 ↦ standardizedMeasure (F i)) = fun _ : Fin 3 ↦ H :=
    funext hstd
  rw [hFeq]
  have hq : IntegrableOn (fun u ↦ ∏ _ : Fin 3, ((H.map (|·|)).quantile u))
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) (fun _ ↦ H) (fun _ ↦ inferInstance)
      (fun _ ↦ hLpH)
  rw [maxExpectedProduct_eq_integral_quantile_abs_of_isNegInvariant (by omega) (fun _ ↦ H) hq,
    intervalIntegral_quantile_abs_cube_eq H]

/-- When all three marginals `F i` have positive variance and standardize to a common symmetric
measure `H` with finite third moment, `minCoskewness F = -∫ x, |x| ^ 3 ∂H`. -/
theorem minCoskewness_eq_neg_integral_abs_cube_of_standardized_eq (F : Fin 3 → Measure ℝ)
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i))
    (H : Measure ℝ) [IsProbabilityMeasure H] (hsymH : H.IsNegInvariant) (hLpH : MemLp id 3 H)
    (hstd : ∀ i, standardizedMeasure (F i) = H) :
    minCoskewness F = -∫ x : ℝ, |x| ^ 3 ∂H := by
  rw [minCoskewness_eq_minExpectedProduct_standardized F hvar]
  have hFeq : (fun i : Fin 3 ↦ standardizedMeasure (F i)) = fun _ : Fin 3 ↦ H :=
    funext hstd
  rw [hFeq]
  have hq : IntegrableOn (fun u ↦ ∏ _ : Fin 3, ((H.map (|·|)).quantile u))
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) (fun _ ↦ H) (fun _ ↦ inferInstance)
      (fun _ ↦ hLpH)
  rw [minExpectedProduct_eq_neg_integral_quantile_abs_of_isNegInvariant (by omega) (fun _ ↦ H) hq,
    intervalIntegral_quantile_abs_cube_eq H]

/-! ### 2. Table 1: Uniform Marginal Distributions `U[aᵢ, bᵢ]` -/

private lemma standardizedMeasure_uniformMeasure {a b : ℝ} (hab : a < b) :
    standardizedMeasure (TauCeti.Probability.uniformMeasure a b) =
      TauCeti.Probability.uniformMeasure (-√3) √3 := by
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [standardizedMeasure_def, TauCeti.Probability.integral_id_uniformMeasure hab,
    TauCeti.Probability.variance_id_uniformMeasure hab]
  have hsig : √((b - a) ^ 2 / 12) = (b - a) / (2 * √3) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hba.le]
    have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsig, ← TauCeti.Probability.map_uniformMeasure_affine hab,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : ℝ ↦ (x - (a + b) / 2) / ((b - a) / (2 * √3))) ∘
      fun u : ℝ ↦ a + (b - a) * u) = fun u : ℝ ↦ (-√3) + (√3 - -√3) * u := by
    ext u
    simp only [Function.comp_apply]
    field_simp [hba.ne', hs3.ne']
    ring
  rw [hcomp, TauCeti.Probability.map_uniformMeasure_affine (by linarith : -√3 < √3)]

/-- **Table 1 (Uniform upper bound)**: for `F i = U[a i, b i]`
with `a i < b i`, `\overline{S} = 3√3 / 4`. -/
theorem maxCoskewness_uniform (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    maxCoskewness (fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) = 3 * √3 / 4 := by
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.uniformMeasure (a i) (b i)) := fun i ↦ by
    rw [TauCeti.Probability.variance_id_uniformMeasure (hab i)]
    have hba : 0 < b i - a i := sub_pos.mpr (hab i)
    positivity
  rw [maxCoskewness_eq_maxExpectedProduct_standardized _ hvar]
  have hstd : (fun i : Fin 3 ↦
      standardizedMeasure (TauCeti.Probability.uniformMeasure (a i) (b i))) =
      fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3 :=
    funext fun i ↦ standardizedMeasure_uniformMeasure (hab i)
  rw [hstd, maxExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 3 = √3 * 3 := by
    calc (√3) ^ 3 = (√3) ^ 2 * √3 := by ring
      _ = √3 * 3 := by rw [hsq]; ring
  norm_num [h3]
  ring

/-- **Table 1 (Uniform lower bound)**: for `F i = U[a i, b i]`
with `a i < b i`, `\underline{S} = -3√3 / 4`. -/
theorem minCoskewness_uniform (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i) :
    minCoskewness (fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) = -(3 * √3 / 4) := by
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.uniformMeasure (a i) (b i)) := fun i ↦ by
    rw [TauCeti.Probability.variance_id_uniformMeasure (hab i)]
    have hba : 0 < b i - a i := sub_pos.mpr (hab i)
    positivity
  rw [minCoskewness_eq_minExpectedProduct_standardized _ hvar]
  have hstd : (fun i : Fin 3 ↦
      standardizedMeasure (TauCeti.Probability.uniformMeasure (a i) (b i))) =
      fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3 :=
    funext fun i ↦ standardizedMeasure_uniformMeasure (hab i)
  rw [hstd, minExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 3 = √3 * 3 := by
    calc (√3) ^ 3 = (√3) ^ 2 * √3 := by ring
      _ = √3 * 3 := by rw [hsq]; ring
  norm_num [h3]
  ring

/-! ### 3. Table 1: Normal Marginal Distributions `N(μᵢ, σᵢ²)` -/

private lemma standardizedMeasure_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    standardizedMeasure (ProbabilityTheory.gaussianReal μ v) =
      ProbabilityTheory.gaussianReal 0 1 := by
  rw [standardizedMeasure_def, ProbabilityTheory.integral_id_gaussianReal,
    ProbabilityTheory.variance_id_gaussianReal]
  have hcomp : (fun x : ℝ ↦ (x - μ) / √(v : ℝ)) =
      (fun y : ℝ ↦ y / √(v : ℝ)) ∘ (fun x : ℝ ↦ x - μ) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
    ProbabilityTheory.gaussianReal_map_sub_const, sub_self,
    ProbabilityTheory.gaussianReal_map_div_const, zero_div]
  congr 1
  ext
  simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one, Real.sq_sqrt v.coe_nonneg]
  exact div_self (NNReal.coe_ne_zero.mpr hv.ne')

private lemma isNegInvariant_gaussianReal_zero :
    (ProbabilityTheory.gaussianReal 0 1).IsNegInvariant := by
  refine ⟨?_⟩
  change (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) = _
  rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]

private lemma integral_abs_cube_gaussianReal_zero_one :
    (∫ x : ℝ, |x| ^ 3 ∂ProbabilityTheory.gaussianReal 0 1) = 2 * √(2 * π) / π := by
  have h := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 3
  simp only [sub_zero, NNReal.coe_one, mul_one, Nat.cast_ofNat] at h
  rw [h]
  have harg : (((3 : ℝ) + 1) / 2) = 1 + 1 := by norm_num
  rw [harg, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add zero_lt_two, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow, Real.sqrt_mul zero_le_two]
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hpisq : (√π) ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  field_simp [hpi.ne']
  rw [hpisq]

/-- **Table 1 (Normal upper bound)**: for `F i = N(μ i, v i)`
with `0 < v i`, `\overline{S} = 2√(2π) / π`. -/
theorem maxCoskewness_gaussian (μ : Fin 3 → ℝ) (v : Fin 3 → ℝ≥0) (hv : ∀ i, 0 < v i) :
    maxCoskewness (fun i ↦ ProbabilityTheory.gaussianReal (μ i) (v i)) =
      2 * √(2 * π) / π := by
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (ProbabilityTheory.gaussianReal (μ i) (v i)) := fun i ↦ by
    rw [ProbabilityTheory.variance_id_gaussianReal]
    exact NNReal.coe_pos.mpr (hv i)
  rw [maxCoskewness_eq_integral_abs_cube_of_standardized_eq _ hvar
    (ProbabilityTheory.gaussianReal 0 1) isNegInvariant_gaussianReal_zero
    (ProbabilityTheory.memLp_id_gaussianReal 3)
    (fun i ↦ standardizedMeasure_gaussianReal (μ i) (hv i)),
    integral_abs_cube_gaussianReal_zero_one]

/-- **Table 1 (Normal lower bound)**: for `F i = N(μ i, v i)`
with `0 < v i`, `\underline{S} = -2√(2π) / π`. -/
theorem minCoskewness_gaussian (μ : Fin 3 → ℝ) (v : Fin 3 → ℝ≥0) (hv : ∀ i, 0 < v i) :
    minCoskewness (fun i ↦ ProbabilityTheory.gaussianReal (μ i) (v i)) =
      -(2 * √(2 * π) / π) := by
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (ProbabilityTheory.gaussianReal (μ i) (v i)) := fun i ↦ by
    rw [ProbabilityTheory.variance_id_gaussianReal]
    exact NNReal.coe_pos.mpr (hv i)
  rw [minCoskewness_eq_neg_integral_abs_cube_of_standardized_eq _ hvar
    (ProbabilityTheory.gaussianReal 0 1) isNegInvariant_gaussianReal_zero
    (ProbabilityTheory.memLp_id_gaussianReal 3)
    (fun i ↦ standardizedMeasure_gaussianReal (μ i) (hv i)),
    integral_abs_cube_gaussianReal_zero_one]

/-! ### 4. Table 1: Laplace Marginal Distributions `Laplace(μᵢ, bᵢ)` -/

private lemma standardizedMeasure_laplaceMeasure (μ : ℝ) {b : ℝ} (hb : 0 < b) :
    standardizedMeasure (TauCeti.Probability.laplaceMeasure μ b) =
      TauCeti.Probability.laplaceMeasure 0 (1 / √2) := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) < 1 / √2 := by positivity
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb0 0
  rw [standardizedMeasure_def, TauCeti.Probability.integral_id_laplaceMeasure hb μ,
    TauCeti.Probability.variance_id_laplaceMeasure hb μ]
  have hsig : √(2 * b ^ 2) = √2 * b := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hb.le]
  rw [hsig]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hmeas : Measurable (fun y : ℝ ↦ (y - μ) / (√2 * b)) := by fun_prop
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun y : ℝ ↦ (y - μ) / (√2 * b)) ⁻¹' Set.Iic x =
      Set.Iic (μ + √2 * b * x) := by
    ext y
    simp only [mem_preimage, mem_Iic, div_le_iff₀ (mul_pos hs2 hb)]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have h1 : TauCeti.Probability.laplaceMeasure μ b (Set.Iic (μ + √2 * b * x)) =
      ENNReal.ofReal (cdf (TauCeti.Probability.laplaceMeasure μ b) (μ + √2 * b * x)) := by
    rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : TauCeti.Probability.laplaceMeasure 0 (1 / √2) (Set.Iic x) =
      ENNReal.ofReal (cdf (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) x) := by
    rw [cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, h2, TauCeti.Probability.cdf_laplaceMeasure_eq hb,
    TauCeti.Probability.cdf_laplaceMeasure_eq hb0]
  congr 1
  have hcond : (μ + √2 * b * x < μ) ↔ (x < 0) := by
    constructor
    · intro h; nlinarith [mul_pos hs2 hb]
    · intro h; nlinarith [mul_pos hs2 hb]
  by_cases hx : x < 0
  · have hx' : μ + √2 * b * x < μ := hcond.mpr hx
    simp only [hx, hx', ↓reduceIte, sub_zero]
    congr 2
    field_simp [hb.ne', hs2.ne']
    ring
  · have hx' : ¬ (μ + √2 * b * x < μ) := fun h ↦ hx (hcond.mp h)
    simp only [hx, hx', ↓reduceIte, sub_zero]
    congr 3
    field_simp [hb.ne', hs2.ne']
    ring

private lemma isNegInvariant_laplaceMeasure_zero :
    (TauCeti.Probability.laplaceMeasure 0 (1 / √2)).IsNegInvariant := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) < 1 / √2 := by positivity
  refine ⟨?_⟩
  change (TauCeti.Probability.laplaceMeasure 0 (1 / √2)).map (fun x : ℝ ↦ -x) = _
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hmp : (volume.map (fun x : ℝ ↦ -x)) = volume := volume.measurePreserving_neg.map_eq
  nth_rw 2 [← hmp]
  rw [setLIntegral_map hs (TauCeti.Probability.measurable_laplacePDF 0 (1 / √2)) measurable_neg]
  refine setLIntegral_congr_fun (measurable_neg hs) fun x _ ↦ ?_
  simp only [TauCeti.Probability.laplacePDF_eq_ofReal,
    TauCeti.Probability.laplacePDFReal_of_pos hb0, sub_zero, abs_neg]

private lemma memLp_laplaceMeasure_zero :
    MemLp id 3 (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) := by
  have hint := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / √2) 0 3
  simp only [sub_zero] at hint
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    aestronglyMeasurable_id]
  simp only [ENNReal.toReal_ofNat, id_eq, Real.eNorm_eq_ofReal_abs]
  have hcast : (fun x : ℝ ↦ ENNReal.ofReal |x| ^ (3 : ℝ)) =
      fun x : ℝ ↦ ENNReal.ofReal (|x| ^ 3) := by
    ext x; rw [ENNReal.rpow_ofNat]; exact (ENNReal.ofReal_pow (abs_nonneg x) 3).symm
  rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma integral_abs_cube_laplaceMeasure_zero :
    (∫ x : ℝ, |x| ^ 3 ∂TauCeti.Probability.laplaceMeasure 0 (1 / √2)) = 3 * √2 / 2 := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) < 1 / √2 := by positivity
  have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb0 0 3
  simp only [sub_zero, Nat.factorial] at h
  rw [h]
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (√2) ^ 4 = 4 := by
    calc (√2) ^ 4 = ((√2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  field_simp [hs2.ne']
  norm_num
  rw [h4]
  ring

/-- **Table 1 (Laplace upper bound)**: for
`F i = Laplace(μ i, b i)` with `0 < b i`, `\overline{S} = 3√2 / 2`. -/
theorem maxCoskewness_laplace (μ b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    maxCoskewness (fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) (b i)) = 3 * √2 / 2 := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) < 1 / √2 := by positivity
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (hb i) (μ i)
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb0 0
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.laplaceMeasure (μ i) (b i)) := fun i ↦ by
    rw [TauCeti.Probability.variance_id_laplaceMeasure (hb i) (μ i)]
    have hbi := hb i
    positivity
  rw [maxCoskewness_eq_integral_abs_cube_of_standardized_eq _ hvar
    (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) isNegInvariant_laplaceMeasure_zero
    memLp_laplaceMeasure_zero (fun i ↦ standardizedMeasure_laplaceMeasure (μ i) (hb i)),
    integral_abs_cube_laplaceMeasure_zero]

/-- **Table 1 (Laplace lower bound)**: for
`F i = Laplace(μ i, b i)` with `0 < b i`, `\underline{S} = -3√2 / 2`. -/
theorem minCoskewness_laplace (μ b : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) :
    minCoskewness (fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) (b i)) = -(3 * √2 / 2) := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (0 : ℝ) < 1 / √2 := by positivity
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (hb i) (μ i)
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb0 0
  have hvar : ∀ i, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.laplaceMeasure (μ i) (b i)) := fun i ↦ by
    rw [TauCeti.Probability.variance_id_laplaceMeasure (hb i) (μ i)]
    have hbi := hb i
    positivity
  rw [minCoskewness_eq_neg_integral_abs_cube_of_standardized_eq _ hvar
    (TauCeti.Probability.laplaceMeasure 0 (1 / √2)) isNegInvariant_laplaceMeasure_zero
    memLp_laplaceMeasure_zero (fun i ↦ standardizedMeasure_laplaceMeasure (μ i) (hb i)),
    integral_abs_cube_laplaceMeasure_zero]

/-! ### 5. Table 1: Student's `t` Marginal Distributions `Student(ν)` (`ν > 3`) -/

private lemma integral_Ioi_studentT_kernel {ν : ℝ} (hν : 3 < ν) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))) =
      2 * ν ^ 2 / ((ν - 3) * (ν - 1)) := by
  have hν0 : 0 < ν := by linarith
  let g : ℝ → ℝ := fun x ↦
    ν * (-ν / (ν - 3) * (1 + x ^ 2 / ν) ^ (-((ν - 3) / 2)) +
      ν / (ν - 1) * (1 + x ^ 2 / ν) ^ (-((ν - 1) / 2)))
  let g' : ℝ → ℝ := fun x ↦ x ^ 3 * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x _
    have hbase_pos : 0 < 1 + x ^ 2 / ν := by positivity
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / ν) (2 * x / ν) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ 1) x := hasDerivAt_pow 2 x
      simpa using (hp.div_const ν).const_add (1 : ℝ)
    have hr1 : HasDerivAt ((fun y : ℝ ↦ y ^ (-((ν - 3) / 2))) ∘ fun t : ℝ ↦ 1 + t ^ 2 / ν)
        ((-((ν - 3) / 2)) * (1 + x ^ 2 / ν) ^ (-((ν - 3) / 2) - 1) * (2 * x / ν)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).comp x hinner
    have hr2 : HasDerivAt ((fun y : ℝ ↦ y ^ (-((ν - 1) / 2))) ∘ fun t : ℝ ↦ 1 + t ^ 2 / ν)
        ((-((ν - 1) / 2)) * (1 + x ^ 2 / ν) ^ (-((ν - 1) / 2) - 1) * (2 * x / ν)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).comp x hinner
    have hg := ((hr1.const_mul (-ν / (ν - 3))).add (hr2.const_mul (ν / (ν - 1)))).const_mul ν
    convert hg using 1
    · rfl
    · have he1 : -((ν - 3) / 2) - 1 = -((ν - 1) / 2) := by ring
      have he2 : -((ν - 1) / 2) - 1 = -((ν + 1) / 2) := by ring
      have he3 : -((ν - 1) / 2) = -((ν + 1) / 2) + 1 := by ring
      rw [he1, he2, he3, Real.rpow_add hbase_pos, Real.rpow_one]
      dsimp only [g']
      have h3 : ν - 3 ≠ 0 := by linarith
      have h1 : ν - 1 ≠ 0 := by linarith
      field_simp [hν0.ne', h3, h1]
      ring
  have hg'_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g' x := fun x hx ↦ by
    dsimp only [g']
    have hx0 : 0 ≤ x := hx.out.le
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hbase_top : Tendsto (fun x : ℝ ↦ 1 + x ^ 2 / ν) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hν0)
    have ht1 : Tendsto (fun x : ℝ ↦ (1 + x ^ 2 / ν) ^ (-((ν - 3) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (ν - 3) / 2)).comp hbase_top
    have ht2 : Tendsto (fun x : ℝ ↦ (1 + x ^ 2 / ν) ^ (-((ν - 1) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (ν - 1) / 2)).comp hbase_top
    have hsum := ((ht1.const_mul (-ν / (ν - 3))).add (ht2.const_mul (ν / (ν - 1)))).const_mul ν
    simpa [g] using hsum
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hlim]
  dsimp only [g]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.one_rpow, mul_one, zero_sub]
  have h3 : ν - 3 ≠ 0 := by linarith
  have h1 : ν - 1 ≠ 0 := by linarith
  field_simp [h3, h1]
  ring

private lemma integral_abs_cube_studentTMeasure {ν : ℝ} (hν : 3 < ν) :
    (∫ x : ℝ, |x| ^ 3 ∂TauCeti.Probability.studentTMeasure ν) =
      4 * ν ^ 2 * Real.Gamma ((ν + 1) / 2) /
        ((3 - 4 * ν + ν ^ 2) * √(ν * π) * Real.Gamma (ν / 2)) := by
  have hν0 : 0 < ν := by linarith
  rw [TauCeti.Probability.integral_studentTMeasure_eq]
  simp only [smul_eq_mul]
  have hint : Integrable (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν x * |x| ^ 3) := by
    simp_rw [← smul_eq_mul, ← TauCeti.Probability.integrable_studentTMeasure_iff]
    have hpow := (TauCeti.Probability.integrable_pow_studentTMeasure_iff hν0 3).mpr
      (by exact_mod_cast hν)
    exact hpow.abs.congr (ae_of_all _ fun x ↦ abs_pow x 3)
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [Set.compl_Iic, add_comm] at hsplit
  rw [← hsplit]
  have hIic : (∫ x in Set.Iic (0 : ℝ), TauCeti.Probability.studentTPDFReal ν x * |x| ^ 3) =
      ∫ x in Set.Ioi (0 : ℝ), TauCeti.Probability.studentTPDFReal ν x * |x| ^ 3 := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν x * |x| ^ 3)
    simp only [neg_zero, TauCeti.Probability.studentTPDFReal_neg, abs_neg] at hneg
    exact hneg.symm
  rw [hIic, ← two_mul]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ TauCeti.Probability.studentTPDFReal ν x * |x| ^ 3)
      (fun x : ℝ ↦ (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2))) *
        (x ^ 3 * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))))
      (Set.Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only
    rw [TauCeti.Probability.studentTPDFReal_of_pos hν0 x, abs_of_pos hx.out]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_studentT_kernel hν]
  have h3 : ν - 3 ≠ 0 := by linarith
  have h1 : ν - 1 ≠ 0 := by linarith
  have hquad : 3 - 4 * ν + ν ^ 2 = (ν - 3) * (ν - 1) := by ring
  have hsq : 0 < √(ν * π) := Real.sqrt_pos.mpr (mul_pos hν0 Real.pi_pos)
  have hg : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hquad]
  field_simp [h3, h1, hsq.ne', hg]
  ring

private lemma standardizedMeasure_studentTMeasure {ν : ℝ} (hν : 3 < ν) :
    standardizedMeasure (TauCeti.Probability.studentTMeasure ν) =
      (TauCeti.Probability.studentTMeasure ν).map (fun x : ℝ ↦ x / √(ν / (ν - 2))) := by
  rw [standardizedMeasure_def, TauCeti.Probability.integral_id_studentTMeasure ν,
    TauCeti.Probability.variance_id_studentTMeasure (by linarith)]
  simp only [sub_zero]

/-- **Table 1 (Student's `t` upper bound)**: for
`F i = Student(ν)` with `3 < ν`,
`\overline{S} = 4(ν - 2)√((ν - 2)π) Γ((ν + 1)/2) / ((3 - 4ν + ν²)π Γ(ν/2))`. -/
theorem maxCoskewness_studentT {ν : ℝ} (hν : 3 < ν) :
    maxCoskewness (fun _ : Fin 3 ↦ TauCeti.Probability.studentTMeasure ν) =
      4 * (ν - 2) * √((ν - 2) * π) * Real.Gamma ((ν + 1) / 2) /
        ((3 - 4 * ν + ν ^ 2) * π * Real.Gamma (ν / 2)) := by
  have hν0 : 0 < ν := by linarith
  have hν2 : 0 < ν - 2 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν0
  let σ : ℝ := √(ν / (ν - 2))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos hν0 hν2)
  let H : Measure ℝ := (TauCeti.Probability.studentTMeasure ν).map (fun x : ℝ ↦ x / σ)
  have _ : IsProbabilityMeasure H := isProbabilityMeasure_map_tbl (by fun_prop)
  have hsymH : H.IsNegInvariant := by
    refine ⟨?_⟩
    change H.map (fun y : ℝ ↦ -y) = H
    dsimp only [H]
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
    nth_rw 2 [← TauCeti.Probability.studentTMeasure_map_neg ν]
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
    congr 1; ext x; simp only [Function.comp_apply]; ring
  have hLpT : MemLp id 3 (TauCeti.Probability.studentTMeasure ν) :=
    (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff hν0 3).mpr (by exact_mod_cast hν)
  have hLpH : MemLp id 3 H :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      (by simpa [div_eq_mul_inv] using hLpT.mul_const σ⁻¹)
  have hvar : ∀ _ : Fin 3, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.studentTMeasure ν) := fun _ ↦ by
    rw [TauCeti.Probability.variance_id_studentTMeasure (by linarith)]
    exact div_pos hν0 hν2
  rw [maxCoskewness_eq_integral_abs_cube_of_standardized_eq _ hvar H hsymH hLpH
    (fun _ ↦ standardizedMeasure_studentTMeasure hν)]
  dsimp only [H]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have habs_div : (fun x : ℝ ↦ |x / σ| ^ 3) = fun x : ℝ ↦ |x| ^ 3 * (σ ^ 3)⁻¹ := by
    ext x
    rw [abs_div, abs_of_pos hσ, div_pow, div_eq_mul_inv]
  rw [habs_div, integral_mul_const, integral_abs_cube_studentTMeasure hν]
  have h3 : ν - 3 ≠ 0 := by linarith
  have h1 : ν - 1 ≠ 0 := by linarith
  have hquad : 3 - 4 * ν + ν ^ 2 = (ν - 3) * (ν - 1) := by ring
  have hqne : 3 - 4 * ν + ν ^ 2 ≠ 0 := by rw [hquad]; exact mul_ne_zero h3 h1
  have hg : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq_vp : 0 < √(ν * π) := Real.sqrt_pos.mpr (mul_pos hν0 Real.pi_pos)
  have hsq_v2p : 0 < √((ν - 2) * π) := Real.sqrt_pos.mpr (mul_pos hν2 Real.pi_pos)
  have hsig_cube : σ ^ 3 = (ν / (ν - 2)) * √(ν / (ν - 2)) := by
    calc σ ^ 3 = σ ^ 2 * σ := by ring
      _ = (ν / (ν - 2)) * σ := by rw [Real.sq_sqrt (div_nonneg hν0.le hν2.le)]
  rw [hsig_cube]
  have hrad : √(ν * π) * √(ν / (ν - 2)) * √((ν - 2) * π) = ν * π := by
    rw [← Real.sqrt_mul (mul_nonneg hν0.le Real.pi_pos.le),
      ← Real.sqrt_mul (by positivity)]
    have hprod : ν * π * (ν / (ν - 2)) * ((ν - 2) * π) = (ν * π) ^ 2 := by
      field_simp [hν2.ne']
    rw [hprod, Real.sqrt_sq (mul_nonneg hν0.le Real.pi_pos.le)]
  field_simp [hqne, hpi, hg, hσ.ne', hsq_vp.ne', hν0.ne', hν2.ne']
  rw [mul_comm π (ν - 2), hrad]

/-- **Table 1 (Student's `t` lower bound)**: for
`F i = Student(ν)` with `3 < ν`,
`\underline{S} = -4(ν - 2)√((ν - 2)π) Γ((ν + 1)/2) / ((3 - 4ν + ν²)π Γ(ν/2))`. -/
theorem minCoskewness_studentT {ν : ℝ} (hν : 3 < ν) :
    minCoskewness (fun _ : Fin 3 ↦ TauCeti.Probability.studentTMeasure ν) =
      -(4 * (ν - 2) * √((ν - 2) * π) * Real.Gamma ((ν + 1) / 2) /
        ((3 - 4 * ν + ν ^ 2) * π * Real.Gamma (ν / 2))) := by
  have hν0 : 0 < ν := by linarith
  have hν2 : 0 < ν - 2 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν0
  have hsym : ∀ _ : Fin 3, (TauCeti.Probability.studentTMeasure ν).map
      (fun x : ℝ ↦ 2 * (∫ y, y ∂TauCeti.Probability.studentTMeasure ν) - x) =
      TauCeti.Probability.studentTMeasure ν := fun _ ↦ by
    rw [TauCeti.Probability.integral_id_studentTMeasure ν]
    simp only [mul_zero, zero_sub]
    exact TauCeti.Probability.studentTMeasure_map_neg ν
  have hLp3 : ∀ _ : Fin 3, MemLp id 3 (TauCeti.Probability.studentTMeasure ν) := fun _ ↦
    (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff hν0 3).mpr (by exact_mod_cast hν)
  have hvar : ∀ _ : Fin 3, 0 < ProbabilityTheory.variance id
      (TauCeti.Probability.studentTMeasure ν) := fun _ ↦ by
    rw [TauCeti.Probability.variance_id_studentTMeasure (by linarith)]
    exact div_pos hν0 hν2
  rw [minCoskewness_eq_neg_maxCoskewness_of_symmetric _ hsym hLp3 hvar,
    maxCoskewness_studentT hν]

end Papers.arxiv_2303_17266

end

end
