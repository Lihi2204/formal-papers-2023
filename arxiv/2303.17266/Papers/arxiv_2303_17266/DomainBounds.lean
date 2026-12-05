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

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_17266.ProductBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Quantile.Map

/-!
# Domain-Restricted Product-Expectation Bounds (`arxiv_2303_17266`)

Formalization of Section 3.1.2 (marginal distributions under non-negative and non-positive
domain restrictions, mixed-moment power bounds, and logarithmic Jensen/mixing bounds) of
Carole Bernard, Jinghui Chen, Ludger Rüschendorf, and Steven Vanduffel,
*Coskewness under dependence uncertainty* (`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.maxExpectedProduct_nonneg_eq`,
  `Papers.arxiv_2303_17266.expectedProduct_quantile_eq_maxExpectedProduct_nonneg`:
  exact comonotonic upper bound on `maxExpectedProduct` for non-negative marginals.
- `Papers.arxiv_2303_17266.exp_sum_integral_log_le_expectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonneg_of_log_sum_eq_const`:
  Jensen lower bound and exact mixing attainment for strictly positive marginals.
- `Papers.arxiv_2303_17266.maxExpectedProduct_pow_nonneg_eq`,
  `Papers.arxiv_2303_17266.expectedProduct_pow_quantile_eq_maxExpectedProduct_pow_nonneg`,
  `Papers.arxiv_2303_17266.minExpectedProduct_pow_nonneg_of_weighted_log_sum_eq_const`:
  `k_i`-th order mixed-moment bounds for non-negative / positive marginals.
- `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_odd_of_log_abs_sum_eq_const`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonpos_odd_eq`,
  `Papers.arxiv_2303_17266.expectedProduct_quantile_eq_minExpectedProduct_nonpos_odd`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_even_eq`,
  `Papers.arxiv_2303_17266.expectedProduct_quantile_eq_maxExpectedProduct_nonpos_even`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonpos_even_of_log_abs_sum_eq_const`:
  exact comonotonic and logarithmic mixing/Jensen bounds for non-positive / negative marginals
  in odd and even dimensions.

## Source correspondence

- Proposition 3.1 (Section 3.1.2):
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonneg_eq`,
  `Papers.arxiv_2303_17266.expectedProduct_quantile_eq_maxExpectedProduct_nonneg`,
  `Papers.arxiv_2303_17266.exp_sum_integral_log_le_expectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonneg_of_log_sum_eq_const`.
- Remark 3.2 on `k`-th order mixed moments (Section 3.1.2):
  `Papers.arxiv_2303_17266.maxExpectedProduct_pow_nonneg_eq`,
  `Papers.arxiv_2303_17266.minExpectedProduct_pow_nonneg_of_weighted_log_sum_eq_const`.
- Proposition 3.2 and subsequent odd-dimension Jensen bound (Section 3.1.2):
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_odd_of_log_abs_sum_eq_const`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonpos_odd_eq`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_nonpos_even_eq`,
  `Papers.arxiv_2303_17266.minExpectedProduct_nonpos_even_of_log_abs_sum_eq_const`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Pointwise

namespace Papers.arxiv_2303_17266

/-! ### Private Helpers -/

private lemma ae_nonneg_of_Iio_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [hsub]
  exact hμ

private lemma ae_pos_of_Iic_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
  rw [hsub]
  exact hμ

private lemma ae_nonpos_of_Ioi_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Ioi 0) = 0) :
    ∀ᵐ x ∂μ, x ≤ 0 := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ x ≤ 0} = Set.Ioi 0 := by ext x; simp
  rw [hsub]
  exact hμ

private lemma map_abs_eq_self_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    μ.map (|·|) = μ := by
  have hae : (fun x : ℝ ↦ |x|) =ᵐ[μ] id := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with x hx
    exact abs_of_nonneg hx
  rw [Measure.map_congr hae, Measure.map_id]

private lemma hasLaw_quantile_comp_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U unitUniformMeasure P) :
    HasLaw (fun ω ↦ μ.quantile (U ω)) μ P := by
  have hU_Ioo : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rwa [← unitUniformMeasure_eq_Ioo]
  have hq : HasLaw μ.quantile μ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    μ.measurePreserving_quantile.hasLaw
  exact hq.comp hU_Ioo

private lemma ae_mem_Ioo_of_hasLaw_unitUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitUniformMeasure_eq_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  exact (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp (hU.map_eq ▸ h1)

private lemma isComonotoneFamily_abs_quantile_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Ioi 0) = 0)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    IsComonotoneFamily P (fun i ω ↦ |(F i).quantile (U ω)|) := by
  let Z : Ω → ℝ := fun ω ↦ 1 - U ω
  have hZ : AEMeasurable Z P :=
    (measurable_const.sub measurable_id).comp_aemeasurable hU.aemeasurable
  have hZIoo : ∀ᵐ ω ∂P, Z ω ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω ⟨h0, h1⟩
    exact ⟨sub_pos.mpr h1, sub_lt_self 1 h0⟩
  let f : Fin d → ℝ → ℝ := fun i v ↦ -((F i).quantile (1 - v))
  have hf : ∀ i, MonotoneOn (f i) (Set.Ioo (0 : ℝ) 1) := by
    intro i a ha b hb hab
    have h1 : 1 - b ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hb.2, sub_lt_self 1 hb.1⟩
    have h2 : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self 1 ha.1⟩
    exact neg_le_neg ((F i).monotoneOn_quantile h1 h2 (sub_le_sub_left hab 1))
  refine isComonotoneFamily_of_comp_monotoneOn_Ioo hZ hZIoo hf fun i ↦ ?_
  filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω hω
  have hle : (F i).quantile (U ω) ≤ 0 :=
    Set.OrdConnected.quantile_mem ordConnected_Iic (ae_nonpos_of_Ioi_eq_zero (hF i)) hω.1 hω.2
  simp [f, Z, abs_of_nonpos hle]

private lemma productExpectationSet_map_neg {d : ℕ} (F : Fin d → Measure ℝ) :
    productExpectationSet (fun i ↦ (F i).map fun x : ℝ ↦ -x) =
      (fun r ↦ (-1 : ℝ) ^ d * r) '' productExpectationSet F := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ -x i
  have hT_meas : Measurable T := Measurable.of_eval fun i ↦ (measurable_pi_apply i).neg
  have hT_inv : ∀ x, T (T x) = x := fun x ↦ funext fun i ↦ neg_neg (x i)
  have hT_prod (x : Fin d → ℝ) : (∏ i : Fin d, T x i) = (-1 : ℝ) ^ d * ∏ i, x i := by
    simp [T, Finset.prod_neg]
  ext r
  simp only [productExpectationSet_def, mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hprob, hπ, hint, rfl⟩
    let π' : Measure (Fin d → ℝ) := π.map T
    have hπ' : TauCeti.Measure.IsMultiCoupling π' F := by
      refine ⟨fun i ↦ ?_⟩
      calc (π.map T).map (Function.eval i)
          = π.map (Function.eval i ∘ T) := Measure.map_map (measurable_pi_apply i) hT_meas
        _ = π.map ((fun x : ℝ ↦ -x) ∘ Function.eval i) := rfl
        _ = (π.map (Function.eval i)).map (fun x : ℝ ↦ -x) :=
            (Measure.map_map measurable_neg (measurable_pi_apply i)).symm
        _ = ((F i).map (fun x : ℝ ↦ -x)).map (fun x : ℝ ↦ -x) := by rw [hπ.marginal_eq i]
        _ = (F i).map ((fun x : ℝ ↦ -x) ∘ (fun x : ℝ ↦ -x)) :=
            Measure.map_map measurable_neg measurable_neg
        _ = F i := by simp
    have hint' : Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π' := by
      rw [integrable_map_measure (by fun_prop) hT_meas.aemeasurable]
      have heq : (fun x : Fin d → ℝ ↦ ∏ i, x i) ∘ T = fun x ↦ (-1 : ℝ) ^ d * ∏ i, x i :=
        funext hT_prod
      rw [heq]
      exact hint.const_mul ((-1 : ℝ) ^ d)
    refine ⟨∫ x, ∏ i, x i ∂π', ⟨π', inferInstance, hπ', hint', rfl⟩, ?_⟩
    rw [integral_map hT_meas.aemeasurable (by fun_prop)]
    simp_rw [hT_prod, integral_const_mul, ← mul_assoc, ← sq, ← pow_mul, mul_comm d 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  · rintro ⟨s, ⟨π, hprob, hπ, hint, rfl⟩, rfl⟩
    let π' : Measure (Fin d → ℝ) := π.map T
    have hπ' : TauCeti.Measure.IsMultiCoupling π' (fun i ↦ (F i).map fun x : ℝ ↦ -x) :=
      hπ.map (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hint' : Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π' := by
      rw [integrable_map_measure (by fun_prop) hT_meas.aemeasurable]
      have heq : (fun x : Fin d → ℝ ↦ ∏ i, x i) ∘ T = fun x ↦ (-1 : ℝ) ^ d * ∏ i, x i :=
        funext hT_prod
      rw [heq]
      exact hint.const_mul ((-1 : ℝ) ^ d)
    refine ⟨π', inferInstance, hπ', hint', ?_⟩
    rw [integral_map hT_meas.aemeasurable (by fun_prop)]
    simp_rw [hT_prod, integral_const_mul]

private lemma maxExpectedProduct_eq_neg_minExpectedProduct_map_neg_of_odd {d : ℕ} (hd : Odd d)
    (F : Fin d → Measure ℝ) :
    maxExpectedProduct F = -minExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ -x) := by
  have hset : productExpectationSet (fun i ↦ (F i).map fun x : ℝ ↦ -x) =
      -productExpectationSet F := by
    rw [productExpectationSet_map_neg, hd.neg_one_pow]
    ext r
    simp [Set.mem_neg]
  rw [maxExpectedProduct_def, minExpectedProduct_def, hset, Real.sInf_neg, neg_neg]

private lemma minExpectedProduct_eq_minExpectedProduct_map_neg_of_even {d : ℕ} (hd : Even d)
    (F : Fin d → Measure ℝ) :
    minExpectedProduct F = minExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ -x) := by
  have hset : productExpectationSet (fun i ↦ (F i).map fun x : ℝ ↦ -x) =
      productExpectationSet F := by
    rw [productExpectationSet_map_neg, hd.neg_one_pow]
    simp
  rw [minExpectedProduct_def, minExpectedProduct_def, hset]

/-! ### 1. Non-Negative Domain (Section 3.1.2, Proposition 3.1) -/

/-- Attainment of the maximum expected product for non-negative marginals by the comonotonic
random vector `X i ω := (F i).quantile (U ω)` for any standard uniform `U`. -/
theorem expectedProduct_quantile_eq_maxExpectedProduct_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Iio 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, (F i).quantile u) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    expectedProduct P (fun i ω ↦ (F i).quantile (U ω)) = maxExpectedProduct F ∧
      maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, (F i).quantile u := by
  have habs_eq : ∀ i, (F i).map (|·|) = F i := fun i ↦ map_abs_eq_self_of_Iio_zero (hF i)
  have hq' : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume := by
    simpa only [habs_eq] using hq
  have hX : ∀ i, HasLaw (fun ω ↦ (F i).quantile (U ω)) (F i) P := fun i ↦
    hasLaw_quantile_comp_unitUniform hU
  have hnonneg_coord : ∀ᵐ ω ∂P, ∀ i, 0 ≤ (F i).quantile (U ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω hω i
    exact Set.OrdConnected.quantile_mem ordConnected_Ici (ae_nonneg_of_Iio_eq_zero (hF i)) hω.1 hω.2
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ ∏ i, (F i).quantile (U ω) := by
    filter_upwards [hnonneg_coord] with ω hω
    exact Finset.prod_nonneg fun i _ ↦ hω i
  have hcom : IsComonotoneFamily P (fun i ω ↦ |(F i).quantile (U ω)|) := by
    refine isComonotoneFamily_of_comp_monotoneOn_Ioo hU.aemeasurable
      (ae_mem_Ioo_of_hasLaw_unitUniform hU) (fun i ↦ (F i).monotoneOn_quantile) fun i ↦ ?_
    filter_upwards [hnonneg_coord] with ω hω
    exact abs_of_nonneg (hω i)
  simpa only [habs_eq] using
    maxExpectedProduct_eq_of_comonotone_abs_nonneg hX hcom hnonneg hq'

/-- For non-negative probability marginals `F : Fin d → Measure ℝ` whose comonotone quantile
product is integrable on `(0, 1)`, the supremum expected product equals
`∫ u in 0..1, ∏ i, (F i).quantile u`, attained canonically on `(ℝ, unitUniformMeasure)`. -/
theorem maxExpectedProduct_nonneg_eq {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Iio 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, (F i).quantile u) (Set.Ioo 0 1) volume) :
    maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, (F i).quantile u :=
  (expectedProduct_quantile_eq_maxExpectedProduct_nonneg hF hq
    (HasLaw.id (μ := unitUniformMeasure))).2

/-- Canonical attainment of `maxExpectedProduct` for non-negative marginals on
`(ℝ, unitUniformMeasure)`. -/
theorem expectedProduct_unitUniformMeasure_quantile_eq_maxExpectedProduct_nonneg
    {d : ℕ} (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, F i (Set.Iio 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, (F i).quantile u) (Set.Ioo 0 1) volume) :
    expectedProduct unitUniformMeasure (fun i u ↦ (F i).quantile u) = maxExpectedProduct F :=
  (expectedProduct_quantile_eq_maxExpectedProduct_nonneg hF hq
    (HasLaw.id (μ := unitUniformMeasure))).1

/-- **Logarithmic Jensen lower bound**: for strictly positive marginals `F i` with integrable
logarithms, any random vector `X` with `X_i ∼ F_i` and integrable product satisfies
`Real.exp (∑ i, ∫ x, Real.log x ∂F i) ≤ expectedProduct P X`. -/
theorem exp_sum_integral_log_le_expectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hF : ∀ i, F i (Set.Iic 0) = 0)
    (hlog : ∀ i, Integrable Real.log (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P) :
    Real.exp (∑ i, ∫ x, Real.log x ∂F i) ≤ expectedProduct P X := by
  have hpos_i : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω := by
    intro i
    have h1 : ∀ᵐ x ∂(F i), 0 < x := ae_pos_of_Iic_eq_zero (hF i)
    exact (ae_map_iff (hX i).aemeasurable measurableSet_Ioi).mp ((hX i).map_eq ▸ h1)
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω := eventually_all.mpr hpos_i
  have hlog_int_i : ∀ i, Integrable (fun ω ↦ Real.log (X i ω)) P := fun i ↦
    (integrable_map_measure Real.measurable_log.aestronglyMeasurable (hX i).aemeasurable).mp
      ((hX i).map_eq ▸ hlog i)
  have hlog_sum_int : Integrable (fun ω ↦ ∑ i, Real.log (X i ω)) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hlog_int_i i
  have hexp_ae : (fun ω ↦ Real.exp (∑ i, Real.log (X i ω))) =ᵐ[P] fun ω ↦ ∏ i, X i ω := by
    filter_upwards [hpos] with ω hω
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hω i)
  have hexp_int : Integrable (Real.exp ∘ fun ω ↦ ∑ i, Real.log (X i ω)) P :=
    hint.congr hexp_ae.symm
  have hjensen :
      Real.exp (∫ ω, ∑ i, Real.log (X i ω) ∂P) ≤
        ∫ ω, Real.exp (∑ i, Real.log (X i ω)) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hlog_sum_int hexp_int
  have hsum_int_eq : (∫ ω, ∑ i, Real.log (X i ω) ∂P) = ∑ i, ∫ x, Real.log x ∂F i := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hlog_int_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hX i).map_eq, integral_map (hX i).aemeasurable Real.measurable_log.aestronglyMeasurable]
  rw [hsum_int_eq, integral_congr_ae hexp_ae, ← expectedProduct_def] at hjensen
  exact hjensen

/-- Under strictly positive marginals `F i` with integrable logarithms, if a random vector `X`
with `X_i ∼ F_i` satisfies the log-mixing condition `∑ i, Real.log (X i ω) = c` a.s., then
`minExpectedProduct F = Real.exp c` and `X` attains this minimum. -/
theorem minExpectedProduct_nonneg_of_log_sum_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} {c : ℝ}
    (hF : ∀ i, F i (Set.Iic 0) = 0)
    (hlog : ∀ i, Integrable Real.log (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hmix : ∀ᵐ ω ∂P, ∑ i, Real.log (X i ω) = c) :
    minExpectedProduct F = Real.exp c ∧ expectedProduct P X = Real.exp c := by
  have hpos_i : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω := by
    intro i
    exact (ae_map_iff (hX i).aemeasurable measurableSet_Ioi).mp
      ((hX i).map_eq ▸ ae_pos_of_Iic_eq_zero (hF i))
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < X i ω := eventually_all.mpr hpos_i
  have hprod_ae : (fun ω ↦ ∏ i, X i ω) =ᵐ[P] fun _ ↦ Real.exp c := by
    filter_upwards [hpos, hmix] with ω hω hc
    rw [← hc, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hω i)).symm
  have hint_X : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    (integrable_const (Real.exp c)).congr hprod_ae.symm
  have hexp_X : expectedProduct P X = Real.exp c := by
    rw [expectedProduct_def, integral_congr_ae hprod_ae, integral_const]
    simp [measureReal_def]
  have hlog_int_i : ∀ i, Integrable (fun ω ↦ Real.log (X i ω)) P := fun i ↦
    (integrable_map_measure Real.measurable_log.aestronglyMeasurable (hX i).aemeasurable).mp
      ((hX i).map_eq ▸ hlog i)
  have hsum_eq_c : (∑ i, ∫ x, Real.log x ∂F i) = c := by
    calc (∑ i, ∫ x, Real.log x ∂F i)
        = ∑ i, ∫ ω, Real.log (X i ω) ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← (hX i).map_eq,
            integral_map (hX i).aemeasurable Real.measurable_log.aestronglyMeasurable]
      _ = ∫ ω, ∑ i, Real.log (X i ω) ∂P :=
          (integral_finsetSum Finset.univ fun i _ ↦ hlog_int_i i).symm
      _ = ∫ _ : Ω, c ∂P := integral_congr_ae hmix
      _ = c := by simp [measureReal_def]
  have hmem : Real.exp c ∈ productExpectationSet F := by
    rw [← hexp_X]
    exact expectedProduct_mem_productExpectationSet hX hint_X
  have hlb : ∀ r ∈ productExpectationSet F, Real.exp c ≤ r := by
    rw [productExpectationSet_def]
    rintro r ⟨π, hprob, hπ, hint, rfl⟩
    have hY : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, hπ.marginal_eq i⟩
    have hj := exp_sum_integral_log_le_expectedProduct hF hlog hY hint
    rw [hsum_eq_c, expectedProduct_def] at hj
    exact hj
  have hmin : minExpectedProduct F = Real.exp c := by
    rw [minExpectedProduct_def]
    exact le_antisymm (csInf_le ⟨Real.exp c, hlb⟩ hmem) (le_csInf ⟨Real.exp c, hmem⟩ hlb)
  exact ⟨hmin, hexp_X⟩

/-! ### 2. Mixed-Moment Power Bounds for Non-Negative Marginals -/

private lemma map_pow_Iio_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (k : ℕ) :
    (μ.map fun x : ℝ ↦ x ^ k) (Set.Iio 0) = 0 := by
  have hae : ∀ᵐ x ∂μ, 0 ≤ x ^ k := by
    filter_upwards [ae_nonneg_of_Iio_eq_zero hμ] with x hx
    exact pow_nonneg hx k
  have hmeas : Measurable (fun x : ℝ ↦ x ^ k) := measurable_id.pow_const k
  have h1 : ∀ᵐ y ∂(μ.map fun x : ℝ ↦ x ^ k), 0 ≤ y :=
    (ae_map_iff hmeas.aemeasurable measurableSet_Ici).mpr hae
  rw [ae_iff] at h1
  have hsub : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by ext y; simp
  rwa [hsub] at h1

private lemma map_pow_Iic_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iic 0) = 0) (k : ℕ) :
    (μ.map fun x : ℝ ↦ x ^ k) (Set.Iic 0) = 0 := by
  have hae : ∀ᵐ x ∂μ, 0 < x ^ k := by
    filter_upwards [ae_pos_of_Iic_eq_zero hμ] with x hx
    exact pow_pos hx k
  have hmeas : Measurable (fun x : ℝ ↦ x ^ k) := measurable_id.pow_const k
  have h1 : ∀ᵐ y ∂(μ.map fun x : ℝ ↦ x ^ k), 0 < y :=
    (ae_map_iff hmeas.aemeasurable measurableSet_Ioi).mpr hae
  rw [ae_iff] at h1
  have hsub : {y : ℝ | ¬ 0 < y} = Set.Iic 0 := by ext y; simp
  rwa [hsub] at h1

private lemma quantile_map_pow_eq_pow_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (k : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (μ.map fun x : ℝ ↦ x ^ k).quantile u = (μ.quantile u) ^ k :=
  Measure.quantile_map_of_monotoneOn ordConnected_Ici (ae_nonneg_of_Iio_eq_zero hμ)
    (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy k)
    (continuous_pow k).continuousOn hu0 hu1

/-- Attainment of the upper bound on `k`-th order mixed moments `𝔼[∏ i, X_i ^ (k i)]` for
non-negative marginals by the comonotonic vector `X i ω := (F i).quantile (U ω)`. -/
theorem expectedProduct_pow_quantile_eq_maxExpectedProduct_pow_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, F i (Set.Iio 0) = 0) (k : Fin d → ℕ)
    (hq : IntegrableOn (fun u ↦ ∏ i, (F i).quantile u ^ k i) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    expectedProduct P (fun i ω ↦ (F i).quantile (U ω) ^ k i) =
        maxExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i) ∧
      maxExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i) =
        ∫ u in (0 : ℝ)..1, ∏ i, (F i).quantile u ^ k i := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i
  have hG_nn : ∀ i, G i (Set.Iio 0) = 0 := fun i ↦ map_pow_Iio_zero_eq_zero (hF i) (k i)
  have hq_ae : (fun u ↦ ∏ i, (G i).quantile u) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ ∏ i, (F i).quantile u ^ k i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Finset.prod_congr rfl fun i _ ↦ quantile_map_pow_eq_pow_quantile (hF i) (k i) hu.1 hu.2
  have hq_G : IntegrableOn (fun u ↦ ∏ i, (G i).quantile u) (Set.Ioo 0 1) volume :=
    hq.congr hq_ae.symm
  have hmain := expectedProduct_quantile_eq_maxExpectedProduct_nonneg hG_nn hq_G hU
  have hprod_ae :
      (fun ω ↦ ∏ i, (F i).quantile (U ω) ^ k i) =ᵐ[P] fun ω ↦ ∏ i, (G i).quantile (U ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω hω
    exact Finset.prod_congr rfl fun i _ ↦
      (quantile_map_pow_eq_pow_quantile (hF i) (k i) hω.1 hω.2).symm
  have hint_eq :
      (∫ u in (0 : ℝ)..1, ∏ i, (G i).quantile u) =
        ∫ u in (0 : ℝ)..1, ∏ i, (F i).quantile u ^ k i := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact integral_congr_ae hq_ae
  refine ⟨?_, hmain.2.trans hint_eq⟩
  rw [expectedProduct_def, integral_congr_ae hprod_ae, ← expectedProduct_def]
  exact hmain.1

/-- For non-negative marginals `F : Fin d → Measure ℝ` and exponents `k : Fin d → ℕ`, the
supremum `k`-th order mixed moment equals `∫ u in 0..1, ∏ i, (F i).quantile u ^ k i`. -/
theorem maxExpectedProduct_pow_nonneg_eq {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Iio 0) = 0) (k : Fin d → ℕ)
    (hq : IntegrableOn (fun u ↦ ∏ i, (F i).quantile u ^ k i) (Set.Ioo 0 1) volume) :
    maxExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i) =
      ∫ u in (0 : ℝ)..1, ∏ i, (F i).quantile u ^ k i :=
  (expectedProduct_pow_quantile_eq_maxExpectedProduct_pow_nonneg hF k hq
    (HasLaw.id (μ := unitUniformMeasure))).2

/-- For strictly positive marginals `F i` with integrable logarithms and exponents `k : Fin d → ℕ`,
if `X_i ∼ F_i` satisfies `∑ i, (k i : ℝ) * Real.log (X i ω) = c` a.s., then the minimum `k`-th
order mixed moment equals `Real.exp c` and is attained by `X`. -/
theorem minExpectedProduct_pow_nonneg_of_weighted_log_sum_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} {c : ℝ} (k : Fin d → ℕ)
    (hF : ∀ i, F i (Set.Iic 0) = 0)
    (hlog : ∀ i, Integrable Real.log (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hmix : ∀ᵐ ω ∂P, ∑ i, (k i : ℝ) * Real.log (X i ω) = c) :
    minExpectedProduct (fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i) = Real.exp c ∧
      expectedProduct P (fun i ω ↦ X i ω ^ k i) = Real.exp c := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map fun x : ℝ ↦ x ^ k i
  have hG_pos : ∀ i, G i (Set.Iic 0) = 0 := fun i ↦ map_pow_Iic_zero_eq_zero (hF i) (k i)
  have hG_log : ∀ i, Integrable Real.log (G i) := by
    intro i
    have hmeas : Measurable (fun x : ℝ ↦ x ^ k i) := measurable_id.pow_const (k i)
    rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable hmeas.aemeasurable]
    have heq : Real.log ∘ (fun x : ℝ ↦ x ^ k i) = fun x ↦ (k i : ℝ) * Real.log x := by
      ext x
      exact Real.log_pow x (k i)
    rw [heq]
    exact (hlog i).const_mul (k i : ℝ)
  have hY : ∀ i, HasLaw (fun ω ↦ X i ω ^ k i) (G i) P := fun i ↦
    (hasLaw_map (measurable_id.pow_const (k i)).aemeasurable).comp (hX i)
  have hY_mix : ∀ᵐ ω ∂P, ∑ i, Real.log (X i ω ^ k i) = c := by
    filter_upwards [hmix] with ω hω
    simpa only [Real.log_pow] using hω
  exact minExpectedProduct_nonneg_of_log_sum_eq_const hG_pos hG_log hY hY_mix

/-! ### 3. Non-Positive Domain (Section 3.1.2, Proposition 3.2) -/

private lemma map_neg_Iic_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Ici 0) = 0) :
    (μ.map fun x : ℝ ↦ -x) (Set.Iic 0) = 0 := by
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext x; simp
  rw [hpre, hμ]

private lemma integrable_log_map_neg {μ : Measure ℝ}
    (hlog : Integrable (fun x ↦ Real.log |x|) μ) :
    Integrable Real.log (μ.map fun x : ℝ ↦ -x) := by
  rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable
    measurable_neg.aemeasurable]
  have heq : Real.log ∘ (fun x : ℝ ↦ -x) = fun x ↦ Real.log |x| := by
    ext x
    simp [Real.log_neg_eq_log, Real.log_abs]
  rw [heq]
  exact hlog

/-- For odd `d` and strictly negative marginals `F i` with integrable `log |·|`, if `X_i ∼ F_i`
satisfies `∑ i, Real.log |X i ω| = c` a.s., then `maxExpectedProduct F = -Real.exp c` and `X`
attains this maximum. -/
theorem maxExpectedProduct_nonpos_odd_of_log_abs_sum_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : Odd d) {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} {c : ℝ}
    (hF : ∀ i, F i (Set.Ici 0) = 0)
    (hlog : ∀ i, Integrable (fun x ↦ Real.log |x|) (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hmix : ∀ᵐ ω ∂P, ∑ i, Real.log |X i ω| = c) :
    maxExpectedProduct F = -Real.exp c ∧ expectedProduct P X = -Real.exp c := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map fun x : ℝ ↦ -x
  have hY : ∀ i, HasLaw (fun ω ↦ -X i ω) (G i) P := fun i ↦
    (hasLaw_map measurable_neg.aemeasurable).comp (hX i)
  have hY_mix : ∀ᵐ ω ∂P, ∑ i, Real.log (-X i ω) = c := by
    filter_upwards [hmix] with ω hω
    simpa only [Real.log_neg_eq_log, Real.log_abs] using hω
  have hmin := minExpectedProduct_nonneg_of_log_sum_eq_const
    (fun i ↦ map_neg_Iic_zero_eq_zero (hF i)) (fun i ↦ integrable_log_map_neg (hlog i)) hY hY_mix
  have hM : maxExpectedProduct F = -Real.exp c := by
    rw [maxExpectedProduct_eq_neg_minExpectedProduct_map_neg_of_odd hd F, hmin.1]
  have hEX : expectedProduct P X = -Real.exp c := by
    have hprod_neg : (fun ω ↦ ∏ i, -X i ω) = fun ω ↦ -(∏ i, X i ω) := by
      ext ω
      simp [Finset.prod_neg, hd.neg_one_pow]
    have h1 : -expectedProduct P X = Real.exp c := by
      rw [expectedProduct_def, ← integral_neg]
      simpa only [expectedProduct_def, hprod_neg] using hmin.2
    linarith
  exact ⟨hM, hEX⟩

/-- Attainment of the minimum expected product for odd `d` and non-positive marginals by the
comonotonic random vector `X i ω := (F i).quantile (U ω)`. -/
theorem expectedProduct_quantile_eq_minExpectedProduct_nonpos_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : Odd d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Ioi 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    expectedProduct P (fun i ω ↦ (F i).quantile (U ω)) = minExpectedProduct F ∧
      minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX : ∀ i, HasLaw (fun ω ↦ (F i).quantile (U ω)) (F i) P := fun i ↦
    hasLaw_quantile_comp_unitUniform hU
  have hcom : IsComonotoneFamily P (fun i ω ↦ |(F i).quantile (U ω)|) :=
    isComonotoneFamily_abs_quantile_of_nonpos hF hU
  have hnonpos : ∀ᵐ ω ∂P, ∏ i, (F i).quantile (U ω) ≤ 0 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω hω
    have hcoord : ∀ i, (F i).quantile (U ω) ≤ 0 := fun i ↦
      Set.OrdConnected.quantile_mem ordConnected_Iic (ae_nonpos_of_Ioi_eq_zero (hF i)) hω.1 hω.2
    have hneg_nn : 0 ≤ ∏ i, -(F i).quantile (U ω) :=
      Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hcoord i)
    rw [Finset.prod_neg, Finset.card_fin, hd.neg_one_pow] at hneg_nn
    linarith
  exact minExpectedProduct_eq_of_comonotone_abs_nonpos hX hcom hnonpos hq

/-- For odd `d` and non-positive marginals `F : Fin d → Measure ℝ`, the minimum expected product
equals `-∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem minExpectedProduct_nonpos_odd_eq {d : ℕ} (hd : Odd d) (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Ioi 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u :=
  (expectedProduct_quantile_eq_minExpectedProduct_nonpos_odd hd hF hq
    (HasLaw.id (μ := unitUniformMeasure))).2

/-- **Logarithmic Jensen upper bound for odd `d` and strictly negative marginals**:
if `X_i ∼ F_i` has integrable product, then
`expectedProduct P X ≤ -Real.exp (∑ i, ∫ x, Real.log |x| ∂F i)`. -/
theorem expectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : Odd d) {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ}
    (hF : ∀ i, F i (Set.Ici 0) = 0)
    (hlog : ∀ i, Integrable (fun x ↦ Real.log |x|) (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P) :
    expectedProduct P X ≤ -Real.exp (∑ i, ∫ x, Real.log |x| ∂F i) := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map fun x : ℝ ↦ -x
  have hY : ∀ i, HasLaw (fun ω ↦ -X i ω) (G i) P := fun i ↦
    (hasLaw_map measurable_neg.aemeasurable).comp (hX i)
  have hprod_neg : (fun ω ↦ ∏ i, -X i ω) = fun ω ↦ -(∏ i, X i ω) := by
    ext ω
    simp [Finset.prod_neg, hd.neg_one_pow]
  have hint_Y : Integrable (fun ω ↦ ∏ i, -X i ω) P := by
    rw [hprod_neg]
    exact hint.neg
  have hj := exp_sum_integral_log_le_expectedProduct
    (fun i ↦ map_neg_Iic_zero_eq_zero (hF i)) (fun i ↦ integrable_log_map_neg (hlog i)) hY hint_Y
  have hsum_eq : (∑ i, ∫ x, Real.log x ∂G i) = ∑ i, ∫ x, Real.log |x| ∂F i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_map measurable_neg.aemeasurable Real.measurable_log.aestronglyMeasurable]
    simp only [Real.log_neg_eq_log, Real.log_abs]
  have hEY : expectedProduct P (fun i ω ↦ -X i ω) = -expectedProduct P X := by
    rw [expectedProduct_def, expectedProduct_def, hprod_neg, integral_neg]
  rw [hsum_eq, hEY] at hj
  linarith

/-- For odd `d` and strictly negative marginals `F i` with integrable `log |·|`, provided the
feasible coupling set `productExpectationSet F` is nonempty (e.g. when every marginal is
integrable), `maxExpectedProduct F ≤ -Real.exp (∑ i, ∫ x, Real.log |x| ∂F i)`. -/
theorem maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs {d : ℕ} (hd : Odd d)
    (F : Fin d → Measure ℝ)
    (hF : ∀ i, F i (Set.Ici 0) = 0)
    (hlog : ∀ i, Integrable (fun x ↦ Real.log |x|) (F i))
    (hne : (productExpectationSet F).Nonempty) :
    maxExpectedProduct F ≤ -Real.exp (∑ i, ∫ x, Real.log |x| ∂F i) := by
  rw [maxExpectedProduct_def]
  rw [productExpectationSet_def] at hne ⊢
  refine csSup_le hne ?_
  rintro r ⟨π, hprob, hπ, hint, rfl⟩
  have hY : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, hπ.marginal_eq i⟩
  simpa only [expectedProduct_def] using
    expectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs hd hF hlog hY hint

/-- Corollary of `maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs` when every
marginal `F i` has a finite first moment (so the independent product coupling witnesses
nonemptiness of `productExpectationSet F`). -/
theorem maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs_of_integrable
    {d : ℕ} (hd : Odd d) (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, F i (Set.Ici 0) = 0)
    (hlog : ∀ i, Integrable (fun x ↦ Real.log |x|) (F i))
    (hint : ∀ i, Integrable id (F i)) :
    maxExpectedProduct F ≤ -Real.exp (∑ i, ∫ x, Real.log |x| ∂F i) := by
  refine maxExpectedProduct_nonpos_odd_le_neg_exp_sum_integral_log_abs hd F hF hlog ?_
  rw [productExpectationSet_def]
  refine ⟨∫ x, ∏ i, x i ∂(Measure.pi F), Measure.pi F, inferInstance,
    TauCeti.Measure.isMultiCoupling_pi F, ?_, rfl⟩
  exact Integrable.fintype_prod (f := fun (_ : Fin d) (x : ℝ) ↦ x) hint

/-- Attainment of the maximum expected product for even `d` and non-positive marginals by the
comonotonic random vector `X i ω := (F i).quantile (U ω)`. -/
theorem expectedProduct_quantile_eq_maxExpectedProduct_nonpos_even {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : Even d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Ioi 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    expectedProduct P (fun i ω ↦ (F i).quantile (U ω)) = maxExpectedProduct F ∧
      maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hX : ∀ i, HasLaw (fun ω ↦ (F i).quantile (U ω)) (F i) P := fun i ↦
    hasLaw_quantile_comp_unitUniform hU
  have hcom : IsComonotoneFamily P (fun i ω ↦ |(F i).quantile (U ω)|) :=
    isComonotoneFamily_abs_quantile_of_nonpos hF hU
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ ∏ i, (F i).quantile (U ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_unitUniform hU] with ω hω
    have hcoord : ∀ i, (F i).quantile (U ω) ≤ 0 := fun i ↦
      Set.OrdConnected.quantile_mem ordConnected_Iic (ae_nonpos_of_Ioi_eq_zero (hF i)) hω.1 hω.2
    have hneg_nn : 0 ≤ ∏ i, -(F i).quantile (U ω) :=
      Finset.prod_nonneg fun i _ ↦ neg_nonneg.mpr (hcoord i)
    rw [Finset.prod_neg, Finset.card_fin, hd.neg_one_pow, one_mul] at hneg_nn
    exact hneg_nn
  exact maxExpectedProduct_eq_of_comonotone_abs_nonneg hX hcom hnonneg hq

/-- For even `d` and non-positive marginals `F : Fin d → Measure ℝ`, the maximum expected product
equals `∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem maxExpectedProduct_nonpos_even_eq {d : ℕ} (hd : Even d) (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Ioi 0) = 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u :=
  (expectedProduct_quantile_eq_maxExpectedProduct_nonpos_even hd hF hq
    (HasLaw.id (μ := unitUniformMeasure))).2

/-- For even `d` and strictly negative marginals `F i` with integrable `log |·|`, if `X_i ∼ F_i`
satisfies `∑ i, Real.log |X i ω| = c` a.s., then `minExpectedProduct F = Real.exp c` and `X`
attains this minimum. -/
theorem minExpectedProduct_nonpos_even_of_log_abs_sum_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : Even d) {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} {c : ℝ}
    (hF : ∀ i, F i (Set.Ici 0) = 0)
    (hlog : ∀ i, Integrable (fun x ↦ Real.log |x|) (F i))
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hmix : ∀ᵐ ω ∂P, ∑ i, Real.log |X i ω| = c) :
    minExpectedProduct F = Real.exp c ∧ expectedProduct P X = Real.exp c := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map fun x : ℝ ↦ -x
  have hY : ∀ i, HasLaw (fun ω ↦ -X i ω) (G i) P := fun i ↦
    (hasLaw_map measurable_neg.aemeasurable).comp (hX i)
  have hY_mix : ∀ᵐ ω ∂P, ∑ i, Real.log (-X i ω) = c := by
    filter_upwards [hmix] with ω hω
    simpa only [Real.log_neg_eq_log, Real.log_abs] using hω
  have hmin := minExpectedProduct_nonneg_of_log_sum_eq_const
    (fun i ↦ map_neg_Iic_zero_eq_zero (hF i)) (fun i ↦ integrable_log_map_neg (hlog i)) hY hY_mix
  have hm : minExpectedProduct F = Real.exp c := by
    rw [minExpectedProduct_eq_minExpectedProduct_map_neg_of_even hd F, hmin.1]
  have hEX : expectedProduct P X = Real.exp c := by
    have hprod_neg : (fun ω ↦ ∏ i, -X i ω) = fun ω ↦ ∏ i, X i ω := by
      ext ω
      simp [Finset.prod_neg, hd.neg_one_pow]
    simpa only [expectedProduct_def, hprod_neg] using hmin.2
  exact ⟨hm, hEX⟩

end Papers.arxiv_2303_17266
