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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Coupling.ProductRearrangement
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Pair

/-!
# Product-Expectation Bounds and Multivariate Comonotonicity (`arxiv_2303_17266`)

Formalization of Section 2 and Section 3.1 (the maximum and minimum product lemmas,
multivariate comonotonicity, `d`-variate upper-tail Fréchet bounds, and classical `d = 2`
product bounds) of Carole Bernard, Jinghui Chen, Ludger Rüschendorf, and Steven Vanduffel,
*Coskewness under dependence uncertainty* (`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.expectedProduct`,
  `Papers.arxiv_2303_17266.productExpectationSet`,
  `Papers.arxiv_2303_17266.minExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct`:
  product-expectation objective, feasible coupling set, and extremal values `m` and `M`.
- `Papers.arxiv_2303_17266.expectedProduct_mem_productExpectationSet`,
  `Papers.arxiv_2303_17266.integrable_prod_of_integrableOn_quantile_abs`,
  `Papers.arxiv_2303_17266.integrableOn_quantile_abs_of_memLp`: coupling membership,
  majorization integrability via AM-GM / quantile rearrangement, and `MemLp id d` sufficiency.
- `Papers.arxiv_2303_17266.IsComonotoneFamilyLaw`,
  `Papers.arxiv_2303_17266.IsComonotoneFamily`,
  `Papers.arxiv_2303_17266.comonotoneMultiCoupling`: multivariate comonotonicity predicates and
  canonical common-uniform quantile multi-coupling.
- `Papers.arxiv_2303_17266.lintegral_ofReal_prod_le_comonotoneMultiCoupling`,
  `Papers.arxiv_2303_17266.lintegral_ofReal_prod_eq_comonotone`:
  `d`-variate exceedance layer-cake upper-tail Fréchet bound and comonotonicity equality.
- `Papers.arxiv_2303_17266.expectedProduct_le_integral_quantile_abs`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_le_integral_quantile_abs`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_eq_of_comonotone_abs_nonneg`,
  `Papers.arxiv_2303_17266.neg_integral_quantile_abs_le_expectedProduct`,
  `Papers.arxiv_2303_17266.neg_integral_quantile_abs_le_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_eq_of_comonotone_abs_nonpos`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_two_eq`,
  `Papers.arxiv_2303_17266.minExpectedProduct_two_eq`:
  maximum/minimum product lemmas and classical `d = 2` bounds.

## Source correspondence

- Eq. (2.1)–(2.2) (Section 2): `Papers.arxiv_2303_17266.minExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_two_eq`,
  `Papers.arxiv_2303_17266.minExpectedProduct_two_eq`.
- Lemma 3.1, Eq. (3.1) (Section 3.1):
  `Papers.arxiv_2303_17266.maxExpectedProduct_le_integral_quantile_abs`,
  `Papers.arxiv_2303_17266.maxExpectedProduct_eq_of_comonotone_abs_nonneg`.
- Lemma 3.2, Eq. (3.2) (Section 3.1):
  `Papers.arxiv_2303_17266.neg_integral_quantile_abs_le_minExpectedProduct`,
  `Papers.arxiv_2303_17266.minExpectedProduct_eq_of_comonotone_abs_nonpos`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Multivariate Product-Expectation Problem -/

/-- The expected product `𝔼[∏ i, X i]` under a measure `P`. -/
def expectedProduct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : ℝ :=
  ∫ ω, ∏ i, X i ω ∂P

/-- Definitional unfolding of `Papers.arxiv_2303_17266.expectedProduct`. -/
theorem expectedProduct_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) :
    expectedProduct P X = ∫ ω, ∏ i, X i ω ∂P := (rfl)

/-- The set of achievable finite expected products `𝔼[∏ i, x i]` over all multi-marginal couplings
`π` of `F : Fin d → Measure ℝ` for which `π` is a probability measure and the product is
`π`-integrable. -/
def productExpectationSet {d : ℕ} (F : Fin d → Measure ℝ) : Set ℝ :=
  {r : ℝ | ∃ π : Measure (Fin d → ℝ),
    IsProbabilityMeasure π ∧
    TauCeti.Measure.IsMultiCoupling π F ∧
    Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π ∧
    ∫ x, ∏ i, x i ∂π = r}

/-- Definitional unfolding of `Papers.arxiv_2303_17266.productExpectationSet`. -/
theorem productExpectationSet_def {d : ℕ} (F : Fin d → Measure ℝ) :
    productExpectationSet F =
      {r : ℝ | ∃ π : Measure (Fin d → ℝ),
        IsProbabilityMeasure π ∧
        TauCeti.Measure.IsMultiCoupling π F ∧
        Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π ∧
        ∫ x, ∏ i, x i ∂π = r} := (rfl)

/-- The infimum of achievable product expectations over probability couplings with prescribed
marginals `F`. -/
def minExpectedProduct {d : ℕ} (F : Fin d → Measure ℝ) : ℝ :=
  sInf (productExpectationSet F)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.minExpectedProduct`. -/
theorem minExpectedProduct_def {d : ℕ} (F : Fin d → Measure ℝ) :
    minExpectedProduct F = sInf (productExpectationSet F) := (rfl)

/-- The supremum of achievable product expectations over probability couplings with prescribed
marginals `F`. -/
def maxExpectedProduct {d : ℕ} (F : Fin d → Measure ℝ) : ℝ :=
  sSup (productExpectationSet F)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.maxExpectedProduct`. -/
theorem maxExpectedProduct_def {d : ℕ} (F : Fin d → Measure ℝ) :
    maxExpectedProduct F = sSup (productExpectationSet F) := (rfl)

/-- Any random vector `(X_1, ..., X_d)` on a probability space with `X_i ∼ F_i` and integrable
product realizes a value in `productExpectationSet F`. -/
theorem expectedProduct_mem_productExpectationSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P) :
    expectedProduct P X ∈ productExpectationSet F := by
  have hmeas : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
  refine ⟨P.map (fun ω i ↦ X i ω), inferInstance, ⟨fun i ↦ ?_⟩, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hmeas]
    exact (hX i).map_eq
  · exact (integrable_map_measure (by fun_prop) hmeas).mpr hint
  · rw [expectedProduct_def]
    exact integral_map hmeas (by fun_prop)

private lemma integrable_of_lintegral_ofReal_abs_lt_top {d : ℕ} {π : Measure (Fin d → ℝ)}
    (hfin : (∫⁻ x, ENNReal.ofReal (∏ i, |x i|) ∂π) < ∞) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π := by
  refine ⟨(Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod] using hfin

private lemma integral_Ioo_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u = ∫ u in (0 : ℝ)..1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [← unitUniformMeasure_eq_Ioo]
  infer_instance

private lemma ae_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
    ext x; simp
  rw [hsub]
  exact hμ

private lemma quantile_nonneg_of_Iio_zero_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ μ.quantile u :=
  Set.OrdConnected.quantile_mem ordConnected_Ici (ae_nonneg_of_Iio_zero_eq_zero hμ) hu0 hu1

private lemma map_abs_Iio_zero_eq_zero (μ : Measure ℝ) : (μ.map (|·|)) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply continuous_abs.measurable measurableSet_Iio]
  have hemp : (|·| : ℝ → ℝ) ⁻¹' Set.Iio 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr (abs_nonneg x) hx
  rw [hemp, measure_empty]

private lemma quantile_map_abs_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] (u : ℝ) :
    0 ≤ (μ.map (|·|)).quantile u := by
  have hprob : IsProbabilityMeasure (μ.map (|·|)) := inferInstance
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [Measure.quantile_of_nonpos _ hu0]
  · rcases lt_or_ge u 1 with hu1 | hu1
    · exact quantile_nonneg_of_Iio_zero_eq_zero (map_abs_Iio_zero_eq_zero μ) hu0 hu1
    · rcases eq_or_lt_of_le hu1 with rfl | hu1'
      · rw [Measure.quantile_def]
        by_cases hne : {x : ℝ | (1 : ℝ) ≤ cdf (μ.map (|·|)) x}.Nonempty
        · refine le_csInf hne fun x hx ↦ ?_
          by_contra hx0
          push Not at hx0
          have h0 : cdf (μ.map (|·|)) x = 0 := by
            rw [cdf_eq_real, measureReal_def]
            have hle : (μ.map (|·|)) (Set.Iic x) ≤ (μ.map (|·|)) (Set.Iio 0) :=
              measure_mono (Set.Iic_subset_Iio.mpr hx0)
            rw [map_abs_Iio_zero_eq_zero] at hle
            simp [nonpos_iff_eq_zero.mp hle]
          have hx1 : (1 : ℝ) ≤ cdf (μ.map (|·|)) x := hx
          linarith
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      · simp [Measure.quantile_of_one_lt _ hu1']

/-! ### 2. Multivariate Comonotonicity and `d`-Variate Upper-Tail Fréchet Bound -/

/-- A joint distribution `π` on `ℝᵈ` is **comonotone** if it is the pushforward of some real
probability law `η` along a family of monotone functions `f i : ℝ → ℝ`. -/
def IsComonotoneFamilyLaw {d : ℕ} (π : Measure (Fin d → ℝ)) : Prop :=
  ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f : Fin d → ℝ → ℝ),
    (∀ i, Monotone (f i)) ∧ π = η.map (fun z i ↦ f i z)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.IsComonotoneFamilyLaw`. -/
theorem isComonotoneFamilyLaw_def {d : ℕ} (π : Measure (Fin d → ℝ)) :
    IsComonotoneFamilyLaw π ↔
      ∃ (η : Measure ℝ) (_ : IsProbabilityMeasure η) (f : Fin d → ℝ → ℝ),
        (∀ i, Monotone (f i)) ∧ π = η.map (fun z i ↦ f i z) := Iff.rfl

/-- A `d`-tuple of random variables `X : Fin d → Ω → ℝ` under `P` is **comonotone** if its joint
law `P.map (fun ω i ↦ X i ω)` satisfies `IsComonotoneFamilyLaw`. -/
def IsComonotoneFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : Prop :=
  IsComonotoneFamilyLaw (P.map fun ω i ↦ X i ω)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.IsComonotoneFamily`. -/
theorem isComonotoneFamily_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) :
    IsComonotoneFamily P X ↔ IsComonotoneFamilyLaw (P.map fun ω i ↦ X i ω) := Iff.rfl

/-- The canonical comonotone multi-marginal coupling of `F : Fin d → Measure ℝ`, realized as
the pushforward of the uniform distribution on `(0, 1)` by `u ↦ (fun i ↦ (F i).quantile u)`. -/
def comonotoneMultiCoupling {d : ℕ} (F : Fin d → Measure ℝ) : Measure (Fin d → ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u i ↦ (F i).quantile u)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.comonotoneMultiCoupling`. -/
theorem comonotoneMultiCoupling_def {d : ℕ} (F : Fin d → Measure ℝ) :
    comonotoneMultiCoupling F =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u i ↦ (F i).quantile u) := (rfl)

/-- `comonotoneMultiCoupling F` is a probability measure. -/
instance instIsProbabilityMeasureComonotoneMultiCoupling {d : ℕ} (F : Fin d → Measure ℝ) :
    IsProbabilityMeasure (comonotoneMultiCoupling F) := by
  have hprobU : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_Ioo
  rw [comonotoneMultiCoupling_def]
  infer_instance

/-- The canonical comonotone quantile coupling `comonotoneMultiCoupling F` is a multi-marginal
coupling of `F`. -/
theorem isMultiCoupling_comonotoneMultiCoupling {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] :
    TauCeti.Measure.IsMultiCoupling (comonotoneMultiCoupling F) F := by
  refine ⟨fun i ↦ ?_⟩
  have hmeas : Measurable (fun (u : ℝ) j ↦ (F j).quantile u) :=
    Measurable.of_eval fun j ↦ Measure.measurable_quantile (F j)
  rw [comonotoneMultiCoupling_def, Measure.map_map (measurable_pi_apply i) hmeas]
  exact (F i).map_quantile_volume_Ioo

private noncomputable def clampUnitQuantile (F : Measure ℝ) (z : ℝ) : ℝ :=
  F.quantile (Real.sigmoid z)

private lemma monotone_clampUnitQuantile (F : Measure ℝ) : Monotone (clampUnitQuantile F) := by
  intro a b hab
  exact F.monotoneOn_quantile (Real.range_sigmoid ▸ Set.mem_range_self a)
    (Real.range_sigmoid ▸ Set.mem_range_self b) (Real.sigmoid_monotone hab)

private noncomputable def logitFun (u : ℝ) : ℝ :=
  -Real.log (u⁻¹ - 1)

private lemma measurable_logitFun : Measurable logitFun := by
  unfold logitFun
  fun_prop

private lemma sigmoid_logitFun {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sigmoid (logitFun u) = u := by
  have hpos : 0 < u⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hu.1).mpr hu.2)
  simp [logitFun, Real.sigmoid_def, Real.exp_log hpos]

/-- `comonotoneMultiCoupling F` is a comonotone joint law. -/
theorem isComonotoneFamilyLaw_comonotoneMultiCoupling {d : ℕ} (F : Fin d → Measure ℝ) :
    IsComonotoneFamilyLaw (comonotoneMultiCoupling F) := by
  let U : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprobU : IsProbabilityMeasure U := isProbabilityMeasure_volume_Ioo
  refine ⟨U.map logitFun, inferInstance,
    fun i ↦ clampUnitQuantile (F i), fun i ↦ monotone_clampUnitQuantile (F i), ?_⟩
  have hmeas_c : Measurable (fun (z : ℝ) i ↦ clampUnitQuantile (F i) z) :=
    Measurable.of_eval fun i ↦ (monotone_clampUnitQuantile (F i)).measurable
  rw [comonotoneMultiCoupling_def, Measure.map_map hmeas_c measurable_logitFun]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  ext i
  simp [clampUnitQuantile, sigmoid_logitFun hu]

/-- If `X i =ᵐ[P] f i ∘ Z` for monotone functions `f i` and an a.e.-measurable real random
variable `Z`, then `X` is a comonotone family under `P`. -/
theorem isComonotoneFamily_of_comp_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {f : Fin d → ℝ → ℝ} (hf : ∀ i, Monotone (f i))
    (hX : ∀ i, X i =ᵐ[P] fun ω ↦ f i (Z ω)) :
    IsComonotoneFamily P X := by
  refine ⟨P.map Z, inferInstance, f, hf, ?_⟩
  have hae : (fun ω i ↦ X i ω) =ᵐ[P] fun ω i ↦ f i (Z ω) := by
    filter_upwards [ae_all_iff.mpr hX] with ω hω
    exact funext hω
  have hmeas_f : Measurable (fun (z : ℝ) i ↦ f i z) :=
    Measurable.of_eval fun i ↦ (hf i).measurable
  change P.map (fun ω i ↦ X i ω) = (P.map Z).map (fun z i ↦ f i z)
  rw [Measure.map_congr hae, AEMeasurable.map_map_of_aemeasurable hmeas_f.aemeasurable hZ]
  rfl

/-- If `X i =ᵐ[P] f i ∘ Z` where `Z` takes values a.e. in `(0, 1)` and each `f i` is monotone on
`(0, 1)`, then `X` is a comonotone family under `P`. -/
theorem isComonotoneFamily_of_comp_monotoneOn_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Fin d → Ω → ℝ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZIoo : ∀ᵐ ω ∂P, Z ω ∈ Set.Ioo (0 : ℝ) 1) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, MonotoneOn (f i) (Set.Ioo (0 : ℝ) 1))
    (hX : ∀ i, X i =ᵐ[P] fun ω ↦ f i (Z ω)) :
    IsComonotoneFamily P X := by
  let g : Fin d → ℝ → ℝ := fun i z ↦ f i (Real.sigmoid z)
  have hg : ∀ i, Monotone (g i) := fun i a b hab ↦
    hf i (Real.range_sigmoid ▸ Set.mem_range_self a)
      (Real.range_sigmoid ▸ Set.mem_range_self b) (Real.sigmoid_monotone hab)
  refine isComonotoneFamily_of_comp_monotone (measurable_logitFun.comp_aemeasurable hZ) hg
    fun i ↦ ?_
  filter_upwards [hX i, hZIoo] with ω hω hu
  change X i ω = f i (Real.sigmoid (logitFun (Z ω)))
  rw [hω, sigmoid_logitFun hu]

private lemma lintegral_ofReal_prod_eq_lintegral_pi_Ioi {d : ℕ} {π : Measure (Fin d → ℝ)}
    [IsFiniteMeasure π] (hπ_nonneg : ∀ᵐ x ∂π, ∀ i : Fin d, 0 ≤ x i) :
    ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂π =
      ∫⁻ t : Fin d → ℝ, π {x | ∀ i, t i < x i}
        ∂(Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ioi 0)) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hprod_eq : (fun x : Fin d → ℝ ↦ ENNReal.ofReal (∏ i, x i)) =ᵐ[π]
      fun x : Fin d → ℝ ↦ ∏ i, ENNReal.ofReal (x i) := by
    filter_upwards [hπ_nonneg] with x hx
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hx i
  rw [lintegral_congr_ae hprod_eq]
  have hlayer (x : Fin d → ℝ) :
      (∏ i, ENNReal.ofReal (x i)) =
        ∫⁻ t : Fin d → ℝ,
          ({t : Fin d → ℝ | ∀ i, t i < x i}).indicator 1 t
          ∂Measure.pi (fun _ : Fin d ↦ μI) := by
    have hrect : {t : Fin d → ℝ | ∀ i, t i < x i} = Set.univ.pi (fun i ↦ Set.Iio (x i)) := by
      ext t; simp
    rw [hrect, lintegral_indicator_one (MeasurableSet.univ_pi fun i ↦ measurableSet_Iio),
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_Iio]
    rcases le_or_gt (x i) 0 with hxi | hxi
    · have hemp : Set.Iio (x i) ∩ Set.Ioi (0 : ℝ) = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro hlt
        exact not_lt.mpr (hlt.le.trans hxi)
      rw [hemp, measure_empty, ENNReal.ofReal_eq_zero.mpr hxi]
    · have hinter : Set.Iio (x i) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (x i) := by
        ext t; simp [and_comm]
      rw [hinter, Real.volume_Ioo, sub_zero]
  simp_rw [hlayer]
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | ∀ i, p.2 i < p.1 i}
  have hS : MeasurableSet S := by
    have hS_eq : S = ⋂ i : Fin d, {p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 i < p.1 i} := by
      ext p; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst)
  have h_ind_eq (x t : Fin d → ℝ) :
      ({t' : Fin d → ℝ | ∀ i, t' i < x i}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) t =
        S.indicator (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞) (x, t) := by
    by_cases h : ∀ i, t i < x i
    · have hx : t ∈ {t' : Fin d → ℝ | ∀ i, t' i < x i} := h
      have hp : (x, t) ∈ S := h
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hp]; rfl
    · have hx : t ∉ {t' : Fin d → ℝ | ∀ i, t' i < x i} := h
      have hp : (x, t) ∉ S := h
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hp]
  simp_rw [h_ind_eq]
  have hmeas_ind : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      S.indicator (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞) p :=
    measurable_const.indicator hS
  rw [← lintegral_prod _ hmeas_ind.aemeasurable, lintegral_prod_symm _ hmeas_ind.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hsec : (fun x : Fin d → ℝ ↦ S.indicator (1 : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ≥0∞) (x, t)) =
      ({x : Fin d → ℝ | ∀ i, t i < x i}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) := by
    ext x
    by_cases h : ∀ i, t i < x i
    · have hx : x ∈ {x' : Fin d → ℝ | ∀ i, t i < x' i} := h
      have hp : (x, t) ∈ S := h
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hp]; rfl
    · have hx : x ∉ {x' : Fin d → ℝ | ∀ i, t i < x' i} := h
      have hp : (x, t) ∉ S := h
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hp]
  have hmeas_t : MeasurableSet {x : Fin d → ℝ | ∀ i, t i < x i} := by
    have hrect : {x : Fin d → ℝ | ∀ i, t i < x i} = Set.univ.pi (fun i ↦ Set.Ioi (t i)) := by
      ext x; simp
    rw [hrect]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioi
  rw [hsec, lintegral_indicator_one hmeas_t]

private lemma ae_nonneg_of_isMultiCoupling_of_Iio_zero {d : ℕ} {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π F)
    (hF : ∀ i, F i (Set.Iio 0) = 0) :
    ∀ᵐ x ∂π, ∀ i : Fin d, 0 ≤ x i := by
  rw [eventually_all]
  intro i
  have hmp : MeasurePreserving (Function.eval i) π (F i) :=
    ⟨measurable_pi_apply i, hπ.marginal_eq i⟩
  exact hmp.quasiMeasurePreserving.ae (ae_nonneg_of_Iio_zero_eq_zero (hF i))

private lemma measure_iInter_Ioi_le_iInf {d : ℕ} {F : Fin d → Measure ℝ}
    {π : Measure (Fin d → ℝ)}
    (hπ : TauCeti.Measure.IsMultiCoupling π F) (t : Fin d → ℝ) (i₀ : Fin d) :
    π {x : Fin d → ℝ | ∀ i, t i < x i} ≤ F i₀ (Set.Ioi (t i₀)) := by
  calc π {x : Fin d → ℝ | ∀ i, t i < x i}
      ≤ π (Function.eval i₀ ⁻¹' Set.Ioi (t i₀)) :=
        measure_mono fun x hx ↦ hx i₀
    _ = F i₀ (Set.Ioi (t i₀)) := by
        rw [← Measure.map_apply (measurable_pi_apply i₀) measurableSet_Ioi, hπ.marginal_eq i₀]

private lemma measure_iInter_Ioi_comonotoneMultiCoupling {d : ℕ} [NeZero d]
    (F : Fin d → Measure ℝ) (t : Fin d → ℝ) :
    comonotoneMultiCoupling F {x : Fin d → ℝ | ∀ i, t i < x i} =
      ENNReal.ofReal (1 - Finset.univ.sup' Finset.univ_nonempty fun i ↦ cdf (F i) (t i)) := by
  have hmeas_q : Measurable (fun (u : ℝ) i ↦ (F i).quantile u) :=
    Measurable.of_eval fun i ↦ Measure.measurable_quantile (F i)
  have hrect : MeasurableSet {x : Fin d → ℝ | ∀ i, t i < x i} := by
    have hrect_eq : {x : Fin d → ℝ | ∀ i, t i < x i} =
        Set.univ.pi (fun i ↦ Set.Ioi (t i)) := by
      ext x; simp
    rw [hrect_eq]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioi
  have hpre : (fun (u : ℝ) i ↦ (F i).quantile u) ⁻¹' {x : Fin d → ℝ | ∀ i, t i < x i} ∩
      Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (Finset.univ.sup' Finset.univ_nonempty fun i ↦ cdf (F i) (t i)) 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo,
      Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hu, hu0, hu1⟩
      exact ⟨fun i ↦ (Measure.lt_quantile_iff (F i) hu0 hu1).mp (hu i), hu1⟩
    · rintro ⟨hsup, hu1⟩
      have hu0 : 0 < u := by
        let i₀ : Fin d := ⟨0, NeZero.pos d⟩
        exact (cdf_nonneg (F i₀) (t i₀)).trans_lt (hsup i₀)
      exact ⟨fun i ↦ (Measure.lt_quantile_iff (F i) hu0 hu1).mpr (hsup i), hu0, hu1⟩
  rw [comonotoneMultiCoupling_def, Measure.map_apply hmeas_q hrect,
    Measure.restrict_apply (hmeas_q hrect), hpre, Real.volume_Ioo]

private lemma measure_iInter_Ioi_le_comonotoneMultiCoupling {d : ℕ} [NeZero d]
    {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {π : Measure (Fin d → ℝ)}
    (hπ : TauCeti.Measure.IsMultiCoupling π F) (t : Fin d → ℝ) :
    π {x : Fin d → ℝ | ∀ i, t i < x i} ≤
      comonotoneMultiCoupling F {x : Fin d → ℝ | ∀ i, t i < x i} := by
  rw [measure_iInter_Ioi_comonotoneMultiCoupling F t]
  let c : Fin d → ℝ := fun i ↦ cdf (F i) (t i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  calc π {x : Fin d → ℝ | ∀ i, t i < x i}
      ≤ F i₀ (Set.Ioi (t i₀)) := measure_iInter_Ioi_le_iInf hπ t i₀
    _ = 1 - F i₀ (Set.Iic (t i₀)) := by
        rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    _ = 1 - ENNReal.ofReal (c i₀) := by
        rw [ofReal_cdf]
    _ = ENNReal.ofReal (1 - c i₀) := by
        rw [ENNReal.ofReal_sub 1 (cdf_nonneg (F i₀) (t i₀)), ENNReal.ofReal_one]
    _ = ENNReal.ofReal (1 - Finset.univ.sup' Finset.univ_nonempty c) := by rw [← hi₀]

/-- **Multivariate upper-tail Fréchet bound (unconditional `ℝ≥0∞` form)**:
for any family of nonnegative probability measures `F : Fin d → Measure ℝ` and any probability
multi-marginal coupling `π` of `F`, the product integral `∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂π`
is bounded above by `∫⁻ u in Set.Ioo 0 1, ENNReal.ofReal (∏ i, (F i).quantile u)`. -/
theorem lintegral_ofReal_prod_le_comonotoneMultiCoupling {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i, F i (Set.Iio 0) = 0)
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F) :
    (∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂π) ≤
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (F i).quantile u) := by
  have hmeas_q : Measurable (fun (u : ℝ) i ↦ (F i).quantile u) :=
    Measurable.of_eval fun i ↦ Measure.measurable_quantile (F i)
  have hcom_eq :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (F i).quantile u) =
        ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂(comonotoneMultiCoupling F) := by
    rw [comonotoneMultiCoupling_def, lintegral_map (by fun_prop) hmeas_q]
  rw [hcom_eq]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have : NeZero d := ⟨hd⟩
    rw [lintegral_ofReal_prod_eq_lintegral_pi_Ioi (ae_nonneg_of_isMultiCoupling_of_Iio_zero hπ hF),
      lintegral_ofReal_prod_eq_lintegral_pi_Ioi
        (ae_nonneg_of_isMultiCoupling_of_Iio_zero (isMultiCoupling_comonotoneMultiCoupling F) hF)]
    exact lintegral_mono fun t ↦ measure_iInter_Ioi_le_comonotoneMultiCoupling hπ t

private lemma measure_iInter_Ioi_eq_comonotoneMultiCoupling_of_isComonotoneFamilyLaw
    {d : ℕ} [NeZero d] {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    {π : Measure (Fin d → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π F)
    (hcom : IsComonotoneFamilyLaw π) (t : Fin d → ℝ) :
    π {x : Fin d → ℝ | ∀ i, t i < x i} =
      comonotoneMultiCoupling F {x : Fin d → ℝ | ∀ i, t i < x i} := by
  rcases hcom with ⟨η, _, f, hf, rfl⟩
  have hmeas_f : Measurable (fun (z : ℝ) i ↦ f i z) :=
    Measurable.of_eval fun i ↦ (hf i).measurable
  have hrect : MeasurableSet {x : Fin d → ℝ | ∀ i, t i < x i} := by
    have hrect_eq : {x : Fin d → ℝ | ∀ i, t i < x i} =
        Set.univ.pi (fun i ↦ Set.Ioi (t i)) := by
      ext x; simp
    rw [hrect_eq]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioi
  have hnest : ∀ i j : Fin d,
      {z : ℝ | t i < f i z} ⊆ {z : ℝ | t j < f j z} ∨
      {z : ℝ | t j < f j z} ⊆ {z : ℝ | t i < f i z} := by
    intro i j
    by_cases hij : ∀ z, t i < f i z → t j < f j z
    · exact Or.inl hij
    · push Not at hij
      rcases hij with ⟨z₀, hzi, hzj⟩
      refine Or.inr fun z (hz : t j < f j z) ↦ ?_
      change t i < f i z
      by_contra! hzi'
      rcases le_total z z₀ with hzz₀ | hz₀z
      · exact hz.not_ge ((hf j hzz₀).trans hzj)
      · exact hzi'.not_gt (hzi.trans_le (hf i hz₀z))
  have hmin : ∃ i₀ : Fin d, ∀ j : Fin d,
      {z : ℝ | t i₀ < f i₀ z} ⊆ {z : ℝ | t j < f j z} := by
    have hmin_fin : ∀ s : Finset (Fin d), s.Nonempty →
        ∃ i₀ ∈ s, ∀ j ∈ s, {z : ℝ | t i₀ < f i₀ z} ⊆ {z : ℝ | t j < f j z} := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | insert a s ha ih =>
          rcases s.eq_empty_or_nonempty with rfl | hs'
          · exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by
              rw [Finset.mem_singleton.mp hj]⟩
          · obtain ⟨b, hbs, hb⟩ := ih hs'
            rcases hnest a b with hab | hba
            · refine ⟨a, Finset.mem_insert_self a s, fun j hj ↦ ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact Subset.rfl
              · exact hab.trans (hb j hjs)
            · refine ⟨b, Finset.mem_insert_of_mem hbs, fun j hj ↦ ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact hba
              · exact hb j hjs
    obtain ⟨i₀, _, hi₀⟩ := hmin_fin Finset.univ Finset.univ_nonempty
    exact ⟨i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩
  obtain ⟨i₀, hi₀⟩ := hmin
  have hinter : (fun z j ↦ f j z) ⁻¹' {x : Fin d → ℝ | ∀ j, t j < x j} =
      {z : ℝ | t i₀ < f i₀ z} := by
    ext z
    simp only [mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h i₀, fun h j ↦ hi₀ j h⟩
  have hpi_eq : (η.map fun z j ↦ f j z) {x : Fin d → ℝ | ∀ j, t j < x j} =
      F i₀ (Set.Ioi (t i₀)) := by
    have hm_eval : (η.map fun z j ↦ f j z).map (Function.eval i₀) = F i₀ := hπ.marginal_eq i₀
    rw [Measure.map_map (measurable_pi_apply i₀) hmeas_f] at hm_eval
    have hcomp : Function.eval i₀ ∘ (fun z j ↦ f j z) = f i₀ := rfl
    rw [hcomp] at hm_eval
    rw [Measure.map_apply hmeas_f hrect, hinter, ← hm_eval,
      Measure.map_apply (hf i₀).measurable measurableSet_Ioi]
    rfl
  refine le_antisymm (measure_iInter_Ioi_le_comonotoneMultiCoupling hπ t) ?_
  rw [hpi_eq, measure_iInter_Ioi_comonotoneMultiCoupling F t]
  let c : Fin d → ℝ := fun i ↦ cdf (F i) (t i)
  have hle_sup : c i₀ ≤ Finset.univ.sup' Finset.univ_nonempty c :=
    Finset.le_sup' c (Finset.mem_univ i₀)
  have hFi₀_eq : F i₀ (Set.Ioi (t i₀)) = ENNReal.ofReal (1 - c i₀) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf (F i₀) (t i₀),
      ENNReal.ofReal_sub 1 (cdf_nonneg (F i₀) (t i₀)), ENNReal.ofReal_one]
  rw [hFi₀_eq]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left hle_sup 1)

/-- For a comonotone probability multi-marginal coupling `π` of nonnegative marginals `F`,
equality holds in the `d`-variate upper-tail Fréchet bound. -/
theorem lintegral_ofReal_prod_eq_comonotone
    {d : ℕ} (F : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, F i (Set.Iio 0) = 0) {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F) (hcom : IsComonotoneFamilyLaw π) :
    (∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂π) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (F i).quantile u) := by
  have hmeas_q : Measurable (fun (u : ℝ) i ↦ (F i).quantile u) :=
    Measurable.of_eval fun i ↦ Measure.measurable_quantile (F i)
  have hcom_eq :
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (F i).quantile u) =
        ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂(comonotoneMultiCoupling F) := by
    rw [comonotoneMultiCoupling_def, lintegral_map (by fun_prop) hmeas_q]
  rw [hcom_eq]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have : NeZero d := ⟨hd⟩
    rw [lintegral_ofReal_prod_eq_lintegral_pi_Ioi (ae_nonneg_of_isMultiCoupling_of_Iio_zero hπ hF),
      lintegral_ofReal_prod_eq_lintegral_pi_Ioi
        (ae_nonneg_of_isMultiCoupling_of_Iio_zero (isMultiCoupling_comonotoneMultiCoupling F) hF)]
    exact lintegral_congr fun t ↦
      measure_iInter_Ioi_eq_comonotoneMultiCoupling_of_isComonotoneFamilyLaw hπ hcom t

/-! ### 3. Integrability Criteria & Maximum/Minimum Product Lemmas -/

/-- If `u ↦ ∏ i, ((F i).map (|·|)).quantile u` is integrable on `(0, 1)`, then every
probability multi-marginal coupling `π` of `F` makes `x ↦ ∏ i, x i` integrable. -/
theorem integrable_prod_of_integrableOn_quantile_abs {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume)
    {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π F) :
    Integrable (fun x : Fin d → ℝ ↦ ∏ i, x i) π := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map (|·|)
  let πabs : Measure (Fin d → ℝ) := π.map (fun x i ↦ |x i|)
  have hmeas_abs : Measurable (fun (x : Fin d → ℝ) i ↦ |x i|) :=
    Measurable.of_eval fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
  have hπabs_coup : TauCeti.Measure.IsMultiCoupling πabs G :=
    hπ.map (fun _ ↦ (|·|)) (fun _ ↦ continuous_abs.measurable)
  have hbound :
      (∫⁻ x, ENNReal.ofReal (∏ i, |x i|) ∂π) ≤
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (G i).quantile u) := by
    have hmap : (∫⁻ x, ENNReal.ofReal (∏ i, |x i|) ∂π) =
        ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂πabs := by
      rw [lintegral_map (by fun_prop) hmeas_abs]
    rw [hmap]
    exact lintegral_ofReal_prod_le_comonotoneMultiCoupling G
      (fun i ↦ map_abs_Iio_zero_eq_zero (F i)) hπabs_coup
  have hq_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ∏ i, (G i).quantile u := fun u _ ↦
    Finset.prod_nonneg fun i _ ↦ quantile_map_abs_nonneg u
  have hq_lt_top :
      (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (G i).quantile u)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hq
      (ae_restrict_of_forall_mem measurableSet_Ioo hq_nonneg)]
    exact ENNReal.ofReal_lt_top
  exact integrable_of_lintegral_ofReal_abs_lt_top (hbound.trans_lt hq_lt_top)

/-- If `1 ≤ d` and each marginal `F i` has a finite `d`-th moment (`MemLp id d (F i)`), then
`u ↦ ∏ i, ((F i).map (|·|)).quantile u` is integrable on `(0, 1)`. -/
theorem integrableOn_quantile_abs_of_memLp {d : ℕ} (hd : 1 ≤ d) {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] (hF : ∀ i : Fin d, MemLp id d (F i)) :
    IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume := by
  have hd_pos : 0 < d := hd
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map (|·|)
  have hG_mem : ∀ i : Fin d, MemLp id d (G i) := by
    intro i
    have hmeas : Measurable (|·| : ℝ → ℝ) := continuous_abs.measurable
    have hcomp : MemLp (id ∘ fun x : ℝ ↦ |x|) d (F i) := by
      simpa only [Function.comp_def, id_eq, ← Real.norm_eq_abs] using (hF i).norm
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas.aemeasurable).mpr hcomp
  have hpow_int :
      ∀ i : Fin d, IntegrableOn (fun u ↦ ((G i).quantile u) ^ d) (Set.Ioo 0 1) volume := by
    intro i
    have hmp : MeasurePreserving (G i).quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) (G i) :=
      (G i).measurePreserving_quantile
    have hint_pow : Integrable (fun x : ℝ ↦ ‖x‖ ^ d) (G i) :=
      (hG_mem i).integrable_norm_pow hd_pos.ne'
    have hint_comp : Integrable (fun u ↦ ‖(G i).quantile u‖ ^ d) (volume.restrict (Set.Ioo 0 1)) :=
      hmp.integrable_comp_of_integrable hint_pow
    refine hint_comp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
    have hnn : 0 ≤ (G i).quantile u := quantile_map_abs_nonneg u
    simp [Real.norm_of_nonneg hnn]
  have hsum_int :
      IntegrableOn (fun u ↦ ((d : ℝ)⁻¹) * ∑ i : Fin d, ((G i).quantile u) ^ d)
        (Set.Ioo 0 1) volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hpow_int i).const_mul _
  have hmeas_prod :
      AEStronglyMeasurable (fun u ↦ ∏ i, (G i).quantile u) (volume.restrict (Set.Ioo 0 1)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      Measure.measurable_quantile (G i)).aestronglyMeasurable
  refine hsum_int.mono' hmeas_prod ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
  have hq_nn : ∀ i : Fin d, 0 ≤ (G i).quantile u := fun i ↦ quantile_map_abs_nonneg u
  have hprod_nn : 0 ≤ ∏ i, (G i).quantile u := Finset.prod_nonneg fun i _ ↦ hq_nn i
  rw [Real.norm_of_nonneg hprod_nn]
  let w : Fin d → ℝ := fun _ ↦ (d : ℝ)⁻¹
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    simp [w, hd_pos.ne']
  have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((G i).quantile u) ^ d :=
    fun i _ ↦ pow_nonneg (hq_nn i) d
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w
    (fun i ↦ ((G i).quantile u) ^ d) hw_nn hw_sum hz_nn
  have hlhs : ∏ i : Fin d, (((G i).quantile u) ^ d) ^ w i = ∏ i : Fin d, (G i).quantile u :=
    Finset.prod_congr rfl fun i _ ↦ Real.pow_rpow_inv_natCast (hq_nn i) hd_pos.ne'
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

private lemma isMultiCoupling_map_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {F : Fin d → Measure ℝ} {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P) :
    TauCeti.Measure.IsMultiCoupling (P.map fun ω i ↦ X i ω) F := by
  have hmeas : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
  refine ⟨fun i ↦ ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hmeas]
  exact (hX i).map_eq

private lemma isMultiCoupling_map_abs_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {F : Fin d → Measure ℝ} {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P) :
    TauCeti.Measure.IsMultiCoupling (P.map fun ω i ↦ |X i ω|) (fun i ↦ (F i).map (|·|)) := by
  refine ⟨fun i ↦ ?_⟩
  have hmeas_abs : AEMeasurable (fun ω i ↦ |X i ω|) P :=
    aemeasurable_pi_iff.mpr fun j ↦ continuous_abs.measurable.comp_aemeasurable (hX j).aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hmeas_abs]
  have hcomp : Function.eval i ∘ (fun ω i ↦ |X i ω|) = (|·|) ∘ X i := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by rw [(hX i).map_eq]; fun_prop)
    (hX i).aemeasurable, (hX i).map_eq]

private lemma integral_prod_abs_le_integral_quantile_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    (∫ ω, ∏ i, |X i ω| ∂P) ≤ ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map (|·|)
  have hmeas_abs : AEMeasurable (fun ω i ↦ |X i ω|) P :=
    aemeasurable_pi_iff.mpr fun i ↦ continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable
  have hm : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal (∏ i, x i)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hlint_le :
      (∫⁻ ω, ENNReal.ofReal (∏ i, |X i ω|) ∂P) ≤
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (G i).quantile u) := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (∏ i, |X i ω|) ∂P) =
        ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂(P.map fun ω i ↦ |X i ω|) := by
      rw [lintegral_map' hm.aemeasurable hmeas_abs]
    rw [h1]
    exact lintegral_ofReal_prod_le_comonotoneMultiCoupling G
      (fun i ↦ map_abs_Iio_zero_eq_zero (F i)) (isMultiCoupling_map_abs_eval hX)
  have hint_abs : Integrable (fun ω ↦ ∏ i, |X i ω|) P := by
    simpa only [Finset.abs_prod] using hint.abs
  have hq_nn : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ ∏ i, (G i).quantile u :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u _ ↦
      Finset.prod_nonneg fun i _ ↦ quantile_map_abs_nonneg u
  have h_abs_nn : 0 ≤ᵐ[P] fun ω ↦ ∏ i, |X i ω| :=
    ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ abs_nonneg (X i ω)
  rw [← integral_Ioo_eq_intervalIntegral,
    ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun u ↦
      Finset.prod_nonneg fun i _ ↦ quantile_map_abs_nonneg u),
    ofReal_integral_eq_lintegral_ofReal hint_abs h_abs_nn,
    ofReal_integral_eq_lintegral_ofReal hq hq_nn]
  exact hlint_le

private lemma integrable_prod_of_hasLaw_of_integrableOn_quantile_abs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    Integrable (fun ω ↦ ∏ i, X i ω) P :=
  (integrable_map_measure (by fun_prop)
    (aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable)).mp
    (integrable_prod_of_integrableOn_quantile_abs hq (isMultiCoupling_map_eval hX))

private lemma integral_prod_abs_eq_integral_quantile_abs_of_comonotone
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {F : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hcom : IsComonotoneFamily P (fun i ω ↦ |X i ω|))
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    (∫ ω, ∏ i, |X i ω| ∂P) = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  let G : Fin d → Measure ℝ := fun i ↦ (F i).map (|·|)
  have hint_X : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    integrable_prod_of_hasLaw_of_integrableOn_quantile_abs hX hq
  have hmeas_abs : AEMeasurable (fun ω i ↦ |X i ω|) P :=
    aemeasurable_pi_iff.mpr fun j ↦ continuous_abs.measurable.comp_aemeasurable (hX j).aemeasurable
  have hm : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal (∏ i, x i)) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hlint_eq :
      (∫⁻ ω, ENNReal.ofReal (∏ i, |X i ω|) ∂P) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (∏ i, (G i).quantile u) := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (∏ i, |X i ω|) ∂P) =
        ∫⁻ x, ENNReal.ofReal (∏ i, x i) ∂(P.map fun ω i ↦ |X i ω|) := by
      rw [lintegral_map' hm.aemeasurable hmeas_abs]
    rw [h1]
    exact lintegral_ofReal_prod_eq_comonotone G
      (fun i ↦ map_abs_Iio_zero_eq_zero (F i)) (isMultiCoupling_map_abs_eval hX) hcom
  have hint_abs : Integrable (fun ω ↦ ∏ i, |X i ω|) P := by
    simpa only [Finset.abs_prod] using hint_X.abs
  have hq_nn : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ ∏ i, (G i).quantile u :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u _ ↦
      Finset.prod_nonneg fun i _ ↦ quantile_map_abs_nonneg u
  have h_abs_nn : 0 ≤ᵐ[P] fun ω ↦ ∏ i, |X i ω| :=
    ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ abs_nonneg (X i ω)
  rw [← integral_Ioo_eq_intervalIntegral,
    ← ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun ω ↦ Finset.prod_nonneg fun i _ ↦ abs_nonneg (X i ω))
      (integral_nonneg fun u ↦ Finset.prod_nonneg fun i _ ↦ quantile_map_abs_nonneg u),
    ofReal_integral_eq_lintegral_ofReal hint_abs h_abs_nn,
    ofReal_integral_eq_lintegral_ofReal hq hq_nn]
  exact hlint_eq

/-- Pointwise upper bound on `expectedProduct`: if `X_i ∼ F_i` and `∏ i, X_i` is integrable,
then `𝔼[∏ i, X_i] ≤ ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u` (provided the RHS is
integrable on `(0, 1)`). -/
theorem expectedProduct_le_integral_quantile_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    expectedProduct P X ≤ ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hint_abs : Integrable (fun ω ↦ ∏ i, |X i ω|) P := by
    simpa only [Finset.abs_prod] using hint.abs
  have h_le_abs : expectedProduct P X ≤ ∫ ω, ∏ i, |X i ω| ∂P := by
    rw [expectedProduct_def]
    refine integral_mono hint hint_abs fun ω ↦ ?_
    rw [← Finset.abs_prod]
    exact le_abs_self _
  exact h_le_abs.trans (integral_prod_abs_le_integral_quantile_abs hX hint hq)

/-- **Maximum product bound**: for any family `F : Fin d → Measure ℝ` of probability measures
such that `u ↦ ∏ i, ((F i).map (|·|)).quantile u` is integrable on `(0, 1)`,
`maxExpectedProduct F ≤ ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem maxExpectedProduct_le_integral_quantile_abs {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    maxExpectedProduct F ≤ ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hpi_ne : (productExpectationSet F).Nonempty := by
    refine ⟨∫ x, ∏ i, x i ∂(Measure.pi F), Measure.pi F, inferInstance,
      TauCeti.Measure.isMultiCoupling_pi F, ?_, rfl⟩
    exact integrable_prod_of_integrableOn_quantile_abs hq (TauCeti.Measure.isMultiCoupling_pi F)
  rw [maxExpectedProduct_def]
  refine csSup_le hpi_ne ?_
  rintro r ⟨π, hprob, hπ, hint, rfl⟩
  have hX : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, hπ.marginal_eq i⟩
  simpa only [expectedProduct_def] using expectedProduct_le_integral_quantile_abs hX hint hq

/-- **Equality in the maximum product bound**: if `X : Fin d → Ω → ℝ` satisfies `X_i ∼ F_i`,
`|X_1|, ..., |X_d|` are comonotonic, and `∏ i, X_i ≥ 0` a.s., then `X` attains
`maxExpectedProduct F` and
`maxExpectedProduct F = ∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem maxExpectedProduct_eq_of_comonotone_abs_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hcom : IsComonotoneFamily P (fun i ω ↦ |X i ω|))
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ ∏ i, X i ω)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    expectedProduct P X = maxExpectedProduct F ∧
      maxExpectedProduct F = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hint_X : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    integrable_prod_of_hasLaw_of_integrableOn_quantile_abs hX hq
  have h_eq_abs : expectedProduct P X = ∫ ω, ∏ i, |X i ω| ∂P := by
    rw [expectedProduct_def]
    refine integral_congr_ae ?_
    filter_upwards [hnonneg] with ω hω
    rw [← Finset.abs_prod, abs_of_nonneg hω]
  have h_val : expectedProduct P X = ∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u :=
    h_eq_abs.trans (integral_prod_abs_eq_integral_quantile_abs_of_comonotone hX hcom hq)
  have hmem : expectedProduct P X ∈ productExpectationSet F :=
    expectedProduct_mem_productExpectationSet hX hint_X
  have hbdd : BddAbove (productExpectationSet F) := by
    refine ⟨∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u, ?_⟩
    rintro r ⟨π', _, hπ', hint', rfl⟩
    have hX' : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π' := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, hπ'.marginal_eq i⟩
    simpa only [expectedProduct_def] using expectedProduct_le_integral_quantile_abs hX' hint' hq
  have hle_M : expectedProduct P X ≤ maxExpectedProduct F := by
    rw [maxExpectedProduct_def]
    exact le_csSup hbdd hmem
  have hM_le : maxExpectedProduct F ≤ expectedProduct P X := by
    rw [h_val]
    exact maxExpectedProduct_le_integral_quantile_abs F hq
  have hM_eq : maxExpectedProduct F = expectedProduct P X := le_antisymm hM_le hle_M
  exact ⟨hM_eq.symm, hM_eq.trans h_val⟩

/-- Pointwise lower bound on `expectedProduct`: if `X_i ∼ F_i` and `∏ i, X_i` is integrable,
then `-∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u ≤ 𝔼[∏ i, X_i]`. -/
theorem neg_integral_quantile_abs_le_expectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hint : Integrable (fun ω ↦ ∏ i, X i ω) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u ≤ expectedProduct P X := by
  have hint_abs : Integrable (fun ω ↦ ∏ i, |X i ω|) P := by
    simpa only [Finset.abs_prod] using hint.abs
  have h_neg_le : -(∫ ω, ∏ i, |X i ω| ∂P) ≤ expectedProduct P X := by
    rw [expectedProduct_def, ← integral_neg]
    refine integral_mono hint_abs.neg hint fun ω ↦ ?_
    rw [← Finset.abs_prod]
    exact neg_le_of_neg_le (neg_le_abs _)
  linarith [integral_prod_abs_le_integral_quantile_abs hX hint hq]

/-- **Minimum product bound**: for any family `F : Fin d → Measure ℝ` of probability measures
such that `u ↦ ∏ i, ((F i).map (|·|)).quantile u` is integrable on `(0, 1)`,
`-∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u ≤ minExpectedProduct F`. -/
theorem neg_integral_quantile_abs_le_minExpectedProduct {d : ℕ} (F : Fin d → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)]
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u ≤ minExpectedProduct F := by
  have hpi_ne : (productExpectationSet F).Nonempty := by
    refine ⟨∫ x, ∏ i, x i ∂(Measure.pi F), Measure.pi F, inferInstance,
      TauCeti.Measure.isMultiCoupling_pi F, ?_, rfl⟩
    exact integrable_prod_of_integrableOn_quantile_abs hq (TauCeti.Measure.isMultiCoupling_pi F)
  rw [minExpectedProduct_def]
  refine le_csInf hpi_ne ?_
  rintro r ⟨π, hprob, hπ, hint, rfl⟩
  have hX : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, hπ.marginal_eq i⟩
  simpa only [expectedProduct_def] using neg_integral_quantile_abs_le_expectedProduct hX hint hq

/-- **Equality in the minimum product bound**: if `X : Fin d → Ω → ℝ` satisfies `X_i ∼ F_i`,
`|X_1|, ..., |X_d|` are comonotonic, and `∏ i, X_i ≤ 0` a.s., then `X` attains
`minExpectedProduct F` and
`minExpectedProduct F = -∫ u in 0..1, ∏ i, ((F i).map (|·|)).quantile u`. -/
theorem minExpectedProduct_eq_of_comonotone_abs_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hcom : IsComonotoneFamily P (fun i ω ↦ |X i ω|))
    (hnonpos : ∀ᵐ ω ∂P, ∏ i, X i ω ≤ 0)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    expectedProduct P X = minExpectedProduct F ∧
      minExpectedProduct F = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
  have hint_X : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    integrable_prod_of_hasLaw_of_integrableOn_quantile_abs hX hq
  have h_eq_neg_abs : expectedProduct P X = -∫ ω, ∏ i, |X i ω| ∂P := by
    rw [expectedProduct_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hnonpos] with ω hω
    rw [← Finset.abs_prod, abs_of_nonpos hω, neg_neg]
  have h_val : expectedProduct P X = -∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u := by
    rw [h_eq_neg_abs, integral_prod_abs_eq_integral_quantile_abs_of_comonotone hX hcom hq]
  have hmem : expectedProduct P X ∈ productExpectationSet F :=
    expectedProduct_mem_productExpectationSet hX hint_X
  have hbdd : BddBelow (productExpectationSet F) := by
    refine ⟨-∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u, ?_⟩
    rintro r ⟨π', _, hπ', hint', rfl⟩
    have hX' : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π' := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, hπ'.marginal_eq i⟩
    simpa only [expectedProduct_def] using
      neg_integral_quantile_abs_le_expectedProduct hX' hint' hq
  have hm_le : minExpectedProduct F ≤ expectedProduct P X := by
    rw [minExpectedProduct_def]
    exact csInf_le hbdd hmem
  have hle_m : expectedProduct P X ≤ minExpectedProduct F := by
    rw [h_val]
    exact neg_integral_quantile_abs_le_minExpectedProduct F hq
  have hm_eq : minExpectedProduct F = expectedProduct P X := le_antisymm hm_le hle_m
  exact ⟨hm_eq.symm, hm_eq.trans h_val⟩

/-! ### 4. Classical `d = 2` Bounds (Section 2) -/

/-- In dimension `d = 2` under square-integrability (`MemLp id 2`), the maximum expected
product is `∫ u in 0..1, (F 0).quantile u * (F 1).quantile u`. -/
theorem maxExpectedProduct_two_eq (F : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, MemLp id 2 (F i)) :
    maxExpectedProduct F = ∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile u := by
  have hmem : (∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile u) ∈
      productExpectationSet F := by
    let π₂ := (F 0).quantileCoupling (F 1)
    have hπ₂ : TauCeti.IsCoupling π₂ (F 0) (F 1) := (F 0).isCoupling_quantileCoupling (F 1)
    let π := π₂.map (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm
    have hπ : TauCeti.Measure.IsMultiCoupling π F := hπ₂.isMultiCoupling_piFinTwo
    have hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π₂ :=
      integrable_mul_of_isCoupling_of_memLp hπ₂ (hF 0) (hF 1)
    have hint : Integrable (fun x : Fin 2 → ℝ ↦ ∏ i, x i) π := by
      have hmeas_symm : Measurable (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm :=
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm.measurable
      rw [integrable_map_measure (by fun_prop) hmeas_symm.aemeasurable]
      simpa only [Function.comp_def, Fin.prod_univ_two, MeasurableEquiv.piFinTwo_symm_apply,
        Fin.cons_zero, Fin.cons_one] using hint₂
    refine ⟨π, inferInstance, hπ, hint, ?_⟩
    rw [integral_map (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm.measurable.aemeasurable
      (by fun_prop)]
    simpa only [Fin.prod_univ_two, MeasurableEquiv.piFinTwo_symm_apply,
      Fin.cons_zero, Fin.cons_one] using integral_mul_quantileCoupling (F 0) (F 1)
  have hbdd : ∀ r ∈ productExpectationSet F,
      r ≤ ∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile u := by
    rintro r ⟨π, _, hπ, _, rfl⟩
    let π₂ : Measure (ℝ × ℝ) := π.map (fun x ↦ (x 0, x 1))
    have hπ₂ : TauCeti.IsCoupling π₂ (F 0) (F 1) := hπ.isCoupling_map_pair 0 1
    have heq : (∫ x : Fin 2 → ℝ, ∏ i, x i ∂π) = ∫ z : ℝ × ℝ, z.1 * z.2 ∂π₂ := by
      have hmeas_pair : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      rw [integral_map hmeas_pair.aemeasurable (by fun_prop)]
      simp [Fin.prod_univ_two]
    rw [heq]
    exact integral_mul_le_integral_quantile_mul_of_memLp hπ₂ (hF 0) (hF 1)
  rw [maxExpectedProduct_def]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbdd)
    (le_csSup ⟨_, hbdd⟩ hmem)

/-- In dimension `d = 2` under square-integrability (`MemLp id 2`), the minimum expected
product is `∫ u in 0..1, (F 0).quantile u * (F 1).quantile (1 - u)`. -/
theorem minExpectedProduct_two_eq (F : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, MemLp id 2 (F i)) :
    minExpectedProduct F = ∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile (1 - u) := by
  have hmem : (∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile (1 - u)) ∈
      productExpectationSet F := by
    let π₂ := (F 0).antitheticCoupling (F 1)
    have hπ₂ : TauCeti.IsCoupling π₂ (F 0) (F 1) := (F 0).isCoupling_antitheticCoupling (F 1)
    let π := π₂.map (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm
    have hπ : TauCeti.Measure.IsMultiCoupling π F := hπ₂.isMultiCoupling_piFinTwo
    have hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π₂ :=
      integrable_mul_of_isCoupling_of_memLp hπ₂ (hF 0) (hF 1)
    have hint : Integrable (fun x : Fin 2 → ℝ ↦ ∏ i, x i) π := by
      have hmeas_symm : Measurable (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm :=
        (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm.measurable
      rw [integrable_map_measure (by fun_prop) hmeas_symm.aemeasurable]
      simpa only [Function.comp_def, Fin.prod_univ_two, MeasurableEquiv.piFinTwo_symm_apply,
        Fin.cons_zero, Fin.cons_one] using hint₂
    refine ⟨π, inferInstance, hπ, hint, ?_⟩
    rw [integral_map (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).symm.measurable.aemeasurable
      (by fun_prop)]
    simpa only [Fin.prod_univ_two, MeasurableEquiv.piFinTwo_symm_apply,
      Fin.cons_zero, Fin.cons_one] using integral_mul_antitheticCoupling (F 0) (F 1)
  have hbdd : ∀ r ∈ productExpectationSet F,
      ∫ u in (0 : ℝ)..1, (F 0).quantile u * (F 1).quantile (1 - u) ≤ r := by
    rintro r ⟨π, _, hπ, _, rfl⟩
    let π₂ : Measure (ℝ × ℝ) := π.map (fun x ↦ (x 0, x 1))
    have hπ₂ : TauCeti.IsCoupling π₂ (F 0) (F 1) := hπ.isCoupling_map_pair 0 1
    have heq : (∫ x : Fin 2 → ℝ, ∏ i, x i ∂π) = ∫ z : ℝ × ℝ, z.1 * z.2 ∂π₂ := by
      have hmeas_pair : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      rw [integral_map hmeas_pair.aemeasurable (by fun_prop)]
      simp [Fin.prod_univ_two]
    rw [heq]
    exact integral_quantile_mul_one_sub_le_of_memLp hπ₂ (hF 0) (hF 1)
  rw [minExpectedProduct_def]
  exact le_antisymm (csInf_le ⟨_, hbdd⟩ hmem) (le_csInf ⟨_, hmem⟩ hbdd)

/-- Any random vector `(X_1, ..., X_d)` with `X_i ∼ F_i` satisfies
`minExpectedProduct F ≤ expectedProduct P X` whenever the comonotone absolute-value quantile
product is integrable on `(0, 1)`. -/
theorem minExpectedProduct_le_expectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    minExpectedProduct F ≤ expectedProduct P X := by
  have hint : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    integrable_prod_of_hasLaw_of_integrableOn_quantile_abs hX hq
  have hbdd : BddBelow (productExpectationSet F) := by
    refine ⟨-∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u, ?_⟩
    rintro r ⟨π', _, hπ', hint', rfl⟩
    have hX' : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π' := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, hπ'.marginal_eq i⟩
    simpa only [expectedProduct_def] using
      neg_integral_quantile_abs_le_expectedProduct hX' hint' hq
  rw [minExpectedProduct_def]
  exact csInf_le hbdd (expectedProduct_mem_productExpectationSet hX hint)

/-- Any random vector `(X_1, ..., X_d)` with `X_i ∼ F_i` satisfies
`expectedProduct P X ≤ maxExpectedProduct F` whenever the comonotone absolute-value quantile
product is integrable on `(0, 1)`. -/
theorem expectedProduct_le_maxExpectedProduct {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    [∀ i, IsProbabilityMeasure (F i)] {X : Fin d → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (F i) P)
    (hq : IntegrableOn (fun u ↦ ∏ i, ((F i).map (|·|)).quantile u) (Set.Ioo 0 1) volume) :
    expectedProduct P X ≤ maxExpectedProduct F := by
  have hint : Integrable (fun ω ↦ ∏ i, X i ω) P :=
    integrable_prod_of_hasLaw_of_integrableOn_quantile_abs hX hq
  have hbdd : BddAbove (productExpectationSet F) := by
    refine ⟨∫ u in (0 : ℝ)..1, ∏ i, ((F i).map (|·|)).quantile u, ?_⟩
    rintro r ⟨π', _, hπ', hint', rfl⟩
    have hX' : ∀ i : Fin d, HasLaw (Function.eval i) (F i) π' := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, hπ'.marginal_eq i⟩
    simpa only [expectedProduct_def] using
      expectedProduct_le_integral_quantile_abs hX' hint' hq
  rw [maxExpectedProduct_def]
  exact le_csSup hbdd (expectedProduct_mem_productExpectationSet hX hint)

end Papers.arxiv_2303_17266
