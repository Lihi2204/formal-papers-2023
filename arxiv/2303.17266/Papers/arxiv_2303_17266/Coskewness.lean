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
public import Papers.arxiv_2303_17266.DomainBounds
public import Papers.arxiv_2303_17266.ProductBounds
public import Papers.arxiv_2303_17266.SymmetricBounds
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Affine

/-!
# Coskewness Risk Bounds under Dependence Uncertainty (`arxiv_2303_17266`)

Formalization of Section 4 and Section 4.1 (coskewness definition, Eq. (4.1)–(4.2),
Proposition 4.1, and Proposition 4.2) of Carole Bernard, Jinghui Chen, Ludger Rüschendorf,
and Steven Vanduffel, *Coskewness under dependence uncertainty* (`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.coskewness`:
  the coskewness `S(X₁, X₂, X₃) = 𝔼[(X₁ - μ₁)(X₂ - μ₂)(X₃ - μ₃)] / (σ₁ σ₂ σ₃)`.
- `Papers.arxiv_2303_17266.standardizedMeasure`,
  `Papers.arxiv_2303_17266.coskewnessSet`,
  `Papers.arxiv_2303_17266.minCoskewness`,
  `Papers.arxiv_2303_17266.maxCoskewness`:
  marginal standardization and sharp coskewness bounds Eq. (4.1)–(4.2).
- `Papers.arxiv_2303_17266.maxCoskewness_eq_maxExpectedProduct_standardized`,
  `Papers.arxiv_2303_17266.minCoskewness_eq_minExpectedProduct_standardized`:
  location-scale standardization invariance of extremal coskewness bounds.
- `Papers.arxiv_2303_17266.maxCoskewness_symmetric_eq`,
  `Papers.arxiv_2303_17266.minCoskewness_symmetric_eq`:
  Proposition 4.1 (Eq. (4.3)–(4.4)).
- `Papers.arxiv_2303_17266.minCoskewness_eq_neg_maxCoskewness_of_symmetric`:
  Proposition 4.2 (`\underline{S} = -\overline{S}` for symmetric marginals).

## Source correspondence

- Coskewness definition and Eq. (4.1)–(4.2) (Section 4):
  `Papers.arxiv_2303_17266.coskewness`, `Papers.arxiv_2303_17266.minCoskewness`,
  `Papers.arxiv_2303_17266.maxCoskewness`,
  `Papers.arxiv_2303_17266.maxCoskewness_eq_maxExpectedProduct_standardized`,
  `Papers.arxiv_2303_17266.minCoskewness_eq_minExpectedProduct_standardized`.
- Proposition 4.1, Eq. (4.3)–(4.4) (Section 4.1):
  `Papers.arxiv_2303_17266.maxCoskewness_symmetric_eq`,
  `Papers.arxiv_2303_17266.minCoskewness_symmetric_eq`.
- Proposition 4.2 (Section 4.1, lines 553–576):
  `Papers.arxiv_2303_17266.minCoskewness_eq_neg_maxCoskewness_of_symmetric`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Coskewness and Marginal Standardization -/

/-- Coskewness of three real-valued random variables `X₁, X₂, X₃` under `P`:
`S(X₁, X₂, X₃) = 𝔼[(X₁ - μ₁)(X₂ - μ₂)(X₃ - μ₃)] / (σ₁ σ₂ σ₃)`. -/
def coskewness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ X₃ : Ω → ℝ) : ℝ :=
  let μ₁ := ∫ ω, X₁ ω ∂P
  let μ₂ := ∫ ω, X₂ ω ∂P
  let μ₃ := ∫ ω, X₃ ω ∂P
  let σ₁ := √(ProbabilityTheory.variance X₁ P)
  let σ₂ := √(ProbabilityTheory.variance X₂ P)
  let σ₃ := √(ProbabilityTheory.variance X₃ P)
  (∫ ω, (X₁ ω - μ₁) * (X₂ ω - μ₂) * (X₃ ω - μ₃) ∂P) / (σ₁ * σ₂ * σ₃)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.coskewness`. -/
theorem coskewness_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ X₂ X₃ : Ω → ℝ) :
    coskewness P X₁ X₂ X₃ =
      (∫ ω, (X₁ ω - ∫ ω', X₁ ω' ∂P) * (X₂ ω - ∫ ω', X₂ ω' ∂P) *
        (X₃ ω - ∫ ω', X₃ ω' ∂P) ∂P) /
        (√(ProbabilityTheory.variance X₁ P) * √(ProbabilityTheory.variance X₂ P) *
          √(ProbabilityTheory.variance X₃ P)) :=
  (rfl)

/-- Standardized marginal distribution `H_i` obtained as the pushforward of `F` under
`x ↦ (x - μ) / σ` where `μ = ∫ x, x ∂F` and `σ = √(Var[id; F])`. -/
def standardizedMeasure (F : Measure ℝ) : Measure ℝ :=
  let μ := ∫ x, x ∂F
  let σ := √(ProbabilityTheory.variance id F)
  F.map (fun x : ℝ ↦ (x - μ) / σ)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.standardizedMeasure`. -/
theorem standardizedMeasure_def (F : Measure ℝ) :
    standardizedMeasure F =
      F.map (fun x : ℝ ↦ (x - ∫ y, y ∂F) / √(ProbabilityTheory.variance id F)) :=
  (rfl)

/-- Attainable set of coskewness values over all 3-dimensional couplings `π` with fixed
marginals `F = (F₀, F₁, F₂)`. -/
def coskewnessSet (F : Fin 3 → Measure ℝ) : Set ℝ :=
  {r : ℝ | ∃ (π : Measure (Fin 3 → ℝ)),
    IsProbabilityMeasure π ∧
    TauCeti.Measure.IsMultiCoupling π F ∧
    Integrable (fun x : Fin 3 → ℝ ↦
      (x 0 - ∫ y, y ∂(F 0)) * (x 1 - ∫ y, y ∂(F 1)) * (x 2 - ∫ y, y ∂(F 2))) π ∧
    coskewness π (fun x ↦ x 0) (fun x ↦ x 1) (fun x ↦ x 2) = r}

/-- Definitional unfolding of `Papers.arxiv_2303_17266.coskewnessSet`. -/
theorem coskewnessSet_def (F : Fin 3 → Measure ℝ) :
    coskewnessSet F =
      {r : ℝ | ∃ (π : Measure (Fin 3 → ℝ)),
        IsProbabilityMeasure π ∧
        TauCeti.Measure.IsMultiCoupling π F ∧
        Integrable (fun x : Fin 3 → ℝ ↦
          (x 0 - ∫ y, y ∂(F 0)) * (x 1 - ∫ y, y ∂(F 1)) * (x 2 - ∫ y, y ∂(F 2))) π ∧
        coskewness π (fun x ↦ x 0) (fun x ↦ x 1) (fun x ↦ x 2) = r} :=
  (rfl)

/-- Sharp lower coskewness bound `\underline{S}` (Eq. (4.1)). -/
def minCoskewness (F : Fin 3 → Measure ℝ) : ℝ :=
  sInf (coskewnessSet F)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.minCoskewness`. -/
theorem minCoskewness_def (F : Fin 3 → Measure ℝ) :
    minCoskewness F = sInf (coskewnessSet F) :=
  (rfl)

/-- Sharp upper coskewness bound `\overline{S}` (Eq. (4.2)). -/
def maxCoskewness (F : Fin 3 → Measure ℝ) : ℝ :=
  sSup (coskewnessSet F)

/-- Definitional unfolding of `Papers.arxiv_2303_17266.maxCoskewness`. -/
theorem maxCoskewness_def (F : Fin 3 → Measure ℝ) :
    maxCoskewness F = sSup (coskewnessSet F) :=
  (rfl)

/-! ### 2. Standardization Properties and Location-Scale Invariance -/

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `standardizedMeasure F` is a probability measure whenever `F` is. -/
instance isProbabilityMeasure_standardizedMeasure (F : Measure ℝ) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (standardizedMeasure F) := by
  rw [standardizedMeasure_def]
  exact isProbabilityMeasure_map_of_measurable (by fun_prop)

/-- The standardized measure has mean `0` whenever `F` is integrable. -/
theorem integral_id_standardizedMeasure (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) :
    ∫ y, y ∂(standardizedMeasure F) = 0 := by
  rw [standardizedMeasure_def]
  change ∫ y : ℝ, id y ∂(F.map _) = 0
  rw [integral_map (μ := F) (f := id) (by fun_prop) (aestronglyMeasurable_id (μ := F.map _))]
  have hF' : Integrable (fun a : ℝ ↦ a) F := hF
  simp only [id_eq, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hF' (integrable_const _), integral_const]
  simp [measureReal_def]

/-- The standardized measure has unit variance whenever `0 < Var[id; F]`. -/
theorem variance_id_standardizedMeasure (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : MemLp id 2 F) (hvar : 0 < ProbabilityTheory.variance id F) :
    ProbabilityTheory.variance id (standardizedMeasure F) = 1 := by
  let μ := ∫ y, y ∂F
  let σ := √(ProbabilityTheory.variance id F)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  rw [standardizedMeasure_def,
    ProbabilityTheory.variance_map aestronglyMeasurable_id.aemeasurable (by fun_prop)]
  have hcomp : (id ∘ fun x : ℝ ↦ (x - μ) / σ) = fun x : ℝ ↦ (id x + (-μ)) * σ⁻¹ := by
    ext x; simp [sub_eq_add_neg, div_eq_mul_inv]
  rw [hcomp, ProbabilityTheory.variance_mul_const,
    ProbabilityTheory.variance_add_const hF.aestronglyMeasurable]
  have hsq : σ ^ 2 = ProbabilityTheory.variance id F := Real.sq_sqrt hvar.le
  change ProbabilityTheory.variance id F * (σ⁻¹) ^ 2 = 1
  rw [← hsq, inv_pow]
  field_simp [hσ.ne']

/-- If `F` is symmetric about its mean `μ = ∫ y, y ∂F`, then `standardizedMeasure F` is
symmetric about `0` (`IsNegInvariant`). -/
theorem isNegInvariant_standardizedMeasure (F : Measure ℝ)
    (hsym : F.map (fun x : ℝ ↦ 2 * (∫ y, y ∂F) - x) = F) :
    (standardizedMeasure F).IsNegInvariant := by
  refine ⟨?_⟩
  let μ := ∫ y, y ∂F
  let σ := √(ProbabilityTheory.variance id F)
  change (F.map (fun x : ℝ ↦ (x - μ) / σ)).map (fun y : ℝ ↦ -y) =
    F.map (fun x : ℝ ↦ (x - μ) / σ)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  nth_rw 2 [← hsym]
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, μ]
  ring

/-- For `0 < Var[id; F]` and `u ∈ (0, 1)`, the quantile of `standardizedMeasure F` satisfies
`H⁻¹(u) = (F⁻¹(u) - μ) / σ`. -/
theorem quantile_standardizedMeasure_eq (F : Measure ℝ) [IsProbabilityMeasure F]
    (hvar : 0 < ProbabilityTheory.variance id F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (standardizedMeasure F).quantile u =
      (F.quantile u - ∫ y, y ∂F) / √(ProbabilityTheory.variance id F) := by
  let μ := ∫ y, y ∂F
  let σ := √(ProbabilityTheory.variance id F)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have haff : (fun x : ℝ ↦ (x - μ) / σ) = fun x : ℝ ↦ (-μ / σ) + σ⁻¹ * x := by
    ext x; ring
  have hset : {y : ℝ | u ≤ cdf (standardizedMeasure F) y} = Set.Ici ((F.quantile u - μ) / σ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, standardizedMeasure_def]
    rw [haff, TauCeti.Probability.cdf_map_affine_of_pos (inv_pos.mpr hσ) y]
    have harg : (y - -μ / σ) / σ⁻¹ = μ + σ * y := by field_simp [hσ.ne']; ring
    rw [harg, ← F.quantile_le_iff hu0 hu1, div_le_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [(standardizedMeasure F).quantile_def u, hset, csInf_Ici]

/-- `coskewnessSet F` equals `productExpectationSet` for the standardized marginals `H_i`. -/
theorem coskewnessSet_eq_productExpectationSet_standardized (F : Fin 3 → Measure ℝ)
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i)) :
    coskewnessSet F = productExpectationSet (fun i ↦ standardizedMeasure (F i)) := by
  let μ : Fin 3 → ℝ := fun i ↦ ∫ y, y ∂(F i)
  let σ : Fin 3 → ℝ := fun i ↦ √(ProbabilityTheory.variance id (F i))
  have hσ : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hvar i)
  have hσprod : 0 < σ 0 * σ 1 * σ 2 := mul_pos (mul_pos (hσ 0) (hσ 1)) (hσ 2)
  ext r
  rw [coskewnessSet_def, productExpectationSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨π, hprob, hπ, hint, rfl⟩
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ (x i - μ i) / σ i
    have hT_meas : Measurable T :=
      Measurable.of_eval fun i ↦ ((measurable_pi_apply i).sub measurable_const).div measurable_const
    let π' : Measure (Fin 3 → ℝ) := π.map T
    have hprob' : IsProbabilityMeasure π' := isProbabilityMeasure_map_of_measurable hT_meas
    have hπ' : TauCeti.Measure.IsMultiCoupling π' (fun i ↦ standardizedMeasure (F i)) := by
      refine ⟨fun i ↦ ?_⟩
      change (π.map T).map (Function.eval i) = (F i).map (fun x : ℝ ↦ (x - μ i) / σ i)
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        hT_meas.aemeasurable, ← hπ.marginal_eq i]
      have hstd_meas : Measurable (fun x : ℝ ↦ (x - μ i) / σ i) :=
        (measurable_id.sub measurable_const).div measurable_const
      exact (AEMeasurable.map_map_of_aemeasurable hstd_meas.aemeasurable
        (measurable_pi_apply i).aemeasurable).symm
    have hprod_eq : (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, T x i) =
        fun x : Fin 3 → ℝ ↦ ((x 0 - μ 0) * (x 1 - μ 1) * (x 2 - μ 2)) / (σ 0 * σ 1 * σ 2) := by
      ext x
      simp only [T, Fin.prod_univ_three]
      ring
    have hint' : Integrable (fun y : Fin 3 → ℝ ↦ ∏ i : Fin 3, y i) π' := by
      rw [integrable_map_measure (by fun_prop) hT_meas.aemeasurable]
      change Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, T x i) π
      rw [hprod_eq]
      exact hint.div_const (σ 0 * σ 1 * σ 2)
    refine ⟨π', hprob', hπ', hint', ?_⟩
    rw [integral_map hT_meas.aemeasurable (by fun_prop), hprod_eq, integral_div, coskewness_def]
    have hcoord_mean : ∀ i : Fin 3, ∫ x : Fin 3 → ℝ, x i ∂π = μ i := fun i ↦ by
      have hm : (∫ x : Fin 3 → ℝ, x i ∂π) = ∫ y : ℝ, y ∂(π.map (Function.eval i)) :=
        (integral_map (μ := π) (measurable_pi_apply i).aemeasurable
          (aestronglyMeasurable_id (μ := π.map (Function.eval i)))).symm
      rw [hm, hπ.marginal_eq i]
    have hcoord_var : ∀ i : Fin 3, ProbabilityTheory.variance (fun x : Fin 3 → ℝ ↦ x i) π =
        ProbabilityTheory.variance id (F i) := fun i ↦ by
      have hv := ProbabilityTheory.variance_map (μ := π) (Y := Function.eval i)
        (aestronglyMeasurable_id (μ := π.map (Function.eval i))).aemeasurable
        (measurable_pi_apply i).aemeasurable
      rw [hπ.marginal_eq i] at hv
      exact hv.symm
    simp only [hcoord_mean, hcoord_var]
    rfl
  · rintro ⟨π', hprob', hπ', hint', rfl⟩
    let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i ↦ μ i + σ i * y i
    have hS_meas : Measurable S :=
      Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
    let π : Measure (Fin 3 → ℝ) := π'.map S
    have hprob : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable hS_meas
    have hπ : TauCeti.Measure.IsMultiCoupling π F := by
      refine ⟨fun i ↦ ?_⟩
      change (π'.map S).map (Function.eval i) = F i
      have haff_meas : Measurable (fun z : ℝ ↦ μ i + σ i * z) :=
        measurable_const.add (measurable_const.mul measurable_id)
      have hstd_meas : Measurable (fun x : ℝ ↦ (x - μ i) / σ i) :=
        (measurable_id.sub measurable_const).div measurable_const
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          hS_meas.aemeasurable]
      have hcomp_eval : (Function.eval i) ∘ S = (fun z : ℝ ↦ μ i + σ i * z) ∘ Function.eval i := rfl
      rw [hcomp_eval,
        ← AEMeasurable.map_map_of_aemeasurable (g := fun z : ℝ ↦ μ i + σ i * z)
          haff_meas.aemeasurable (measurable_pi_apply i).aemeasurable,
        hπ'.marginal_eq i, standardizedMeasure_def,
        AEMeasurable.map_map_of_aemeasurable (g := fun z : ℝ ↦ μ i + σ i * z)
          haff_meas.aemeasurable hstd_meas.aemeasurable]
      have hid : ((fun z : ℝ ↦ μ i + σ i * z) ∘ fun x : ℝ ↦ (x - μ i) / σ i) = id := by
        ext x; simp only [Function.comp_apply, id_eq]; field_simp [(hσ i).ne']; ring
      rw [hid, Measure.map_id]
    have hprod_eq : (fun y : Fin 3 → ℝ ↦
          (S y 0 - μ 0) * (S y 1 - μ 1) * (S y 2 - μ 2)) =
        fun y : Fin 3 → ℝ ↦ (σ 0 * σ 1 * σ 2) * ∏ i : Fin 3, y i := by
      ext y
      simp only [S, Fin.prod_univ_three]
      ring
    have hint : Integrable (fun x : Fin 3 → ℝ ↦
        (x 0 - μ 0) * (x 1 - μ 1) * (x 2 - μ 2)) π := by
      rw [integrable_map_measure (by fun_prop) hS_meas.aemeasurable]
      change Integrable (fun y : Fin 3 → ℝ ↦
        (S y 0 - μ 0) * (S y 1 - μ 1) * (S y 2 - μ 2)) π'
      rw [hprod_eq]
      exact hint'.const_mul (σ 0 * σ 1 * σ 2)
    refine ⟨π, hprob, hπ, hint, ?_⟩
    rw [coskewness_def]
    have hcoord_mean : ∀ i : Fin 3, ∫ x : Fin 3 → ℝ, x i ∂π = μ i := fun i ↦ by
      have hm : (∫ x : Fin 3 → ℝ, x i ∂π) = ∫ y : ℝ, y ∂(π.map (Function.eval i)) :=
        (integral_map (μ := π) (measurable_pi_apply i).aemeasurable
          (aestronglyMeasurable_id (μ := π.map (Function.eval i)))).symm
      rw [hm, hπ.marginal_eq i]
    have hcoord_var : ∀ i : Fin 3, ProbabilityTheory.variance (fun x : Fin 3 → ℝ ↦ x i) π =
        ProbabilityTheory.variance id (F i) := fun i ↦ by
      have hv := ProbabilityTheory.variance_map (μ := π) (Y := Function.eval i)
        (aestronglyMeasurable_id (μ := π.map (Function.eval i))).aemeasurable
        (measurable_pi_apply i).aemeasurable
      rw [hπ.marginal_eq i] at hv
      exact hv.symm
    simp only [hcoord_mean, hcoord_var]
    change (∫ x : Fin 3 → ℝ, (x 0 - μ 0) * (x 1 - μ 1) * (x 2 - μ 2) ∂π) /
      (σ 0 * σ 1 * σ 2) = _
    rw [integral_map hS_meas.aemeasurable (by fun_prop)]
    change (∫ y : Fin 3 → ℝ, (S y 0 - μ 0) * (S y 1 - μ 1) * (S y 2 - μ 2) ∂π') /
      (σ 0 * σ 1 * σ 2) = _
    rw [hprod_eq, integral_const_mul]
    exact mul_div_cancel_left₀ _ hσprod.ne'

/-- Location-scale standardization invariance for `maxCoskewness`:
`maxCoskewness F = maxExpectedProduct (fun i ↦ standardizedMeasure (F i))`. -/
theorem maxCoskewness_eq_maxExpectedProduct_standardized (F : Fin 3 → Measure ℝ)
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i)) :
    maxCoskewness F = maxExpectedProduct (fun i ↦ standardizedMeasure (F i)) := by
  rw [maxCoskewness_def, maxExpectedProduct_def,
    coskewnessSet_eq_productExpectationSet_standardized F hvar]

/-- Location-scale standardization invariance for `minCoskewness`:
`minCoskewness F = minExpectedProduct (fun i ↦ standardizedMeasure (F i))`. -/
theorem minCoskewness_eq_minExpectedProduct_standardized (F : Fin 3 → Measure ℝ)
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i)) :
    minCoskewness F = minExpectedProduct (fun i ↦ standardizedMeasure (F i)) := by
  rw [minCoskewness_def, minExpectedProduct_def,
    coskewnessSet_eq_productExpectationSet_standardized F hvar]

/-! ### 3. Proposition 4.1 and Proposition 4.2 -/

private lemma memLp_standardizedMeasure_three (F : Measure ℝ) [IsProbabilityMeasure F]
    (hLp3 : MemLp id 3 F) (hvar : 0 < ProbabilityTheory.variance id F) :
    MemLp id 3 (standardizedMeasure F) := by
  let μ := ∫ y, y ∂F
  let σ := √(ProbabilityTheory.variance id F)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have hmem : MemLp (fun x : ℝ ↦ (x - μ) / σ) 3 F := by
    have hsub : MemLp (fun x : ℝ ↦ x - μ) 3 F := hLp3.sub (memLp_const μ)
    simpa [div_eq_mul_inv] using hsub.mul_const σ⁻¹
  rw [standardizedMeasure_def]
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hmem

private lemma ae_mem_Ioo_unitUniform_cosk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W unitUniformMeasure P) :
    ∀ᵐ ω ∂P, W ω ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitUniformMeasure_eq_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← hW.map_eq] at h1
  exact (ae_map_iff hW.aemeasurable measurableSet_Ioo).mp h1

/-- **Proposition 4.1 (upper bound)**: for symmetric
marginals `F_i` (`i = 0, 1, 2`) with finite third moments and positive variances,
`\overline{S} = ∫ u in 0..1, ∏ i, ((standardizedMeasure (F i)).map (|·|)).quantile u`,
attained when `X_i = F_i⁻¹(U_i)` with `U_i` given by Eq. (3.3). -/
theorem maxCoskewness_symmetric_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)]
    (hsym : ∀ i, (F i).map (fun x : ℝ ↦ 2 * (∫ y, y ∂(F i)) - x) = F i)
    (hLp3 : ∀ i, MemLp id 3 (F i))
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i))
    {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let X : Fin 3 → Ω → ℝ := fun i ω ↦ (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))
    (∀ i, HasLaw (X i) (F i) P) ∧
      coskewness P (X 0) (X 1) (X 2) = maxCoskewness F ∧
      maxCoskewness F =
        ∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((standardizedMeasure (F i)).map (|·|)).quantile u := by
  dsimp only
  let H : Fin 3 → Measure ℝ := fun i ↦ standardizedMeasure (F i)
  have hprobH : ∀ i, IsProbabilityMeasure (H i) := fun _ ↦ inferInstance
  have hsymH : ∀ i, (H i).IsNegInvariant := fun i ↦
    isNegInvariant_standardizedMeasure (F i) (hsym i)
  have hLpH3 : ∀ i, MemLp id 3 (H i) := fun i ↦
    memLp_standardizedMeasure_three (F i) (hLp3 i) (hvar i)
  have hq : IntegrableOn (fun u ↦ ∏ i : Fin 3, ((H i).map (|·|)).quantile u)
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) H hprobH hLpH3
  have hX := fun i ↦ hasLaw_quantile_crossProductMaxOdd (by omega : 2 ≤ 3) F hU hV hUV i
  have hthm := @crossProductMaxOdd_attains_maxExpectedProduct Ω _ P _ 3 (by decide) (by omega)
    H hprobH hsymH hq U V hU hV hUV
  have hmax_eq : maxCoskewness F =
      ∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((H i).map (|·|)).quantile u := by
    rw [maxCoskewness_eq_maxExpectedProduct_standardized F hvar]
    exact hthm.2.2
  have hae_std : ∀ i : Fin 3, ∀ᵐ ω ∂P,
      (H i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)) =
        ((F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)) - ∫ y, y ∂(F i)) /
          √(ProbabilityTheory.variance id (F i)) := by
    intro i
    have hUi := hasLaw_crossProductMaxOddCoord (by omega : 2 ≤ 3) hU hV hUV i
    filter_upwards [ae_mem_Ioo_unitUniform_cosk hUi] with ω hu
    exact quantile_standardizedMeasure_eq (F i) (hvar i) hu.1 hu.2
  have hcosk : coskewness P
      (fun ω ↦ (F 0).quantile (crossProductMaxOddCoord 3 0 (U ω) (V ω)))
      (fun ω ↦ (F 1).quantile (crossProductMaxOddCoord 3 1 (U ω) (V ω)))
      (fun ω ↦ (F 2).quantile (crossProductMaxOddCoord 3 2 (U ω) (V ω))) =
      expectedProduct P
        (fun i ω ↦ (H i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))) := by
    rw [coskewness_def, expectedProduct_def]
    have hmean : ∀ i : Fin 3,
        (∫ ω, (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)) ∂P) =
          ∫ y, y ∂(F i) := fun i ↦ by
      have hm : (∫ ω, (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)) ∂P) =
          ∫ y, y ∂(P.map fun ω ↦ (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))) :=
        (integral_map (hX i).aemeasurable
          (aestronglyMeasurable_id (μ := P.map _))).symm
      rw [hm, (hX i).map_eq]
    have hvari : ∀ i : Fin 3,
        ProbabilityTheory.variance
          (fun ω ↦ (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))) P =
          ProbabilityTheory.variance id (F i) := fun i ↦ by
      have hv := ProbabilityTheory.variance_map (μ := P)
        (Y := fun ω ↦ (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)))
        (aestronglyMeasurable_id (μ := P.map _)).aemeasurable (hX i).aemeasurable
      rw [(hX i).map_eq] at hv
      exact hv.symm
    simp only [hmean, hvari]
    have hae_prod : (fun ω ↦
          (((F 0).quantile (crossProductMaxOddCoord 3 0 (U ω) (V ω)) - ∫ y, y ∂(F 0)) *
            ((F 1).quantile (crossProductMaxOddCoord 3 1 (U ω) (V ω)) - ∫ y, y ∂(F 1)) *
            ((F 2).quantile (crossProductMaxOddCoord 3 2 (U ω) (V ω)) - ∫ y, y ∂(F 2))) /
          (√(ProbabilityTheory.variance id (F 0)) * √(ProbabilityTheory.variance id (F 1)) *
            √(ProbabilityTheory.variance id (F 2)))) =ᵐ[P]
        fun ω ↦ ∏ i : Fin 3, (H i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω)) := by
      filter_upwards [hae_std 0, hae_std 1, hae_std 2] with ω h0 h1 h2
      rw [Fin.prod_univ_three, h0, h1, h2]
      ring
    rw [← integral_div, integral_congr_ae hae_prod]
  have hatt : expectedProduct P
      (fun i ω ↦ (H i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))) = maxCoskewness F := by
    rw [maxCoskewness_eq_maxExpectedProduct_standardized F hvar]
    exact hthm.2.1
  exact ⟨hX, hcosk.trans hatt, hmax_eq⟩

/-- **Proposition 4.1 (lower bound)**: for symmetric
marginals `F_i` (`i = 0, 1, 2`) with finite third moments and positive variances,
`\underline{S} = -∫ u in 0..1, ∏ i, ((standardizedMeasure (F i)).map (|·|)).quantile u`,
attained when `X_i = F_i⁻¹(U_i)` with `U_i` given by Eq. (3.5). -/
theorem minCoskewness_symmetric_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)]
    (hsym : ∀ i, (F i).map (fun x : ℝ ↦ 2 * (∫ y, y ∂(F i)) - x) = F i)
    (hLp3 : ∀ i, MemLp id 3 (F i))
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i))
    {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let X : Fin 3 → Ω → ℝ := fun i ω ↦ (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))
    (∀ i, HasLaw (X i) (F i) P) ∧
      coskewness P (X 0) (X 1) (X 2) = minCoskewness F ∧
      minCoskewness F =
        -∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((standardizedMeasure (F i)).map (|·|)).quantile u := by
  dsimp only
  let H : Fin 3 → Measure ℝ := fun i ↦ standardizedMeasure (F i)
  have hprobH : ∀ i, IsProbabilityMeasure (H i) := fun _ ↦ inferInstance
  have hsymH : ∀ i, (H i).IsNegInvariant := fun i ↦
    isNegInvariant_standardizedMeasure (F i) (hsym i)
  have hLpH3 : ∀ i, MemLp id 3 (H i) := fun i ↦
    memLp_standardizedMeasure_three (F i) (hLp3 i) (hvar i)
  have hq : IntegrableOn (fun u ↦ ∏ i : Fin 3, ((H i).map (|·|)).quantile u)
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) H hprobH hLpH3
  have hX := fun i ↦ hasLaw_quantile_crossProductMinOdd (by omega : 2 ≤ 3) F hU hV hUV i
  have hthm := @crossProductMinOdd_attains_minExpectedProduct Ω _ P _ 3 (by decide) (by omega)
    H hprobH hsymH hq U V hU hV hUV
  have hmin_eq : minCoskewness F =
      -∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((H i).map (|·|)).quantile u := by
    rw [minCoskewness_eq_minExpectedProduct_standardized F hvar]
    exact hthm.2.2
  have hae_std : ∀ i : Fin 3, ∀ᵐ ω ∂P,
      (H i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)) =
        ((F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)) - ∫ y, y ∂(F i)) /
          √(ProbabilityTheory.variance id (F i)) := by
    intro i
    have hUi := hasLaw_crossProductMinOddCoord (by omega : 2 ≤ 3) hU hV hUV i
    filter_upwards [ae_mem_Ioo_unitUniform_cosk hUi] with ω hu
    exact quantile_standardizedMeasure_eq (F i) (hvar i) hu.1 hu.2
  have hcosk : coskewness P
      (fun ω ↦ (F 0).quantile (crossProductMinOddCoord 3 0 (U ω) (V ω)))
      (fun ω ↦ (F 1).quantile (crossProductMinOddCoord 3 1 (U ω) (V ω)))
      (fun ω ↦ (F 2).quantile (crossProductMinOddCoord 3 2 (U ω) (V ω))) =
      expectedProduct P
        (fun i ω ↦ (H i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))) := by
    rw [coskewness_def, expectedProduct_def]
    have hmean : ∀ i : Fin 3,
        (∫ ω, (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)) ∂P) =
          ∫ y, y ∂(F i) := fun i ↦ by
      have hm : (∫ ω, (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)) ∂P) =
          ∫ y, y ∂(P.map fun ω ↦ (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))) :=
        (integral_map (hX i).aemeasurable
          (aestronglyMeasurable_id (μ := P.map _))).symm
      rw [hm, (hX i).map_eq]
    have hvari : ∀ i : Fin 3,
        ProbabilityTheory.variance
          (fun ω ↦ (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))) P =
          ProbabilityTheory.variance id (F i) := fun i ↦ by
      have hv := ProbabilityTheory.variance_map (μ := P)
        (Y := fun ω ↦ (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)))
        (aestronglyMeasurable_id (μ := P.map _)).aemeasurable (hX i).aemeasurable
      rw [(hX i).map_eq] at hv
      exact hv.symm
    simp only [hmean, hvari]
    have hae_prod : (fun ω ↦
          (((F 0).quantile (crossProductMinOddCoord 3 0 (U ω) (V ω)) - ∫ y, y ∂(F 0)) *
            ((F 1).quantile (crossProductMinOddCoord 3 1 (U ω) (V ω)) - ∫ y, y ∂(F 1)) *
            ((F 2).quantile (crossProductMinOddCoord 3 2 (U ω) (V ω)) - ∫ y, y ∂(F 2))) /
          (√(ProbabilityTheory.variance id (F 0)) * √(ProbabilityTheory.variance id (F 1)) *
            √(ProbabilityTheory.variance id (F 2)))) =ᵐ[P]
        fun ω ↦ ∏ i : Fin 3, (H i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω)) := by
      filter_upwards [hae_std 0, hae_std 1, hae_std 2] with ω h0 h1 h2
      rw [Fin.prod_univ_three, h0, h1, h2]
      ring
    rw [← integral_div, integral_congr_ae hae_prod]
  have hatt : expectedProduct P
      (fun i ω ↦ (H i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))) = minCoskewness F := by
    rw [minCoskewness_eq_minExpectedProduct_standardized F hvar]
    exact hthm.2.1
  exact ⟨hX, hcosk.trans hatt, hmin_eq⟩

/-- **Proposition 4.2**: when `F_i` (`i = 0, 1, 2`) are symmetric with finite third moments and
positive variances, `minCoskewness F = -maxCoskewness F`. -/
theorem minCoskewness_eq_neg_maxCoskewness_of_symmetric (F : Fin 3 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (F i)]
    (hsym : ∀ i, (F i).map (fun x : ℝ ↦ 2 * (∫ y, y ∂(F i)) - x) = F i)
    (hLp3 : ∀ i, MemLp id 3 (F i))
    (hvar : ∀ i, 0 < ProbabilityTheory.variance id (F i)) :
    minCoskewness F = -maxCoskewness F := by
  let P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) unitUniformMeasure P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
        rw [hid, Measure.map_id, hU.map_eq, hV.map_eq])
  have hmax := (maxCoskewness_symmetric_eq F hsym hLp3 hvar hU hV hUV).2.2
  have hmin := (minCoskewness_symmetric_eq F hsym hLp3 hvar hU hV hUV).2.2
  rw [hmax, hmin]

end Papers.arxiv_2303_17266

end

end
