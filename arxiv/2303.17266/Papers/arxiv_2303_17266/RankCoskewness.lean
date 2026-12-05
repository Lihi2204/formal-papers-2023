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
public import Papers.arxiv_2303_17266.Coskewness
public import Papers.arxiv_2303_17266.DomainBounds
public import Papers.arxiv_2303_17266.ProductBounds
public import Papers.arxiv_2303_17266.SymmetricBounds
public import Papers.arxiv_2303_17266.SymmetricExamples
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Standardized Rank Coskewness (`arxiv_2303_17266`)

Formalization of Section 4.2 (Definition 4.1, Eq. (4.5), and
Proposition 4.3) of Carole Bernard, Jinghui Chen, Ludger Rüschendorf,
and Steven Vanduffel, *Coskewness under dependence uncertainty* (`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.standardizedRankCoskewness`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_eq_thirtyTwo_mul`:
  Definition 4.1 and Eq. (4.5).
- `Papers.arxiv_2303_17266.standardizedRankCoskewness_mem_Icc`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_crossProductMaxOdd_eq_one`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_crossProductMinOdd_eq_neg_one`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_comp_strictMono`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_eq_zero_of_iIndepFun`:
  Proposition 4.3 (parts (1)–(4)).

## Source correspondence

- Definition 4.1 and Eq. (4.5) (Section 4.2):
  `Papers.arxiv_2303_17266.standardizedRankCoskewness`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_eq_thirtyTwo_mul`.
- Proposition 4.3 (parts (1)–(4), Section 4.2):
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_mem_Icc`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_crossProductMaxOdd_eq_one`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_crossProductMinOdd_eq_neg_one`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_comp_strictMono`,
  `Papers.arxiv_2303_17266.standardizedRankCoskewness_eq_zero_of_iIndepFun`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17266

/-! ### 1. Definition 4.1 and Probability Integral Transform -/

/-- **Definition 4.1**: for random variables
`X₁ ~ F₁`, `X₂ ~ F₂`, `X₃ ~ F₃` with continuous strictly increasing marginal CDFs, the
standardized rank coskewness is `RS(X₁, X₂, X₃) = (4√3 / 9) S(F₁(X₁), F₂(X₂), F₃(X₃))`. -/
def standardizedRankCoskewness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F₁ F₂ F₃ : Measure ℝ) (X₁ X₂ X₃ : Ω → ℝ) : ℝ :=
  (4 * √3 / 9) *
    coskewness P (fun ω ↦ cdf F₁ (X₁ ω)) (fun ω ↦ cdf F₂ (X₂ ω)) (fun ω ↦ cdf F₃ (X₃ ω))

/-- Definitional unfolding of `Papers.arxiv_2303_17266.standardizedRankCoskewness`. -/
theorem standardizedRankCoskewness_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F₁ F₂ F₃ : Measure ℝ) (X₁ X₂ X₃ : Ω → ℝ) :
    standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ =
      (4 * √3 / 9) *
        coskewness P (fun ω ↦ cdf F₁ (X₁ ω)) (fun ω ↦ cdf F₂ (X₂ ω)) (fun ω ↦ cdf F₃ (X₃ ω)) :=
  (rfl)

/-- If `F` is a probability measure with continuous `cdf F`, then `F` has no atoms
(`NullSingletonClass F`). -/
theorem nullSingletonClass_of_continuous_cdf (F : Measure ℝ) [IsProbabilityMeasure F]
    (hcont : Continuous (cdf F)) :
    NullSingletonClass F := by
  refine ⟨fun x ↦ ?_⟩
  have hle : ∀ n : ℕ, F {x} ≤ ENNReal.ofReal (cdf F x - cdf F (x - 2 / ((n : ℝ) + 1))) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h12 : (1 : ℝ) / ((n : ℝ) + 1) < 2 / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (by norm_num) hn
    have hsub : ({x} : Set ℝ) ⊆ Set.Iic x \ Set.Iio (x - 1 / ((n : ℝ) + 1)) := by
      rintro y rfl
      exact ⟨le_rfl, not_lt.mpr (by linarith)⟩
    have hmono : Set.Iio (x - 1 / ((n : ℝ) + 1)) ⊆ Set.Iic x :=
      Set.Iio_subset_Iic (by linarith)
    have hsub2 : Set.Iic (x - 2 / ((n : ℝ) + 1)) ⊆ Set.Iio (x - 1 / ((n : ℝ) + 1)) :=
      Set.Iic_subset_Iio.mpr (by linarith)
    calc F {x}
        ≤ F (Set.Iic x \ Set.Iio (x - 1 / ((n : ℝ) + 1))) := measure_mono hsub
      _ = F (Set.Iic x) - F (Set.Iio (x - 1 / ((n : ℝ) + 1))) :=
            measure_sdiff hmono measurableSet_Iio.nullMeasurableSet (measure_ne_top F _)
      _ ≤ F (Set.Iic x) - F (Set.Iic (x - 2 / ((n : ℝ) + 1))) :=
            tsub_le_tsub_left (measure_mono hsub2) _
      _ = ENNReal.ofReal (cdf F x - cdf F (x - 2 / ((n : ℝ) + 1))) := by
            rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
              ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top F _),
              ENNReal.ofReal_toReal (measure_ne_top F _)]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cdf F x - cdf F (x - 2 / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n : ℕ ↦ x - 2 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hinv2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
      simpa using (tendsto_const_nhds (x := x)).sub hinv2
    have hdiff : Tendsto (fun n : ℕ ↦ cdf F x - cdf F (x - 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cdf F x)).sub (hcont.continuousAt.tendsto.comp ht0)
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiff
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact le_bot_iff.mp (ge_of_tendsto' hlim hle)

/-- Probability integral transform: if `X` has law `F` under `P` and `cdf F` is continuous,
then `cdf F ∘ X` has law `TauCeti.Probability.uniformMeasure 0 1` under `P`. -/
theorem hasLaw_cdf_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} [IsProbabilityMeasure F] (hcont : Continuous (cdf F))
    {X : Ω → ℝ} (hX : HasLaw X F P) :
    HasLaw (fun ω ↦ cdf F (X ω)) (TauCeti.Probability.uniformMeasure 0 1) P := by
  have : NullSingletonClass F := nullSingletonClass_of_continuous_cdf F hcont
  refine ⟨hcont.measurable.comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map ((cdf F) ∘ X) P = TauCeti.Probability.uniformMeasure 0 1
  rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hX.aemeasurable,
    hX.map_eq, F.cdf_map_eq_volume_restrict, TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- **Eq. (4.5)**: for continuous marginal CDFs,
`RS(X₁, X₂, X₃) = 32 * 𝔼[(F₁(X₁) - 1/2)(F₂(X₂) - 1/2)(F₃(X₃) - 1/2)]`. -/
theorem standardizedRankCoskewness_eq_thirtyTwo_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (hcont₁ : Continuous (cdf F₁)) (hcont₂ : Continuous (cdf F₂)) (hcont₃ : Continuous (cdf F₃))
    {X₁ X₂ X₃ : Ω → ℝ}
    (hX₁ : HasLaw X₁ F₁ P) (hX₂ : HasLaw X₂ F₂ P) (hX₃ : HasLaw X₃ F₃ P) :
    standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ =
      32 * ∫ ω, (cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
        (cdf F₃ (X₃ ω) - 1 / 2) ∂P := by
  have hU₁ := hasLaw_cdf_uniformMeasure hcont₁ hX₁
  have hU₂ := hasLaw_cdf_uniformMeasure hcont₂ hX₂
  have hU₃ := hasLaw_cdf_uniformMeasure hcont₃ hX₃
  have hmean : ∀ {W : Ω → ℝ}, HasLaw W (TauCeti.Probability.uniformMeasure 0 1) P →
      (∫ ω, W ω ∂P) = 1 / 2 := by
    intro W hW
    have hm : (∫ ω, W ω ∂P) = ∫ u : ℝ, u ∂(P.map W) :=
      (integral_map hW.aemeasurable (aestronglyMeasurable_id (μ := P.map W))).symm
    rw [hm, hW.map_eq, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]
    norm_num
  have hvar : ∀ {W : Ω → ℝ}, HasLaw W (TauCeti.Probability.uniformMeasure 0 1) P →
      ProbabilityTheory.variance W P = 1 / 12 := by
    intro W hW
    have hv := ProbabilityTheory.variance_map (μ := P) (Y := W)
      (aestronglyMeasurable_id (μ := P.map W)).aemeasurable hW.aemeasurable
    rw [hW.map_eq, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one] at hv
    simp only [Function.id_comp, sub_zero, one_pow] at hv
    exact hv.symm
  rw [standardizedRankCoskewness_def, coskewness_def,
    hmean hU₁, hmean hU₂, hmean hU₃, hvar hU₁, hvar hU₂, hvar hU₃]
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (√3) ^ 4 = 9 := by
    calc (√3) ^ 4 = ((√3) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
  have h12 : √((1 : ℝ) / 12) = 1 / (2 * √3) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h12_eq : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [h12_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h12]
  field_simp [hs3.ne']
  rw [h4]
  ring

/-! ### 2. Proposition 4.3 -/

private lemma isProbabilityMeasure_map_src {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isNegInvariant_uniform_neg_sqrt_three_src :
    (TauCeti.Probability.uniformMeasure (-√3) √3).IsNegInvariant := by
  refine ⟨?_⟩
  change (TauCeti.Probability.uniformMeasure (-√3) √3).map (fun x : ℝ ↦ -x) = _
  rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.map_smul]
  · congr 1
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-√3) √3 = Set.Ico (-√3) √3 := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨a, b⟩ <;>
        exact ⟨by linarith, by linarith⟩
    calc (volume.restrict (Set.Ioc (-√3) √3)).map (fun x : ℝ ↦ -x)
        = (volume.restrict (Set.Ico (-√3) √3)).map (fun x : ℝ ↦ -x) := by
            rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      _ = (volume.restrict ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-√3) √3)).map (fun x : ℝ ↦ -x) := by
            rw [hpre]
      _ = (volume.map (fun x : ℝ ↦ -x)).restrict (Set.Ioc (-√3) √3) :=
            (Measure.restrict_map measurable_neg measurableSet_Ioc).symm
      _ = volume.restrict (Set.Ioc (-√3) √3) := by
            rw [(volume.measurePreserving_neg).map_eq]
  · exact measurable_neg.aemeasurable

/-- **Proposition 4.3 (part (1))**: for `X_i ~ F_i` with continuous
marginal CDFs, `-1 ≤ RS(X₁, X₂, X₃) ∧ RS(X₁, X₂, X₃) ≤ 1`. -/
theorem standardizedRankCoskewness_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (hcont₁ : Continuous (cdf F₁)) (hcont₂ : Continuous (cdf F₂)) (hcont₃ : Continuous (cdf F₃))
    {X₁ X₂ X₃ : Ω → ℝ}
    (hX₁ : HasLaw X₁ F₁ P) (hX₂ : HasLaw X₂ F₂ P) (hX₃ : HasLaw X₃ F₃ P) :
    -1 ≤ standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ ∧
      standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ ≤ 1 := by
  have hU₁ := hasLaw_cdf_uniformMeasure hcont₁ hX₁
  have hU₂ := hasLaw_cdf_uniformMeasure hcont₂ hX₂
  have hU₃ := hasLaw_cdf_uniformMeasure hcont₃ hX₃
  have hsc : ∀ {W : Ω → ℝ}, HasLaw W (TauCeti.Probability.uniformMeasure 0 1) P →
      HasLaw (fun ω ↦ 2 * √3 * (W ω - 1 / 2))
        (TauCeti.Probability.uniformMeasure (-√3) √3) P := by
    intro W hW
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have haff : (fun u : ℝ ↦ 2 * √3 * (u - 1 / 2)) =
        fun u : ℝ ↦ (-√3) + (√3 - -√3) * u := by
      ext u; ring
    refine ⟨(by fun_prop : Measurable fun u : ℝ ↦ 2 * √3 * (u - 1 / 2)).comp_aemeasurable
        hW.aemeasurable, ?_⟩
    change Measure.map ((fun u : ℝ ↦ 2 * √3 * (u - 1 / 2)) ∘ W) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW.aemeasurable,
      hW.map_eq, haff, TauCeti.Probability.map_uniformMeasure_affine (by linarith)]
  let Y : Fin 3 → Ω → ℝ := ![
    fun ω ↦ 2 * √3 * (cdf F₁ (X₁ ω) - 1 / 2),
    fun ω ↦ 2 * √3 * (cdf F₂ (X₂ ω) - 1 / 2),
    fun ω ↦ 2 * √3 * (cdf F₃ (X₃ ω) - 1 / 2)]
  have hY : ∀ i : Fin 3, HasLaw (Y i) (TauCeti.Probability.uniformMeasure (-√3) √3) P := by
    intro i; fin_cases i
    · exact hsc hU₁
    · exact hsc hU₂
    · exact hsc hU₃
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-√3) √3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hint_prod : Integrable (fun ω ↦ ∏ i : Fin 3, Y i ω) P := by
    have hbnd : ∀ᵐ ω ∂P, ‖∏ i : Fin 3, Y i ω‖ ≤ (√3) ^ 3 := by
      have hae_coord : ∀ i : Fin 3, ∀ᵐ ω ∂P, Y i ω ∈ Set.Ioc (-√3) √3 := fun i ↦
        (ae_map_iff (hY i).aemeasurable measurableSet_Ioc).mp
          ((hY i).map_eq ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
      filter_upwards [hae_coord 0, hae_coord 1, hae_coord 2] with ω h0 h1 h2
      rw [Fin.prod_univ_three, Real.norm_eq_abs, abs_mul, abs_mul]
      have ha : ∀ {y : ℝ}, y ∈ Set.Ioc (-√3) √3 → |y| ≤ √3 := fun hy ↦
        abs_le.mpr ⟨hy.1.le, hy.2⟩
      calc |Y 0 ω| * |Y 1 ω| * |Y 2 ω|
          ≤ √3 * √3 * √3 := mul_le_mul (mul_le_mul (ha h0) (ha h1) (abs_nonneg _) hs3.le)
            (ha h2) (abs_nonneg _) (by positivity)
        _ = (√3) ^ 3 := by ring
    exact Integrable.of_bound
      ((((hY 0).aemeasurable.aestronglyMeasurable.mul
          (hY 1).aemeasurable.aestronglyMeasurable).mul
        (hY 2).aemeasurable.aestronglyMeasurable).congr
        (ae_of_all _ fun ω ↦ by simp [Fin.prod_univ_three, mul_assoc]))
      ((√3) ^ 3) hbnd
  let π : Measure (Fin 3 → ℝ) := P.map fun ω i ↦ Y i ω
  have hm : AEMeasurable (fun ω i ↦ Y i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hY i).aemeasurable
  have hprobπ : IsProbabilityMeasure π :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  have hπ : TauCeti.Measure.IsMultiCoupling π
      (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3) := by
    refine ⟨fun i ↦ ?_⟩
    change (P.map fun ω j ↦ Y j ω).map (Function.eval i) = _
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hm]
    exact (hY i).map_eq
  have hintπ : Integrable (fun x : Fin 3 → ℝ ↦ ∏ i, x i) π :=
    (integrable_map_measure (by fun_prop) hm).mpr hint_prod
  have hmem : expectedProduct P Y ∈
      productExpectationSet (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3) := by
    rw [expectedProduct_def, productExpectationSet_def, Set.mem_ofPred_eq]
    refine ⟨π, hprobπ, hπ, hintπ, ?_⟩
    rw [integral_map hm (by fun_prop)]
  have hle_max : expectedProduct P Y ≤ (3 * √3 / 4) := by
    have hmax := maxExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)
    rw [maxExpectedProduct_def] at hmax
    have hbdd : BddAbove
        (productExpectationSet (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3)) := by
      rw [productExpectationSet_def]
      refine ⟨(√3) ^ 3, ?_⟩
      rintro r ⟨π', _, hπ', hint', rfl⟩
      have hae_le : ∀ᵐ x ∂π', ∏ i : Fin 3, x i ≤ (√3) ^ 3 := by
        have hc : ∀ i : Fin 3, ∀ᵐ x ∂π', x i ∈ Set.Ioc (-√3) √3 := fun i ↦
          (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioc).mp
            (hπ'.marginal_eq i ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
        filter_upwards [hc 0, hc 1, hc 2] with x h0 h1 h2
        rw [Fin.prod_univ_three]
        have ha : ∀ {y : ℝ}, y ∈ Set.Ioc (-√3) √3 → |y| ≤ √3 := fun hy ↦
          abs_le.mpr ⟨hy.1.le, hy.2⟩
        have habs : |x 0 * x 1 * x 2| ≤ (√3) ^ 3 := by
          rw [abs_mul, abs_mul]
          calc |x 0| * |x 1| * |x 2|
              ≤ √3 * √3 * √3 := mul_le_mul (mul_le_mul (ha h0) (ha h1) (abs_nonneg _) hs3.le)
                (ha h2) (abs_nonneg _) (by positivity)
            _ = (√3) ^ 3 := by ring
        exact (le_abs_self _).trans habs
      exact (integral_mono_ae hint' (integrable_const _) hae_le).trans (by simp [measureReal_def])
    have hle := (le_csSup hbdd hmem).trans hmax.le
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow3 : (√3) ^ 3 / (((3 : ℕ) : ℝ) + 1) = 3 * √3 / 4 := by
      have h3 : (√3) ^ 3 = √3 * 3 := by
        calc (√3) ^ 3 = (√3) ^ 2 * √3 := by ring
          _ = √3 * 3 := by rw [hsq]; ring
      norm_num [h3]
      ring
    linarith
  have hge_min : -(3 * √3 / 4) ≤ expectedProduct P Y := by
    have hmin := minExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)
    rw [minExpectedProduct_def] at hmin
    have hbdd : BddBelow
        (productExpectationSet (fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure (-√3) √3)) := by
      rw [productExpectationSet_def]
      refine ⟨-((√3) ^ 3), ?_⟩
      rintro r ⟨π', _, hπ', hint', rfl⟩
      have hae_ge : ∀ᵐ x ∂π', -((√3) ^ 3) ≤ ∏ i : Fin 3, x i := by
        have hc : ∀ i : Fin 3, ∀ᵐ x ∂π', x i ∈ Set.Ioc (-√3) √3 := fun i ↦
          (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioc).mp
            (hπ'.marginal_eq i ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
        filter_upwards [hc 0, hc 1, hc 2] with x h0 h1 h2
        rw [Fin.prod_univ_three]
        have ha : ∀ {y : ℝ}, y ∈ Set.Ioc (-√3) √3 → |y| ≤ √3 := fun hy ↦
          abs_le.mpr ⟨hy.1.le, hy.2⟩
        have habs : |x 0 * x 1 * x 2| ≤ (√3) ^ 3 := by
          rw [abs_mul, abs_mul]
          calc |x 0| * |x 1| * |x 2|
              ≤ √3 * √3 * √3 := mul_le_mul (mul_le_mul (ha h0) (ha h1) (abs_nonneg _) hs3.le)
                (ha h2) (abs_nonneg _) (by positivity)
            _ = (√3) ^ 3 := by ring
        linarith [neg_abs_le (x 0 * x 1 * x 2)]
      exact (by simp [measureReal_def] : -((√3) ^ 3) = ∫ _ : Fin 3 → ℝ, -((√3) ^ 3) ∂π') ▸
        integral_mono_ae (integrable_const _) hint' hae_ge
    have hge := (Eq.ge hmin).trans (csInf_le hbdd hmem)
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow3 : (√3) ^ 3 / (((3 : ℕ) : ℝ) + 1) = 3 * √3 / 4 := by
      have h3 : (√3) ^ 3 = √3 * 3 := by
        calc (√3) ^ 3 = (√3) ^ 2 * √3 := by ring
          _ = √3 * 3 := by rw [hsq]; ring
      norm_num [h3]
      ring
    linarith
  have hrel : standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ =
      (4 * √3 / 9) * expectedProduct P Y := by
    rw [standardizedRankCoskewness_eq_thirtyTwo_mul hcont₁ hcont₂ hcont₃ hX₁ hX₂ hX₃,
      expectedProduct_def]
    have hprodY : (fun ω ↦ ∏ i : Fin 3, Y i ω) =
        fun ω ↦ 24 * √3 * ((cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
          (cdf F₃ (X₃ ω) - 1 / 2)) := by
      ext ω
      simp only [Y, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (2 * √3 * (cdf F₁ (X₁ ω) - 1 / 2)) *
              (2 * √3 * (cdf F₂ (X₂ ω) - 1 / 2)) *
              (2 * √3 * (cdf F₃ (X₃ ω) - 1 / 2))
          = 8 * (√3) ^ 2 * √3 * ((cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
              (cdf F₃ (X₃ ω) - 1 / 2)) := by ring
        _ = 24 * √3 * ((cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
              (cdf F₃ (X₃ ω) - 1 / 2)) := by rw [hsq]; ring
    rw [hprodY, integral_const_mul]
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 32 * ∫ ω, (cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
          (cdf F₃ (X₃ ω) - 1 / 2) ∂P
        = (4 / 9) * (24 * (√3) ^ 2) * ∫ ω, (cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
            (cdf F₃ (X₃ ω) - 1 / 2) ∂P := by rw [hsq]; ring
      _ = (4 * √3 / 9) * (24 * √3 * ∫ ω, (cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
            (cdf F₃ (X₃ ω) - 1 / 2) ∂P) := by ring
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hunit : (4 * √3 / 9) * (3 * √3 / 4) = 1 := by
    calc (4 * √3 / 9) * (3 * √3 / 4) = (√3) ^ 2 / 3 := by ring
      _ = 1 := by rw [hsq]; norm_num
  rw [hrel]
  constructor <;> nlinarith

private lemma cdf_quantile_of_continuous_strictMono (F : Measure ℝ)
    (hcont : Continuous (cdf F)) (hmono : StrictMono (cdf F)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    cdf F (F.quantile u) = u := by
  have hle_bot : ∀ᶠ x in atBot, cdf F x ≤ u :=
    (tendsto_cdf_atBot (μ := F)).eventually (ge_mem_nhds hu0)
  have hge_top : ∀ᶠ x in atTop, u ≤ cdf F x :=
    (tendsto_cdf_atTop (μ := F)).eventually (le_mem_nhds hu1)
  obtain ⟨a, ha⟩ := hle_bot.exists
  obtain ⟨b, hb⟩ := hge_top.exists
  have hab : a ≤ b := le_of_not_gt fun hba ↦ not_le.mpr (hmono hba) (ha.trans hb)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
  have hq : F.quantile u = x := by
    rw [F.quantile_def u, ← hx]
    have hset : {y : ℝ | cdf F x ≤ cdf F y} = Set.Ici x := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ici, hmono.le_iff_le]
    rw [hset, csInf_Ici]
  rw [hq, hx]

/-- **Proposition 4.3 (part (2a))**: for continuous strictly increasing
`F₁, F₂, F₃`, `RS(X₁, X₂, X₃) = 1` when `X_i = F_i⁻¹(U_i)` with `U_i` given in
Eq. (3.3). -/
theorem standardizedRankCoskewness_crossProductMaxOdd_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (hcont₁ : Continuous (cdf F₁)) (hcont₂ : Continuous (cdf F₂)) (hcont₃ : Continuous (cdf F₃))
    (hmono₁ : StrictMono (cdf F₁)) (hmono₂ : StrictMono (cdf F₂)) (hmono₃ : StrictMono (cdf F₃))
    {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let F : Fin 3 → Measure ℝ := ![F₁, F₂, F₃]
    let X : Fin 3 → Ω → ℝ := fun i ω ↦ (F i).quantile (crossProductMaxOddCoord 3 i (U ω) (V ω))
    standardizedRankCoskewness P F₁ F₂ F₃ (X 0) (X 1) (X 2) = 1 := by
  dsimp only
  let F : Fin 3 → Measure ℝ := ![F₁, F₂, F₃]
  have hprobF : ∀ i : Fin 3, IsProbabilityMeasure (F i) := by
    intro i
    fin_cases i
    · exact ‹IsProbabilityMeasure F₁›
    · exact ‹IsProbabilityMeasure F₂›
    · exact ‹IsProbabilityMeasure F₃›
  have hX := fun i ↦
    @hasLaw_quantile_crossProductMaxOdd Ω _ P _ 3 (by omega) F hprobF U V hU hV hUV i
  have hX0 : HasLaw (fun ω ↦ F₁.quantile (crossProductMaxOddCoord 3 0 (U ω) (V ω))) F₁ P := hX 0
  have hX1 : HasLaw (fun ω ↦ F₂.quantile (crossProductMaxOddCoord 3 1 (U ω) (V ω))) F₂ P := hX 1
  have hX2 : HasLaw (fun ω ↦ F₃.quantile (crossProductMaxOddCoord 3 2 (U ω) (V ω))) F₃ P := hX 2
  change standardizedRankCoskewness P F₁ F₂ F₃
    (fun ω ↦ F₁.quantile (crossProductMaxOddCoord 3 0 (U ω) (V ω)))
    (fun ω ↦ F₂.quantile (crossProductMaxOddCoord 3 1 (U ω) (V ω)))
    (fun ω ↦ F₃.quantile (crossProductMaxOddCoord 3 2 (U ω) (V ω))) = 1
  rw [standardizedRankCoskewness_eq_thirtyTwo_mul hcont₁ hcont₂ hcont₃ hX0 hX1 hX2]
  have hU_coord := fun i : Fin 3 ↦ hasLaw_crossProductMaxOddCoord (by omega : 2 ≤ 3) hU hV hUV i
  have hIoo : ∀ i : Fin 3, ∀ᵐ ω ∂P,
      crossProductMaxOddCoord 3 i (U ω) (V ω) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [unitUniformMeasure_eq_Ioo]; exact ae_restrict_mem measurableSet_Ioo
    rw [← (hU_coord i).map_eq] at h1
    exact (ae_map_iff (hU_coord i).aemeasurable measurableSet_Ioo).mp h1
  have hae_cdf : ∀ᵐ ω ∂P,
      (cdf F₁ (F₁.quantile (crossProductMaxOddCoord 3 0 (U ω) (V ω))) - 1 / 2) *
        (cdf F₂ (F₂.quantile (crossProductMaxOddCoord 3 1 (U ω) (V ω))) - 1 / 2) *
        (cdf F₃ (F₃.quantile (crossProductMaxOddCoord 3 2 (U ω) (V ω))) - 1 / 2) =
      (∏ i : Fin 3, (TauCeti.Probability.uniformMeasure (-√3) √3).quantile
        (crossProductMaxOddCoord 3 i (U ω) (V ω))) / (24 * √3) := by
    filter_upwards [hIoo 0, hIoo 1, hIoo 2] with ω h0 h1 h2
    have hc0 := cdf_quantile_of_continuous_strictMono F₁ hcont₁ hmono₁ h0.1 h0.2
    have hc1 := cdf_quantile_of_continuous_strictMono F₂ hcont₂ hmono₂ h1.1 h1.2
    have hc2 := cdf_quantile_of_continuous_strictMono F₃ hcont₃ hmono₃ h2.1 h2.2
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hab : -√3 < √3 := by linarith
    have hq_unif : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
        (TauCeti.Probability.uniformMeasure (-√3) √3).quantile u = 2 * √3 * (u - 1 / 2) := by
      intro u hu
      rw [TauCeti.Probability.quantile_uniformMeasure hab hu]
      ring
    rw [hc0, hc1, hc2, Fin.prod_univ_three, hq_unif h0, hq_unif h1, hq_unif h2]
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h24 : 24 * √3 ≠ 0 := by positivity
    field_simp [h24]
    rw [hsq]
    ring
  rw [integral_congr_ae hae_cdf, integral_div, ← expectedProduct_def]
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  let G : Fin 3 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (-√3) √3
  have hprobG : ∀ i, IsProbabilityMeasure (G i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hsymG : ∀ i, (G i).IsNegInvariant := fun _ ↦ isNegInvariant_uniform_neg_sqrt_three_src
  have hmemG : ∀ i, MemLp id 3 (G i) := fun _ ↦ by
    refine MemLp.of_bound aestronglyMeasurable_id (√3) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2⟩
  have hqG : IntegrableOn (fun u ↦ ∏ i : Fin 3, ((G i).map (|·|)).quantile u)
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) G hprobG hmemG
  have hthm := @crossProductMaxOdd_attains_maxExpectedProduct Ω _ P _ 3 (by decide) (by omega)
    G hprobG hsymG hqG U V hU hV hUV
  rw [hthm.2.1, maxExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h24 : 24 * √3 ≠ 0 := by positivity
  field_simp [h24]
  rw [hsq]
  norm_num

/-- **Proposition 4.3 (part (2b))**: for continuous strictly increasing
`F₁, F₂, F₃`, `RS(X₁, X₂, X₃) = -1` when `X_i = F_i⁻¹(U_i)` with `U_i` given in
Eq. (3.5). -/
theorem standardizedRankCoskewness_crossProductMinOdd_eq_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (hcont₁ : Continuous (cdf F₁)) (hcont₂ : Continuous (cdf F₂)) (hcont₃ : Continuous (cdf F₃))
    (hmono₁ : StrictMono (cdf F₁)) (hmono₂ : StrictMono (cdf F₂)) (hmono₃ : StrictMono (cdf F₃))
    {U V : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) (hV : HasLaw V unitUniformMeasure P)
    (hUV : IndepFun U V P) :
    let F : Fin 3 → Measure ℝ := ![F₁, F₂, F₃]
    let X : Fin 3 → Ω → ℝ := fun i ω ↦ (F i).quantile (crossProductMinOddCoord 3 i (U ω) (V ω))
    standardizedRankCoskewness P F₁ F₂ F₃ (X 0) (X 1) (X 2) = -1 := by
  dsimp only
  let F : Fin 3 → Measure ℝ := ![F₁, F₂, F₃]
  have hprobF : ∀ i : Fin 3, IsProbabilityMeasure (F i) := by
    intro i
    fin_cases i
    · exact ‹IsProbabilityMeasure F₁›
    · exact ‹IsProbabilityMeasure F₂›
    · exact ‹IsProbabilityMeasure F₃›
  have hX := fun i ↦
    @hasLaw_quantile_crossProductMinOdd Ω _ P _ 3 (by omega) F hprobF U V hU hV hUV i
  have hX0 : HasLaw (fun ω ↦ F₁.quantile (crossProductMinOddCoord 3 0 (U ω) (V ω))) F₁ P := hX 0
  have hX1 : HasLaw (fun ω ↦ F₂.quantile (crossProductMinOddCoord 3 1 (U ω) (V ω))) F₂ P := hX 1
  have hX2 : HasLaw (fun ω ↦ F₃.quantile (crossProductMinOddCoord 3 2 (U ω) (V ω))) F₃ P := hX 2
  change standardizedRankCoskewness P F₁ F₂ F₃
    (fun ω ↦ F₁.quantile (crossProductMinOddCoord 3 0 (U ω) (V ω)))
    (fun ω ↦ F₂.quantile (crossProductMinOddCoord 3 1 (U ω) (V ω)))
    (fun ω ↦ F₃.quantile (crossProductMinOddCoord 3 2 (U ω) (V ω))) = -1
  rw [standardizedRankCoskewness_eq_thirtyTwo_mul hcont₁ hcont₂ hcont₃ hX0 hX1 hX2]
  have hU_coord := fun i : Fin 3 ↦ hasLaw_crossProductMinOddCoord (by omega : 2 ≤ 3) hU hV hUV i
  have hIoo : ∀ i : Fin 3, ∀ᵐ ω ∂P,
      crossProductMinOddCoord 3 i (U ω) (V ω) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [unitUniformMeasure_eq_Ioo]; exact ae_restrict_mem measurableSet_Ioo
    rw [← (hU_coord i).map_eq] at h1
    exact (ae_map_iff (hU_coord i).aemeasurable measurableSet_Ioo).mp h1
  have hae_cdf : ∀ᵐ ω ∂P,
      (cdf F₁ (F₁.quantile (crossProductMinOddCoord 3 0 (U ω) (V ω))) - 1 / 2) *
        (cdf F₂ (F₂.quantile (crossProductMinOddCoord 3 1 (U ω) (V ω))) - 1 / 2) *
        (cdf F₃ (F₃.quantile (crossProductMinOddCoord 3 2 (U ω) (V ω))) - 1 / 2) =
      (∏ i : Fin 3, (TauCeti.Probability.uniformMeasure (-√3) √3).quantile
        (crossProductMinOddCoord 3 i (U ω) (V ω))) / (24 * √3) := by
    filter_upwards [hIoo 0, hIoo 1, hIoo 2] with ω h0 h1 h2
    have hc0 := cdf_quantile_of_continuous_strictMono F₁ hcont₁ hmono₁ h0.1 h0.2
    have hc1 := cdf_quantile_of_continuous_strictMono F₂ hcont₂ hmono₂ h1.1 h1.2
    have hc2 := cdf_quantile_of_continuous_strictMono F₃ hcont₃ hmono₃ h2.1 h2.2
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hab : -√3 < √3 := by linarith
    have hq_unif : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
        (TauCeti.Probability.uniformMeasure (-√3) √3).quantile u = 2 * √3 * (u - 1 / 2) := by
      intro u hu
      rw [TauCeti.Probability.quantile_uniformMeasure hab hu]
      ring
    rw [hc0, hc1, hc2, Fin.prod_univ_three, hq_unif h0, hq_unif h1, hq_unif h2]
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h24 : 24 * √3 ≠ 0 := by positivity
    field_simp [h24]
    rw [hsq]
    ring
  rw [integral_congr_ae hae_cdf, integral_div, ← expectedProduct_def]
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  let G : Fin 3 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (-√3) √3
  have hprobG : ∀ i, IsProbabilityMeasure (G i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hsymG : ∀ i, (G i).IsNegInvariant := fun _ ↦ isNegInvariant_uniform_neg_sqrt_three_src
  have hmemG : ∀ i, MemLp id 3 (G i) := fun _ ↦ by
    refine MemLp.of_bound aestronglyMeasurable_id (√3) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]; exact ⟨hx.1.le, hx.2⟩
  have hqG : IntegrableOn (fun u ↦ ∏ i : Fin 3, ((G i).map (|·|)).quantile u)
      (Set.Ioo 0 1) volume :=
    @integrableOn_quantile_abs_of_memLp 3 (by omega) G hprobG hmemG
  have hthm := @crossProductMinOdd_attains_minExpectedProduct Ω _ P _ 3 (by decide) (by omega)
    G hprobG hsymG hqG U V hU hV hUV
  rw [hthm.2.1, minExpectedProduct_uniform_neg_sqrt_three (d := 3) (by omega)]
  have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h24 : 24 * √3 ≠ 0 := by positivity
  field_simp [h24]
  rw [hsq]
  norm_num

/-- **Proposition 4.3 (part (3))**: standardized rank coskewness is
invariant under strictly increasing transformations `f₁, f₂, f₃ : ℝ → ℝ`:
`RS(f₁(X₁), f₂(X₂), f₃(X₃)) = RS(X₁, X₂, X₃)`. -/
theorem standardizedRankCoskewness_comp_strictMono {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (X₁ X₂ X₃ : Ω → ℝ)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (hf₃ : StrictMono f₃) :
    standardizedRankCoskewness P (F₁.map f₁) (F₂.map f₂) (F₃.map f₃)
      (f₁ ∘ X₁) (f₂ ∘ X₂) (f₃ ∘ X₃) =
      standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ := by
  have hcdf_comp : ∀ (F : Measure ℝ) [IsProbabilityMeasure F] {f : ℝ → ℝ} (hf : StrictMono f)
      (x : ℝ), cdf (F.map f) (f x) = cdf F x := by
    intro F _ f hf x
    have : IsProbabilityMeasure (F.map f) :=
      isProbabilityMeasure_map_src hf.monotone.measurable
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hf.monotone.measurable measurableSet_Iic]
    have hpre : f ⁻¹' Set.Iic (f x) = Set.Iic x := by
      ext y; simp only [mem_preimage, mem_Iic, hf.le_iff_le]
    rw [hpre]
  simp only [standardizedRankCoskewness_def, Function.comp_apply,
    hcdf_comp F₁ hf₁, hcdf_comp F₂ hf₂, hcdf_comp F₃ hf₃]

/-- **Proposition 4.3 (part (4))**: if `X₁, X₂, X₃` are mutually
independent (`iIndepFun ![X₁, X₂, X₃] P`) with continuous marginal CDFs, then
`RS(X₁, X₂, X₃) = 0`. -/
theorem standardizedRankCoskewness_eq_zero_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ F₂ F₃ : Measure ℝ} [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃]
    (hcont₁ : Continuous (cdf F₁)) (hcont₂ : Continuous (cdf F₂)) (hcont₃ : Continuous (cdf F₃))
    {X₁ X₂ X₃ : Ω → ℝ}
    (hX₁ : HasLaw X₁ F₁ P) (hX₂ : HasLaw X₂ F₂ P) (hX₃ : HasLaw X₃ F₃ P)
    (hindep : iIndepFun ![X₁, X₂, X₃] P) :
    standardizedRankCoskewness P F₁ F₂ F₃ X₁ X₂ X₃ = 0 := by
  rw [standardizedRankCoskewness_eq_thirtyTwo_mul hcont₁ hcont₂ hcont₃ hX₁ hX₂ hX₃]
  let g : Fin 3 → ℝ → ℝ := ![
    fun x ↦ cdf F₁ x - 1 / 2,
    fun x ↦ cdf F₂ x - 1 / 2,
    fun x ↦ cdf F₃ x - 1 / 2]
  have hg_meas : ∀ i : Fin 3, Measurable (g i) := by
    intro i; fin_cases i
    · exact hcont₁.measurable.sub measurable_const
    · exact hcont₂.measurable.sub measurable_const
    · exact hcont₃.measurable.sub measurable_const
  have hindep_g : iIndepFun (fun i : Fin 3 ↦ (g i) ∘ (![X₁, X₂, X₃] i)) P :=
    hindep.comp g hg_meas
  have hmeas_comp : ∀ i : Fin 3, AEStronglyMeasurable ((g i) ∘ (![X₁, X₂, X₃] i)) P := by
    intro i; fin_cases i
    · exact ((hg_meas 0).comp_aemeasurable hX₁.aemeasurable).aestronglyMeasurable
    · exact ((hg_meas 1).comp_aemeasurable hX₂.aemeasurable).aestronglyMeasurable
    · exact ((hg_meas 2).comp_aemeasurable hX₃.aemeasurable).aestronglyMeasurable
  have hprod_eq : (fun ω ↦ (cdf F₁ (X₁ ω) - 1 / 2) * (cdf F₂ (X₂ ω) - 1 / 2) *
        (cdf F₃ (X₃ ω) - 1 / 2)) =
      ∏ i : Fin 3, (g i) ∘ (![X₁, X₂, X₃] i) := by
    ext ω
    simp [g, Fin.prod_univ_three]
  rw [hprod_eq, hindep_g.integral_prod_eq_prod_integral hmeas_comp, Fin.prod_univ_three]
  have hzero0 : (∫ ω, ((g 0) ∘ (![X₁, X₂, X₃] 0)) ω ∂P) = 0 := by
    have hU₁ := hasLaw_cdf_uniformMeasure hcont₁ hX₁
    have hm : (∫ ω, cdf F₁ (X₁ ω) ∂P) = ∫ u : ℝ, u ∂(P.map fun ω ↦ cdf F₁ (X₁ ω)) :=
      (integral_map hU₁.aemeasurable (aestronglyMeasurable_id (μ := P.map _))).symm
    have hmean : (∫ ω, cdf F₁ (X₁ ω) ∂P) = 1 / 2 := by
      rw [hm, hU₁.map_eq, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one]; norm_num
    have hint1 : Integrable (fun ω ↦ cdf F₁ (X₁ ω)) P :=
      MemLp.integrable one_le_two (by
        refine MemLp.of_bound hU₁.aemeasurable.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [cdf_nonneg F₁ (X₁ ω)], cdf_le_one F₁ (X₁ ω)⟩)
    simp only [g, Function.comp_apply, Matrix.cons_val_zero]
    rw [integral_sub hint1 (integrable_const _), hmean, integral_const]
    simp [measureReal_def]
  rw [hzero0, zero_mul, zero_mul, mul_zero]

end Papers.arxiv_2303_17266

end

end
