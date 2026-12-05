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
public import PaperLib.Probability.Coupling.ProductRearrangement
public import Papers.arxiv_2303_17266.ProductBounds
public import Papers.arxiv_2303_17266.SymmetricBounds
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Uniform Symmetric Bounds and Asymmetric Counterexample (`arxiv_2303_17266`)

Formalization of Corollary 3.1 and Remark 3.1
(asymmetric discrete counterexample showing that non-symmetric marginals need not attain the
Theorem 3.1 bound via the cross-product copula) from Section 3.1.1 of Carole Bernard, Jinghui Chen,
Ludger Rüschendorf, and Steven Vanduffel, *Coskewness under dependence uncertainty*
(`arXiv:2303.17266`).

## Main declarations

- `Papers.arxiv_2303_17266.maxExpectedProduct_uniform_neg_sqrt_three`,
  `Papers.arxiv_2303_17266.minExpectedProduct_uniform_neg_sqrt_three`:
  Corollary 3.1.
- `Papers.arxiv_2303_17266.remark31_asymmetric_twoPoint_counterexample`:
  Remark 3.1 asymmetric discrete counterexample.

## Source correspondence

- Corollary 3.1 (Section 3.1.1):
  `Papers.arxiv_2303_17266.maxExpectedProduct_uniform_neg_sqrt_three`,
  `Papers.arxiv_2303_17266.minExpectedProduct_uniform_neg_sqrt_three`.
- Remark 3.1 (Section 3.1.1, lines 259–263):
  `Papers.arxiv_2303_17266.remark31_asymmetric_twoPoint_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

/-! ### 1. Private Helpers -/

private lemma ae_mem_Ioo_unitUniform_ex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitUniformMeasure_eq_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  exact (ae_map_iff hU.aemeasurable measurableSet_Ioo).mp (hU.map_eq ▸ h1)

private lemma ae_ne_half_unitUniform_ex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U unitUniformMeasure P) :
    ∀ᵐ ω ∂P, U ω ≠ (1 / 2 : ℝ) := by
  have h1 : ∀ᵐ u ∂unitUniformMeasure, u ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]
    have hs : {u : ℝ | ¬ u ≠ (1 / 2 : ℝ)} = {(1 / 2 : ℝ)} := by ext u; simp
    rw [hs, unitUniformMeasure_def, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  exact (ae_map_iff hU.aemeasurable (measurableSet_singleton (1 / 2 : ℝ)).compl).mp
    (hU.map_eq ▸ h1)

private lemma intervalIntegral_ite_le_half_ex (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, if u ≤ 1 / 2 then a else b) = (a + b) / 2 := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ 1 / 2 then a else b) volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := a)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_left hu.2).symm
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ if u ≤ 1 / 2 then a else b) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := b)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_right (not_le.mpr hu.1)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), if u ≤ 1 / 2 then a else b) = a / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (1 / 2) →
        (if u ≤ 1 / 2 then a else b) = a :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_left hu.2
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hi2 : (∫ u in (1 / 2 : ℝ)..1, if u ≤ 1 / 2 then a else b) = b / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) 1 →
        (if u ≤ 1 / 2 then a else b) = b :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_right (not_le.mpr hu.1)
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hi1, hi2]
  ring

private lemma intervalIntegral_ite_half_lt_ex (a b : ℝ) :
    (∫ u in (0 : ℝ)..1, if (1 / 2 : ℝ) < u then a else b) = (a + b) / 2 := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ if (1 / 2 : ℝ) < u then a else b) volume 0 (1 / 2) :=
    (intervalIntegrable_const (c := b)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_right (not_lt.mpr hu.2)).symm
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ if (1 / 2 : ℝ) < u then a else b) volume (1 / 2) 1 :=
    (intervalIntegrable_const (c := a)).congr fun u hu ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hu
      exact (ite_eq_left hu.1).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), if (1 / 2 : ℝ) < u then a else b) = b / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (1 / 2) →
        (if (1 / 2 : ℝ) < u then a else b) = b :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_right (not_lt.mpr hu.2)
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]; ring
  have hi2 : (∫ u in (1 / 2 : ℝ)..1, if (1 / 2 : ℝ) < u then a else b) = a / 2 := by
    have hcongr : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) 1 →
        (if (1 / 2 : ℝ) < u then a else b) = a :=
      ae_of_all _ fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hu; exact ite_eq_left hu.1
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hi1, hi2]
  ring

/-! ### 2. Corollary 3.1 -/

private lemma isNegInvariant_uniformMeasure_neg_self (a : ℝ) :
    (TauCeti.Probability.uniformMeasure (-a) a).IsNegInvariant := by
  refine ⟨?_⟩
  change (TauCeti.Probability.uniformMeasure (-a) a).map (fun x : ℝ ↦ -x) =
    TauCeti.Probability.uniformMeasure (-a) a
  rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.map_smul]
  · congr 1
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-a) a = Set.Ico (-a) a := by
      ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    calc (volume.restrict (Set.Ioc (-a) a)).map (fun x : ℝ ↦ -x)
        = (volume.restrict (Set.Ico (-a) a)).map (fun x : ℝ ↦ -x) := by
            rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      _ = (volume.restrict ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-a) a)).map (fun x : ℝ ↦ -x) := by
            rw [hpre]
      _ = (volume.map (fun x : ℝ ↦ -x)).restrict (Set.Ioc (-a) a) :=
            (Measure.restrict_map measurable_neg measurableSet_Ioc).symm
      _ = volume.restrict (Set.Ioc (-a) a) := by
            rw [(volume.measurePreserving_neg).map_eq]
  · exact measurable_neg.aemeasurable

private lemma integral_quantile_abs_pow_uniform_neg_sqrt_three (d : ℕ) :
    (∫ u in (0 : ℝ)..1,
      ((TauCeti.Probability.uniformMeasure (-√3) √3).map (|·|)).quantile u ^ d) =
      (√3) ^ d / ((d : ℝ) + 1) := by
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-√3) √3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let G : Measure ℝ := (TauCeti.Probability.uniformMeasure (-√3) √3).map (|·|)
  have h1 : (∫ u in (0 : ℝ)..1, G.quantile u ^ d) = ∫ u in Set.Ioo (0 : ℝ) 1, G.quantile u ^ d := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
  have h2 : (∫ u in Set.Ioo (0 : ℝ) 1, G.quantile u ^ d) = ∫ y, y ^ d ∂G := by
    have hcomp : (∫ y, y ^ d ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map G.quantile)) =
        ∫ u in Set.Ioo (0 : ℝ) 1, G.quantile u ^ d :=
      integral_map (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
        (Measure.measurable_quantile G).aemeasurable (f := fun y : ℝ ↦ y ^ d) (by fun_prop)
    rw [G.measurePreserving_quantile.map_eq] at hcomp
    exact hcomp.symm
  have h3 : (∫ y, y ^ d ∂G) = ∫ x, |x| ^ d ∂(TauCeti.Probability.uniformMeasure (-√3) √3) :=
    integral_map continuous_abs.measurable.aemeasurable (by fun_prop)
  rw [h1, h2, h3, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ d) volume (-√3) 0 :=
    (continuous_abs.pow d).intervalIntegrable (-√3) 0
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ d) volume 0 (√3) :=
    (continuous_abs.pow d).intervalIntegrable 0 (√3)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ x in (-√3)..0, |x| ^ d) = (√3) ^ (d + 1) / ((d : ℝ) + 1) := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x| ^ d) (fun x : ℝ ↦ (-x) ^ d) (Set.uIcc (-√3) 0) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      dsimp only; rw [abs_of_nonpos hx.2]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x ^ d), neg_neg, neg_zero, integral_pow]
    simp
  have hi2 : (∫ x in (0 : ℝ)..(√3), |x| ^ d) = (√3) ^ (d + 1) / ((d : ℝ) + 1) := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x| ^ d) (fun x : ℝ ↦ x ^ d) (Set.uIcc 0 (√3)) := by
      intro x hx
      rw [Set.uIcc_of_le hs3.le] at hx
      dsimp only; rw [abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    simp
  rw [hi1, hi2]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hsub : √3 - -√3 = 2 * √3 := by ring
  rw [hsub, pow_succ]
  field_simp [hs3.ne', hd1]
  ring

private lemma memLp_id_uniform_neg_sqrt_three (d : ℕ) :
    MemLp id d (TauCeti.Probability.uniformMeasure (-√3) √3) := by
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-√3) √3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  refine MemLp.of_bound aestronglyMeasurable_id (√3) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨hx.1.le, hx.2⟩

/-- **Corollary 3.1 (upper bound)**: for `d ≥ 2` and
identical uniform marginals `U[-√3, √3]`, `maxExpectedProduct = (√3)^d / (d + 1)`. -/
theorem maxExpectedProduct_uniform_neg_sqrt_three {d : ℕ} (hd2 : 2 ≤ d) :
    maxExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-√3) √3) =
      (√3) ^ d / ((d : ℝ) + 1) := by
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  let F : Fin d → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (-√3) √3
  have hprob : ∀ i, IsProbabilityMeasure (F i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hsym : ∀ i, (F i).IsNegInvariant := fun _ ↦ isNegInvariant_uniformMeasure_neg_self (√3)
  have hq := @integrableOn_quantile_abs_of_memLp d (by omega) F hprob
    fun _ ↦ memLp_id_uniform_neg_sqrt_three d
  change maxExpectedProduct F = _
  rw [@maxExpectedProduct_eq_integral_quantile_abs_of_isNegInvariant d hd2 F hprob hsym hq]
  simp only [F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact integral_quantile_abs_pow_uniform_neg_sqrt_three d

/-- **Corollary 3.1 (lower bound)**: for `d ≥ 2` and
identical uniform marginals `U[-√3, √3]`, `minExpectedProduct = -((√3)^d / (d + 1))`. -/
theorem minExpectedProduct_uniform_neg_sqrt_three {d : ℕ} (hd2 : 2 ≤ d) :
    minExpectedProduct (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure (-√3) √3) =
      -((√3) ^ d / ((d : ℝ) + 1)) := by
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : -√3 < √3 := by linarith
  let F : Fin d → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure (-√3) √3
  have hprob : ∀ i, IsProbabilityMeasure (F i) := fun _ ↦
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hsym : ∀ i, (F i).IsNegInvariant := fun _ ↦ isNegInvariant_uniformMeasure_neg_self (√3)
  have hq := @integrableOn_quantile_abs_of_memLp d (by omega) F hprob
    fun _ ↦ memLp_id_uniform_neg_sqrt_three d
  change minExpectedProduct F = _
  rw [@minExpectedProduct_eq_neg_integral_quantile_abs_of_isNegInvariant d hd2 F hprob hsym hq]
  simp only [F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_quantile_abs_pow_uniform_neg_sqrt_three d]

/-! ### 3. Remark 3.1 Asymmetric Two-Point Counterexample -/

private lemma quantile_twoPointMeasure_of_lt {a b u : ℝ} (hab : a < b) (hu0 : 0 < u) (hu1 : u < 1) :
    (twoPointMeasure a b).quantile u = if u ≤ 1 / 2 then a else b := by
  rw [(twoPointMeasure a b).quantile_def]
  by_cases hu : u ≤ 1 / 2
  · rw [ite_eq_left hu]
    have hset : {x : ℝ | u ≤ cdf (twoPointMeasure a b) x} = Set.Ici a := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, cdf_twoPointMeasure hab]
      split_ifs with hxa hxb
      · exact ⟨fun h ↦ absurd (h.trans_lt hu0) (lt_irrefl u),
          fun h ↦ absurd (h.trans_lt hxa) (lt_irrefl a)⟩
      · exact ⟨fun _ ↦ not_lt.mp hxa, fun _ ↦ hu⟩
      · exact ⟨fun _ ↦ not_lt.mp hxa, fun _ ↦ hu1.le⟩
    rw [hset, csInf_Ici]
  · rw [ite_eq_right hu]
    have hgt : 1 / 2 < u := not_le.mp hu
    have hset : {x : ℝ | u ≤ cdf (twoPointMeasure a b) x} = Set.Ici b := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, cdf_twoPointMeasure hab]
      split_ifs with hxa hxb
      · exact ⟨fun h ↦ absurd (h.trans_lt hu0) (lt_irrefl u),
          fun h ↦ absurd (hab.trans_le h) (not_lt.mpr hxa.le)⟩
      · exact ⟨fun h ↦ absurd (hgt.trans_le h) (lt_irrefl _),
          fun h ↦ absurd (h.trans_lt hxb) (lt_irrefl b)⟩
      · exact ⟨fun _ ↦ not_lt.mp hxb, fun _ ↦ hu1.le⟩
    rw [hset, csInf_Ici]

private lemma ae_mem_pair_twoPointMeasure (a b : ℝ) :
    ∀ᵐ x ∂(twoPointMeasure a b), x ∈ ({a, b} : Set ℝ) := by
  rw [ae_iff, twoPointMeasure_def]
  simp

private lemma memLp_id_twoPointMeasure (a b : ℝ) (p : ℝ≥0∞) :
    MemLp id p (twoPointMeasure a b) := by
  refine MemLp.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [ae_mem_pair_twoPointMeasure a b] with x hx
  rw [id_eq, Real.norm_eq_abs]
  rcases hx with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Remark 3.1**: for `d = 3` and asymmetric discrete marginals `F_i = twoPointMeasure (-1) 10`
(equal probability `1/2` on `-1` and `10`):
1. Under comonotonic dependence, `𝔼[X_1 X_2 X_3] = 499.5` (`999 / 2`).
2. Under the cross-product copula Eq. (3.3),
   `𝔼[X_1 X_2 X_3] = 257.5 < 499.5` (`515 / 2 < 999 / 2`).
3. The Lemma 3.1 upper bound `𝔼[|X_1| |X_2| |X_3|] = 500.5` (`1001 / 2`) is not attainable:
   `maxExpectedProduct F < 1001 / 2`. -/
theorem remark31_asymmetric_twoPoint_counterexample :
    let F : Fin 3 → Measure ℝ := fun _ ↦ twoPointMeasure (-1) 10
    let P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
    (∫ u in (0 : ℝ)..1, ∏ i : Fin 3, (F i).quantile u) = 999 / 2 ∧
      expectedProduct P
        (fun i p ↦ (F i).quantile (crossProductMaxOddCoord 3 i p.1 p.2)) = 515 / 2 ∧
      (515 / 2 : ℝ) < 999 / 2 ∧
      (∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((F i).map (|·|)).quantile u) = 1001 / 2 ∧
      maxExpectedProduct F < 1001 / 2 := by
  dsimp only
  let μ : Measure ℝ := twoPointMeasure (-1) 10
  let F : Fin 3 → Measure ℝ := fun _ ↦ μ
  let P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure
  have hab : (-1 : ℝ) < 10 := by norm_num
  have hU_id : HasLaw (id : ℝ → ℝ) unitUniformMeasure unitUniformMeasure :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 : (∫ u in (0 : ℝ)..1, ∏ i : Fin 3, (F i).quantile u) = 999 / 2 := by
    have hprod : (fun u : ℝ ↦ ∏ _ : Fin 3, μ.quantile u) = fun u : ℝ ↦ μ.quantile u ^ 3 := by
      ext u; simp [pow_three]
    rw [hprod, ← integral_unitUniformMeasure]
    have hae : (fun u : ℝ ↦ μ.quantile u ^ 3) =ᵐ[unitUniformMeasure]
        fun u : ℝ ↦ if u ≤ 1 / 2 then (-1 : ℝ) else 1000 := by
      filter_upwards [ae_mem_Ioo_unitUniform_ex hU_id] with u hu
      dsimp only [id_eq] at hu
      rw [quantile_twoPointMeasure_of_lt hab hu.1 hu.2]
      split_ifs <;> norm_num
    rw [integral_congr_ae hae, integral_unitUniformMeasure, intervalIntegral_ite_le_half_ex]
    norm_num
  have h2 : expectedProduct P
      (fun i p ↦ (F i).quantile (crossProductMaxOddCoord 3 i p.1 p.2)) = 515 / 2 := by
    rw [expectedProduct_def]
    have hprod_fn : (fun p : ℝ × ℝ ↦
          ∏ i : Fin 3, (F i).quantile (crossProductMaxOddCoord 3 i p.1 p.2)) =
        fun p : ℝ × ℝ ↦ μ.quantile (crossProductMaxOddCoord 3 0 p.1 p.2) *
          (μ.quantile (crossProductMaxOddCoord 3 1 p.1 p.2) *
            μ.quantile (crossProductMaxOddCoord 3 2 p.1 p.2)) := by
      ext p; simp [F, Fin.prod_univ_three, mul_assoc]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        μ.quantile (crossProductMaxOddCoord 3 0 p.1 p.2) *
          (μ.quantile (crossProductMaxOddCoord 3 1 p.1 p.2) *
            μ.quantile (crossProductMaxOddCoord 3 2 p.1 p.2))) P := by
      have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ) unitUniformMeasure P :=
        ⟨measurable_fst.aemeasurable, by simp [P]⟩
      have hV : HasLaw (Prod.snd : ℝ × ℝ → ℝ) unitUniformMeasure P :=
        ⟨measurable_snd.aemeasurable, by simp [P]⟩
      have hUV : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
        (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable).mpr (by
            have hid : (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id := rfl
            rw [hid, Measure.map_id, hU.map_eq, hV.map_eq])
      have hX := fun i ↦ hasLaw_quantile_crossProductMaxOdd (by omega : 2 ≤ 3) F hU hV hUV i
      have hm : AEMeasurable (fun p : ℝ × ℝ ↦ fun i : Fin 3 ↦
          (F i).quantile (crossProductMaxOddCoord 3 i p.1 p.2)) P :=
        aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable
      have hcoup : TauCeti.Measure.IsMultiCoupling
          (P.map fun p : ℝ × ℝ ↦ fun i : Fin 3 ↦
            (F i).quantile (crossProductMaxOddCoord 3 i p.1 p.2)) F := by
        refine ⟨fun i ↦ ?_⟩
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hm]
        exact (hX i).map_eq
      have hint3 := integrable_prod_of_integrableOn_quantile_abs
        (@integrableOn_quantile_abs_of_memLp 3 (by omega) F inferInstance
          fun _ ↦ memLp_id_twoPointMeasure (-1) 10 3) hcoup
      have hint3' := (integrable_map_measure (by fun_prop) hm).mp hint3
      refine hint3'.congr (ae_of_all _ fun p ↦ ?_)
      simp [F, Fin.prod_univ_three, mul_assoc]
    rw [hprod_fn, MeasureTheory.integral_prod _ hint_prod]
    have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ 1 / 2 →
        (∫ v, μ.quantile (crossProductMaxOddCoord 3 0 u v) *
          (μ.quantile (crossProductMaxOddCoord 3 1 u v) *
            μ.quantile (crossProductMaxOddCoord 3 2 u v)) ∂unitUniformMeasure) =
          if (1 / 2 : ℝ) < u then 505 else 10 := by
      intro u hu hne
      have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
      have hae_v : ∀ᵐ v ∂unitUniformMeasure,
          μ.quantile (crossProductMaxOddCoord 3 0 u v) *
            (μ.quantile (crossProductMaxOddCoord 3 1 u v) *
              μ.quantile (crossProductMaxOddCoord 3 2 u v)) =
            if (1 / 2 : ℝ) < u then
              if (1 / 2 : ℝ) < v then 1000 else 10
            else 10 := by
        filter_upwards [ae_mem_Ioo_unitUniform_ex hU_id] with v hv
        dsimp only [id_eq] at hv
        rw [crossProductMaxOddCoord_lt (by simp : (0 : Fin 3).val < 3 - 2),
          crossProductMaxOddCoord_sub_two (i := (1 : Fin 3)) rfl,
          crossProductMaxOddCoord_sub_one (by omega : 2 ≤ 3) (i := (2 : Fin 3)) rfl]
        by_cases hu_half : (1 / 2 : ℝ) < u
        · rw [ite_eq_left hu_half, ite_eq_left hu_half]
          have hqu : μ.quantile u = 10 := by
            rw [quantile_twoPointMeasure_of_lt hab hu.1 hu.2, ite_eq_right (not_le.mpr hu_half)]
          have hq1u : μ.quantile (1 - u) = -1 := by
            rw [quantile_twoPointMeasure_of_lt hab h1u.1 h1u.2, ite_eq_left (by linarith)]
          by_cases hv_half : (1 / 2 : ℝ) < v
          · rw [ite_eq_left hv_half, ite_eq_left hv_half, hqu]; norm_num
          · rw [ite_eq_right hv_half, ite_eq_right hv_half, hqu, hq1u]; norm_num
        · rw [ite_eq_right hu_half, ite_eq_right hu_half]
          have hu_lt : u < 1 / 2 := lt_of_le_of_ne (not_lt.mp hu_half) hne
          have hqu : μ.quantile u = -1 := by
            rw [quantile_twoPointMeasure_of_lt hab hu.1 hu.2, ite_eq_left hu_lt.le]
          have hq1u : μ.quantile (1 - u) = 10 := by
            rw [quantile_twoPointMeasure_of_lt hab h1u.1 h1u.2, ite_eq_right (by linarith)]
          by_cases hv_half : (1 / 2 : ℝ) < v
          · rw [ite_eq_left hv_half, ite_eq_left hv_half, hqu, hq1u]; norm_num
          · rw [ite_eq_right hv_half, ite_eq_right hv_half, hqu, hq1u]; norm_num
      rw [integral_congr_ae hae_v]
      by_cases hu_half : (1 / 2 : ℝ) < u
      · have hite : (fun v : ℝ ↦ if (1 / 2 : ℝ) < u then if (1 / 2 : ℝ) < v then (1000 : ℝ) else 10
            else 10) = fun v : ℝ ↦ if (1 / 2 : ℝ) < v then (1000 : ℝ) else 10 :=
          funext fun v ↦ ite_eq_left hu_half
        rw [ite_eq_left hu_half, hite, integral_unitUniformMeasure, intervalIntegral_ite_half_lt_ex]
        norm_num
      · have hite : (fun v : ℝ ↦ if (1 / 2 : ℝ) < u then if (1 / 2 : ℝ) < v then (1000 : ℝ) else 10
            else 10) = fun _ : ℝ ↦ (10 : ℝ) :=
          funext fun v ↦ ite_eq_right hu_half
        rw [ite_eq_right hu_half, hite, integral_const]
        simp [measureReal_def]
    have hae_u : (fun u : ℝ ↦ ∫ v, μ.quantile (crossProductMaxOddCoord 3 0 u v) *
          (μ.quantile (crossProductMaxOddCoord 3 1 u v) *
            μ.quantile (crossProductMaxOddCoord 3 2 u v)) ∂unitUniformMeasure)
        =ᵐ[unitUniformMeasure]
        fun u : ℝ ↦ if (1 / 2 : ℝ) < u then (505 : ℝ) else 10 := by
      filter_upwards [ae_mem_Ioo_unitUniform_ex hU_id, ae_ne_half_unitUniform_ex hU_id]
        with u hu hne
      dsimp only [id_eq] at hu hne
      exact hinner u hu hne
    rw [integral_congr_ae hae_u, integral_unitUniformMeasure, intervalIntegral_ite_half_lt_ex]
    norm_num
  have h3 : (∫ u in (0 : ℝ)..1, ∏ i : Fin 3, ((F i).map (|·|)).quantile u) = 1001 / 2 := by
    have hmap : μ.map (|·|) = twoPointMeasure 1 10 := by
      dsimp only [μ]
      rw [twoPointMeasure_def, twoPointMeasure_def,
        Measure.map_add _ _ continuous_abs.measurable,
        Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (-1), Measure.map_dirac 10]
      · norm_num
      · exact continuous_abs.aemeasurable
      · exact continuous_abs.aemeasurable
    have hab' : (1 : ℝ) < 10 := by norm_num
    have hprod : (fun u : ℝ ↦ ∏ _ : Fin 3, (μ.map (|·|)).quantile u) =
        fun u : ℝ ↦ (twoPointMeasure 1 10).quantile u ^ 3 := by
      ext u; simp [hmap, pow_three]
    rw [hprod, ← integral_unitUniformMeasure]
    have hae : (fun u : ℝ ↦ (twoPointMeasure 1 10).quantile u ^ 3) =ᵐ[unitUniformMeasure]
        fun u : ℝ ↦ if u ≤ 1 / 2 then (1 : ℝ) else 1000 := by
      filter_upwards [ae_mem_Ioo_unitUniform_ex hU_id] with u hu
      dsimp only [id_eq] at hu
      rw [quantile_twoPointMeasure_of_lt hab' hu.1 hu.2]
      split_ifs <;> norm_num
    rw [integral_congr_ae hae, integral_unitUniformMeasure, intervalIntegral_ite_le_half_ex]
    norm_num
  have h4 : maxExpectedProduct F < 1001 / 2 := by
    rw [maxExpectedProduct_def, productExpectationSet_def]
    have hne : {r : ℝ | ∃ π : Measure (Fin 3 → ℝ), IsProbabilityMeasure π ∧
        TauCeti.Measure.IsMultiCoupling π F ∧
        Integrable (fun x : Fin 3 → ℝ ↦ ∏ i, x i) π ∧ ∫ x, ∏ i, x i ∂π = r}.Nonempty := by
      refine ⟨∫ x, ∏ i, x i ∂(Measure.pi F), Measure.pi F, inferInstance,
        TauCeti.Measure.isMultiCoupling_pi F, ?_, rfl⟩
      exact Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) ↦ x) fun _ ↦
        (memLp_id_twoPointMeasure (-1) 10 2).integrable one_le_two
    refine lt_of_le_of_lt (csSup_le hne ?_) (by norm_num : (999 / 2 : ℝ) < 1001 / 2)
    rintro r ⟨π, hprob, hπ, hint, rfl⟩
    have hcoord : ∀ i : Fin 3, ∀ᵐ x ∂π, x i ∈ ({-1, 10} : Set ℝ) := fun i ↦ by
      have hmem : ∀ᵐ y ∂(π.map (Function.eval i)), y ∈ ({-1, 10} : Set ℝ) := by
        rw [hπ.marginal_eq i]
        exact ae_mem_pair_twoPointMeasure (-1) 10
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable
        (by measurability : MeasurableSet ({-1, 10} : Set ℝ))).mp hmem
    have hae_le : ∀ᵐ x ∂π, ∏ i : Fin 3, x i ≤ (91 / 3 : ℝ) * (x 0 + (x 1 + x 2)) + 90 := by
      filter_upwards [ae_all_iff.mpr hcoord] with x hx
      rw [Fin.prod_univ_three]
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1' | h1' <;> rcases hx 2 with h2' | h2' <;>
        rw [h0, h1', h2'] <;> norm_num
    have hint_coord : ∀ i : Fin 3, Integrable (fun x : Fin 3 → ℝ ↦ x i) π := fun i ↦ by
      have hi : Integrable (id : ℝ → ℝ) (π.map (Function.eval i)) := by
        rw [hπ.marginal_eq i]
        exact (memLp_id_twoPointMeasure (-1) 10 1).integrable le_rfl
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurable_pi_apply i).aemeasurable).mp hi
    have hsum_int : Integrable (fun x : Fin 3 → ℝ ↦ x 0 + (x 1 + x 2)) π :=
      (hint_coord 0).add ((hint_coord 1).add (hint_coord 2))
    have hlin_int : Integrable (fun x : Fin 3 → ℝ ↦ (91 / 3 : ℝ) * (x 0 + (x 1 + x 2)) + 90) π :=
      (hsum_int.const_mul _).add (integrable_const 90)
    have hbound := integral_mono_ae hint hlin_int hae_le
    have hsum_eq : (∫ x : Fin 3 → ℝ, x 0 + (x 1 + x 2) ∂π) =
        (∫ x : Fin 3 → ℝ, x 0 ∂π) + ((∫ x : Fin 3 → ℝ, x 1 ∂π) + ∫ x : Fin 3 → ℝ, x 2 ∂π) :=
      (integral_add (hint_coord 0) ((hint_coord 1).add (hint_coord 2))).trans
        (congrArg _ (integral_add (hint_coord 1) (hint_coord 2)))
    rw [integral_add (hsum_int.const_mul _) (integrable_const 90), integral_const_mul,
      hsum_eq, integral_const] at hbound
    have hmean : ∀ i : Fin 3, ∫ x : Fin 3 → ℝ, x i ∂π = 9 / 2 := fun i ↦ by
      have hm : (∫ x : Fin 3 → ℝ, x i ∂π) = ∫ y : ℝ, y ∂(π.map (Function.eval i)) :=
        (integral_map (μ := π) (measurable_pi_apply i).aemeasurable
          (aestronglyMeasurable_id (μ := π.map (Function.eval i)))).symm
      rw [hm, hπ.marginal_eq i]
      dsimp only [F, μ]
      rw [twoPointMeasure_def,
        integral_add_measure
          ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
          ((integrable_dirac (by norm_num)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num [ENNReal.toReal_inv]
    simp only [hmean, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hbound
    linarith
  exact ⟨h1, h2, by norm_num, h3, h4⟩

end Papers.arxiv_2303_17266

end

end
