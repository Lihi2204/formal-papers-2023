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

public import PaperLib.Probability.Coupling.ProductRearrangement
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real

/-!
# Formalization Notes and Sharp Repair for Remark 3.2 (`arxiv_2303_17266`)

This module documents and formalizes a statement discrepancy in Remark 3.2 of
`ARXIV.tex` (arXiv:2303.17266), together with the sharp repaired
statement for the bivariate standard uniform case.

Remark 3.2 asserts that for `k₁ = k₂ = ⋯ = k_d = l` (`l ≥ 1` integer), the sharp lower bound for
`E[X₁^l ⋯ X_d^l]` with `X_i ~ U[0, 1]` equals `m^l`, where `m` is the minimum expected product from
Eq. (2.3) (Wang–Wang 2011). At `d = 2`, Eq. (2.3) yields
`c₂ = 1 / 2` and `m = 1 / 6`, whereas for `l = 2` the sharp lower bound over all couplings of
`uniformMeasure 0 1` is `1 / 30` (attained by the antithetic coupling `u ↦ (u, 1 - u)`), strictly
exceeding `(1 / 6)^2 = 1 / 36`. The underlying reason is that `ln X₁, …, ln X_d` for `X_i ~ U[0, 1]`
are never completely mixable for any `d ≥ 1`, so Jensen's inequality in Proposition 3.1(2) is
strict when applied to `X_i ~ U[0, 1]`.

## Main declarations

* `Papers.arxiv_2303_17266.uniform_two_min_formula_check`: verifies that `c = 1 / 2` solves the
  `d = 2` equation `Real.log (1 - 2 + 1 / c) = 2 - 4 * c`, that Eq. (2.3)
  evaluates to `1 / 6`, and that this equals the sharp coupling infimum of `E[X₁ X₂]` for
  `uniformMeasure 0 1`.
* `Papers.arxiv_2303_17266.erratum_remark32_uniform_two_sq_lower_bound`: proves that every
  coupling `π` of `uniformMeasure 0 1` satisfies `1 / 30 ≤ ∫ z, z.1 ^ 2 * z.2 ^ 2 ∂π`, with
  attainment by the antithetic coupling and strict separation `(1 / 6 : ℝ) ^ 2 < 1 / 30`.
* `Papers.arxiv_2303_17266.erratum_remark32_not_log_mixable_uniform`: proves that for every
  `d ≥ 1` and every `c : ℝ`, no multi-coupling `π` of `d` copies of `uniformMeasure 0 1` satisfies
  `∀ᵐ x ∂π, ∑ i : Fin d, Real.log (x i) = c`.
* `Papers.arxiv_2303_17266.erratum_remark32_repaired_uniform_two_pow`: proves the sharp repaired
  formula for `d = 2` and all `l : ℕ`: the sharp coupling infimum of `E[X₁^l X₂^l]` is
  `∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l`, attained by the antithetic coupling, bounded below by
  `(1 / 6 : ℝ) ^ l` for `l ≥ 1`, and strictly larger at `l = 2`.

## Source correspondence

* Remark 3.2 (lines 284–286) and Eq. (2.3) (line 135) of
  `ARXIV.tex`: `uniform_two_min_formula_check`,
  `erratum_remark32_uniform_two_sq_lower_bound`, `erratum_remark32_not_log_mixable_uniform`,
  `erratum_remark32_repaired_uniform_two_pow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2303_17266

section UniformHelpers

private lemma uniformMeasure_zero_one_eq_unitUniformMeasure :
    TauCeti.Probability.uniformMeasure 0 1 = unitUniformMeasure := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, unitUniformMeasure_def]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private lemma quantile_uniformMeasure_zero_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (TauCeti.Probability.uniformMeasure 0 1).quantile u = u := by
  rw [uniformMeasure_zero_one_eq_unitUniformMeasure]
  refine le_antisymm ?_ ?_
  · exact (Measure.quantile_le_iff unitUniformMeasure hu0 hu1).mpr (by
      rw [cdf_unitUniformMeasure, min_eq_left hu1.le, max_eq_right hu0.le])
  · by_contra hlt
    push Not at hlt
    have hcdf : cdf unitUniformMeasure (unitUniformMeasure.quantile u) < u := by
      rw [cdf_unitUniformMeasure]
      rcases lt_or_ge (unitUniformMeasure.quantile u) 0 with hneg | hnn
      · rw [min_eq_left (hneg.le.trans zero_le_one), max_eq_left hneg.le]; exact hu0
      · rw [min_eq_left (hlt.le.trans hu1.le), max_eq_right hnn]; exact hlt
    exact lt_irrefl _ ((Measure.lt_quantile_iff unitUniformMeasure hu0 hu1).mpr hcdf)

private lemma ae_mem_Icc_uniformMeasure_zero_one :
    ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ∈ Set.Icc (0 : ℝ) 1 :=
  uniformMeasure_zero_one_eq_unitUniformMeasure.symm ▸ ae_mem_Icc_unitUniformMeasure

private lemma memLp_id_two_uniformMeasure_zero_one :
    MemLp id 2 (TauCeti.Probability.uniformMeasure 0 1) :=
  memLp_id_two_of_ae_mem_Icc ae_mem_Icc_uniformMeasure_zero_one

private lemma integral_u_mul_one_sub_u :
    (∫ u in (0 : ℝ)..1, u * (1 - u)) = 1 / 6 := by
  have hfun : (fun u : ℝ ↦ u * (1 - u)) = fun u : ℝ ↦ u - u ^ 2 := funext fun u ↦ by ring
  rw [hfun,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_id, integral_pow]
  norm_num

private lemma integral_u_sq_mul_one_sub_u_sq :
    (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u) ^ 2) = 1 / 30 := by
  have hfun : (fun u : ℝ ↦ u ^ 2 * (1 - u) ^ 2) = fun u : ℝ ↦ u ^ 2 - 2 * u ^ 3 + u ^ 4 :=
    funext fun u ↦ by ring
  rw [hfun,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

private lemma integral_pow_antitheticCoupling_uniform (l : ℕ) :
    ∫ z, z.1 ^ l * z.2 ^ l ∂((TauCeti.Probability.uniformMeasure 0 1).antitheticCoupling
        (TauCeti.Probability.uniformMeasure 0 1)) =
      ∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l := by
  rw [Measure.antitheticCoupling_def,
    integral_map (f := fun z : ℝ × ℝ ↦ z.1 ^ l * z.2 ^ l) (by fun_prop) (by fun_prop),
    ← unitUniformMeasure_eq_Ioo, ← integral_unitUniformMeasure]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
  have h1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h2 : 1 - u < 1 := sub_lt_self 1 hu.1
  rw [quantile_uniformMeasure_zero_one hu.1 hu.2, quantile_uniformMeasure_zero_one h1 h2]

private lemma integral_pow_mul_antithetic_le_of_isCoupling {π : Measure (ℝ × ℝ)} (l : ℕ)
    (hπ : TauCeti.IsCoupling π (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1)) :
    (∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l) ≤ ∫ z, z.1 ^ l * z.2 ^ l ∂π := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let φ : ℝ → ℝ := fun x ↦ x ^ l
  have hφ_meas : Measurable φ := measurable_id.pow_const l
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := fun x hx y hy hxy ↦
    pow_le_pow_left₀ hx.1 hxy l
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map φ φ)) (U.map φ) (U.map φ) :=
    hπ.map hφ_meas hφ_meas
  have hUφ : ∀ᵐ x ∂(U.map φ), x ∈ Set.Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hφ_meas.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [ae_mem_Icc_uniformMeasure_zero_one] with x hx
    exact ⟨pow_nonneg hx.1 l, pow_le_one₀ hx.1 hx.2⟩
  have hle := integral_quantile_mul_one_sub_le_of_ae_mem_Icc hπ' hUφ hUφ
  have hrhs : (∫ w, w.1 * w.2 ∂(π.map (Prod.map φ φ))) = ∫ z, z.1 ^ l * z.2 ^ l ∂π :=
    integral_map (hφ_meas.prodMap hφ_meas).aemeasurable (by fun_prop)
  have hlhs : (∫ u in (0 : ℝ)..1, (U.map φ).quantile u * (U.map φ).quantile (1 - u)) =
      ∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l := by
    rw [← integral_unitUniformMeasure, ← integral_unitUniformMeasure]
    have hq1 := quantile_map_ae_of_monotoneOn (μ := U) ordConnected_Icc
      ae_mem_Icc_uniformMeasure_zero_one hφ_mono
    have hq2 := quantile_map_one_sub_ae_of_monotoneOn (μ := U) ordConnected_Icc
      ae_mem_Icc_uniformMeasure_zero_one hφ_mono
    refine integral_congr_ae ?_
    filter_upwards [hq1, hq2, ae_mem_Ioo_unitUniformMeasure] with u hu1 hu2 hu
    dsimp only [φ] at hu1 hu2 ⊢
    rw [hu1, hu2, quantile_uniformMeasure_zero_one hu.1 hu.2,
      quantile_uniformMeasure_zero_one (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)]
  rw [hlhs, hrhs] at hle
  exact hle

end UniformHelpers

/-! ### 1. Verification of the `d = 2` Uniform Minimum Product Formula -/

/-- Verification of Eq. (2.3) at `d = 2`: `c = 1 / 2` solves
`Real.log (1 - 2 + 1 / c) = 2 - 4 * c`, the closed-form expression evaluates to `1 / 6`, and this
matches both `∫ u in 0..1, u * (1 - u)` and the sharp coupling infimum of `E[X₁ X₂]` for
`uniformMeasure 0 1`. -/
theorem uniform_two_min_formula_check :
    let c : ℝ := 1 / 2
    Real.log (1 - 2 + 1 / c) = 2 - 4 * c ∧
      (1 / ((2 : ℝ) - 1) ^ 2) *
          (1 / ((2 : ℝ) + 1) - (1 - ((2 : ℝ) - 1) * c) ^ 2 +
            (2 / ((2 : ℝ) + 1)) * (1 - ((2 : ℝ) - 1) * c) ^ 3) +
        (1 - 2 * c) * c * (1 - ((2 : ℝ) - 1) * c) ^ 1 = 1 / 6 ∧
      (∫ u in (0 : ℝ)..1, u * (1 - u)) = 1 / 6 ∧
      sInf ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 * z.2 ∂π) ''
          {π | TauCeti.IsCoupling π (TauCeti.Probability.uniformMeasure 0 1)
            (TauCeti.Probability.uniformMeasure 0 1)}) = 1 / 6 := by
  dsimp only
  refine ⟨?_, ?_, integral_u_mul_one_sub_u, ?_⟩
  · norm_num [Real.log_one]
  · norm_num
  · rw [csInf_image_integral_mul_isCoupling_of_memLp memLp_id_two_uniformMeasure_zero_one
        memLp_id_two_uniformMeasure_zero_one,
      ← integral_unitUniformMeasure]
    have hcongr : (∫ u, (TauCeti.Probability.uniformMeasure 0 1).quantile u *
          (TauCeti.Probability.uniformMeasure 0 1).quantile (1 - u) ∂unitUniformMeasure) =
        ∫ u, u * (1 - u) ∂unitUniformMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      rw [quantile_uniformMeasure_zero_one hu.1 hu.2,
        quantile_uniformMeasure_zero_one (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1)]
    rw [hcongr, integral_unitUniformMeasure, integral_u_mul_one_sub_u]

/-! ### 2. Counterexample to Remark 3.2 at `d = 2, l = 2` -/

/-- **Counterexample to Remark 3.2 at `d = 2, l = 2`**: every coupling `π` of
`uniformMeasure 0 1` satisfies `1 / 30 ≤ ∫ z, z.1 ^ 2 * z.2 ^ 2 ∂π`, this lower bound `1 / 30` is
attained by the antithetic coupling, and `(1 / 6 : ℝ) ^ 2 < 1 / 30` (so the sharp lower bound
`1 / 30` differs from the claimed value `m ^ 2 = (1 / 6) ^ 2 = 1 / 36`). -/
theorem erratum_remark32_uniform_two_sq_lower_bound :
    (∀ π : Measure (ℝ × ℝ),
        TauCeti.IsCoupling π (TauCeti.Probability.uniformMeasure 0 1)
          (TauCeti.Probability.uniformMeasure 0 1) →
        (1 / 30 : ℝ) ≤ ∫ z, z.1 ^ 2 * z.2 ^ 2 ∂π) ∧
      (∫ z, z.1 ^ 2 * z.2 ^ 2 ∂((TauCeti.Probability.uniformMeasure 0 1).antitheticCoupling
        (TauCeti.Probability.uniformMeasure 0 1)) = 1 / 30) ∧
      ((1 / 6 : ℝ) ^ 2 < 1 / 30) := by
  refine ⟨fun π hπ ↦ ?_, ?_, by norm_num⟩
  · rw [← integral_u_sq_mul_one_sub_u_sq]
    exact integral_pow_mul_antithetic_le_of_isCoupling 2 hπ
  · rw [integral_pow_antitheticCoupling_uniform 2, integral_u_sq_mul_one_sub_u_sq]

/-! ### 3. Non-Mixability of `ln X₁, …, ln X_d` for Standard Uniform Marginals -/

/-- **Non-mixability of log-uniform marginals**: for every `d ≥ 1` and every real constant `c`,
there is no multi-coupling `π` of `d` copies of `uniformMeasure 0 1` such that
`∀ᵐ x ∂π, ∑ i : Fin d, Real.log (x i) = c`. In particular, `ln X₁, …, ln X_d` for `X_i ~ U[0, 1]`
are never completely mixable. -/
theorem erratum_remark32_not_log_mixable_uniform {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    ¬ ∃ π : Measure (Fin d → ℝ),
      TauCeti.Measure.IsMultiCoupling π (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) ∧
      ∀ᵐ x ∂π, ∑ i : Fin d, Real.log (x i) = c := by
  rintro ⟨π, hπ, hsum⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hprobπ : IsProbabilityMeasure π := hπ.isProbabilityMeasure i₀
  have hcoord : ∀ i : Fin d, ∀ᵐ x ∂π, x i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦ by
    have hmem : ∀ᵐ y ∂(π.map (Function.eval i)), y ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [hπ.marginal_eq i]
      exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioc).mp hmem
  have hall : ∀ᵐ x ∂π, ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1 := ae_all_iff.mpr hcoord
  have hbound : ∀ᵐ x ∂π, Real.exp c ≤ x i₀ := by
    filter_upwards [hall, hsum] with x hx hxc
    have hle : ∑ i : Fin d, Real.log (x i) ≤ Real.log (x i₀) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Real.log (x i)) (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, Real.log (x i) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ Real.log_nonpos (hx i).1.le (hx i).2
      linarith
    rw [hxc] at hle
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (hx i₀).1)
  have hzero : π (Function.eval i₀ ⁻¹' Set.Iio (Real.exp c)) = 0 := by
    have hsub : Function.eval i₀ ⁻¹' Set.Iio (Real.exp c) ⊆ {x : Fin d → ℝ | ¬ Real.exp c ≤ x i₀} :=
      fun x hx ↦ not_le.mpr hx
    exact measure_mono_null hsub (ae_iff.mp hbound)
  have hU_zero : TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (Real.exp c)) = 0 := by
    rw [← hπ.marginal_eq i₀, Measure.map_apply (measurable_pi_apply i₀) measurableSet_Iio]
    exact hzero
  have hpos : 0 < TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (Real.exp c)) := by
    have hexp_pos : 0 < Real.exp c := Real.exp_pos c
    rcases le_or_gt (Real.exp c) 1 with hc1 | hc1
    · rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one hc1]
      simp only [sub_zero, div_one, ENNReal.ofReal_pos]
      exact hexp_pos
    · have hsub : Set.Iio (1 : ℝ) ⊆ Set.Iio (Real.exp c) := Set.Iio_subset_Iio hc1.le
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one le_rfl]
      norm_num
  exact hpos.ne' hU_zero

/-! ### 4. Sharp Repaired Theorem for `d = 2` and General Power `l : ℕ` -/

/-- **Sharp repaired bound for Remark 3.2 at `d = 2`**: for any `l : ℕ`, the sharp lower bound of
`E[X₁^l X₂^l]` over all couplings `π` of `uniformMeasure 0 1` is
`∫ u in 0..1, u ^ l * (1 - u) ^ l`, attained by the antithetic coupling; moreover, for `l ≥ 1`
this sharp bound dominates `(1 / 6 : ℝ) ^ l` by Jensen's inequality, with strict inequality at
`l = 2`. -/
theorem erratum_remark32_repaired_uniform_two_pow (l : ℕ) :
    sInf ((fun π : Measure (ℝ × ℝ) ↦ ∫ z, z.1 ^ l * z.2 ^ l ∂π) ''
        {π | TauCeti.IsCoupling π (TauCeti.Probability.uniformMeasure 0 1)
          (TauCeti.Probability.uniformMeasure 0 1)}) =
      (∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l) ∧
      (∫ z, z.1 ^ l * z.2 ^ l ∂((TauCeti.Probability.uniformMeasure 0 1).antitheticCoupling
        (TauCeti.Probability.uniformMeasure 0 1)) =
        ∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l) ∧
      (1 ≤ l → (1 / 6 : ℝ) ^ l ≤ ∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have hatt : ∫ z, z.1 ^ l * z.2 ^ l ∂(U.antitheticCoupling U) =
      ∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l :=
    integral_pow_antitheticCoupling_uniform l
  refine ⟨?_, hatt, fun hl ↦ ?_⟩
  · refine le_antisymm ?_ (le_csInf
      ⟨_, U.antitheticCoupling U, U.isCoupling_antitheticCoupling U, rfl⟩ ?_)
    · rw [← hatt]
      exact csInf_le ⟨∫ u in (0 : ℝ)..1, u ^ l * (1 - u) ^ l, by
          rintro _ ⟨π, hπ, rfl⟩; exact integral_pow_mul_antithetic_le_of_isCoupling l hπ⟩
        ⟨U.antitheticCoupling U, U.isCoupling_antitheticCoupling U, rfl⟩
    · rintro _ ⟨π, hπ, rfl⟩
      exact integral_pow_mul_antithetic_le_of_isCoupling l hπ
  · have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ l) := convexOn_pow l
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ l) (Set.Ici (0 : ℝ)) :=
      (continuous_pow l).continuousOn
    have hclosed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
    have hf_mem : ∀ᵐ u ∂unitUniformMeasure, u * (1 - u) ∈ Set.Ici (0 : ℝ) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
      exact mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    have hf_cont : Continuous (fun u : ℝ ↦ u * (1 - u)) := by fun_prop
    have hf_int : Integrable (fun u : ℝ ↦ u * (1 - u)) unitUniformMeasure := by
      rw [← uniformMeasure_zero_one_eq_unitUniformMeasure]
      exact TauCeti.Probability.integrable_uniformMeasure
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hcomp_cont : Continuous (fun u : ℝ ↦ (u * (1 - u)) ^ l) := by fun_prop
    have hcomp_int : Integrable (fun u : ℝ ↦ (u * (1 - u)) ^ l) unitUniformMeasure := by
      rw [← uniformMeasure_zero_one_eq_unitUniformMeasure]
      exact TauCeti.Probability.integrable_uniformMeasure
        (hcomp_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hjensen := hconv.map_integral_le hcont hclosed hf_mem hf_int hcomp_int
    have hpow_eq : (fun u : ℝ ↦ (u * (1 - u)) ^ l) = fun u : ℝ ↦ u ^ l * (1 - u) ^ l :=
      funext fun u ↦ mul_pow u (1 - u) l
    rw [integral_unitUniformMeasure, integral_u_mul_one_sub_u, hpow_eq,
      integral_unitUniformMeasure] at hjensen
    exact hjensen

end Papers.arxiv_2303_17266

end

end
