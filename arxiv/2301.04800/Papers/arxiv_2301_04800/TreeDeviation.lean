module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2301_04800.Trees

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2301_04800.PivotalVariance
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Cdf

/-!
# Deviation, Moment, and Variance Bounds for Edge-Constrained Minimum Weight Trees

This module formalizes the probabilistic deviation, expectation, exponential-moment, and variance
estimates for edge-constrained minimum weight trees in the complete graph
`K_n = (⊤ : SimpleGraph (Fin n))` from Section 2 of Ghurumuruhan Ganesan, *Minimum Weight Random
Graphs with Edge Constraints* (`arXiv:2301.04800`).

Given independent edge weights `w(e) ≤ 1` on `K_n` whose cumulative distribution functions satisfy
the two-sided power-law condition `D₁ x ^ (1 / α) ≤ F_e(x) ≤ D₂ x ^ (1 / α)` on `[0, 1]` with
`0 < D₁ ≤ D₂` and `0 < α < 1`, we prove:

1. **First-moment and exponential-moment bounds for minimum external incident edge weights**:
   for any prefix embedding `a : Fin j ↪ Fin n` (`1 ≤ j < n`), the minimum external incident edge
   weight `Y_j = Papers.arxiv_2301_04800.minWeightOutside a hj1 hj2 w` has expectation of order
   `(n - j) ^ (-α)` and moment generating function at `s > 1` bounded by
   `exp (C / (n - j) ^ α)` for `1 ≤ j ≤ n - K`.
2. **Pivotal-edge variance bound for `Papers.arxiv_2301_04800.minWeightTree`**: for independent
   `[0, 1]`-valued edge weights and `1 ≤ n`, `τ ≤ n - 1`, `Var(M_n(τ)) ≤ n - 1 ≤ 2 n`.
3. **Two-sided deviation, expectation, and variance bounds for `M_n(τ)`**: when `1 ≤ τ ≤ n - 1`
   and `τ ≥ ρ n` (`0 < ρ ≤ 1`), `M_n(τ)` concentrates within `[C₁ n ^ (1 - α), C₂ n ^ (1 - α)]`
   with failure probability at most `exp (-C₃ n ^ (1 - α))`, satisfies
   `C₁ n ^ (1 - α) ≤ E[M_n(τ)] ≤ C₂ n ^ (1 - α)`, and has variance at most `2 n`, with positive
   constants `C₁, C₂, C₃` depending only on `ρ, D₁, D₂, α`.
4. **Canonical power-law model inhabitation**: on the product probability space of independent
   uniform `[0, 1]` coordinates mapped by `u ↦ u ^ α`, all hypotheses of the main theorem hold
   simultaneously with `D₁ = D₂ = 1`.

## Main declarations

* `Papers.arxiv_2301_04800.exists_integral_minWeightOutside_bounds`: uniform two-sided
  `Θ((n - j) ^ (-α))` expectation bounds for `Papers.arxiv_2301_04800.minWeightOutside`.
* `Papers.arxiv_2301_04800.exists_integral_exp_mul_minWeightOutside_le`: uniform
  exponential-moment upper bound `E[exp(s * Y_j)] ≤ exp(C / (n - j) ^ α)` for `s > 1` and
  `1 ≤ j ≤ n - K`.
* `Papers.arxiv_2301_04800.variance_minWeightTree_le`: Kesten--Efron--Stein variance bound
  `variance (M_n(τ)) P ≤ (n - 1 : ℕ)` for independent `[0, 1]`-valued edge weights.
* `Papers.arxiv_2301_04800.exists_minWeightTree_deviation_bounds`: main two-sided concentration,
  expectation, and variance theorem for `M_n(τ)`.
* `Papers.arxiv_2301_04800.powerLawProductMeasure`,
  `Papers.arxiv_2301_04800.powerLawEdgeWeight`,
  `Papers.arxiv_2301_04800.powerLawEdgeWeight_satisfies_hypotheses`,
  `Papers.arxiv_2301_04800.exists_powerLawEdgeWeight_minWeightTree_bounds`: concrete non-vacuity
  and joint consistency of the edge-weight hypotheses on the canonical power-law complete-graph
  model.

## Source correspondence

* `main.tex`:
  - Lemma `\label{yj_lem}`, equation `\label{eyj_est_lem}`:
    `Papers.arxiv_2301_04800.exists_integral_minWeightOutside_bounds`.
  - Lemma `\label{yj_lem}`, equation `\label{eyj_est_lem2}`:
    `Papers.arxiv_2301_04800.exists_integral_exp_mul_minWeightOutside_le`.
  - Theorem `\label{mst_thm}`, equation `\label{mst_dev}`, expectation bounds, and variance bound:
    `Papers.arxiv_2301_04800.variance_minWeightTree_le`,
    `Papers.arxiv_2301_04800.exists_minWeightTree_deviation_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04800

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators ENNReal

/-! ### 1. Edge-weight support, survival probabilities, and bounded layer-cake representation -/

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma ae_nonneg_of_cdf_le_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {D₂ α : ℝ} (hα0 : 0 < α)
    (hcdf0 : ProbabilityTheory.cdf (P.map f) 0 ≤ D₂ * (0 : ℝ) ^ (1 / α)) :
    ∀ᵐ ω ∂P, 0 ≤ f ω := by
  have h0 : (0 : ℝ) ^ (1 / α) = 0 := Real.zero_rpow (one_div_ne_zero hα0.ne')
  have hmap : ProbabilityTheory.cdf (P.map f) 0 = P.real (f ⁻¹' Iic 0) :=
    Measure.cdf_map P f hf.aemeasurable 0
  have hle : P.real (f ⁻¹' Iic 0) ≤ 0 := by
    rw [hmap, h0, mul_zero] at hcdf0
    exact hcdf0
  have hzero_real : P.real (f ⁻¹' Iic 0) = 0 := le_antisymm hle measureReal_nonneg
  have hzero : P (f ⁻¹' Iic 0) = 0 :=
    (measureReal_eq_zero_iff (μ := P) (s := f ⁻¹' Iic 0)).mp hzero_real
  have hpos : ∀ᵐ ω ∂P, 0 < f ω := by
    rw [ae_iff]
    simpa [Set.preimage, not_lt] using hzero
  exact hpos.mono fun _ h ↦ h.le

private lemma ae_forall_mem_Icc_of_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_le_one : ∀ e, ∀ᵐ ω ∂P, w e ω ≤ 1)
    {D₁ D₂ α : ℝ} (hα0 : 0 < α)
    (hcdf : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
      D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x ∧
        ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) :
    ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1 := by
  refine Filter.eventually_all.mpr fun e ↦ ?_
  have h0 : ∀ᵐ ω ∂P, 0 ≤ w e ω :=
    ae_nonneg_of_cdf_le_rpow P (hw_meas e) hα0 (hcdf e 0 ⟨le_rfl, zero_le_one⟩).2
  filter_upwards [h0, hw_le_one e] with ω hω0 hω1 using ⟨hω0, hω1⟩

private lemma measureReal_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    P.real {ω | t < f ω} = 1 - ProbabilityTheory.cdf (P.map f) t := by
  have hcompl : {ω | t < f ω} = (f ⁻¹' Iic t)ᶜ := by
    ext ω
    simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (hf measurableSet_Iic),
    Measure.cdf_map P f hf.aemeasurable t]

private lemma measureReal_gt_minWeightOutside_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) (a : Fin j ↪ Fin n) (t : ℝ) :
    P.real {ω | t < minWeightOutside a hj1 hj2 (fun e ↦ w e ω)} =
      ∏ e ∈ outsideIncidentEdges a hj1, (1 - ProbabilityTheory.cdf (P.map (w e)) t) := by
  have hset : {ω | t < minWeightOutside a hj1 hj2 (fun e ↦ w e ω)} =
      ⋂ e ∈ outsideIncidentEdges a hj1, w e ⁻¹' Ioi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_minWeightOutside_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ioi]
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hw_indep)
    (outsideIncidentEdges a hj1) (sets := fun _ ↦ Ioi t) (fun _ _ ↦ measurableSet_Ioi)
  rw [hset, measureReal_def, hind, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← measureReal_def]
  exact measureReal_gt_eq_one_sub_cdf P (hw_meas e) t

private lemma integrableOn_Ioc_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) :
    IntegrableOn (fun t : ℝ ↦ P.real {ω | t < Y ω}) (Ioc 0 1) volume := by
  have hanti : Antitone (fun t : ℝ ↦ P.real {ω | t < Y ω}) :=
    fun _ _ hst ↦ measureReal_mono fun _ h ↦ lt_of_le_of_lt hst h
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume := by simp
  refine hconst.mono' hanti.measurable.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one_of_prob P _

private lemma integral_eq_setIntegral_Ioc_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1) :
    ∫ ω, Y ω ∂P = ∫ t in Ioc (0 : ℝ) 1, P.real {ω | t < Y ω} := by
  have hY_int : Integrable Y P := Integrable.of_mem_Icc 0 1 hY.aemeasurable hY01
  rw [hY_int.integral_eq_integral_meas_lt (hY01.mono fun _ h ↦ h.1)]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self ?_
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have ht1 : 1 < t := by
    simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  have hnull : P {ω | 1 < Y ω} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hY01] with ω hω using not_lt.mpr hω.2
  have hnull_t : P {ω | t < Y ω} = 0 :=
    measure_mono_null (fun _ h ↦ lt_of_lt_of_le ht1 h.le) hnull
  simp [measureReal_def, hnull_t]

private lemma measurable_minWeightOutside_eval {Ω : Type*} [MeasurableSpace Ω] {n j : ℕ}
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ} (hw_meas : ∀ e, Measurable (w e))
    (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n) :
    Measurable (fun ω ↦ minWeightOutside a hj1 hj2 (fun e ↦ w e ω)) :=
  (measurable_minWeightOutside a hj1 hj2).comp (Measurable.of_eval hw_meas)

private lemma ae_minWeightOutside_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n j : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    (a : Fin j ↪ Fin n) (hj1 : 1 ≤ j) (hj2 : j < n) :
    ∀ᵐ ω ∂P, minWeightOutside a hj1 hj2 (fun e ↦ w e ω) ∈ Icc (0 : ℝ) 1 :=
  hw_ae.mono fun _ hω ↦
    ⟨minWeightOutside_nonneg a hj1 hj2 fun e ↦ (hω e).1,
      minWeightOutside_le_one a hj1 hj2 fun e ↦ (hω e).2⟩

/-! ### 2. First-moment and exponential-moment bounds for `minWeightOutside` -/

private lemma integral_minWeightOutside_ge_aux {D₂ α : ℝ} (hD₂ : 0 < D₂) (hα0 : 0 < α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    (hcdf_up : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) (a : Fin j ↪ Fin n) :
    ((1 / 2) * min (1 / 2) ((1 / (2 * D₂)) ^ α)) / ((n - j : ℕ) : ℝ) ^ α ≤
      ∫ ω, minWeightOutside a hj1 hj2 (fun e ↦ w e ω) ∂P := by
  set c₀ : ℝ := min (1 / 2) ((1 / (2 * D₂)) ^ α)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) α)
  set m : ℕ := n - j
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmα_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hm1) hα0.le
  have hmα_pos : 0 < (m : ℝ) ^ α := by positivity
  set Y : Ω → ℝ := fun ω ↦ minWeightOutside a hj1 hj2 (fun e ↦ w e ω)
  have hY_meas : Measurable Y := measurable_minWeightOutside_eval hw_meas a hj1 hj2
  have hY01 : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1 := ae_minWeightOutside_mem_Icc hw_ae a hj1 hj2
  rw [integral_eq_setIntegral_Ioc_measureReal_gt P hY_meas hY01]
  have hint_tail : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < Y ω}) (Ioc 0 1) volume :=
    integrableOn_Ioc_measureReal_gt P Y
  set b : ℝ := c₀ / (m : ℝ) ^ α
  have hb_pos : 0 < b := div_pos hc₀_pos hmα_pos
  have hb_le1 : b ≤ 1 := by
    calc b ≤ (1 / 2) / (m : ℝ) ^ α := div_le_div_of_nonneg_right (min_le_left _ _) hmα_pos.le
      _ ≤ (1 / 2) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hmα_ge1
      _ ≤ 1 := by norm_num
  have hsub : Ioc (0 : ℝ) b ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hb_le1
  have hpt_low : ∀ t ∈ Ioc (0 : ℝ) b, (1 / 2 : ℝ) ≤ P.real {ω | t < Y ω} := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hb_le1⟩
    have ht_bound : t ≤ (1 / (2 * D₂ * (m : ℝ))) ^ α := by
      calc t ≤ c₀ / (m : ℝ) ^ α := ht.2
        _ ≤ (1 / (2 * D₂)) ^ α / (m : ℝ) ^ α :=
          div_le_div_of_nonneg_right (min_le_right _ _) hmα_pos.le
        _ = ((1 / (2 * D₂)) / (m : ℝ)) ^ α :=
          (Real.div_rpow (by positivity) hm_pos.le α).symm
        _ = (1 / (2 * D₂ * (m : ℝ))) ^ α := by rw [div_div]
    have hpow_le : t ^ (1 / α) ≤ 1 / (2 * D₂ * (m : ℝ)) := by
      calc t ^ (1 / α) ≤ ((1 / (2 * D₂ * (m : ℝ))) ^ α) ^ (1 / α) :=
            Real.rpow_le_rpow ht.1.le ht_bound (by positivity)
        _ = (1 / (2 * D₂ * (m : ℝ))) ^ (α * (1 / α)) :=
            (Real.rpow_mul (by positivity) α (1 / α)).symm
        _ = 1 / (2 * D₂ * (m : ℝ)) := by rw [mul_one_div_cancel hα0.ne', Real.rpow_one]
    have hD₂_mul : D₂ * t ^ (1 / α) ≤ 1 / (2 * (m : ℝ)) := by
      calc D₂ * t ^ (1 / α) ≤ D₂ * (1 / (2 * D₂ * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_le hD₂.le
        _ = 1 / (2 * (m : ℝ)) := by field_simp [hD₂.ne', hm_pos.ne']
    have h1m_nonneg : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hprod_ge : (1 - 1 / (2 * (m : ℝ))) ^ m ≤ P.real {ω | t < Y ω} := by
      rw [measureReal_gt_minWeightOutside_eq_prod P hw_meas hw_indep hj1 hj2 a t]
      calc (1 - 1 / (2 * (m : ℝ))) ^ m
          = ∏ _e ∈ outsideIncidentEdges a hj1, (1 - 1 / (2 * (m : ℝ))) := by
            rw [Finset.prod_const, card_outsideIncidentEdges]
        _ ≤ ∏ e ∈ outsideIncidentEdges a hj1, (1 - ProbabilityTheory.cdf (P.map (w e)) t) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ h1m_nonneg) fun e _ ↦ ?_
            linarith [hcdf_up e t ht_Icc]
    have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
      have hx : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by
        have : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
        linarith
      have hb0 := one_add_mul_le_pow hx m
      have hmul : (m : ℝ) * -(1 / (2 * (m : ℝ))) = -(1 / 2) := by field_simp [hm_pos.ne']
      rw [sub_eq_add_neg]
      linarith
    exact hbern.trans hprod_ge
  calc ((1 / 2) * c₀) / (m : ℝ) ^ α
      = b * (1 / 2) := by dsimp [b]; ring
    _ = ∫ _ in Ioc (0 : ℝ) b, (1 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hb_pos.le, sub_zero]
    _ ≤ ∫ t in Ioc (0 : ℝ) b, P.real {ω | t < Y ω} :=
        setIntegral_mono_on (by simp) (hint_tail.mono_set hsub) measurableSet_Ioc hpt_low
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, P.real {ω | t < Y ω} :=
        setIntegral_mono_set hint_tail (ae_of_all _ fun _ ↦ measureReal_nonneg)
          (Filter.Eventually.of_forall hsub)

private lemma integral_minWeightOutside_le_aux {D₁ α : ℝ} (hD₁ : 0 < D₁) (hα0 : 0 < α)
    (hα1 : α < 1) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    (hcdf_low : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n) (a : Fin j ↪ Fin n) :
    ∫ ω, minWeightOutside a hj1 hj2 (fun e ↦ w e ω) ∂P ≤
      (1 + 2 / (D₁ ^ 2 * (2 / α - 1))) / ((n - j : ℕ) : ℝ) ^ α := by
  have h2α : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
  have hden_pos : 0 < 2 / α - 1 := by linarith
  set m : ℕ := n - j
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmα_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hm1) hα0.le
  have hmα_pos : 0 < (m : ℝ) ^ α := by positivity
  set Y : Ω → ℝ := fun ω ↦ minWeightOutside a hj1 hj2 (fun e ↦ w e ω)
  have hY_meas : Measurable Y := measurable_minWeightOutside_eval hw_meas a hj1 hj2
  have hY01 : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1 := ae_minWeightOutside_mem_Icc hw_ae a hj1 hj2
  rw [integral_eq_setIntegral_Ioc_measureReal_gt P hY_meas hY01]
  have hint_tail : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < Y ω}) (Ioc 0 1) volume :=
    integrableOn_Ioc_measureReal_gt P Y
  set a₀ : ℝ := 1 / (m : ℝ) ^ α
  have ha₀_pos : 0 < a₀ := div_pos zero_lt_one hmα_pos
  have ha₀_le1 : a₀ ≤ 1 := div_le_one_of_le₀ hmα_ge1 hmα_pos.le
  have hunion : Ioc (0 : ℝ) 1 = Ioc 0 a₀ ∪ Ioc a₀ 1 :=
    (Ioc_union_Ioc_eq_Ioc ha₀_pos.le ha₀_le1).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) a₀) (Ioc a₀ 1) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
    (hint_tail.mono_set (Ioc_subset_Ioc_right ha₀_le1))
    (hint_tail.mono_set (Ioc_subset_Ioc_left ha₀_pos.le))]
  have hpart1 : ∫ t in Ioc (0 : ℝ) a₀, P.real {ω | t < Y ω} ≤ a₀ := by
    calc ∫ t in Ioc (0 : ℝ) a₀, P.real {ω | t < Y ω}
        ≤ ∫ _ in Ioc (0 : ℝ) a₀, (1 : ℝ) :=
          setIntegral_mono_on (hint_tail.mono_set (Ioc_subset_Ioc_right ha₀_le1))
            (by simp) measurableSet_Ioc fun _ _ ↦ measureReal_le_one_of_prob P _
      _ = a₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioc_of_le ha₀_pos.le, sub_zero]
  have hdom_cont : ContinuousOn (fun t : ℝ ↦ (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)))
      (Icc a₀ 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)
    exact Or.inl (lt_of_lt_of_le ha₀_pos ht.1).ne'
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)))
      (Ioc a₀ 1) volume :=
    (hdom_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hpt_high : ∀ t ∈ Ioc a₀ 1,
      P.real {ω | t < Y ω} ≤ (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans ha₀_pos ht.1
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht.2⟩
    have hprod_le : P.real {ω | t < Y ω} ≤ Real.exp (-((m : ℝ) * D₁ * t ^ (1 / α))) := by
      rw [measureReal_gt_minWeightOutside_eq_prod P hw_meas hw_indep hj1 hj2 a t]
      calc ∏ e ∈ outsideIncidentEdges a hj1, (1 - ProbabilityTheory.cdf (P.map (w e)) t)
          ≤ ∏ _e ∈ outsideIncidentEdges a hj1, Real.exp (-(D₁ * t ^ (1 / α))) := by
            refine Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr (cdf_le_one _ _)) fun e _ ↦ ?_
            have h1 : 1 - ProbabilityTheory.cdf (P.map (w e)) t ≤ 1 - D₁ * t ^ (1 / α) := by
              linarith [hcdf_low e t ht_Icc]
            exact h1.trans (by linarith [Real.add_one_le_exp (-(D₁ * t ^ (1 / α)))])
        _ = Real.exp (-(D₁ * t ^ (1 / α))) ^ m := by
            rw [Finset.prod_const, card_outsideIncidentEdges]
        _ = Real.exp (-((m : ℝ) * D₁ * t ^ (1 / α))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    set u : ℝ := (m : ℝ) * D₁ * t ^ (1 / α)
    have hu_pos : 0 < u := by positivity
    have hquad : u ^ 2 / 2 ≤ Real.exp u := by
      linarith [Real.quadratic_le_exp_of_nonneg hu_pos.le]
    have hexp_inv : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg]
      calc (Real.exp u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hquad
        _ = 2 / u ^ 2 := by rw [inv_div]
    have hu_sq : 2 / u ^ 2 = (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)) := by
      have ht2 : (t ^ (1 / α)) ^ 2 = t ^ (2 / α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        congr 1
        ring
      have ht_inv : (t ^ (2 / α))⁻¹ = t ^ (-(2 / α)) := (Real.rpow_neg ht_pos.le _).symm
      calc 2 / u ^ 2 = (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * ((t ^ (1 / α)) ^ 2)⁻¹ := by
            dsimp [u]; ring
        _ = (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)) := by rw [ht2, ht_inv]
    exact hprod_le.trans (hu_sq ▸ hexp_inv)
  have hpart2 : ∫ t in Ioc a₀ 1, P.real {ω | t < Y ω} ≤
      (2 / (D₁ ^ 2 * (2 / α - 1))) / (m : ℝ) ^ α := by
    have hrpow_int : ∫ t in Ioc a₀ 1, t ^ (-(2 / α)) =
        (a₀ ^ (-(2 / α) + 1) - 1) / (2 / α - 1) := by
      rw [← intervalIntegral.integral_of_le ha₀_le1,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le ha₀_le1] at h0
          linarith [h0.1]⟩)]
      rw [Real.one_rpow]
      set q : ℝ := a₀ ^ (-(2 / α) + 1)
      have hp : -(2 / α) + 1 = -(2 / α - 1) := by ring
      rw [hp, div_neg]
      ring
    have ha₀_pow : a₀ ^ (-(2 / α) + 1) = (m : ℝ) ^ 2 / (m : ℝ) ^ α := by
      have ha₀_eq : a₀ = (m : ℝ) ^ (-α) := by
        dsimp [a₀]
        rw [one_div, Real.rpow_neg hm_pos.le]
      rw [ha₀_eq, ← Real.rpow_mul hm_pos.le]
      have hexp : -α * (-(2 / α) + 1) = 2 - α := by field_simp [hα0.ne']; ring
      rw [hexp, Real.rpow_sub hm_pos, Real.rpow_two]
    calc ∫ t in Ioc a₀ 1, P.real {ω | t < Y ω}
        ≤ ∫ t in Ioc a₀ 1, (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * t ^ (-(2 / α)) :=
          setIntegral_mono_on (hint_tail.mono_set (Ioc_subset_Ioc_left ha₀_pos.le))
            hdom_int measurableSet_Ioc hpt_high
      _ = (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * ∫ t in Ioc a₀ 1, t ^ (-(2 / α)) :=
          integral_const_mul _ _
      _ = (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * ((a₀ ^ (-(2 / α) + 1) - 1) / (2 / α - 1)) := by
          rw [hrpow_int]
      _ ≤ (2 / (D₁ ^ 2 * (m : ℝ) ^ 2)) * (a₀ ^ (-(2 / α) + 1) / (2 / α - 1)) := by
          gcongr
          linarith
      _ = (2 / (D₁ ^ 2 * (2 / α - 1))) / (m : ℝ) ^ α := by
          rw [ha₀_pow]
          field_simp [hD₁.ne', hm_pos.ne', hden_pos.ne', hmα_pos.ne']
  calc (∫ t in Ioc (0 : ℝ) a₀, P.real {ω | t < Y ω}) +
        ∫ t in Ioc a₀ 1, P.real {ω | t < Y ω}
      ≤ 1 / (m : ℝ) ^ α + (2 / (D₁ ^ 2 * (2 / α - 1))) / (m : ℝ) ^ α :=
        add_le_add hpart1 hpart2
    _ = (1 + 2 / (D₁ ^ 2 * (2 / α - 1))) / (m : ℝ) ^ α := by ring

/-- For independent edge weights bounded above by `1` whose cumulative distribution functions
satisfy `D₁ x ^ (1 / α) ≤ F_e(x) ≤ D₂ x ^ (1 / α)` on `[0, 1]` (`0 < D₁ ≤ D₂`, `0 < α < 1`), there
exist positive constants `C₁, C₂ > 0` depending only on `D₁, D₂, α` such that for every
`1 ≤ j < n` and every prefix embedding `a : Fin j ↪ Fin n`, the expected minimum external incident
edge weight lies between `C₁ / (n - j) ^ α` and `C₂ / (n - j) ^ α`. -/
theorem exists_integral_minWeightOutside_bounds {D₁ D₂ α : ℝ}
    (hD₁ : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ),
        (∀ e, Measurable (w e)) →
        iIndepFun w P →
        (∀ e, ∀ᵐ ω ∂P, w e ω ≤ 1) →
        (∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
          D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x ∧
            ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) →
        ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < n) (a : Fin j ↪ Fin n),
          C₁ / ((n - j : ℕ) : ℝ) ^ α ≤
              ∫ ω, minWeightOutside a hj1 hj2 (fun e ↦ w e ω) ∂P ∧
            ∫ ω, minWeightOutside a hj1 hj2 (fun e ↦ w e ω) ∂P ≤
              C₂ / ((n - j : ℕ) : ℝ) ^ α := by
  have hD₂ : 0 < D₂ := hD₁.trans_le hD₁₂
  have hc₀_pos : 0 < min (1 / 2) ((1 / (2 * D₂)) ^ α) :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) α)
  have h2α : 2 < 2 / α := (lt_div_iff₀ hα0).mpr (by linarith)
  have hden_pos : 0 < 2 / α - 1 := by linarith
  refine ⟨(1 / 2) * min (1 / 2) ((1 / (2 * D₂)) ^ α), by positivity,
    1 + 2 / (D₁ ^ 2 * (2 / α - 1)), by positivity, ?_⟩
  intro Ω _ P _ n w hw_meas hw_indep hw_le_one hcdf j hj1 hj2 a
  have hw_ae := ae_forall_mem_Icc_of_cdf P hw_meas hw_le_one hα0 hcdf
  exact ⟨integral_minWeightOutside_ge_aux hD₂ hα0 P hw_meas hw_indep hw_ae
      (fun e x hx ↦ (hcdf e x hx).2) hj1 hj2 a,
    integral_minWeightOutside_le_aux hD₁ hα0 hα1 P hw_meas hw_indep hw_ae
      (fun e x hx ↦ (hcdf e x hx).1) hj1 hj2 a⟩

private lemma exp_le_one_add_two_mul_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hq := Real.exp_le_one_add_add_sq_div_of_le hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3)
  norm_num at hq
  nlinarith

/-- For independent edge weights bounded above by `1` whose cumulative distribution functions
satisfy `D₁ x ^ (1 / α) ≤ F_e(x) ≤ D₂ x ^ (1 / α)` on `[0, 1]` (`0 < D₁ ≤ D₂`, `0 < α < 1`) and
any `s > 1`, there exist constants `K ≥ 1` and `C ≥ 1` depending only on `D₁, D₂, α, s` such that
for all `1 ≤ j ≤ n - K` and every prefix embedding `a : Fin j ↪ Fin n`,
`∫ ω, exp (s * minWeightOutside a hj1 _ (fun e ↦ w e ω)) ∂P ≤ exp (C / (n - j) ^ α)`. -/
theorem exists_integral_exp_mul_minWeightOutside_le {D₁ D₂ α s : ℝ}
    (hD₁ : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) (hα0 : 0 < α) (hα1 : α < 1) (hs : 1 < s) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (C : ℝ), 1 ≤ C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ} (w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ),
        (∀ e, Measurable (w e)) →
        iIndepFun w P →
        (∀ e, ∀ᵐ ω ∂P, w e ω ≤ 1) →
        (∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
          D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x ∧
            ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) →
        ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ n - K) (a : Fin j ↪ Fin n),
          ∫ ω, Real.exp (s * minWeightOutside a hj1 (by omega) (fun e ↦ w e ω)) ∂P ≤
            Real.exp (C / ((n - j : ℕ) : ℝ) ^ α) := by
  obtain ⟨_, _, C₂, hC₂_pos, hEY⟩ :=
    exists_integral_minWeightOutside_bounds hD₁ hD₁₂ hα0 hα1
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  set δ : ℝ := min (1 / 2) (D₁ * (1 / (2 * s)) ^ (1 / α))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (mul_pos hD₁ (Real.rpow_pos_of_pos (by positivity) (1 / α)))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  set K : ℕ := max 1 ⌈(Real.exp s / δ) ^ (1 / (1 - α))⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  set C : ℝ := max 1 (2 * s * C₂ + 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨K, hK1, C, hC1, ?_⟩
  intro Ω _ P _ n w hw_meas hw_indep hw_le_one hcdf j hj1 hjK a
  have hj2 : j < n := by omega
  set m : ℕ := n - j
  have hmK : K ≤ m := by omega
  have hm1 : 1 ≤ m := le_trans hK1 hmK
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmα_pos : 0 < (m : ℝ) ^ α := by positivity
  set Y : Ω → ℝ := fun ω ↦ minWeightOutside a hj1 hj2 (fun e ↦ w e ω)
  have hY_meas : Measurable Y := measurable_minWeightOutside_eval hw_meas a hj1 hj2
  have hw_ae := ae_forall_mem_Icc_of_cdf P hw_meas hw_le_one hα0 hcdf
  have hY01 : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1 := ae_minWeightOutside_mem_Icc hw_ae a hj1 hj2
  have hY_int : Integrable Y P := Integrable.of_mem_Icc 0 1 hY_meas.aemeasurable hY01
  have hexp_int : Integrable (fun ω ↦ Real.exp (s * Y ω)) P :=
    integrable_exp_mul_of_mem_Icc hY_meas.aemeasurable hY01
  set A : Set Ω := {ω | 1 / (2 * s) < Y ω}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hY_meas
  have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h2_int : Integrable (fun ω : Ω ↦ 2 * s * Y ω) P := hY_int.const_mul (2 * s)
  have h12_int : Integrable (fun ω ↦ 1 + 2 * s * Y ω) P := h1_int.add h2_int
  have h3_int : Integrable (fun ω : Ω ↦ A.indicator (fun _ ↦ Real.exp s) ω) P :=
    (integrable_const (Real.exp s)).indicator hA_meas
  have hdom_int : Integrable
      (fun ω ↦ (1 + 2 * s * Y ω) + A.indicator (fun _ ↦ Real.exp s) ω) P :=
    h12_int.add h3_int
  have hpt : ∀ᵐ ω ∂P,
      Real.exp (s * Y ω) ≤ (1 + 2 * s * Y ω) + A.indicator (fun _ ↦ Real.exp s) ω := by
    filter_upwards [hY01] with ω hω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have hexp_le : Real.exp (s * Y ω) ≤ Real.exp s :=
        Real.exp_le_exp.mpr (by nlinarith [hω.2])
      have hnonneg : 0 ≤ 1 + 2 * s * Y ω := by nlinarith [hω.1]
      linarith
    · rw [Set.indicator_of_notMem hA, add_zero]
      have hle : Y ω ≤ 1 / (2 * s) := not_lt.mp hA
      have hsY1 : s * Y ω ≤ 1 / 2 := by
        calc s * Y ω ≤ s * (1 / (2 * s)) := mul_le_mul_of_nonneg_left hle hs_pos.le
          _ = 1 / 2 := by field_simp [hs_pos.ne']
      linarith [exp_le_one_add_two_mul_of_mem_Icc (mul_nonneg hs_pos.le hω.1) hsY1]
  have ht_Icc : 1 / (2 * s) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hPA : P.real A ≤ (1 - δ) ^ m := by
    change P.real {ω | 1 / (2 * s) < Y ω} ≤ (1 - δ) ^ m
    rw [measureReal_gt_minWeightOutside_eq_prod P hw_meas hw_indep hj1 hj2 a (1 / (2 * s))]
    calc ∏ e ∈ outsideIncidentEdges a hj1,
            (1 - ProbabilityTheory.cdf (P.map (w e)) (1 / (2 * s)))
        ≤ ∏ _e ∈ outsideIncidentEdges a hj1, (1 - δ) := by
          refine Finset.prod_le_prod₀ (fun e _ ↦ sub_nonneg.mpr (cdf_le_one _ _)) fun e _ ↦ ?_
          linarith [(hcdf e (1 / (2 * s)) ht_Icc).1,
            show δ ≤ D₁ * (1 / (2 * s)) ^ (1 / α) from min_le_right _ _]
      _ = (1 - δ) ^ m := by rw [Finset.prod_const, card_outsideIncidentEdges]
  have hI2 : Real.exp s * P.real A ≤ 1 / (m : ℝ) ^ α := by
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith [show δ ≤ 1 / 2 from min_le_left _ _]
    have hpow_exp : (1 - δ) ^ m ≤ Real.exp (-((m : ℝ) * δ)) := by
      calc (1 - δ) ^ m ≤ (Real.exp (-δ)) ^ m :=
            pow_le_pow_left₀ h1δ_nonneg (by linarith [Real.add_one_le_exp (-δ)]) m
        _ = Real.exp (-((m : ℝ) * δ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_inv : Real.exp (-((m : ℝ) * δ)) ≤ 1 / ((m : ℝ) * δ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) * δ)])
    have hm_rpow : Real.exp s / δ ≤ (m : ℝ) ^ (1 - α) := by
      have hceil : (Real.exp s / δ) ^ (1 / (1 - α)) ≤ (m : ℝ) := by
        calc (Real.exp s / δ) ^ (1 / (1 - α))
            ≤ (⌈(Real.exp s / δ) ^ (1 / (1 - α))⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
          _ ≤ (m : ℝ) := by exact_mod_cast hmK
      calc Real.exp s / δ
          = ((Real.exp s / δ) ^ (1 / (1 - α))) ^ (1 - α) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α_pos.ne', Real.rpow_one]
        _ ≤ (m : ℝ) ^ (1 - α) := Real.rpow_le_rpow (by positivity) hceil h1α_pos.le
    have hdiv_le : (Real.exp s / δ) / (m : ℝ) ≤ 1 / (m : ℝ) ^ α := by
      rw [div_le_div_iff₀ hm_pos hmα_pos, one_mul]
      calc (Real.exp s / δ) * (m : ℝ) ^ α
          ≤ (m : ℝ) ^ (1 - α) * (m : ℝ) ^ α := mul_le_mul_of_nonneg_right hm_rpow hmα_pos.le
        _ = (m : ℝ) ^ (1 - α + α) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) := by simp
    calc Real.exp s * P.real A
        ≤ Real.exp s * (1 - δ) ^ m := mul_le_mul_of_nonneg_left hPA (Real.exp_pos s).le
      _ ≤ Real.exp s * Real.exp (-((m : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hpow_exp (Real.exp_pos s).le
      _ ≤ Real.exp s * (1 / ((m : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos s).le
      _ = (Real.exp s / δ) / (m : ℝ) := by ring
      _ ≤ 1 / (m : ℝ) ^ α := hdiv_le
  have hEY_up : ∫ ω, Y ω ∂P ≤ C₂ / (m : ℝ) ^ α :=
    (hEY P w hw_meas hw_indep hw_le_one hcdf j hj1 hj2 a).2
  have hdom_eval : ∫ ω, ((1 + 2 * s * Y ω) + A.indicator (fun _ ↦ Real.exp s) ω) ∂P =
      1 + 2 * s * (∫ ω, Y ω ∂P) + Real.exp s * P.real A := by
    rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const_mul, integral_indicator_const _ hA_meas]
    simp [smul_eq_mul, mul_comm]
  calc ∫ ω, Real.exp (s * Y ω) ∂P
      ≤ ∫ ω, ((1 + 2 * s * Y ω) + A.indicator (fun _ ↦ Real.exp s) ω) ∂P :=
        integral_mono_ae hexp_int hdom_int hpt
    _ = 1 + 2 * s * (∫ ω, Y ω ∂P) + Real.exp s * P.real A := hdom_eval
    _ ≤ 1 + 2 * s * (C₂ / (m : ℝ) ^ α) + 1 / (m : ℝ) ^ α := by
        linarith [mul_le_mul_of_nonneg_left hEY_up (by positivity : 0 ≤ 2 * s)]
    _ = 1 + (2 * s * C₂ + 1) / (m : ℝ) ^ α := by ring
    _ ≤ 1 + C / (m : ℝ) ^ α := by gcongr; exact le_max_right 1 _
    _ ≤ Real.exp (C / (m : ℝ) ^ α) := by linarith [Real.add_one_le_exp (C / (m : ℝ) ^ α)]

/-! ### 3. Pivotal-edge variance bound and greedy-path MGF recursion -/

/-- For independent `[0, 1]`-valued edge weights on `K_n` (`1 ≤ n`, `τ ≤ n - 1`), the variance of
`Papers.arxiv_2301_04800.minWeightTree n τ` is at most `(n - 1 : ℕ)`. -/
theorem variance_minWeightTree_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_Icc : ∀ e, ∀ᵐ ω ∂P, w e ω ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.variance (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)) P ≤
      ((n - 1 : ℕ) : ℝ) := by
  have hne := completeTreeEdgeSets_nonempty hn hτ
  have hfn : (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)) =
      fun ω ↦ minWeightSum (completeTreeEdgeSets n τ) hne (fun e ↦ w e ω) := by
    funext ω
    rw [minWeightTree_eq_min' hn hτ, minWeightSum_def]
  rw [hfn]
  have hw0 : ∀ e, ∀ᵐ ω ∂P, 0 ≤ w e ω := fun e ↦ (hw_Icc e).mono fun _ h ↦ h.1
  have hw2 : ∀ e, MemLp (w e) 2 P := fun e ↦
    MemLp.of_bound (hw_meas e).aestronglyMeasurable 1 ((hw_Icc e).mono fun _ h ↦ by
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have hM : ∀ e, ∫ ω, (w e ω) ^ 2 ∂P ≤ (1 : ℝ) := fun e ↦ by
    have hsq_int : Integrable (fun ω ↦ (w e ω) ^ 2) P := by simpa using (hw2 e).integrable_sq
    calc ∫ ω, (w e ω) ^ 2 ∂P
        ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_ae hsq_int (integrable_const 1)
            ((hw_Icc e).mono fun _ h ↦ by nlinarith [h.1, h.2])
      _ = 1 := by simp
  have hvar := variance_minWeightSum_le_card hw_meas hw_indep hw0 hw2 zero_le_one hM
    (completeTreeEdgeSets n τ) hne (fun _ hS ↦ card_le_sub_one_of_mem_completeTreeEdgeSets hS)
  linarith

private lemma sum_one_div_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ) ^ α ≤ (N : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hterm : ∀ i : ℕ,
      1 / ((i + 1 : ℕ) : ℝ) ^ α ≤
        (((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)) / (1 - α) := by
    intro i
    let f : ℝ → ℝ := fun x ↦ x ^ (1 - α)
    have hlt : (i : ℝ) < (i : ℝ) + 1 := lt_add_one _
    have hcont : ContinuousOn f (Icc (i : ℝ) ((i : ℝ) + 1)) :=
      (Real.continuous_rpow_const h1α.le).continuousOn
    have hderiv : ∀ x ∈ Ioo (i : ℝ) ((i : ℝ) + 1),
        HasDerivAt f ((1 - α) * x ^ ((1 - α) - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg i) hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
    have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg i) hc.1
    have hc_le : c ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; exact hc.2.le
    have hpow_ge : 1 / ((i + 1 : ℕ) : ℝ) ^ α ≤ c ^ ((1 - α) - 1) := by
      have hexp : (1 - α) - 1 = -α := by ring
      rw [hexp, Real.rpow_neg hc_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α) (Real.rpow_le_rpow hc_pos.le hc_le hα0.le)
    have hdiff : ((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α) =
        (1 - α) * c ^ ((1 - α) - 1) := by
      have h1 : ((i : ℝ) + 1) - (i : ℝ) = 1 := by ring
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := Nat.cast_add_one i
      dsimp [f] at hslope
      rw [h1, div_one, ← hcast] at hslope
      exact hslope.symm
    rw [le_div_iff₀ h1α, hdiff, mul_comm]
    exact mul_le_mul_of_nonneg_left hpow_ge h1α.le
  calc ∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ) ^ α
      ≤ ∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)) / (1 - α) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α))) / (1 - α) :=
        (Finset.sum_div _ _ _).symm
    _ = ((N : ℝ) ^ (1 - α) - ((0 : ℕ) : ℝ) ^ (1 - α)) / (1 - α) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - α)) N]
    _ = (N : ℝ) ^ (1 - α) / (1 - α) := by
        rw [Nat.cast_zero, Real.zero_rpow h1α.ne', sub_zero]

private noncomputable def greedyPartialSum {n : ℕ} (hn : 0 < n)
    (w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) (k : ℕ) (hk : k ≤ n - 1) : ℝ :=
  ∑ l : Fin k, greedyStepWeight hn w l.1 (by omega)

private lemma measurable_greedyPartialSum {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n - 1) :
    Measurable (fun w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ ↦ greedyPartialSum hn w k hk) :=
  Finset.measurable_sum Finset.univ fun l _ ↦ measurable_greedyStepWeight hn l.1 (by omega)

private lemma greedyPartialSum_mem_Icc {n : ℕ} (hn : 0 < n)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ} (hw : ∀ e, w e ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk : k ≤ n - 1) :
    greedyPartialSum hn w k hk ∈ Icc (0 : ℝ) (k : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ ↦ ?_, ?_⟩
  · rw [greedyStepWeight_def]
    exact (hw _).1
  · calc ∑ l : Fin k, greedyStepWeight hn w l.1 (by omega)
        ≤ ∑ _l : Fin k, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
          rw [greedyStepWeight_def]
          exact (hw _).2
      _ = (k : ℝ) := by simp

private lemma greedyPartialSum_mgf_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn0 : 0 < n)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    {C_step α : ℝ}
    (hstep_all : ∀ (j' : ℕ) (hj1 : 1 ≤ j') (hj2 : j' < n) (a : Fin j' ↪ Fin n),
      ∫ ω, Real.exp (2 * minWeightOutside a hj1 hj2 (fun e ↦ w e ω)) ∂P ≤
        Real.exp (C_step / ((n - j' : ℕ) : ℝ) ^ α))
    (k : ℕ) (hk : k ≤ n - 1) :
    ∫ ω, Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) k hk) ∂P ≤
      Real.exp (∑ l : Fin k, C_step / ((n - (l.1 + 1) : ℕ) : ℝ) ^ α) := by
  induction k with
  | zero =>
    simp [greedyPartialSum]
  | succ j ih =>
    have hj : j + 1 < n := by omega
    have hj_le : j ≤ n - 1 := by omega
    let U : (Fin (j + 1) ↪ Fin n) → Ω → ℝ := fun a ω ↦
      greedyPrefixFactor hn0 j hj a 2 (fun e ↦ w e.1 ω)
    let V : (Fin (j + 1) ↪ Fin n) → Ω → ℝ := fun a ω ↦
      Real.exp (2 * minWeightOutsideOn a (Nat.succ_pos j) hj (fun e ↦ w e.1 ω))
    have hU_meas : ∀ a, Measurable (U a) := fun a ↦
      (measurable_greedyPrefixFactor hn0 j hj a 2).comp
        (Measurable.of_eval fun e ↦ hw_meas e.1)
    have hV_meas : ∀ a, Measurable (V a) := fun a ↦
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_minWeightOutsideOn a (Nat.succ_pos j) hj))).comp
        (Measurable.of_eval fun e ↦ hw_meas e.1)
    have hUV_indep : ∀ a, IndepFun (U a) (V a) P := fun a ↦
      (hw_indep.indepFun_finset (prefixEdges a) (outsideIncidentEdges a (Nat.succ_pos j))
        (disjoint_prefixEdges_outsideIncidentEdges a) hw_meas).comp
        (measurable_greedyPrefixFactor hn0 j hj a 2)
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_minWeightOutsideOn a (Nat.succ_pos j) hj)))
    have hU_eq : ∀ a ω, U a ω =
        if greedyPrefixEmb hn0 (fun e ↦ w e ω) (j + 1) (by omega) = a then
          Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) j hj_le)
        else 0 := fun a ω ↦
      greedyPrefixFactor_eq hn0 j hj a 2 (fun e ↦ w e ω)
    have hV_eq : ∀ a ω, V a ω =
        Real.exp (2 * minWeightOutside a (Nat.succ_pos j) hj (fun e ↦ w e ω)) := fun a ω ↦ by
      dsimp [V]
      rw [minWeightOutside_eq_minWeightOutsideOn a (Nat.succ_pos j) hj (fun e ↦ w e ω)]
    have hU_nonneg : ∀ a ω, 0 ≤ U a ω := fun a ω ↦ by
      rw [hU_eq]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hU_int : ∀ a, Integrable (U a) P := fun a ↦ by
      refine (integrable_const (Real.exp (2 * (j : ℝ)))).mono'
        (hU_meas a).aestronglyMeasurable (hw_ae.mono fun ω hω ↦ ?_)
      rw [Real.norm_of_nonneg (hU_nonneg a ω), hU_eq]
      split_ifs
      · exact Real.exp_le_exp.mpr (by linarith [(greedyPartialSum_mem_Icc hn0 hω j hj_le).2])
      · exact (Real.exp_pos _).le
    have hUV_int : ∀ a, Integrable (fun ω ↦ U a ω * V a ω) P := fun a ↦ by
      refine (integrable_const (Real.exp (2 * (j : ℝ) + 2))).mono'
        ((hU_meas a).mul (hV_meas a)).aestronglyMeasurable (hw_ae.mono fun ω hω ↦ ?_)
      have hV_le : V a ω ≤ Real.exp 2 := by
        rw [hV_eq]
        exact Real.exp_le_exp.mpr
          (by linarith [minWeightOutside_le_one a (Nat.succ_pos j) hj fun e ↦ (hω e).2])
      have hV_nn : 0 ≤ V a ω := by rw [hV_eq]; exact (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg (hU_nonneg a ω) hV_nn), Real.exp_add]
      refine mul_le_mul ?_ hV_le hV_nn (Real.exp_pos _).le
      rw [hU_eq]
      split_ifs
      · exact Real.exp_le_exp.mpr (by linarith [(greedyPartialSum_mem_Icc hn0 hω j hj_le).2])
      · exact (Real.exp_pos _).le
    have hdecomp : ∀ ω,
        Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) (j + 1) hk) =
          ∑ a : Fin (j + 1) ↪ Fin n, U a ω * V a ω := by
      intro ω
      have hsum_step : greedyPartialSum hn0 (fun e ↦ w e ω) (j + 1) hk =
          greedyPartialSum hn0 (fun e ↦ w e ω) j hj_le +
            greedyStepWeight hn0 (fun e ↦ w e ω) j hj := by
        dsimp [greedyPartialSum]
        exact Fin.sum_univ_castSucc _
      rw [hsum_step, mul_add, Real.exp_add]
      symm
      rw [Finset.sum_eq_single (greedyPrefixEmb hn0 (fun e ↦ w e ω) (j + 1) (by omega))]
      · rw [hU_eq, ite_eq_left rfl, hV_eq,
          greedyStepWeight_eq_minWeightOutside hn0 (fun e ↦ w e ω) hj _ rfl]
      · intro a _ hne
        rw [hU_eq, ite_eq_right (Ne.symm hne), zero_mul]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have hsum_U : ∀ ω, ∑ a : Fin (j + 1) ↪ Fin n, U a ω =
        Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) j hj_le) := by
      intro ω
      rw [Finset.sum_eq_single (greedyPrefixEmb hn0 (fun e ↦ w e ω) (j + 1) (by omega))]
      · rw [hU_eq, ite_eq_left rfl]
      · intro a _ hne
        rw [hU_eq, ite_eq_right (Ne.symm hne)]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have hfactor : ∀ a : Fin (j + 1) ↪ Fin n,
        ∫ ω, U a ω * V a ω ∂P ≤
          (∫ ω, U a ω ∂P) * Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) := by
      intro a
      rw [(hUV_indep a).integral_fun_mul_eq_mul_integral
        (hU_meas a).aestronglyMeasurable (hV_meas a).aestronglyMeasurable]
      have hV_bound : ∫ ω, V a ω ∂P ≤ Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) := by
        simp_rw [hV_eq]
        exact hstep_all (j + 1) (Nat.succ_pos j) hj a
      exact mul_le_mul_of_nonneg_left hV_bound (integral_nonneg (hU_nonneg a))
    calc ∫ ω, Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) (j + 1) hk) ∂P
        = ∫ ω, (∑ a : Fin (j + 1) ↪ Fin n, U a ω * V a ω) ∂P := by simp_rw [hdecomp]
      _ = ∑ a : Fin (j + 1) ↪ Fin n, ∫ ω, U a ω * V a ω ∂P :=
          integral_finsetSum Finset.univ fun a _ ↦ hUV_int a
      _ ≤ ∑ a : Fin (j + 1) ↪ Fin n,
            (∫ ω, U a ω ∂P) * Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) :=
          Finset.sum_le_sum fun a _ ↦ hfactor a
      _ = (∑ a : Fin (j + 1) ↪ Fin n, ∫ ω, U a ω ∂P) *
            Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∫ ω, Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) j hj_le) ∂P) *
            Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) := by
          rw [← integral_finsetSum Finset.univ fun a _ ↦ hU_int a]
          simp_rw [hsum_U]
      _ ≤ Real.exp (∑ l : Fin j, C_step / ((n - (l.1 + 1) : ℕ) : ℝ) ^ α) *
            Real.exp (C_step / ((n - (j + 1) : ℕ) : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right (ih hj_le) (Real.exp_pos _).le
      _ = Real.exp (∑ l : Fin (j + 1), C_step / ((n - (l.1 + 1) : ℕ) : ℝ) ^ α) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc]
          rfl

private lemma exists_mgf_minWeightTree_two_le {D₁ D₂ α : ℝ}
    (hD₁ : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ B > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n τ : ℕ}, 1 ≤ n → τ ≤ n - 1 →
        ∀ (w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ),
        (∀ e, Measurable (w e)) →
        iIndepFun w P →
        (∀ e, ∀ᵐ ω ∂P, w e ω ≤ 1) →
        (∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
          D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x ∧
            ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) →
        ∫ ω, Real.exp (2 * minWeightTree n τ (fun e ↦ w e ω)) ∂P ≤
          Real.exp (B * (n : ℝ) ^ (1 - α)) := by
  obtain ⟨K, hK1, C, hC1, hexp_step⟩ :=
    exists_integral_exp_mul_minWeightOutside_le hD₁ hD₁₂ hα0 hα1 (by norm_num : (1 : ℝ) < 2)
  set C_step : ℝ := max C (2 * (K : ℝ) ^ α)
  have hC_step_pos : 0 < C_step := lt_of_lt_of_le zero_lt_one (hC1.trans (le_max_left _ _))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨C_step / (1 - α), by positivity, ?_⟩
  intro Ω _ P _ n τ hn hτ w hw_meas hw_indep hw_le_one hcdf
  have hn0 : 0 < n := by omega
  have hw_ae := ae_forall_mem_Icc_of_cdf P hw_meas hw_le_one hα0 hcdf
  have hstep_all : ∀ (j' : ℕ) (hj1 : 1 ≤ j') (hj2 : j' < n) (a : Fin j' ↪ Fin n),
      ∫ ω, Real.exp (2 * minWeightOutside a hj1 hj2 (fun e ↦ w e ω)) ∂P ≤
        Real.exp (C_step / ((n - j' : ℕ) : ℝ) ^ α) := by
    intro j' hj1 hj2 a
    by_cases hjK : j' ≤ n - K
    · refine (hexp_step P w hw_meas hw_indep hw_le_one hcdf j' hj1 hjK a).trans ?_
      exact Real.exp_le_exp.mpr (by gcongr; exact le_max_left _ _)
    · set m : ℕ := n - j'
      have hm1 : 1 ≤ m := by omega
      have hmK : m ≤ K := by omega
      have hmα_pos : 0 < (m : ℝ) ^ α := by positivity
      have hm_le_K : (m : ℝ) ^ α ≤ (K : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmK) hα0.le
      have h2_le : 2 ≤ C_step / (m : ℝ) ^ α := by
        rw [le_div_iff₀ hmα_pos]
        exact (mul_le_mul_of_nonneg_left hm_le_K zero_le_two).trans (le_max_right _ _)
      set Y : Ω → ℝ := fun ω ↦ minWeightOutside a hj1 hj2 (fun e ↦ w e ω)
      have hY_meas : Measurable Y := measurable_minWeightOutside_eval hw_meas a hj1 hj2
      have hY01 : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1 := ae_minWeightOutside_mem_Icc hw_ae a hj1 hj2
      have hexp_int : Integrable (fun ω ↦ Real.exp (2 * Y ω)) P :=
        integrable_exp_mul_of_mem_Icc hY_meas.aemeasurable hY01
      calc ∫ ω, Real.exp (2 * Y ω) ∂P
          ≤ ∫ _ω, Real.exp 2 ∂P :=
            integral_mono_ae hexp_int (integrable_const _)
              (hY01.mono fun _ hω ↦ Real.exp_le_exp.mpr (by linarith [hω.2]))
        _ = Real.exp 2 := by simp
        _ ≤ Real.exp (C_step / (m : ℝ) ^ α) := Real.exp_le_exp.mpr h2_le
  have hsum_bound : ∑ l : Fin (n - 1), C_step / ((n - (l.1 + 1) : ℕ) : ℝ) ^ α ≤
      (C_step / (1 - α)) * (n : ℝ) ^ (1 - α) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ C_step / ((n - (i + 1) : ℕ) : ℝ) ^ α) (n - 1)]
    have hreflect : ∑ i ∈ Finset.range (n - 1), C_step / ((n - (i + 1) : ℕ) : ℝ) ^ α =
        ∑ i ∈ Finset.range (n - 1), C_step / ((i + 1 : ℕ) : ℝ) ^ α := by
      rw [← Finset.sum_range_reflect (fun i ↦ C_step / ((i + 1 : ℕ) : ℝ) ^ α) (n - 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hidx : n - 1 - 1 - i + 1 = n - (i + 1) := by omega
      rw [hidx]
    rw [hreflect]
    have hpull : ∑ i ∈ Finset.range (n - 1), C_step / ((i + 1 : ℕ) : ℝ) ^ α =
        C_step * ∑ i ∈ Finset.range (n - 1), 1 / ((i + 1 : ℕ) : ℝ) ^ α := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]
    calc C_step * ∑ i ∈ Finset.range (n - 1), 1 / ((i + 1 : ℕ) : ℝ) ^ α
        ≤ C_step * (((n - 1 : ℕ) : ℝ) ^ (1 - α) / (1 - α)) :=
          mul_le_mul_of_nonneg_left (sum_one_div_rpow_le hα0 hα1 (n - 1)) hC_step_pos.le
      _ ≤ C_step * ((n : ℝ) ^ (1 - α) / (1 - α)) := by gcongr; exact Nat.sub_le n 1
      _ = (C_step / (1 - α)) * (n : ℝ) ^ (1 - α) := by ring
  have hM_meas : Measurable (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)) :=
    (measurable_minWeightTree n τ).comp (Measurable.of_eval hw_meas)
  have hM_int : Integrable (fun ω ↦ Real.exp (2 * minWeightTree n τ (fun e ↦ w e ω))) P := by
    refine (integrable_const (Real.exp (2 * ((n - 1 : ℕ) : ℝ)))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hM_meas)).aestronglyMeasurable
      (hw_ae.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr
      (by linarith [minWeightTree_le_sub_one_of_le_one hn hτ fun e ↦ (hω e).2])
  have hS_int : Integrable
      (fun ω ↦ Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) (n - 1) le_rfl)) P := by
    refine (integrable_const (Real.exp (2 * ((n - 1 : ℕ) : ℝ)))).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          ((measurable_greedyPartialSum hn0 (n - 1) le_rfl).comp
            (Measurable.of_eval hw_meas)))).aestronglyMeasurable
      (hw_ae.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [(greedyPartialSum_mem_Icc hn0 hω (n - 1) le_rfl).2])
  calc ∫ ω, Real.exp (2 * minWeightTree n τ (fun e ↦ w e ω)) ∂P
      ≤ ∫ ω, Real.exp (2 * greedyPartialSum hn0 (fun e ↦ w e ω) (n - 1) le_rfl) ∂P := by
        refine integral_mono hM_int hS_int fun ω ↦ Real.exp_le_exp.mpr ?_
        dsimp [greedyPartialSum]
        linarith [minWeightTree_le_sum_greedyStepWeight hn0 hτ (fun e ↦ w e ω)]
    _ ≤ Real.exp (∑ l : Fin (n - 1), C_step / ((n - (l.1 + 1) : ℕ) : ℝ) ^ α) :=
        greedyPartialSum_mgf_le P hn0 hw_meas hw_indep hw_ae hstep_all (n - 1) le_rfl
    _ ≤ Real.exp ((C_step / (1 - α)) * (n : ℝ) ^ (1 - α)) :=
        Real.exp_le_exp.mpr hsum_bound

private lemma exp_integral_le_integral_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hexp : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    Real.exp (∫ ω, f ω ∂P) ≤ ∫ ω, Real.exp (f ω) ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have hpt : ∀ ω, (f ω - m) + 1 ≤ Real.exp (f ω) * Real.exp (-m) := fun ω ↦ by
    calc (f ω - m) + 1 ≤ Real.exp (f ω - m) := Real.add_one_le_exp (f ω - m)
      _ = Real.exp (f ω) * Real.exp (-m) := by rw [sub_eq_add_neg, Real.exp_add]
  have hfm : Integrable (fun ω ↦ f ω - m) P := hf.sub (integrable_const m)
  have hint_lhs : Integrable (fun ω ↦ (f ω - m) + 1) P := hfm.add (integrable_const 1)
  have hle := integral_mono hint_lhs (hexp.mul_const (Real.exp (-m))) hpt
  have hlhs : ∫ ω, ((f ω - m) + 1) ∂P = 1 := by
    rw [integral_add hfm (integrable_const 1), integral_sub hf (integrable_const m)]
    simp [m]
  rw [hlhs, integral_mul_const] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos m).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-! ### 4. Main two-sided deviation, expectation, and variance theorem -/

private lemma nat_choose_two_bounds {n : ℕ} (hn2 : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have heq : 2 * n.choose 2 = n * (n - 1) := by
    have h := Nat.choose_two_right n
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    omega
  have hcast : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hn1 : 1 ≤ n := by omega
    have h1 : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast heq
    push_cast [hn1] at h1
    exact h1
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  constructor <;> nlinarith

private lemma measureReal_minWeightTree_lt_le_exp {ρ D₂ α c₁ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hc₁ : c₁ ≤ (11 / 16) * ρ * (ρ / (2 * max D₂ 1)) ^ α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n τ : ℕ} (hn2 : 2 ≤ n) (hτn : τ ≤ n - 1) (hτ : ρ * (n : ℝ) ≤ (τ : ℝ))
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    (hcdf_up : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) :
    P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * (n : ℝ) ^ (1 - α)} ≤
      Real.exp (-(ρ / 512) * (n : ℝ) ^ (1 - α)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set M₂ : ℝ := max D₂ 1
  have hM₂_ge1 : 1 ≤ M₂ := le_max_right _ _
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one hM₂_ge1
  set γ : ℝ := ρ / (2 * M₂)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_half : γ ≤ 1 / 2 := by
    calc γ ≤ 1 / (2 * M₂) := div_le_div_of_nonneg_right hρ1 (by positivity)
      _ ≤ 1 / (2 * 1) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  set X : ℝ := (n : ℝ) ^ (1 - α)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hn_pos _
  have hX_le_n : X ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans_eq (Real.rpow_one _)
  set c : ℝ := (γ / (n : ℝ)) ^ α
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) α
  have hc_le1 : c ≤ 1 := by
    have hdiv_le1 : γ / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]) hn_pos.le
    exact (Real.rpow_le_rpow (by positivity) hdiv_le1 hα0.le).trans_eq (Real.one_rpow α)
  let W : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ :=
    fun e ω ↦ {ω' | w e ω' < c}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hW_meas : ∀ e, Measurable (W e) := fun e ↦
    measurable_const.indicator (measurableSet_lt (hw_meas e) measurable_const)
  have hW_indep : iIndepFun W P :=
    hw_indep.comp (fun _ ↦ (Iio c).indicator fun _ ↦ (1 : ℝ))
      (fun _ ↦ measurable_const.indicator measurableSet_Iio)
  have hW01 : ∀ e, ∀ᵐ ω ∂P, W e ω ∈ Icc (0 : ℝ) 1 := fun e ↦
    ae_of_all _ fun ω ↦ by
      dsimp [W]
      by_cases h : ω ∈ {ω' | w e ω' < c}
      · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  set μ₂ : ℝ := M₂ * γ / (n : ℝ)
  have hμ₂_eq : μ₂ = ρ / (2 * (n : ℝ)) := by
    dsimp [μ₂, γ]; field_simp [hM₂_pos.ne', hn_pos.ne']
  have hW_mean : ∀ e, ∫ ω, W e ω ∂P ≤ μ₂ := fun e ↦ by
    have hmeas_lt : MeasurableSet {ω | w e ω < c} :=
      measurableSet_lt (hw_meas e) measurable_const
    rw [integral_indicator_const _ hmeas_lt, smul_eq_mul, mul_one]
    have hle_cdf : P.real {ω | w e ω < c} ≤ ProbabilityTheory.cdf (P.map (w e)) c := by
      rw [Measure.cdf_map P (w e) (hw_meas e).aemeasurable c]
      exact measureReal_mono fun _ h ↦ le_of_lt h
    have hc_pow : c ^ (1 / α) = γ / (n : ℝ) := by
      dsimp [c]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one]
    calc P.real {ω | w e ω < c}
        ≤ D₂ * c ^ (1 / α) := hle_cdf.trans (hcdf_up e c ⟨hc_pos.le, hc_le1⟩)
      _ ≤ M₂ * c ^ (1 / α) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = μ₂ := by rw [hc_pow]; ring
  have hchern := measureReal_sum_gt_mul_one_add_le_exp_of_iIndepFun hW_meas hW_indep hW01
    (by positivity : 0 ≤ μ₂) hW_mean (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hm_card : (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) = (n.choose 2 : ℝ) := by
    exact_mod_cast card_completeEdgeSet_eq_choose n
  obtain ⟨hm_low, hm_high⟩ := nat_choose_two_bounds hn2
  have hae_sub : {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤ᵐ[P]
      {ω | (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) * μ₂ * (1 + 1 / 4) <
        ∑ e, W e ω} := by
    filter_upwards [hw_ae] with ω hω hM_lt
    have hsum_card : ∑ e, W e ω = ((Finset.univ.filter fun e ↦ w e ω < c).card : ℝ) := by
      calc ∑ e, W e ω = ∑ e, if w e ω < c then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            dsimp [W]
            by_cases h : w e ω < c <;> simp [h]
        _ = ((Finset.univ.filter fun e ↦ w e ω < c).card : ℝ) := by rw [Finset.sum_boole]
    rw [hsum_card, hm_card]
    by_contra hnot_gt
    push Not at hnot_gt
    have hcard_le : ((Finset.univ.filter fun e ↦ w e ω < c).card : ℝ) ≤
        (5 / 16) * ρ * (n : ℝ) := by
      have h1 : (n.choose 2 : ℝ) * (ρ / (2 * (n : ℝ))) * (5 / 4) ≤
          ((n : ℝ) ^ 2 / 2) * (ρ / (2 * (n : ℝ))) * (5 / 4) := by gcongr
      have hsimp : ((n : ℝ) ^ 2 / 2) * (ρ / (2 * (n : ℝ))) * (5 / 4) =
          (5 / 16) * ρ * (n : ℝ) := by field_simp [hn_pos.ne']; ring
      rw [hμ₂_eq] at hnot_gt
      linarith
    have hdet := le_minWeightTree_of_card_lt hn1 hτn (fun e ↦ (hω e).1) hc_pos.le
    have hc_eq : c = γ ^ α * (n : ℝ) ^ (-α) := by
      dsimp [c]
      rw [div_eq_mul_inv, Real.mul_rpow hγ_pos.le (by positivity), Real.inv_rpow hn_pos.le,
        ← Real.rpow_neg hn_pos.le]
    have hnx : (n : ℝ) * (n : ℝ) ^ (-α) = X := by
      dsimp [X]
      rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
      congr 1
    have hlow_M : c₁ * X ≤ minWeightTree n τ (fun e ↦ w e ω) := by
      calc c₁ * X
          ≤ ((11 / 16) * ρ * γ ^ α) * X := mul_le_mul_of_nonneg_right hc₁ hX_pos.le
        _ = ((11 / 16) * ρ * (n : ℝ)) * c := by rw [hc_eq, ← hnx]; ring
        _ ≤ ((τ : ℝ) - ((Finset.univ.filter fun e ↦ w e ω < c).card : ℝ)) * c :=
            mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
        _ ≤ minWeightTree n τ (fun e ↦ w e ω) := hdet
    exact not_lt_of_ge hlow_M hM_lt
  have hreal_mono : P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤
      Real.exp (-((1 / 4 : ℝ) ^ 2 / 4) * (n.choose 2 : ℝ) * μ₂) := by
    have hm_mono := measure_mono_ae hae_sub
    have hr_mono : P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤
        P.real {ω | (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) * μ₂ * (1 + 1 / 4) <
          ∑ e, W e ω} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) hm_mono
    have hchern' := hr_mono.trans hchern
    rwa [hm_card] at hchern'
  refine hreal_mono.trans (Real.exp_le_exp.mpr ?_)
  have h1 : (((n : ℝ) ^ 2 / 4) * (ρ / (2 * (n : ℝ)))) / 64 ≤
      ((n.choose 2 : ℝ) * (ρ / (2 * (n : ℝ)))) / 64 := by gcongr
  have h2 : (((n : ℝ) ^ 2 / 4) * (ρ / (2 * (n : ℝ)))) / 64 = (ρ / 512) * (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  rw [hμ₂_eq]
  nlinarith

private lemma measureReal_minWeightTree_lt_le_half_of_le {D₂ α N_max c₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hN_max : 2 ≤ N_max) (hc₁_pos : 0 < c₁)
    (hc₁_1 : c₁ ≤ 1 / N_max)
    (hc₁_2 : c₁ ≤ ((1 / (2 * max D₂ 1 * N_max ^ 2)) ^ α) / N_max)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1) (hn_le : (n : ℝ) ≤ N_max)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e))
    (hw_ae : ∀ᵐ ω ∂P, ∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ω ∈ Icc (0 : ℝ) 1)
    (hcdf_up : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) :
    P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * (n : ℝ) ^ (1 - α)} ≤ 1 / 2 := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hN_pos : 0 < N_max := lt_of_lt_of_le zero_lt_two hN_max
  set M₂ : ℝ := max D₂ 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set X : ℝ := (n : ℝ) ^ (1 - α)
  have hX_le_n : X ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans_eq (Real.rpow_one _)
  set t₀ : ℝ := c₁ * N_max
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le1 : t₀ ≤ 1 := by
    calc c₁ * N_max ≤ (1 / N_max) * N_max := mul_le_mul_of_nonneg_right hc₁_1 hN_pos.le
      _ = 1 := one_div_mul_cancel hN_pos.ne'
  have hc₁X_le_t₀ : c₁ * X ≤ t₀ := mul_le_mul_of_nonneg_left (hX_le_n.trans hn_le) hc₁_pos.le
  have hae_edge : {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤ᵐ[P]
      ⋃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ⁻¹' Iic t₀ := by
    filter_upwards [hw_ae] with ω hω hM_lt
    change minWeightTree n τ (fun e ↦ w e ω) < _ at hM_lt
    rw [minWeightTree_eq_min' hn1 hτn] at hM_lt
    have hmem := Finset.min'_mem
      ((completeTreeEdgeSets n τ).image fun S ↦ ∑ e ∈ S, w e ω)
      ((completeTreeEdgeSets_nonempty hn1 hτn).image _)
    rcases Finset.mem_image.mp hmem with ⟨S, hS, hsum⟩
    rw [← hsum] at hM_lt
    have hScard : 1 ≤ S.card := le_trans hτ1 (card_ge_of_mem_completeTreeEdgeSets hS)
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hwe₀_le : w e₀ ω ≤ ∑ e ∈ S, w e ω :=
      Finset.single_le_sum (fun e _ ↦ (hω e).1) he₀
    exact mem_iUnion.mpr ⟨e₀, le_trans (hwe₀_le.trans hM_lt.le) hc₁X_le_t₀⟩
  have hprob_u : P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤
      ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, P.real (w e ⁻¹' Iic t₀) := by
    have hm1 := measure_mono_ae hae_edge
    have hr1 : P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X} ≤
        P.real (⋃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ⁻¹' Iic t₀) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) hm1
    have heq_bi : (⋃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, w e ⁻¹' Iic t₀) =
        ⋃ e ∈ (Finset.univ : Finset (⊤ : SimpleGraph (Fin n)).edgeSet), w e ⁻¹' Iic t₀ := by simp
    rw [heq_bi] at hr1
    exact hr1.trans (measureReal_biUnion_finset_le Finset.univ _)
  have ht₀_pow : t₀ ^ (1 / α) ≤ 1 / (2 * M₂ * N_max ^ 2) := by
    have ht₀_bound : t₀ ≤ (1 / (2 * M₂ * N_max ^ 2)) ^ α := by
      calc c₁ * N_max
          ≤ (((1 / (2 * M₂ * N_max ^ 2)) ^ α) / N_max) * N_max :=
            mul_le_mul_of_nonneg_right hc₁_2 hN_pos.le
        _ = (1 / (2 * M₂ * N_max ^ 2)) ^ α := div_mul_cancel₀ _ hN_pos.ne'
    calc t₀ ^ (1 / α)
        ≤ ((1 / (2 * M₂ * N_max ^ 2)) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow ht₀_pos.le ht₀_bound (by positivity)
      _ = 1 / (2 * M₂ * N_max ^ 2) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα0.ne', Real.rpow_one]
  have hm_le_Nsq : (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) ≤ N_max ^ 2 := by
    have hm_c : (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) = (n.choose 2 : ℝ) := by
      exact_mod_cast card_completeEdgeSet_eq_choose n
    rw [hm_c]
    have h2 := (nat_choose_two_bounds hn2).2
    have hnsq : (n : ℝ) ^ 2 ≤ N_max ^ 2 := sq_le_sq' (by linarith) hn_le
    linarith
  calc P.real {ω | minWeightTree n τ (fun e ↦ w e ω) < c₁ * X}
      ≤ ∑ e : (⊤ : SimpleGraph (Fin n)).edgeSet, P.real (w e ⁻¹' Iic t₀) := hprob_u
    _ ≤ ∑ _e : (⊤ : SimpleGraph (Fin n)).edgeSet, (M₂ * t₀ ^ (1 / α)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← Measure.cdf_map P (w e) (hw_meas e).aemeasurable t₀]
        exact (hcdf_up e t₀ ⟨ht₀_pos.le, ht₀_le1⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ = (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) * (M₂ * t₀ ^ (1 / α)) := by simp
    _ ≤ N_max ^ 2 * (M₂ * (1 / (2 * M₂ * N_max ^ 2))) :=
        mul_le_mul hm_le_Nsq (mul_le_mul_of_nonneg_left ht₀_pow hM₂_pos.le)
          (by positivity) (by positivity)
    _ = 1 / 2 := by field_simp [hM₂_pos.ne', hN_pos.ne']

/-- For any `0 < ρ ≤ 1`, `0 < D₁ ≤ D₂`, and `0 < α < 1`, there exist positive constants
`C₁, C₂, C₃ > 0` (depending only on `ρ, D₁, D₂, α`) such that for every probability space
`(Ω, P)`, every `n, τ` with `1 ≤ τ ≤ n - 1` and `ρ n ≤ τ`, and every family of independent edge
weights `w(e) ≤ 1` on `K_n` whose cumulative distribution functions satisfy
`D₁ x ^ (1 / α) ≤ F_e(x) ≤ D₂ x ^ (1 / α)` on `[0, 1]`, the minimum weight `M_n(τ)` over trees in
`K_n` with at least `τ` edges satisfies:
1. `P(C₁ n ^ (1 - α) ≤ M_n(τ) ≤ C₂ n ^ (1 - α)) ≥ 1 - exp (-C₃ n ^ (1 - α))`,
2. `C₁ n ^ (1 - α) ≤ E[M_n(τ)] ≤ C₂ n ^ (1 - α)`, and
3. `variance (M_n(τ)) P ≤ 2 n`. -/
theorem exists_minWeightTree_deviation_bounds {ρ D₁ D₂ α : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hD₁ : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n τ : ℕ}, 1 ≤ τ → τ ≤ n - 1 → ρ * (n : ℝ) ≤ (τ : ℝ) →
        ∀ (w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ),
        (∀ e, Measurable (w e)) →
        iIndepFun w P →
        (∀ e, ∀ᵐ ω ∂P, w e ω ≤ 1) →
        (∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
          D₁ * x ^ (1 / α) ≤ ProbabilityTheory.cdf (P.map (w e)) x ∧
            ProbabilityTheory.cdf (P.map (w e)) x ≤ D₂ * x ^ (1 / α)) →
        (1 - Real.exp (-C₃ * (n : ℝ) ^ (1 - α)) ≤
          P.real {ω | C₁ * (n : ℝ) ^ (1 - α) ≤ minWeightTree n τ (fun e ↦ w e ω) ∧
            minWeightTree n τ (fun e ↦ w e ω) ≤ C₂ * (n : ℝ) ^ (1 - α)}) ∧
        (C₁ * (n : ℝ) ^ (1 - α) ≤ ∫ ω, minWeightTree n τ (fun e ↦ w e ω) ∂P ∧
          ∫ ω, minWeightTree n τ (fun e ↦ w e ω) ∂P ≤ C₂ * (n : ℝ) ^ (1 - α)) ∧
        ProbabilityTheory.variance (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)) P ≤
          2 * (n : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨B, hB_pos, hmgf⟩ := exists_mgf_minWeightTree_two_le hD₁ hD₁₂ hα0 hα1
  set M₂ : ℝ := max D₂ 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set γ : ℝ := ρ / (2 * M₂)
  have hγ_pos : 0 < γ := by positivity
  set a_rate : ℝ := ρ / 512
  have ha_pos : 0 < a_rate := by positivity
  set X₀ : ℝ := 2 * Real.log 2 / a_rate
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX₀_pos : 0 < X₀ := by positivity
  set N_max : ℝ := max 2 (X₀ ^ (1 / (1 - α)))
  have hN_max_pos : 0 < N_max := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  set c₁_prob : ℝ := min ((11 / 16) * ρ * γ ^ α)
    (min (1 / N_max) (((1 / (2 * M₂ * N_max ^ 2)) ^ α) / N_max))
  have hc₁_prob_pos : 0 < c₁_prob := by
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    exact div_pos (Real.rpow_pos_of_pos (by positivity) α) hN_max_pos
  set C₁ : ℝ := c₁_prob / 2
  set C₂ : ℝ := max ((B + a_rate) / 2) N_max
  set C₃ : ℝ := a_rate / 2
  refine ⟨C₁, by positivity, C₂, by positivity, C₃, by positivity, ?_⟩
  intro Ω _ P _ n τ hτ1 hτn hτ w hw_meas hw_indep hw_le_one hcdf
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set X : ℝ := (n : ℝ) ^ (1 - α)
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow hn_ge1 h1α.le
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hw_ae := ae_forall_mem_Icc_of_cdf P hw_meas hw_le_one hα0 hcdf
  have hw_Icc : ∀ e, ∀ᵐ ω ∂P, w e ω ∈ Icc (0 : ℝ) 1 := fun e ↦ hw_ae.mono fun _ h ↦ h e
  set M : Ω → ℝ := fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)
  have hM_meas : Measurable M :=
    (measurable_minWeightTree n τ).comp (Measurable.of_eval hw_meas)
  have hM01 : ∀ᵐ ω ∂P, M ω ∈ Icc (0 : ℝ) ((n - 1 : ℕ) : ℝ) :=
    hw_ae.mono fun ω hω ↦
      ⟨minWeightTree_nonneg fun e ↦ (hω e).1,
        minWeightTree_le_sub_one_of_le_one hn1 hτn fun e ↦ (hω e).2⟩
  have hM_int : Integrable M P :=
    Integrable.of_mem_Icc 0 ((n - 1 : ℕ) : ℝ) hM_meas.aemeasurable hM01
  have hexp2M_int : Integrable (fun ω ↦ Real.exp (2 * M ω)) P := by
    refine (integrable_const (Real.exp (2 * ((n - 1 : ℕ) : ℝ)))).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hM_meas)).aestronglyMeasurable
      (hM01.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hω.2])
  have hmgf_n := hmgf P hn1 hτn w hw_meas hw_indep hw_le_one hcdf
  have hEM_upper : ∫ ω, M ω ∂P ≤ C₂ * X := by
    have hjensen : Real.exp (2 * ∫ ω, M ω ∂P) ≤ Real.exp (B * X) := by
      rw [← integral_const_mul]
      exact (exp_integral_le_integral_exp P (hM_int.const_mul 2) hexp2M_int).trans hmgf_n
    have h2 : 2 * ∫ ω, M ω ∂P ≤ B * X := Real.exp_le_exp.mp hjensen
    have hBC₂ : B / 2 ≤ C₂ := by linarith [show (B + a_rate) / 2 ≤ C₂ from le_max_left _ _]
    exact (show ∫ ω, M ω ∂P ≤ (B / 2) * X by linarith).trans
      (mul_le_mul_of_nonneg_right hBC₂ hX_pos.le)
  have hupper_fail : P.real {ω | C₂ * X < M ω} ≤ Real.exp (-a_rate * X) := by
    have hsub : {ω | C₂ * X < M ω} ⊆ {ω | C₂ * X ≤ M ω} :=
      fun _ (h : C₂ * X < M _) ↦ show C₂ * X ≤ M _ from h.le
    have h2C₂ : B + a_rate ≤ 2 * C₂ := by
      linarith [show (B + a_rate) / 2 ≤ C₂ from le_max_left _ _]
    calc P.real {ω | C₂ * X < M ω}
        ≤ P.real {ω | C₂ * X ≤ M ω} := measureReal_mono hsub
      _ ≤ Real.exp (-2 * (C₂ * X)) * mgf M P 2 :=
          measure_ge_le_exp_mul_mgf (C₂ * X) zero_le_two hexp2M_int
      _ ≤ Real.exp (-2 * (C₂ * X)) * Real.exp (B * X) :=
          mul_le_mul_of_nonneg_left hmgf_n (Real.exp_pos _).le
      _ = Real.exp ((-2 * C₂ + B) * X) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-a_rate * X) := Real.exp_le_exp.mpr (by nlinarith)
  have hlower_chernoff : P.real {ω | M ω < c₁_prob * X} ≤ Real.exp (-a_rate * X) :=
    measureReal_minWeightTree_lt_le_exp hρ0 hρ1 hα0 hα1 (min_le_left _ _) P hn2 hτn hτ
      hw_meas hw_indep hw_ae (fun e x hx ↦ (hcdf e x hx).2)
  have hfail_and_half :
      P.real {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} ≤ Real.exp (-C₃ * X) ∧
        P.real {ω | M ω < c₁_prob * X} ≤ 1 / 2 := by
    by_cases hX_case : X₀ ≤ X
    · have haX : 2 * Real.log 2 ≤ a_rate * X := by
        have := mul_le_mul_of_nonneg_left hX_case ha_pos.le
        have hcancel : a_rate * X₀ = 2 * Real.log 2 := by dsimp [X₀]; field_simp [ha_pos.ne']
        linarith
      have hunion_le : P.real {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} ≤
          2 * Real.exp (-a_rate * X) := by
        have heq : {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} =
            {ω | M ω < c₁_prob * X} ∪ {ω | C₂ * X < M ω} := rfl
        rw [heq]
        calc P.real ({ω | M ω < c₁_prob * X} ∪ {ω | C₂ * X < M ω})
            ≤ P.real {ω | M ω < c₁_prob * X} + P.real {ω | C₂ * X < M ω} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-a_rate * X) + Real.exp (-a_rate * X) :=
              add_le_add hlower_chernoff hupper_fail
          _ = 2 * Real.exp (-a_rate * X) := by ring
      have h2exp : 2 * Real.exp (-a_rate * X) ≤ Real.exp (-C₃ * X) := by
        rw [← Real.exp_log zero_lt_two, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by dsimp [C₃]; linarith)
      have hhalf : Real.exp (-a_rate * X) ≤ 1 / 2 := by
        calc Real.exp (-a_rate * X) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
      exact ⟨hunion_le.trans h2exp, hlower_chernoff.trans hhalf⟩
    · push Not at hX_case
      have hn_le_Nmax : (n : ℝ) ≤ N_max := by
        have hn_eq : (n : ℝ) = X ^ (1 / (1 - α)) := by
          dsimp [X]
          rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel h1α.ne', Real.rpow_one]
        rw [hn_eq]
        exact (Real.rpow_le_rpow hX_pos.le hX_case.le (by positivity)).trans (le_max_right _ _)
      have hupper_zero : P {ω | C₂ * X < M ω} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hM01] with ω hω hlt
        have hM_le_n : M ω ≤ (n : ℝ) := hω.2.trans (by exact_mod_cast Nat.sub_le n 1)
        have hN_le_C₂X : N_max ≤ C₂ * X := by
          calc N_max = N_max * 1 := (mul_one _).symm
            _ ≤ C₂ * X := mul_le_mul (le_max_right _ _) hX_ge1 zero_le_one (by positivity)
        linarith
      have hlower_small : P.real {ω | M ω < c₁_prob * X} ≤ 1 / 2 :=
        measureReal_minWeightTree_lt_le_half_of_le hα0 hα1 (le_max_left _ _) hc₁_prob_pos
          ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) P hτ1 hτn hn_le_Nmax hw_meas hw_ae
          (fun e x hx ↦ (hcdf e x hx).2)
      have hunion_eq : P.real {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} ≤ 1 / 2 := by
        have heq : {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} =
            {ω | M ω < c₁_prob * X} ∪ {ω | C₂ * X < M ω} := rfl
        rw [heq]
        have h0_real : P.real {ω | C₂ * X < M ω} = 0 := by simp [measureReal_def, hupper_zero]
        linarith [measureReal_union_le (μ := P) {ω | M ω < c₁_prob * X} {ω | C₂ * X < M ω}]
      have hexp_ge_half : (1 / 2 : ℝ) ≤ Real.exp (-C₃ * X) := by
        have hC₃X : C₃ * X ≤ Real.log 2 := by
          have := mul_le_mul_of_nonneg_left hX_case.le (by positivity : 0 ≤ a_rate / 2)
          have hcancel : (a_rate / 2) * X₀ = Real.log 2 := by dsimp [X₀]; field_simp [ha_pos.ne']
          dsimp [C₃]; linarith
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
          _ ≤ Real.exp (-C₃ * X) := Real.exp_le_exp.mpr (by linarith)
      exact ⟨hunion_eq.trans hexp_ge_half, hlower_small⟩
  refine ⟨?_, ⟨?_, hEM_upper⟩, ?_⟩
  · have hgood_meas : MeasurableSet {ω | c₁_prob * X ≤ M ω ∧ M ω ≤ C₂ * X} :=
      (measurableSet_le measurable_const hM_meas).inter
        (measurableSet_le hM_meas measurable_const)
    have hcompl_eq : ({ω | c₁_prob * X ≤ M ω ∧ M ω ≤ C₂ * X})ᶜ =
        {ω | M ω < c₁_prob * X ∨ C₂ * X < M ω} := by
      ext ω
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le]
    have hprob_c₁ : 1 - Real.exp (-C₃ * X) ≤
        P.real {ω | c₁_prob * X ≤ M ω ∧ M ω ≤ C₂ * X} := by
      have h1 := probReal_compl_eq_one_sub (μ := P) hgood_meas
      rw [hcompl_eq] at h1
      linarith [hfail_and_half.1]
    refine hprob_c₁.trans (measureReal_mono fun ω hω ↦ ⟨?_, hω.2⟩)
    have hC₁_le : C₁ * X ≤ c₁_prob * X := by dsimp [C₁]; linarith [mul_pos hc₁_prob_pos hX_pos]
    exact hC₁_le.trans hω.1
  · have hge_meas : MeasurableSet {ω | c₁_prob * X ≤ M ω} :=
      measurableSet_le measurable_const hM_meas
    have hprob_ge_half : (1 / 2 : ℝ) ≤ P.real {ω | c₁_prob * X ≤ M ω} := by
      have hcompl : ({ω | c₁_prob * X ≤ M ω})ᶜ = {ω | M ω < c₁_prob * X} := by
        ext ω; simp [not_le]
      have h1 := probReal_compl_eq_one_sub (μ := P) hge_meas
      rw [hcompl] at h1
      linarith [hfail_and_half.2]
    have hind_int : Integrable
        (fun ω ↦ {ω' | c₁_prob * X ≤ M ω'}.indicator (fun _ ↦ c₁_prob * X) ω) P :=
      (integrable_const _).indicator hge_meas
    have hpt_markov : ∀ᵐ ω ∂P,
        {ω' | c₁_prob * X ≤ M ω'}.indicator (fun _ ↦ c₁_prob * X) ω ≤ M ω := by
      filter_upwards [hM01] with ω hω
      by_cases h : ω ∈ {ω' | c₁_prob * X ≤ M ω'}
      · rw [Set.indicator_of_mem h]; exact h
      · rw [Set.indicator_of_notMem h]; exact hω.1
    calc C₁ * X = (c₁_prob * X) * (1 / 2) := by dsimp [C₁]; ring
      _ ≤ (c₁_prob * X) * P.real {ω | c₁_prob * X ≤ M ω} :=
          mul_le_mul_of_nonneg_left hprob_ge_half (by positivity)
      _ = ∫ ω, {ω' | c₁_prob * X ≤ M ω'}.indicator (fun _ ↦ c₁_prob * X) ω ∂P := by
          rw [integral_indicator_const _ hge_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, M ω ∂P := integral_mono_ae hind_int hM_int hpt_markov
  · have hvar := variance_minWeightTree_le P hn1 hτn hw_meas hw_indep hw_Icc
    have hn_sub : ((n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    exact hvar.trans hn_sub

/-! ### 5. Canonical power-law complete-graph model (intended-domain non-vacuity) -/

/-- The canonical product probability measure on edge configurations of `K_n` with independent
uniform marginals on `[0, 1]`. -/
noncomputable def powerLawProductMeasure (n : ℕ) :
    Measure ((⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :=
  Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1)

/-- Unfolding definition of `powerLawProductMeasure`. -/
lemma powerLawProductMeasure_def (n : ℕ) :
    powerLawProductMeasure n = Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1) := by
  rfl

local instance instIsProbabilityMeasureRestrictIcc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- `powerLawProductMeasure n` is a probability measure on `(⊤ : SimpleGraph (Fin n)).edgeSet → ℝ`.
-/
instance instIsProbabilityMeasurePowerLawProductMeasure (n : ℕ) :
    IsProbabilityMeasure (powerLawProductMeasure n) := by
  rw [powerLawProductMeasure_def]
  infer_instance

/-- Canonical power-law edge weights `w_e(ω) = (ω e) ^ α` on `K_n`. -/
noncomputable def powerLawEdgeWeight {n : ℕ} (α : ℝ)
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet)
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) : ℝ :=
  (ω e) ^ α

/-- Unfolding definition of `powerLawEdgeWeight`. -/
lemma powerLawEdgeWeight_def {n : ℕ} (α : ℝ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet)
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    powerLawEdgeWeight α e ω = (ω e) ^ α := by
  rfl

/-- Evaluating `powerLawEdgeWeight α e` on an edge configuration `ω` yields `(ω e) ^ α`. -/
@[simp, grind =]
theorem powerLawEdgeWeight_apply {n : ℕ} (α : ℝ) (e : (⊤ : SimpleGraph (Fin n)).edgeSet)
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) :
    powerLawEdgeWeight α e ω = (ω e) ^ α := by
  rfl

/-- For every `n : ℕ` and `0 < α`, the canonical power-law edge weights `powerLawEdgeWeight α`
under `powerLawProductMeasure n` are measurable, mutually independent, almost surely bounded above
by `1`, and have exact cumulative distribution function `x ^ (1 / α)` on `[0, 1]`. -/
theorem powerLawEdgeWeight_satisfies_hypotheses (n : ℕ) {α : ℝ} (hα0 : 0 < α) :
    (∀ e, Measurable (powerLawEdgeWeight (n := n) α e)) ∧
    iIndepFun (powerLawEdgeWeight (n := n) α) (powerLawProductMeasure n) ∧
    (∀ e, ∀ᵐ ω ∂powerLawProductMeasure n, powerLawEdgeWeight α e ω ≤ 1) ∧
    (∀ e, ∀ x ∈ Icc (0 : ℝ) 1,
      ProbabilityTheory.cdf ((powerLawProductMeasure n).map (powerLawEdgeWeight α e)) x =
        x ^ (1 / α)) := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hmeas : ∀ e, Measurable (powerLawEdgeWeight (n := n) α e) := fun e ↦
    (measurable_pi_apply e).pow_const α
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · rw [powerLawProductMeasure_def]
    exact iIndepFun_pi (X := fun _ (u : ℝ) ↦ u ^ α)
      (fun _ ↦ (measurable_id.pow_const α).aemeasurable)
  · intro e
    rw [powerLawProductMeasure_def]
    have hae0 : ∀ᵐ u ∂μ₀, u ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hae := (measurePreserving_eval (fun _ : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ μ₀) e)
      |>.quasiMeasurePreserving.ae hae0
    refine hae.mono fun ω hω ↦ ?_
    rw [powerLawEdgeWeight_apply]
    exact (Real.rpow_le_rpow hω.1 hω.2 hα0.le).trans_eq (Real.one_rpow α)
  · intro e x hx
    have hpow_meas : Measurable (fun u : ℝ ↦ u ^ α) := measurable_id.pow_const α
    have hmp := measurePreserving_eval (fun _ : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ μ₀) e
    have hmap_eq : (powerLawProductMeasure n).map (powerLawEdgeWeight α e) =
        μ₀.map (fun u : ℝ ↦ u ^ α) := by
      rw [powerLawProductMeasure_def]
      have hcomp : powerLawEdgeWeight (n := n) α e = (fun u : ℝ ↦ u ^ α) ∘ (fun ω ↦ ω e) := rfl
      rw [hcomp, ← Measure.map_map hpow_meas (measurable_pi_apply e), hmp.map_eq]
    rw [hmap_eq, Measure.cdf_map μ₀ (fun u : ℝ ↦ u ^ α) hpow_meas.aemeasurable x]
    have hx_pow0 : 0 ≤ x ^ (1 / α) := Real.rpow_nonneg hx.1 (1 / α)
    have hx_pow1 : x ^ (1 / α) ≤ 1 :=
      (Real.rpow_le_rpow hx.1 hx.2 (by positivity)).trans_eq (Real.one_rpow _)
    have hset : ((fun u : ℝ ↦ u ^ α) ⁻¹' Iic x) ∩ Icc (0 : ℝ) 1 = Icc 0 (x ^ (1 / α)) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hu_pow, hu0, _⟩
        refine ⟨hu0, ?_⟩
        calc u = (u ^ α) ^ (1 / α) := by
              rw [← Real.rpow_mul hu0, mul_one_div_cancel hα0.ne', Real.rpow_one]
          _ ≤ x ^ (1 / α) := Real.rpow_le_rpow (Real.rpow_nonneg hu0 α) hu_pow (by positivity)
      · rintro ⟨hu0, hu_le⟩
        refine ⟨?_, hu0, hu_le.trans hx_pow1⟩
        calc u ^ α ≤ (x ^ (1 / α)) ^ α := Real.rpow_le_rpow hu0 hu_le hα0.le
          _ = x := by rw [← Real.rpow_mul hx.1, one_div_mul_cancel hα0.ne', Real.rpow_one]
    dsimp [μ₀]
    rw [measureReal_restrict_apply (hpow_meas measurableSet_Iic), hset,
      Real.volume_real_Icc_of_le hx_pow0, sub_zero]

/-- Concrete instantiation of `exists_minWeightTree_deviation_bounds` on the canonical power-law
complete-graph model `(powerLawProductMeasure n, powerLawEdgeWeight α)` (`D₁ = D₂ = 1`). -/
theorem exists_powerLawEdgeWeight_minWeightTree_bounds {ρ α : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {n τ : ℕ}, 1 ≤ τ → τ ≤ n - 1 → ρ * (n : ℝ) ≤ (τ : ℝ) →
        (1 - Real.exp (-C₃ * (n : ℝ) ^ (1 - α)) ≤
          (powerLawProductMeasure n).real
            {ω | C₁ * (n : ℝ) ^ (1 - α) ≤
                minWeightTree n τ (fun e ↦ powerLawEdgeWeight α e ω) ∧
              minWeightTree n τ (fun e ↦ powerLawEdgeWeight α e ω) ≤
                C₂ * (n : ℝ) ^ (1 - α)}) ∧
        (C₁ * (n : ℝ) ^ (1 - α) ≤
            ∫ ω, minWeightTree n τ (fun e ↦ powerLawEdgeWeight α e ω)
              ∂powerLawProductMeasure n ∧
          ∫ ω, minWeightTree n τ (fun e ↦ powerLawEdgeWeight α e ω)
              ∂powerLawProductMeasure n ≤
            C₂ * (n : ℝ) ^ (1 - α)) ∧
        ProbabilityTheory.variance
            (fun ω ↦ minWeightTree n τ (fun e ↦ powerLawEdgeWeight α e ω))
            (powerLawProductMeasure n) ≤
          2 * (n : ℝ) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hmain⟩ :=
    exists_minWeightTree_deviation_bounds hρ0 hρ1 zero_lt_one le_rfl hα0 hα1
  refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, fun {n τ} hτ1 hτn hτ ↦ ?_⟩
  obtain ⟨hmeas, hindep, hle1, hcdf_eq⟩ := powerLawEdgeWeight_satisfies_hypotheses n hα0
  refine hmain (powerLawProductMeasure n) hτ1 hτn hτ (powerLawEdgeWeight α) hmeas hindep hle1 ?_
  intro e x hx
  rw [hcdf_eq e x hx, one_mul]
  exact ⟨le_rfl, le_rfl⟩

end Papers.arxiv_2301_04800
