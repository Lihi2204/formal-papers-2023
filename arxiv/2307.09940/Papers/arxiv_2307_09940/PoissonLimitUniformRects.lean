module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_09940.PoissonLimitBridge
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform (0, 1) Expected Rectangle Counts and Finite-Dimensional Laplace Limits

This module proves expected rectangle count convergence (`tendsto_uniform_rect_expected_count`),
finite-dimensional rectangle Laplace transform convergence (`tendsto_uniform_laplace_rects`), and
compact intensity bounds (`uniformRescaledPointMeasure_box_lintegral_le`) for the uniform $(0, 1)$
regime of Theorem 5 in Fontes, Machado, and Schinazi (`arXiv:2307.09940`).

## Main declarations

* `Papers.arxiv_2307_09940.tendsto_uniform_rect_expected_count`
* `Papers.arxiv_2307_09940.tendsto_uniform_laplace_rects`
* `Papers.arxiv_2307_09940.uniformRescaledPointMeasure_box_lintegral_le`

## Formalization Notes

* In `main.tex` lines 265 and 287, the displayed limit of $\ln M^{(L)}(\mathbf{t})$ omits the
  leading minus sign present in `main.tex` line 258; `tendsto_uniform_laplace_rects` proves the
  exact signed limit $\exp(-\sum_{j,k} (1 - e^{-t(j,k)}) \int_{a_k}^{b_k} \int_{w_j}^{z_j}
  e^{-sy} \, ds \, dy)$.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

private lemma uniformMeasure_zero_one_eq_withDensity :
    TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity
        (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    ← withDensity_one (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))]
  change (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun _ ↦ (1 : ℝ≥0∞)) =
    volume.withDensity
      (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x))
  rw [← withDensity_indicator measurableSet_Ioo (fun _ ↦ (1 : ℝ≥0∞))]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]

private lemma integral_exp_neg_mul_eq {w z y : ℝ} (hy : 0 < y) :
    (∫ s in w..z, Real.exp (-(s * y))) =
      (Real.exp (-(w * y)) - Real.exp (-(z * y))) / y := by
  have hderiv : ∀ s ∈ Set.uIcc w z,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t * y)) / y) (Real.exp (-(s * y))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ (-y) * t) (-y) s := by
      simpa using (hasDerivAt_id s).const_mul (-y)
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp ((-y) * t) / y)
        (-((Real.exp ((-y) * s)) * (-y)) / y) s := (h1.exp.neg).div_const y
    convert h2 using 1
    · ext t; simp [mul_comm]
    · field_simp [hy.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).intervalIntegrable w z)]
  ring

private lemma tendsto_uniform_rect_expected_count_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {w z a b : ℝ} (hw : 0 < w) (hwz : w < z) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)}) atTop
      (𝓝 (∫ y in a..b, (Real.exp (-(w * y)) - Real.exp (-(z * y))) / y)) := by
  let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ioo
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  let F : ℝ → ℝ → ℝ := fun L y ↦
    ((1 - y / L) ^ (⌈L * w⌉₊ - 1) - (1 - y / L) ^ ⌊L * z⌋₊) / y
  have h_eq : ∀ᶠ L : ℝ in atTop,
      (∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)}) =
      ∫ y in a..b, F L y := by
    filter_upwards [eventually_ge_atTop (max (1 / w) (b + 1))] with L hL
    have hLw_ge : 1 / w ≤ L := (le_max_left _ _).trans hL
    have hb1L : b + 1 ≤ L := (le_max_right _ _).trans hL
    have hbL_lt : b < L := lt_of_lt_of_le (lt_add_one b) hb1L
    have hbL : b ≤ L := hbL_lt.le
    have hLpos : 0 < L := lt_of_lt_of_le (ha.trans_le hab) hbL
    have hLw1 : 1 ≤ L * w := by
      calc (1 : ℝ) = (1 / w) * w := (one_div_mul_cancel hw.ne').symm
        _ ≤ L * w := mul_le_mul_of_nonneg_right hLw_ge hw.le
    have haL : 0 < a / L := div_pos ha hLpos
    have habL : a / L ≤ b / L := div_le_div_of_nonneg_right hab hLpos.le
    have hbL1_lt : b / L < 1 := (div_lt_one hLpos).mpr hbL_lt
    have hbL1 : b / L ≤ 1 := hbL1_lt.le
    let S : Finset ℕ := (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ))
    have hint_term : ∀ ℓ ∈ S,
        Integrable (fun ω ↦ if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)
          then (1 : ℝ) else 0) P := fun ℓ _ ↦
      Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
        ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo))
        measurable_const measurable_const)) 1 (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
    have hsum_int : (∑ ℓ ∈ S,
          P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)}) =
        ∫ ω, (∑ ℓ ∈ S, if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)
          then (1 : ℝ) else 0) ∂P := by
      rw [integral_finsetSum S hint_term]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have heq_ind : (fun ω ↦ if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)
          then (1 : ℝ) else 0) =
          ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo (a / L) (b / L)).indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      have hset_eq : ({ω | ℓ ≤ G ℓ ω} ∩ c ℓ ⁻¹' Set.Ioo (a / L) (b / L)) =
          {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)} := by ext ω; rfl
      rw [heq_ind, integral_indicator
        ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo)),
        setIntegral_const, smul_eq_mul, mul_one, hset_eq]
    rw [hsum_int, expected_rescaled_rect_eq_integral hc_meas hG_meas hc_law hG_cond
      hf_meas hf_nn uniformMeasure_zero_one_eq_withDensity hLpos hwz hLw1 haL habL hbL1]
    have hcongr_f : (∫ x in (a / L)..(b / L),
          ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x * f x) =
        ∫ x in (a / L)..(b / L),
          ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x := by
      rw [intervalIntegral.integral_of_le habL, intervalIntegral.integral_of_le habL]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Set.mem_Ioc] at hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨haL.trans hx.1, lt_of_le_of_lt hx.2 hbL1_lt⟩
      simp [f, hx01]
    rw [hcongr_f]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun x : ℝ ↦ ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x)
      (a := a) (b := b) hLpos.ne'
    rw [smul_eq_mul] at hcomp
    calc (∫ x in (a / L)..(b / L),
          ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x)
        = L⁻¹ * (L * ∫ x in (a / L)..(b / L),
            ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x) := by
          rw [inv_mul_cancel_left₀ hLpos.ne']
      _ = L⁻¹ * ∫ x in a..b,
            ((1 - x / L) ^ (⌈L * w⌉₊ - 1) - (1 - x / L) ^ ⌊L * z⌋₊) / (x / L) := by
          rw [hcomp]
      _ = ∫ x in a..b,
            L⁻¹ * (((1 - x / L) ^ (⌈L * w⌉₊ - 1) - (1 - x / L) ^ ⌊L * z⌋₊) / (x / L)) := by
          rw [← intervalIntegral.integral_const_mul]
      _ = ∫ y in a..b, F L y := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp only [F]
          field_simp [hLpos.ne']
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ 2 / a) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun L ↦ (by fun_prop : Measurable (F L)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (max (1 / w) (b + 1))] with L hL
    have hbL : b ≤ L := (by linarith : b ≤ b + 1).trans ((le_max_right _ _).trans hL)
    have hLpos : 0 < L := lt_of_lt_of_le (ha.trans_le hab) hbL
    refine ae_of_all _ fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab] at hy
    have hy_pos : 0 < y := ha.trans hy.1
    have hy_nn : 0 ≤ y / L := div_nonneg hy_pos.le hLpos.le
    have hy_le1 : y / L ≤ 1 := (div_le_one hLpos).mpr (hy.2.trans hbL)
    have hpow1 : |1 - y / L| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hp1 : |(1 - y / L) ^ (⌈L * w⌉₊ - 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hpow1
    have hp2 : |(1 - y / L) ^ ⌊L * z⌋₊| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hpow1
    have hnum : |(1 - y / L) ^ (⌈L * w⌉₊ - 1) - (1 - y / L) ^ ⌊L * z⌋₊| ≤ 2 := by
      calc |(1 - y / L) ^ (⌈L * w⌉₊ - 1) - (1 - y / L) ^ ⌊L * z⌋₊|
          ≤ |(1 - y / L) ^ (⌈L * w⌉₊ - 1)| + |(1 - y / L) ^ ⌊L * z⌋₊| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hp1 hp2
        _ = 2 := by norm_num
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy_pos]
    exact div_le_div₀ (by norm_num) hnum ha hy.1.le
  · refine ae_of_all _ fun y hy ↦ ?_
    rw [Set.uIoc_of_le hab] at hy
    have hy_pos : 0 < y := ha.trans hy.1
    have h1 : Tendsto (fun L : ℝ ↦ (1 + (-y) / L) ^ (⌈L * w⌉₊ - 1)) atTop
        (𝓝 (Real.exp (w * (-y)))) :=
      tendsto_one_add_div_rpow_nat tendsto_const_nhds (tendsto_natCeil_sub_one_div hw)
        tendsto_id
    have h2 : Tendsto (fun L : ℝ ↦ (1 + (-y) / L) ^ ⌊L * z⌋₊) atTop
        (𝓝 (Real.exp (z * (-y)))) :=
      tendsto_one_add_div_rpow_nat tendsto_const_nhds
        (tendsto_natFloor_div (hw.le.trans hwz.le)) tendsto_id
    have hsub : Tendsto (fun L : ℝ ↦ F L y) atTop
        (𝓝 ((Real.exp (w * (-y)) - Real.exp (z * (-y))) / y)) := by
      have hcongr : (fun L : ℝ ↦ F L y) =
          fun L : ℝ ↦ ((1 + (-y) / L) ^ (⌈L * w⌉₊ - 1) - (1 + (-y) / L) ^ ⌊L * z⌋₊) / y := by
        ext L; simp [F, sub_eq_add_neg, neg_div]
      rw [hcongr]
      exact (h1.sub h2).div_const y
    simpa [mul_neg] using hsub

private lemma probReal_uniform_marker_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ}
    (hc_meas : ∀ k, Measurable (c k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (k : ℕ) :
    P.real {ω | c k ω ∈ Set.Ioo (0 : ℝ) (δ / L)} ≤ δ / L := by
  have hpre : {ω | c k ω ∈ Set.Ioo (0 : ℝ) (δ / L)} = c k ⁻¹' Set.Ioo (0 : ℝ) (δ / L) := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (hc_meas k) measurableSet_Ioo,
    (hc_law k).map_eq, TauCeti.Probability.uniformMeasure_apply]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hinter : Set.Ioo (0 : ℝ) (δ / L) ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) (δ / L) :=
    fun x hx ↦ ⟨hx.1.1, hx.1.2.le⟩
  calc (volume (Set.Ioo (0 : ℝ) (δ / L) ∩ Set.Ioc (0 : ℝ) 1)).toReal
      ≤ (volume (Set.Ioc (0 : ℝ) (δ / L))).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono hinter)
    _ = δ / L := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (div_nonneg hδ hL.le)]

private lemma probReal_uniform_marker_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ}
    (hc_meas : ∀ k, Measurable (c k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (k : ℕ) (x : ℝ) :
    P.real {ω | c k ω = x} = 0 := by
  have hpre : {ω | c k ω = x} = c k ⁻¹' {x} := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (hc_meas k) (measurableSet_singleton x),
    (hc_law k).map_eq, TauCeti.Probability.uniformMeasure_apply]
  have hle : volume ({x} ∩ Set.Ioc (0 : ℝ) 1) ≤ volume ({x} : Set ℝ) :=
    measure_mono Set.inter_subset_left
  rw [Real.volume_singleton, nonpos_iff_eq_zero] at hle
  simp [hle]

/-- Expected rectangle count convergence in the uniform $(0, 1)$ regime (`main.tex` lines
268–285): for $0 < w < z$ and $0 \le a \le b$,
$$\lim_{L \to \infty} \sum_{L w \le \ell \le L z} \mathbb{P}(G_\ell \ge \ell,\, L c_\ell \in (a, b))
= \int_a^b \int_w^z e^{-sy}\,ds\,dy.$$ -/
theorem tendsto_uniform_rect_expected_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {w z a b : ℝ} (hw : 0 < w) (hwz : w < z) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (a / L) (b / L)}) atTop
      (𝓝 (∫ y in a..b, ∫ s in w..z, Real.exp (-(s * y)))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hab with rfl | hb_pos
    · simp
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hz1_pos : 0 < z + 1 := by linarith
      let δ : ℝ := min (b / 2) (ε / (4 * (z + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos hb_pos) (div_pos hε (mul_pos (by norm_num) hz1_pos))
      have hδ_b : δ ≤ b / 2 := min_le_left _ _
      have hδ_lt_b : δ < b := lt_of_le_of_lt hδ_b (half_lt_self hb_pos)
      have hδ_ε : δ ≤ ε / (4 * (z + 1)) := min_le_right _ _
      have hlim_pos := tendsto_uniform_rect_expected_count_pos hc_meas hG_meas hc_law hG_cond
        hw hwz hδ_pos hδ_lt_b.le
      have hcongr_int : (∫ y in δ..b, (Real.exp (-(w * y)) - Real.exp (-(z * y))) / y) =
          ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y)) := by
        rw [intervalIntegral.integral_of_le hδ_lt_b.le, intervalIntegral.integral_of_le hδ_lt_b.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
          (integral_exp_neg_mul_eq (hδ_pos.trans hy.1)).symm
      rw [hcongr_int] at hlim_pos
      have hint_cont : Continuous (fun y : ℝ ↦ ∫ s in w..z, Real.exp (-(s * y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (y : ℝ) (s : ℝ) ↦ Real.exp (-(s * y)))
          (Real.continuous_exp.comp (continuous_snd.mul continuous_fst).neg) w z
      have hint_split : (∫ y in (0 : ℝ)..b, ∫ s in w..z, Real.exp (-(s * y))) =
          (∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))) +
            ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable 0 δ) (hint_cont.intervalIntegrable δ b)).symm
      have htail_int : |∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))| ≤ ε / 4 := by
        have hnn : 0 ≤ ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y)) :=
          intervalIntegral.integral_nonneg hδ_pos.le fun y _ ↦
            intervalIntegral.integral_nonneg hwz.le fun s _ ↦ (Real.exp_pos _).le
        have hsub_le : (∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))) ≤
            ∫ _y in (0 : ℝ)..δ, (z - w) := by
          refine intervalIntegral.integral_mono_on hδ_pos.le
            (hint_cont.intervalIntegrable 0 δ) intervalIntegrable_const fun y hy ↦ ?_
          have hinner : (∫ s in w..z, Real.exp (-(s * y))) ≤ ∫ _s in w..z, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hwz.le
              ((Real.continuous_exp.comp
                (continuous_id.mul continuous_const).neg).intervalIntegrable w z)
              intervalIntegrable_const fun s hs ↦
                Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                  (mul_nonneg (hw.le.trans hs.1) hy.1))
          simpa [hwz.le] using hinner
        have hconst : (∫ _y in (0 : ℝ)..δ, (z - w)) = δ * (z - w) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        rw [abs_of_nonneg hnn]
        calc (∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y)))
            ≤ δ * (z - w) := hsub_le.trans_eq hconst
          _ ≤ δ * (z + 1) := by gcongr; linarith
          _ ≤ (ε / (4 * (z + 1))) * (z + 1) := by gcongr
          _ = ε / 4 := by field_simp [hz1_pos.ne']
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        Metric.tendsto_nhds.mp hlim_pos (ε / 4) (by positivity)] with L hL1 hL_ev
      have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
      rw [Real.dist_eq] at hL_ev ⊢
      let S : Finset ℕ := (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ))
      have hsplit_sum :
          (∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 / L) (b / L)}) =
          (∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) +
            ∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)} := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hA_meas : MeasurableSet
            {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} :=
          (measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo)
        have hB_meas : MeasurableSet
            {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)} :=
          (measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo)
        have hC_meas : MeasurableSet {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω = δ / L} :=
          (measurableSet_le measurable_const (hG_meas ℓ)).inter
            ((hc_meas ℓ) (measurableSet_singleton (δ / L)))
        have hdisj_AB : Disjoint
            {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}
            {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)} :=
          Set.disjoint_left.mpr fun ω h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
        have hdisj_ABC : Disjoint
            ({ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} ∪
              {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)})
            {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω = δ / L} := by
          rw [Set.disjoint_left]
          rintro ω (h1 | h2) h3
          · linarith [h1.2.2, h3.2]
          · linarith [h2.2.1, h3.2]
        have hunion : {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 / L) (b / L)} =
            ({ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} ∪
              {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) ∪
              {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω = δ / L} := by
          ext ω
          simp only [zero_div, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioo]
          constructor
          · rintro ⟨hG, h0, hb'⟩
            rcases lt_trichotomy (c ℓ ω) (δ / L) with hlt | heq | hgt
            · exact Or.inl (Or.inl ⟨hG, h0, hlt⟩)
            · exact Or.inr ⟨hG, heq⟩
            · exact Or.inl (Or.inr ⟨hG, hgt, hb'⟩)
          · rintro ((⟨hG, h0, hlt⟩ | ⟨hG, hgt, hb'⟩) | ⟨hG, heq⟩)
            · exact ⟨hG, h0, hlt.trans (div_lt_div_of_pos_right hδ_lt_b hLpos)⟩
            · exact ⟨hG, (div_pos hδ_pos hLpos).trans hgt, hb'⟩
            · exact ⟨hG, heq ▸ div_pos hδ_pos hLpos,
                heq ▸ div_lt_div_of_pos_right hδ_lt_b hLpos⟩
        have hC_zero : P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω = δ / L} = 0 := by
          refine le_antisymm ?_ measureReal_nonneg
          have hsubC : {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω = δ / L} ⊆ {ω | c ℓ ω = δ / L} :=
            fun _ h ↦ h.2
          exact (measureReal_mono hsubC).trans_eq
            (probReal_uniform_marker_eq_zero hc_meas hc_law ℓ (δ / L))
        rw [hunion, measureReal_union hdisj_ABC hC_meas, hC_zero, add_zero,
          measureReal_union hdisj_AB hB_meas]
      have hsmall_sum :
          ∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} ≤ ε / 2 := by
        calc ∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}
            ≤ ∑ ℓ ∈ S, P.real {ω | c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} :=
              Finset.sum_le_sum fun ℓ _ ↦ measureReal_mono (fun ω h ↦ h.2)
          _ ≤ ∑ _ℓ ∈ S, (δ / L) := Finset.sum_le_sum fun ℓ _ ↦
              probReal_uniform_marker_le hc_meas hc_law hLpos hδ_pos.le ℓ
          _ = (S.card : ℝ) * (δ / L) := by simp
          _ ≤ ((⌊L * z⌋₊ + 1 : ℕ) : ℝ) * (δ / L) := by
              gcongr
              exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          _ ≤ (L * z + 1) * (δ / L) := by
              gcongr
              rw [Nat.cast_add, Nat.cast_one]
              linarith [Nat.floor_le (mul_nonneg hLpos.le (hw.trans hwz).le)]
          _ = δ * z + δ / L := by field_simp [hLpos.ne']
          _ ≤ δ * z + δ := by gcongr; exact div_le_self hδ_pos.le hL1
          _ = δ * (z + 1) := by ring
          _ ≤ (ε / (4 * (z + 1))) * (z + 1) := by gcongr
          _ = ε / 4 := by field_simp [hz1_pos.ne']
          _ ≤ ε / 2 := by linarith
      have hsmall_nn :
          0 ≤ ∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rw [hsplit_sum, hint_split]
      have htri := abs_add_le
        ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) -
          ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y)))
        ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
          ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y)))
      have hsub_eq :
          ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) +
            ∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
          ((∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))) +
            ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y))) =
          ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) -
            ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))) +
          ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
            ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y))) := by ring
      rw [hsub_eq]
      calc |((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) -
              ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))) +
            ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
              ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y)))|
          ≤ |(∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) -
              ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))| +
            |(∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
              ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y))| := htri
        _ ≤ ((∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) +
              |∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))|) +
            |(∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (δ / L) (b / L)}) -
              ∫ y in δ..b, ∫ s in w..z, Real.exp (-(s * y))| := by
              gcongr
              calc |∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)} -
                      ∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))|
                  ≤ |∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}| +
                    |∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))| := abs_sub _ _
                _ = (∑ ℓ ∈ S, P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (0 : ℝ) (δ / L)}) +
                    |∫ y in (0 : ℝ)..δ, ∫ s in w..z, Real.exp (-(s * y))| := by
                    rw [abs_of_nonneg hsmall_nn]
        _ < (ε / 2 + ε / 4) + ε / 4 := by linarith
        _ = ε := by ring
  · have hlim := tendsto_uniform_rect_expected_count_pos hc_meas hG_meas hc_law hG_cond
      hw hwz ha_pos hab
    have hcongr_int : (∫ y in a..b, (Real.exp (-(w * y)) - Real.exp (-(z * y))) / y) =
        ∫ y in a..b, ∫ s in w..z, Real.exp (-(s * y)) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
        (integral_exp_neg_mul_eq (ha_pos.trans hy.1)).symm
    rwa [hcongr_int] at hlim

/-- Horizontal slices `p.2 = c` have zero `uniformIntensityMeasure`. -/
theorem uniformIntensityMeasure_slice_eq_zero (c : ℝ) :
    uniformIntensityMeasure {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = c} = 0 := by
  by_cases hc : 0 ≤ c
  · let c0 : ℝ≥0 := ⟨c, hc⟩
    have heq : {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = c} = Set.univ ×ˢ ({c0} : Set ℝ≥0) := by
      ext ⟨s, y⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, Set.mem_singleton_iff.mpr (Subtype.ext h)⟩,
        fun ⟨_, hy⟩ ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp hy)⟩
    rw [heq, uniformIntensityMeasure_def,
      withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton c0))]
    have hprod0 : (TauCeti.nnvolume.prod TauCeti.nnvolume)
        (Set.univ ×ˢ ({c0} : Set ℝ≥0)) = 0 := by
      rw [Measure.prod_prod, measure_singleton, mul_zero]
    exact setLIntegral_measure_zero _ _ hprod0
  · have hemp : {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = c} = ∅ := by
      ext ⟨s, y⟩
      exact ⟨fun h ↦ hc (h ▸ y.2), False.elim⟩
    rw [hemp, measure_empty]

/-- Intensity measure upper bound for `uniformIntensityMeasure` on strips
`{p | u ≤ p.1 ∧ p.1 ≤ v ∧ p.2 ≤ Y}` (`0 ≤ u ≤ v`, `0 ≤ Y`). -/
theorem uniformIntensityMeasure_strip_le {u v Y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hY : 0 ≤ Y) :
    uniformIntensityMeasure
        {p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ (p.2 : ℝ) ≤ Y} ≤
      ENNReal.ofReal ((v - u) * Y) := by
  let E : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ (p.2 : ℝ) ≤ Y}
  have hE_split : E =
      ({p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ v}) ∩
        {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ Y} := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic)
  rw [uniformIntensityMeasure_def, withDensity_apply _ hE_meas]
  let u0 : ℝ≥0 := ⟨u, hu⟩
  let v0 : ℝ≥0 := ⟨v, hu.trans huv⟩
  let Y0 : ℝ≥0 := ⟨Y, hY⟩
  calc ∫⁻ p in E, ENNReal.ofReal (Real.exp (-((p.1 : ℝ) * (p.2 : ℝ))))
        ∂(TauCeti.nnvolume.prod TauCeti.nnvolume)
      ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂(TauCeti.nnvolume.prod TauCeti.nnvolume) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun p _ ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.1.2 p.2.2))))
    _ = (TauCeti.nnvolume.prod TauCeti.nnvolume) E := by rw [setLIntegral_const, one_mul]
    _ = TauCeti.nnvolume (Set.Icc u0 v0) * TauCeti.nnvolume (Set.Iic Y0) := by
        have heq : E = Set.Icc u0 v0 ×ˢ Set.Iic Y0 := by
          ext ⟨s, y⟩
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨Subtype.coe_le_coe.mp h1, Subtype.coe_le_coe.mp h2⟩,
              Subtype.coe_le_coe.mp h3⟩,
            fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨Subtype.coe_le_coe.mpr h1, Subtype.coe_le_coe.mpr h2,
              Subtype.coe_le_coe.mpr h3⟩⟩
        rw [heq, Measure.prod_prod]
    _ = ENNReal.ofReal ((v - u) * Y) := by
        rw [TauCeti.nnvolume_Icc, TauCeti.nnvolume_Iic, ← ENNReal.coe_mul,
          ← ENNReal.ofReal_coe_nnreal]
        congr 1
        rw [NNReal.coe_mul, NNReal.coe_sub (show u0 ≤ v0 from huv)]
        rfl

private lemma uniformIntensityMeasure_real_rect_Ioo {w z a b : ℝ}
    (hw : 0 ≤ w) (hwz : w ≤ z) (ha : 0 ≤ a) (hab : a ≤ b) :
    uniformIntensityMeasure.real
        {p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b} =
      ∫ y in a..b, ∫ s in w..z, Real.exp (-(s * y)) := by
  let E_open : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b}
  let E_closed : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b}
  have hsub : E_open ⊆ E_closed := fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have hdiff_sub : E_closed \ E_open ⊆
      {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = a} ∪ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = b} := by
    rintro ⟨s, y⟩ ⟨⟨hsw, hsz, hya, hyb⟩, hnot⟩
    by_cases ha_eq : (y : ℝ) = a
    · exact Or.inl ha_eq
    · have hya_lt : a < (y : ℝ) := lt_of_le_of_ne hya (Ne.symm ha_eq)
      by_cases hyb_eq : (y : ℝ) = b
      · exact Or.inr hyb_eq
      · exact False.elim (hnot ⟨hsw, hsz, hya_lt, lt_of_le_of_ne hyb hyb_eq⟩)
  have hdiff_zero : uniformIntensityMeasure (E_closed \ E_open) = 0 := by
    refine le_antisymm ?_ bot_le
    calc uniformIntensityMeasure (E_closed \ E_open)
        ≤ uniformIntensityMeasure
            ({p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = a} ∪ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = b}) :=
          measure_mono hdiff_sub
      _ ≤ uniformIntensityMeasure {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = a} +
            uniformIntensityMeasure {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = b} :=
          measure_union_le _ _
      _ = 0 := by
          rw [uniformIntensityMeasure_slice_eq_zero a, uniformIntensityMeasure_slice_eq_zero b,
            add_zero]
  have hE_open_split : E_open =
      ({p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ z}) ∩
        ({p : ℝ≥0 × ℝ≥0 | a < (p.2 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) < b}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_open_meas : MeasurableSet E_open := by
    rw [hE_open_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      (((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ioi).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iio))
  have hE_closed_split : E_closed =
      ({p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ z}) ∩
        ({p : ℝ≥0 × ℝ≥0 | a ≤ (p.2 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ b}) := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hE_closed_meas : MeasurableSet E_closed := by
    rw [hE_closed_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      (((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic))
  have hmeas_eq : uniformIntensityMeasure.real E_open = uniformIntensityMeasure.real E_closed := by
    have hunion : E_closed = E_open ∪ (E_closed \ E_open) := (Set.union_sdiff_cancel hsub).symm
    rw [Measure.real, Measure.real]
    conv_rhs => rw [hunion, measure_union disjoint_sdiff_self_right
      (hE_closed_meas.diff hE_open_meas), hdiff_zero, add_zero]
  rw [hmeas_eq]
  change ((TauCeti.nnvolume.prod TauCeti.nnvolume).withDensity
      (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)))))).real
      {p : ℝ≥0 × ℝ≥0 | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b} =
    ∫ y in a..b, ∫ s in w..z, Real.exp (-(s * y))
  exact nnvolume_prod_nnvolume_real_rect (g := fun s y : ℝ ↦ Real.exp (-(s * y))) hw hwz ha hab
    (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg)
    (fun _ _ _ _ ↦ (Real.exp_pos _).le)

/-- **Theorem 5 (Uniform $(0, 1)$, finite-dimensional rectangle Laplace transforms)** (`main.tex`
lines 224–288): for disjoint closed time intervals $[w_j, z_j] \subset (0, \infty)$ and disjoint
open spatial intervals $(a_k, b_k) \subset (0, \infty)$, the joint Laplace transform of rectangle
counts of `uniformRescaledPointMeasure` converges to
$$\exp\!\left(-\sum_{j,k} (1 - e^{-t_{j,k}}) \int_{a_k}^{b_k} \int_{w_j}^{z_j}
e^{-sy}\,ds\,dy\right).$$ -/
theorem tendsto_uniform_laplace_rects
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {m n : ℕ} {w z : Fin m → ℝ}
    (hw : ∀ j, 0 < w j) (hwz : ∀ j, w j < z j)
    (hI_disj : Pairwise (Disjoint on fun j ↦ Set.Icc (w j) (z j)))
    {a b : Fin n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a k < b k)
    (hJ_disj : Pairwise (Disjoint on fun k ↦ Set.Ioo (a k) (b k)))
    {t : Fin m → Fin n → ℝ} (ht : ∀ j k, 0 ≤ t j k) :
    Tendsto (fun L : ℝ ↦ ∫ ω, Real.exp (- ∑ j : Fin m, ∑ k : Fin n,
      t j k * (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)).real
        {p : ℝ≥0 × ℝ≥0 | w j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z j ∧
          a k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b k}) ∂P)
      atTop
      (𝓝 (Real.exp (- ∑ j : Fin m, ∑ k : Fin n, (1 - Real.exp (-t j k)) *
        uniformIntensityMeasure.real
          {p : ℝ≥0 × ℝ≥0 | w j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z j ∧
            a k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b k}))) := by
  let u : ℝ → Fin n → ℝ := fun L k ↦ a k / L
  let v : ℝ → Fin n → ℝ := fun L k ↦ b k / L
  have huv_disj : ∀ᶠ L : ℝ in atTop,
      Pairwise (Disjoint on fun k : Fin n ↦ Set.Ioo (u L k) (v L k)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL k₁ k₂ hk
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hmem₁ : L * x ∈ Set.Ioo (a k₁) (b k₁) := by
      rw [Set.mem_Ioo] at hx₁ ⊢
      exact ⟨(div_lt_iff₀' hL).mp hx₁.1, (lt_div_iff₀' hL).mp hx₁.2⟩
    have hmem₂ : L * x ∈ Set.Ioo (a k₂) (b k₂) := by
      rw [Set.mem_Ioo] at hx₂ ⊢
      exact ⟨(div_lt_iff₀' hL).mp hx₂.1, (lt_div_iff₀' hL).mp hx₂.2⟩
    exact Set.disjoint_left.mp (hJ_disj hk) hmem₁ hmem₂
  let Mlen : ℝ := ∑ k : Fin n, (b k - a k)
  let ε : ℝ → ℝ := fun L ↦ Mlen / L
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprob_le : ∀ᶠ L : ℝ in atTop, ∀ ℓ : ℕ,
      ∑ k : Fin n, P.real {ω | c ℓ ω ∈ Set.Ioo (u L k) (v L k)} ≤ ε L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL ℓ
    calc ∑ k : Fin n, P.real {ω | c ℓ ω ∈ Set.Ioo (a k / L) (b k / L)}
        ≤ ∑ k : Fin n, (b k - a k) / L := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hpre : {ω | c ℓ ω ∈ Set.Ioo (a k / L) (b k / L)} =
              c ℓ ⁻¹' Set.Ioo (a k / L) (b k / L) := rfl
          rw [Measure.real, hpre, ← Measure.map_apply (hc_meas ℓ) measurableSet_Ioo,
            (hc_law ℓ).map_eq, TauCeti.Probability.uniformMeasure_apply]
          simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
          have hinter : Set.Ioo (a k / L) (b k / L) ∩ Set.Ioc (0 : ℝ) 1 ⊆
              Set.Ioc (a k / L) (b k / L) := fun _ hx ↦ ⟨hx.1.1, hx.1.2.le⟩
          calc (volume (Set.Ioo (a k / L) (b k / L) ∩ Set.Ioc (0 : ℝ) 1)).toReal
              ≤ (volume (Set.Ioc (a k / L) (b k / L))).toReal :=
                ENNReal.toReal_mono (by simp) (measure_mono hinter)
            _ = (b k - a k) / L := by
                rw [Real.volume_Ioc, ← sub_div,
                  ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (hab k).le) hL.le)]
      _ = Mlen / L := by rw [← Finset.sum_div]
  let lam : Fin m → Fin n → ℝ := fun j k ↦
    uniformIntensityMeasure.real
      {p : ℝ≥0 × ℝ≥0 | w j ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z j ∧
        a k < (p.2 : ℝ) ∧ (p.2 : ℝ) < b k}
  have hcount_lim : ∀ j k, Tendsto (fun L : ℝ ↦
      ∑ ℓ ∈ (Finset.range (⌊L * z j⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w j ≤ (ℓ : ℝ)),
        P.real {ω | ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L k) (v L k)}) atTop (𝓝 (lam j k)) := by
    intro j k
    dsimp only [lam, u, v]
    rw [uniformIntensityMeasure_real_rect_Ioo (hw j).le (hwz j).le (ha k) (hab k).le]
    exact tendsto_uniform_rect_expected_count hc_meas hG_meas hc_law hG_cond
      (hw j) (hwz j) (ha k) (hab k).le
  have hbase := tendsto_rect_laplace_of_expected_count hc_meas hG_meas hindep hw hwz hI_disj
    huv_disj ht hcount_lim hε_lim hprob_le
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  congr 1
  ext ω
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  let Q : ℝ≥0 → Prop := fun y ↦ a k < (y : ℝ) ∧ (y : ℝ) < b k
  have hQ_meas : MeasurableSet {y : ℝ≥0 | Q y} :=
    (NNReal.continuous_coe.measurable measurableSet_Ioo :
      MeasurableSet (Subtype.val ⁻¹' Set.Ioo (a k) (b k)))
  have hrect := rescaledPointMeasure_real_rect c G hL (hw j).le (hwz j).le
    (fun L y ↦ Real.toNNReal (L * y))
    (fun _ ↦ continuous_real_toNNReal.measurable.comp (measurable_const.mul measurable_id))
    hQ_meas ω
  refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans hrect.symm
  have hiff : (ℓ ≤ G ℓ ω ∧ Q (Real.toNNReal (L * c ℓ ω))) ↔
      (ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo (u L k) (v L k)) := by
    dsimp only [Q, u, v]
    rw [Set.mem_Ioo, lt_div_iff₀' hL, div_lt_iff₀' hL]
    constructor
    · rintro ⟨hG, ha_lt, hb_lt⟩
      have hpos : 0 < L * c ℓ ω := by
        by_contra hle
        rw [Real.toNNReal_of_nonpos (not_lt.mp hle), NNReal.coe_zero] at ha_lt
        linarith [ha k]
      rw [Real.coe_toNNReal _ hpos.le] at ha_lt hb_lt
      exact ⟨hG, ha_lt, hb_lt⟩
    · rintro ⟨hG, ha_lt, hb_lt⟩
      have hpos : 0 < L * c ℓ ω := (ha k).trans_lt ha_lt
      rw [Real.coe_toNNReal _ hpos.le]
      exact ⟨hG, ha_lt, hb_lt⟩
  split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›

private lemma toMeasure_uniformRescaledPointMeasure_apply
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) {L : ℝ} (hL : 0 < L) (ω : Ω)
    {E : Set (ℝ≥0 × ℝ≥0)} (hE : MeasurableSet E) :
    (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E =
      ∑' k : ℕ, if k ≤ G k ω then
        E.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (Real.toNNReal ((k : ℝ) / L), Real.toNNReal (L * c k ω)) else 0 := by
  have hmap : Measurable (fun p : ℕ × ℝ ↦
      (Real.toNNReal ((p.1 : ℝ) / L), Real.toNNReal (L * p.2))) := by
    fun_prop
  rw [toMeasure_uniformRescaledPointMeasure_of_pos c G hL ω, Measure.map_apply hmap hE,
    limitPointMeasure_apply c G ω (hmap hE)]
  rfl

/-- Expected mass bound for `uniformRescaledPointMeasure` over any strip
`[u, v] × [0, Y]` (`0 ≤ u ≤ v`, `0 ≤ Y`) when `0 < L`. -/
theorem uniformRescaledPointMeasure_strip_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {L : ℝ} (hL : 0 < L) {u v Y : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hY : 0 ≤ Y) :
    (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0))
        {p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ (p.2 : ℝ) ≤ Y} ∂P) ≤
      ENNReal.ofReal ((v - u) * Y + Y / L) := by
  let E : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ (p.2 : ℝ) ≤ Y}
  have hE_split : E =
      ({p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ)} ∩ {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ v}) ∩
        {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) ≤ Y} := by
    ext ⟨s, y⟩
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_split]
    exact (((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
      ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
      ((NNReal.continuous_coe.measurable.comp measurable_snd) measurableSet_Iic)
  let S : Finset ℕ := (Finset.range (⌊L * v⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * u ≤ (ℓ : ℝ))
  let B : ℕ → Set Ω := fun ℓ ↦ {ω' | ℓ ≤ G ℓ ω' ∧ L * c ℓ ω' ≤ Y}
  have hB : ∀ ℓ, MeasurableSet (B ℓ) := fun ℓ ↦
    (measurableSet_le measurable_const (hG_meas ℓ)).inter
      ((measurable_const.mul (hc_meas ℓ)) measurableSet_Iic)
  have hpt : ∀ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E ≤
      ∑ ℓ ∈ S, (B ℓ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [toMeasure_uniformRescaledPointMeasure_apply c G hL ω hE_meas]
    have hvanish : ∀ ℓ ∉ S,
        (if ℓ ≤ G ℓ ω then
          E.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (Real.toNNReal ((ℓ : ℝ) / L), Real.toNNReal (L * c ℓ ω)) else 0) = 0 := by
      intro ℓ hℓ
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hℓ
      split_ifs
      · refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        change u ≤ (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ∧
          (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ≤ v ∧
          (Real.toNNReal (L * c ℓ ω) : ℝ) ≤ Y at hm
        rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg ℓ) hL.le)] at hm
        have h1 : L * u ≤ (ℓ : ℝ) := by linarith [(le_div_iff₀ hL).mp hm.1]
        have h2 : ℓ < ⌊L * v⌋₊ + 1 :=
          Nat.lt_succ_iff.mpr ((div_le_iff_le_natFloor hL (hu.trans huv)).mp hm.2.1)
        linarith [hℓ h2, h1]
      · rfl
    rw [tsum_eq_sum hvanish]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    by_cases hcond : ω ∈ B ℓ
    · rw [Set.indicator_of_mem hcond]
      split_ifs
      · exact Set.indicator_le (fun _ _ ↦ le_rfl) _
      · exact zero_le_one
    · rw [Set.indicator_of_notMem hcond]
      split_ifs with hℓG
      · have hnot_le : ¬(L * c ℓ ω ≤ Y) := fun h ↦ hcond ⟨hℓG, h⟩
        have hpos : 0 < L * c ℓ ω := hY.trans_lt (not_le.mp hnot_le)
        refine (Set.indicator_of_notMem (fun hm ↦ ?_) _).le
        change u ≤ (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ∧
          (Real.toNNReal ((ℓ : ℝ) / L) : ℝ) ≤ v ∧
          (Real.toNNReal (L * c ℓ ω) : ℝ) ≤ Y at hm
        rw [Real.coe_toNNReal _ hpos.le] at hm
        exact hnot_le hm.2.2
      · exact le_rfl
  have hcard_le : (S.card : ℝ) ≤ L * (v - u) + 1 := by
    have hv_nn : 0 ≤ v := hu.trans huv
    have hsub : S ⊆ Finset.Ico ⌈L * u⌉₊ (⌊L * v⌋₊ + 1) := by
      intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_range] at hℓ
      exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hℓ.2, hℓ.1⟩
    calc (S.card : ℝ)
        ≤ ((Finset.Ico ⌈L * u⌉₊ (⌊L * v⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ L * (v - u) + 1 := by
          rw [Nat.card_Ico]
          by_cases hle : ⌈L * u⌉₊ ≤ ⌊L * v⌋₊ + 1
          · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
            linarith [Nat.floor_le (mul_nonneg hL.le hv_nn), Nat.le_ceil (L * u)]
          · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]
            have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
            positivity
  calc (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0)) E ∂P)
      ≤ ∫⁻ ω, (∑ ℓ ∈ S, (B ℓ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
        lintegral_mono hpt
    _ = ∑ ℓ ∈ S, P (B ℓ) := by
        rw [lintegral_finsetSum S fun ℓ _ ↦ measurable_const.indicator (hB ℓ)]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [lintegral_indicator (hB ℓ), setLIntegral_const, one_mul]
    _ ≤ ∑ _ℓ ∈ S, ENNReal.ofReal (Y / L) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hpre : B ℓ ⊆ c ℓ ⁻¹' Set.Iic (Y / L) :=
          fun ω h ↦ (le_div_iff₀' hL).mpr h.2
        calc P (B ℓ)
            ≤ P (c ℓ ⁻¹' Set.Iic (Y / L)) := measure_mono hpre
          _ = TauCeti.Probability.uniformMeasure 0 1 (Set.Iic (Y / L)) := by
              rw [← Measure.map_apply (hc_meas ℓ) measurableSet_Iic, (hc_law ℓ).map_eq]
          _ ≤ ENNReal.ofReal (Y / L) := by
              rw [TauCeti.Probability.uniformMeasure_apply]
              simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
              have hinter : Set.Iic (Y / L) ∩ Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc (0 : ℝ) (Y / L) :=
                fun x hx ↦ ⟨hx.2.1, hx.1⟩
              calc volume (Set.Iic (Y / L) ∩ Set.Ioc (0 : ℝ) 1)
                  ≤ volume (Set.Ioc (0 : ℝ) (Y / L)) := measure_mono hinter
                _ = ENNReal.ofReal (Y / L) := by rw [Real.volume_Ioc, sub_zero]
    _ ≤ ENNReal.ofReal ((v - u) * Y + Y / L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hnat : ((S.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) := by simp
        rw [hnat, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right hcard_le (div_nonneg hY hL.le)
        have hid : (L * (v - u) + 1) * (Y / L) = (v - u) * Y + Y / L := by
          field_simp [hL.ne']
        linarith

/-- Expected mass bound for `uniformRescaledPointMeasure` over any compact box
`[0, v₀] × [0, y₀]` (`0 ≤ v₀`, `0 ≤ y₀`) when `1 ≤ L` and `y₀ ≤ L`. -/
theorem uniformRescaledPointMeasure_box_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {L v₀ y₀ : ℝ} (hL1 : 1 ≤ L) (hv₀ : 0 ≤ v₀) (hy₀ : 0 ≤ y₀) (hy₀L : y₀ ≤ L) :
    (∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0))
        {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ v₀ ∧ (p.2 : ℝ) ≤ y₀} ∂P) ≤
      ENNReal.ofReal (1 + v₀ * y₀) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hsub : {p : ℝ≥0 × ℝ≥0 | (p.1 : ℝ) ≤ v₀ ∧ (p.2 : ℝ) ≤ y₀} ⊆
      {p : ℝ≥0 × ℝ≥0 | (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v₀ ∧ (p.2 : ℝ) ≤ y₀} :=
    fun p hp ↦ ⟨p.1.2, hp.1, hp.2⟩
  have h1 := (lintegral_mono fun ω ↦ measure_mono hsub).trans
    (uniformRescaledPointMeasure_strip_lintegral_le hc_meas hG_meas hc_law hL le_rfl hv₀ hy₀)
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdiv1 : y₀ / L ≤ 1 := (div_le_one hL).mpr hy₀L
  linarith

/-- Expected mass of `uniformRescaledPointMeasure` on any horizontal line `p.2 = y₀` vanishes
for `0 < L`. -/
theorem uniformRescaledPointMeasure_slice_lintegral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) (TauCeti.Probability.uniformMeasure 0 1) P)
    {L : ℝ} (hL : 0 < L) (y₀ : ℝ) :
    ∫⁻ ω, (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0))
      {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = y₀} ∂P = 0 := by
  have hslice_meas : MeasurableSet {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = y₀} :=
    (NNReal.continuous_coe.measurable.comp measurable_snd) (measurableSet_singleton y₀)
  have hfn_meas : Measurable (fun ω ↦
      (uniformRescaledPointMeasure c G L ω : Measure (ℝ≥0 × ℝ≥0))
        {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = y₀}) :=
    (Measure.measurable_coe hslice_meas).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp
        (measurable_uniformRescaledPointMeasure hc_meas hG_meas L))
  rw [lintegral_eq_zero_iff' hfn_meas.aemeasurable]
  by_cases hy₀ : 0 ≤ y₀
  · have hae_zero : ∀ᵐ ω ∂P, ∀ k : ℕ, c k ω ≠ y₀ / L := ae_all_iff.mpr fun k ↦ by
      have hprob0 : P {ω | c k ω = y₀ / L} = 0 := by
        have hr := probReal_uniform_marker_eq_zero hc_meas hc_law k (y₀ / L)
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
        exact hr.resolve_right (measure_ne_top P _)
      rw [ae_iff]
      simpa using hprob0
    have hae_pos : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < c k ω := ae_all_iff.mpr fun k ↦ by
      have hprob0 : P {ω | c k ω ≤ 0} = 0 := by
        have hpre : {ω | c k ω ≤ 0} = c k ⁻¹' Set.Iic (0 : ℝ) := rfl
        have h1 : P (c k ⁻¹' Set.Iic (0 : ℝ)) = 0 := by
          rw [← Measure.map_apply (hc_meas k) measurableSet_Iic, (hc_law k).map_eq,
            TauCeti.Probability.uniformMeasure_apply]
          simp [(Set.Iic_disjoint_Ioc le_rfl).inter_eq]
        exact hpre ▸ h1
      rw [ae_iff]
      simpa only [not_lt] using hprob0
    filter_upwards [hae_zero, hae_pos] with ω hω hpos
    rw [toMeasure_uniformRescaledPointMeasure_apply c G hL ω hslice_meas]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    split_ifs
    · refine Set.indicator_of_notMem (fun hm ↦ hω k ?_) _
      change (Real.toNNReal (L * c k ω) : ℝ) = y₀ at hm
      have hcpos : 0 < L * c k ω := mul_pos hL (hpos k)
      rw [Real.coe_toNNReal _ hcpos.le] at hm
      exact (eq_div_iff hL.ne').mpr ((mul_comm _ _).trans hm)
    · rfl
  · refine ae_of_all _ fun ω ↦ ?_
    have hemp : {p : ℝ≥0 × ℝ≥0 | (p.2 : ℝ) = y₀} = ∅ := by
      ext ⟨s, y⟩
      exact ⟨fun h ↦ hy₀ (h ▸ y.2), False.elim⟩
    simp [hemp]

end Papers.arxiv_2307_09940
