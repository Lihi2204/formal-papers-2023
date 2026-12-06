/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Arianna Estefanía
   López-Ramírez, Luis Urquiza-Aguiar, and Diana Pamela Moya Osorio, "Novel Expressions for the
   Outage Probability and Diversity Gains in Fluid Antenna System", arXiv:2309.08441 (v1),
   https://arxiv.org/abs/2309.08441. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08441.MGCOutage

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# Inter-Branch Correlation Counterexamples (`arXiv:2309.08441v1`)

This module proves Discrepancy 3's counterexamples for `README.md#formalization-notes`: under a
correlated Nakagami-`1` 2-port joint measure `fasBranchPortMeasure 2 1 1 (1 / 2)` (correlation
`ρ² = 1 / 2 ∈ (0, 1)`), both 1-port branch marginals equal `fasBranchPortMeasure 1 1 1 0`, yet
without the inter-branch independence assumption of Appendix A (`Main.tex:419–423`), both the
origin CDF equivalence (`Eq. (9)`) and the high-SNR outage approximation fail.

## Main declarations

* `Papers.arxiv_2309_08441.correlatedBranches_marginal_eq`: exact marginal law verification for
  both branches under `fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2)`.
* `Papers.arxiv_2309_08441.correlatedBranches_not_isEquivalent_mgcApproxCDF`: failure of the
  Stage-2 origin CDF equivalence (`Eq. (9)`) without inter-branch independence.
* `Papers.arxiv_2309_08441.correlatedBranches_not_isEquivalent_mgcApproxOP`: failure of the
  high-SNR MGC outage equivalence (`Proposition 1`, `Eq. (9)`) without inter-branch independence.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval BigOperators Asymptotics

namespace Papers.arxiv_2309_08441

/-! ### Discrepancy 3 counterexample: inter-branch correlation (`Main.tex:247,256–277,419–423`) -/

private instance instIsProbabilityMeasure_fasSingleCondMeasure_local {K : ℕ} (hK : 0 < K)
    (m : ℝ) (Ω μSq : Fin K → ℝ) (k : Fin K) (r : ℝ) :
    IsProbabilityMeasure (fasSingleCondMeasure hK m Ω μSq k r) := by
  rw [fasSingleCondMeasure_def]
  split_ifs with hm hk
  · infer_instance
  · have hm2 : 0 ≤ 2 * m := by linarith
    have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
        (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hm2 _
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_id).aemeasurable).mpr inferInstance
  · infer_instance

private instance instIsProbabilityMeasure_fasCondPortMeasure_local {K : ℕ} (hK : 0 < K) (m : ℝ)
    (Ω μSq : Fin K → ℝ) (r : ℝ) :
    IsProbabilityMeasure (fasCondPortMeasure hK m Ω μSq r) := by
  rw [fasCondPortMeasure_def]
  infer_instance

private lemma measurable_fasCondPortMeasure_local {K : ℕ} (hK : 0 < K) (m : ℝ)
    (Ω μSq : Fin K → ℝ) :
    Measurable (fasCondPortMeasure hK m Ω μSq) := by
  have heq : fasCondPortMeasure hK m Ω μSq =
      fun r : ℝ ↦ (ProbabilityMeasure.pi fun k : Fin K ↦
        ⟨fasSingleCondMeasure hK m Ω μSq k r, inferInstance⟩).toMeasure := by
    ext1 r
    simp [ProbabilityMeasure.pi, fasCondPortMeasure_def]
  rw [heq]
  refine TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure _ fun k ↦ ?_
  refine Measurable.subtype_mk ?_
  have hsingle : ∀ k : Fin K, fasSingleCondMeasure hK m Ω μSq k = fun r : ℝ ↦
      if 0 < m then
        if k = ⟨0, hK⟩ then Measure.dirac (r ^ 2)
        else (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
          (Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))))).map
          (fun y : ℝ ↦ ((Ω k) ^ 2 * (1 - μSq k) / (2 * m)) * y)
      else Measure.dirac 0 := fun k ↦ by ext1 r; rw [fasSingleCondMeasure_def]
  rw [hsingle k]
  split_ifs with hm hk
  · exact Measure.measurable_dirac.comp (measurable_id.pow_const 2)
  · have hncp : Measurable fun r : ℝ ↦
        Real.toNNReal (2 * m * μSq k * r ^ 2 / ((Ω ⟨0, hK⟩) ^ 2 * (1 - μSq k))) :=
      measurable_real_toNNReal.comp
        (((measurable_const.mul (measurable_id.pow_const 2))).div_const _)
    exact (Measure.measurable_map _ (measurable_const.mul measurable_id)).comp
      (TauCeti.Probability.measurable_noncentralChiSquaredMeasure.comp
        (measurable_const.prodMk hncp))
  · exact measurable_const

private lemma fasBranchPortMeasure_one_map_eval_zero :
    (fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0)).map (fun u : Fin 1 → ℝ ↦ u 0) =
      ProbabilityTheory.gammaMeasure 1 1 := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, fasBranchPortMeasure_def,
    dite_eq_left one_pos, ite_eq_left ⟨one_pos, one_pos⟩,
    Measure.bind_apply ((measurable_pi_apply 0) hs)
      (measurable_fasCondPortMeasure_local one_pos 1 _ _).aemeasurable]
  have hmap_dirac : ∀ r : ℝ,
      fasCondPortMeasure one_pos 1 (fun _ ↦ 1) (fun _ ↦ 0) r
        ((fun u : Fin 1 → ℝ ↦ u 0) ⁻¹' s) = s.indicator 1 (r ^ 2) := fun r ↦ by
    rw [← Measure.map_apply (measurable_pi_apply 0) hs, fasCondPortMeasure_def]
    have hev := (MeasureTheory.measurePreserving_eval
      (fun k : Fin 1 ↦ fasSingleCondMeasure one_pos 1 (fun _ ↦ 1) (fun _ ↦ 0) k r) 0).map_eq
    have hz : (0 : Fin 1) = ⟨0, one_pos⟩ := rfl
    rw [hev, fasSingleCondMeasure_def, ite_eq_left one_pos, ite_eq_left hz,
      Measure.dirac_apply' _ hs]
  simp_rw [hmap_dirac]
  have hsq : TauCeti.Probability.nakagamiMeasure 1 ((1 : ℝ) ^ 2) =
      TauCeti.Probability.nakagamiMeasure 1 1 := by simp
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [hsq]
  change ∫⁻ r : ℝ, s.indicator 1 ((fun x : ℝ ↦ x ^ 2) r)
      ∂TauCeti.Probability.nakagamiMeasure 1 1 = ProbabilityTheory.gammaMeasure 1 1 s
  have hl := lintegral_map (μ := TauCeti.Probability.nakagamiMeasure 1 1)
    (Measurable.indicator measurable_const hs : Measurable (s.indicator (1 : ℝ → ENNReal)))
    hsq_meas
  rw [← hl, TauCeti.Probability.nakagamiMeasure_map_sq one_pos one_pos, div_one,
    lintegral_indicator hs]
  simp

private lemma correlated_branch_zero_map_eval_zero :
    (fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        (fun ω : Fin 2 → ℝ ↦ ω 0) =
      ProbabilityTheory.gammaMeasure 1 1 := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, fasBranchPortMeasure_def,
    dite_eq_left (by norm_num : 0 < 2), ite_eq_left ⟨one_pos, one_pos⟩,
    Measure.bind_apply ((measurable_pi_apply 0) hs)
      (measurable_fasCondPortMeasure_local (by norm_num : 0 < 2) 1 _ _).aemeasurable]
  have hmap_dirac : ∀ r : ℝ,
      fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) r
        ((fun ω : Fin 2 → ℝ ↦ ω 0) ⁻¹' s) = s.indicator 1 (r ^ 2) := fun r ↦ by
    rw [← Measure.map_apply (measurable_pi_apply 0) hs, fasCondPortMeasure_def]
    have hev := (MeasureTheory.measurePreserving_eval
      (fun k : Fin 2 ↦ fasSingleCondMeasure (by norm_num : 0 < 2) 1
        (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) k r) 0).map_eq
    have hz : (0 : Fin 2) = ⟨0, by norm_num⟩ := rfl
    rw [hev, fasSingleCondMeasure_def, ite_eq_left one_pos, ite_eq_left hz,
      Measure.dirac_apply' _ hs]
  simp_rw [hmap_dirac]
  have hsq : TauCeti.Probability.nakagamiMeasure 1 ((1 : ℝ) ^ 2) =
      TauCeti.Probability.nakagamiMeasure 1 1 := by simp
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [hsq]
  change ∫⁻ r : ℝ, s.indicator 1 ((fun x : ℝ ↦ x ^ 2) r)
      ∂TauCeti.Probability.nakagamiMeasure 1 1 = ProbabilityTheory.gammaMeasure 1 1 s
  have hl := lintegral_map (μ := TauCeti.Probability.nakagamiMeasure 1 1)
    (Measurable.indicator measurable_const hs : Measurable (s.indicator (1 : ℝ → ENNReal)))
    hsq_meas
  rw [← hl, TauCeti.Probability.nakagamiMeasure_map_sq one_pos one_pos, div_one,
    lintegral_indicator hs]
  simp

private lemma lintegral_exp_neg_mul_pow_div_factorial_gammaMeasure (n : ℕ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)
        ∂ProbabilityTheory.gammaMeasure 1 1 =
      ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) := by
  have hg1 : ProbabilityTheory.gammaMeasure 1 1 =
      volume.withDensity (ProbabilityTheory.gammaPDF 1 1) := rfl
  have hmeas_f : Measurable fun u : ℝ ↦
      ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) :=
    (((Real.continuous_exp.comp continuous_neg).measurable.mul
      (measurable_id.pow_const n)).div_const _).ennreal_ofReal
  rw [hg1, lintegral_withDensity_eq_lintegral_mul _
    (TauCeti.Probability.measurable_gammaPDF 1 1) hmeas_f]
  simp_rw [Pi.mul_apply]
  have hintegrand : (fun u : ℝ ↦ ProbabilityTheory.gammaPDF 1 1 u *
        ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)) =
      fun u : ℝ ↦ ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
        ProbabilityTheory.gammaPDF (↑(n + 1)) 2 u := by
    ext u
    by_cases hu : 0 ≤ u
    · have hpdf1 : ProbabilityTheory.gammaPDFReal 1 1 u = Real.exp (-u) := by
        simp [TauCeti.Probability.gammaPDFReal_of_nonneg hu]
      have hpdf2 : ProbabilityTheory.gammaPDFReal (↑(n + 1)) 2 u =
          2 ^ (n + 1) / n.factorial * u ^ n * Real.exp (-(2 * u)) := by
        rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega) hu, Nat.add_sub_cancel]
      have hmul : ProbabilityTheory.gammaPDFReal 1 1 u *
            (Real.exp (-u) * u ^ n / n.factorial) =
          (1 / (2 : ℝ) ^ (n + 1)) * ProbabilityTheory.gammaPDFReal (↑(n + 1)) 2 u := by
        rw [hpdf1, hpdf2]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
        have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        have hexp : Real.exp (-u) * Real.exp (-u) = Real.exp (-(2 * u)) := by
          rw [← Real.exp_add]
          ring_nf
        calc Real.exp (-u) * (Real.exp (-u) * u ^ n / n.factorial)
            = (Real.exp (-u) * Real.exp (-u)) * u ^ n / n.factorial := by ring
          _ = Real.exp (-(2 * u)) * u ^ n / n.factorial := by rw [hexp]
          _ = (1 / (2 : ℝ) ^ (n + 1)) *
              (2 ^ (n + 1) / n.factorial * u ^ n * Real.exp (-(2 * u))) := by
              field_simp [hfac, h2]
      rw [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDF,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gammaPDFReal_nonneg one_pos one_pos u),
        ← ENNReal.ofReal_mul (by positivity), hmul]
    · have hneg : u < 0 := not_le.mp hu
      simp [ProbabilityTheory.gammaPDF_of_neg hneg]
  rw [hintegrand, lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _),
    ProbabilityTheory.lintegral_gammaPDF_eq_one (by positivity) (by norm_num), mul_one]

private lemma fasSingleCond_branch_one_Iic (r x : ℝ) :
    fasSingleCondMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) 1 r
        (Iic x) =
      TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
        (Iic (4 * x)) := by
  have hne : (1 : Fin 2) ≠ ⟨0, by norm_num⟩ := by decide
  rw [fasSingleCondMeasure_def, ite_eq_left one_pos, ite_eq_right hne]
  have hscale : (1 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) / (2 * 1) = (1 / 4 : ℝ) := by norm_num
  have hncp : 2 * 1 * (1 / 2 : ℝ) * r ^ 2 / ((1 : ℝ) ^ 2 * (1 - 1 / 2)) = 2 * r ^ 2 := by ring
  have hmul2 : (2 : ℝ) * 1 = 2 := by norm_num
  have hmeas : Measurable (fun y : ℝ ↦ (1 / 4 : ℝ) * y) := measurable_const.mul measurable_id
  rw [hscale, hncp, hmul2, Measure.map_apply hmeas measurableSet_Iic]
  congr 1
  ext y
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

private lemma correlated_branch_one_map_eval_one :
    (fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        (fun ω : Fin 2 → ℝ ↦ ω 1) =
      ProbabilityTheory.gammaMeasure 1 1 := by
  let P := fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))
  have : IsProbabilityMeasure (P.map (fun ω : Fin 2 → ℝ ↦ ω 1)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 1).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure one_pos one_pos
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  have hmap_Iic : ∀ r : ℝ,
      fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) r
        ((fun ω : Fin 2 → ℝ ↦ ω 1) ⁻¹' Iic x) =
      TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
        (Iic (4 * x)) := fun r ↦ by
    rw [← Measure.map_apply (measurable_pi_apply 1) measurableSet_Iic, fasCondPortMeasure_def]
    have hev := (MeasureTheory.measurePreserving_eval
      (fun k : Fin 2 ↦ fasSingleCondMeasure (by norm_num : 0 < 2) 1
        (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) k r) 1).map_eq
    rw [hev, fasSingleCond_branch_one_Iic r x]
  have hP_Iic : (P.map (fun ω : Fin 2 → ℝ ↦ ω 1)) (Iic x) =
      ∫⁻ r : ℝ, TauCeti.Probability.noncentralChiSquaredMeasure 2
        (Real.toNNReal (2 * r ^ 2)) (Iic (4 * x))
        ∂TauCeti.Probability.nakagamiMeasure 1 1 := by
    rw [Measure.map_apply (measurable_pi_apply 1) measurableSet_Iic]
    dsimp only [P]
    rw [fasBranchPortMeasure_def, dite_eq_left (by norm_num : 0 < 2),
      ite_eq_left ⟨one_pos, one_pos⟩,
      Measure.bind_apply ((measurable_pi_apply 1) measurableSet_Iic)
        (measurable_fasCondPortMeasure_local (by norm_num : 0 < 2) 1 _ _).aemeasurable]
    simpa only [one_pow] using lintegral_congr (fun r ↦ hmap_Iic r)
  by_cases hx : x ≤ 0
  · have hrhs : cdf (ProbabilityTheory.gammaMeasure 1 1) x = 0 := by
      rw [TauCeti.Probability.cdf_gammaMeasure_eq one_pos one_pos x, one_mul,
        TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ hx]
    have hzero_r : ∀ r : ℝ,
        TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
          (Iic (4 * x)) = 0 := fun r ↦ by
      let ν := TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
      have : IsProbabilityMeasure ν :=
        TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) _
      rw [← ProbabilityTheory.ofReal_cdf ν (4 * x)]
      rcases hx.lt_or_eq with hx_neg | rfl
      · rw [TauCeti.Probability.cdf_noncentralChiSquaredMeasure_of_neg _ (by linarith),
          ENNReal.ofReal_zero]
      · rw [mul_zero, TauCeti.Probability.cdf_noncentralChiSquaredMeasure_zero (by norm_num),
          ite_eq_right (by norm_num), ENNReal.ofReal_zero]
    have hzero : (P.map (fun ω : Fin 2 → ℝ ↦ ω 1)) (Iic x) = 0 := by
      rw [hP_Iic]
      simp_rw [hzero_r, lintegral_zero]
    rw [hrhs, cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero]
  · have hx_pos : 0 < x := not_le.mp hx
    have hterm_expr : ∀ r : ℝ,
        TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
          (Iic (4 * x)) =
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
          ENNReal.ofReal (TauCeti.regularizedGamma (1 + n) (2 * x)) := fun r ↦ by
      let ν := TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
      have : IsProbabilityMeasure ν :=
        TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) _
      rw [← ProbabilityTheory.ofReal_cdf ν (4 * x),
        TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq (by norm_num) _ (4 * x)]
      have harg_nn : ((Real.toNNReal (2 * r ^ 2) : ℝ) / 2) = r ^ 2 := by
        rw [Real.coe_toNNReal _ (by positivity)]
        ring
      have hsimp : (fun n : ℕ ↦
          (Real.exp (-(Real.toNNReal (2 * r ^ 2) : ℝ) / 2) *
              ((Real.toNNReal (2 * r ^ 2) : ℝ) / 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma ((2 + 2 * ↑n) / 2) (4 * x / 2)) =
          fun n : ℕ ↦ (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma (1 + n) (2 * x) := by
        ext n
        have hneg : -(Real.toNNReal (2 * r ^ 2) : ℝ) / 2 = -r ^ 2 := by
          rw [neg_div, harg_nn]
        have hdeg : ((2 : ℝ) + 2 * ↑n) / 2 = 1 + ↑n := by ring
        have hx2 : 4 * x / 2 = 2 * x := by ring
        rw [hneg, harg_nn, hdeg, hx2]
      rw [hsimp]
      have hnn : ∀ n : ℕ, 0 ≤ (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (1 + n) (2 * x) := fun n ↦
        mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg r) n))
          (Nat.cast_nonneg _)) (TauCeti.regularizedGamma_nonneg _ _)
      have hsum : Summable fun n : ℕ ↦ (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (1 + n) (2 * x) := by
        refine Summable.of_nonneg_of_le hnn (fun n ↦ ?_)
          ((Real.summable_pow_div_factorial (r ^ 2)).mul_left (Real.exp (-r ^ 2)))
        calc (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
              TauCeti.regularizedGamma (1 + n) (2 * x)
            ≤ (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) * 1 :=
              mul_le_mul_of_nonneg_left (TauCeti.regularizedGamma_le_one _ _)
                (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg r) n))
                  (Nat.cast_nonneg _))
          _ = Real.exp (-r ^ 2) * ((r ^ 2) ^ n / n.factorial) := by ring
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      refine tsum_congr fun n ↦ ENNReal.ofReal_mul (div_nonneg
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg r) n)) (Nat.cast_nonneg _))
    have hP_sum : (P.map (fun ω : Fin 2 → ℝ ↦ ω 1)) (Iic x) =
        ∑' n : ℕ, ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
          ENNReal.ofReal (TauCeti.regularizedGamma (1 + n) (2 * x)) := by
      rw [hP_Iic]
      simp_rw [hterm_expr]
      have hmeas_t : ∀ n : ℕ, Measurable fun r : ℝ ↦
          ENNReal.ofReal (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) *
            ENNReal.ofReal (TauCeti.regularizedGamma (1 + n) (2 * x)) := fun n ↦
        ((((Real.continuous_exp.comp ((continuous_pow 2).neg)).measurable.mul
          ((measurable_id.pow_const 2).pow_const n)).div_const _).ennreal_ofReal).mul
          measurable_const
      rw [lintegral_tsum (fun n ↦ (hmeas_t n).aemeasurable)]
      refine tsum_congr fun n ↦ ?_
      have hmeas_n : Measurable fun r : ℝ ↦
          ENNReal.ofReal (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial) :=
        (((Real.continuous_exp.comp ((continuous_pow 2).neg)).measurable.mul
          ((measurable_id.pow_const 2).pow_const n)).div_const _).ennreal_ofReal
      rw [lintegral_mul_const _ hmeas_n]
      have hmap_sq : (∫⁻ r : ℝ,
            ENNReal.ofReal (Real.exp (-r ^ 2) * (r ^ 2) ^ n / n.factorial)
            ∂TauCeti.Probability.nakagamiMeasure 1 1) =
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial)
            ∂ProbabilityTheory.gammaMeasure 1 1 := by
        have hsq := TauCeti.Probability.nakagamiMeasure_map_sq one_pos one_pos
        rw [div_one] at hsq
        have hmeas_u0 : Measurable fun u : ℝ ↦
            ENNReal.ofReal (Real.exp (-u) * u ^ n / n.factorial) :=
          (by fun_prop : Continuous fun u : ℝ ↦
            Real.exp (-u) * u ^ n / n.factorial).measurable.ennreal_ofReal
        have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
        rw [← hsq, lintegral_map hmeas_u0 hsq_meas]
      rw [hmap_sq, lintegral_exp_neg_mul_pow_div_factorial_gammaMeasure n]
    have hterm_int : ∀ n : ℕ,
        ENNReal.ofReal (1 / (2 : ℝ) ^ (n + 1)) *
            ENNReal.ofReal (TauCeti.regularizedGamma (1 + n) (2 * x)) =
          ∫⁻ u in Ioc (0 : ℝ) x,
            ENNReal.ofReal (u ^ n / n.factorial * Real.exp (-(2 * u))) := fun n ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hreg : (1 / (2 : ℝ) ^ (n + 1)) * TauCeti.regularizedGamma (1 + n) (2 * x) =
          ∫ u in (0 : ℝ)..x, u ^ n / n.factorial * Real.exp (-(2 * u)) := by
        rw [TauCeti.regularizedGamma_eq_div,
          TauCeti.lowerIncompleteGamma_eq_integral (by positivity),
          show (1 + (n : ℝ)) = (n : ℝ) + 1 by ring,
          Real.Gamma_nat_eq_factorial]
        have hexp_simpl : (fun t : ℝ ↦ t ^ ((n : ℝ) + 1 - 1) * Real.exp (-t)) =
            fun t : ℝ ↦ t ^ n * Real.exp (-t) := by
          ext t
          rw [add_sub_cancel_right, Real.rpow_natCast]
        rw [hexp_simpl]
        have hsub := intervalIntegral.integral_comp_mul_left
          (fun t : ℝ ↦ t ^ n * Real.exp (-t)) (a := 0) (b := x) (c := 2) (by norm_num)
        simp only [mul_zero, smul_eq_mul] at hsub
        have hpow_mul : ∀ u : ℝ, (2 * u) ^ n * Real.exp (-(2 * u)) =
            2 ^ n * (u ^ n * Real.exp (-(2 * u))) := fun u ↦ by
          rw [mul_pow]; ring
        simp_rw [hpow_mul, intervalIntegral.integral_const_mul] at hsub
        have hint_eq : ∫ t in (0 : ℝ)..(2 * x), t ^ n * Real.exp (-t) =
            2 ^ (n + 1) * ∫ u in (0 : ℝ)..x, u ^ n * Real.exp (-(2 * u)) := by
          calc ∫ t in (0 : ℝ)..(2 * x), t ^ n * Real.exp (-t)
              = 2 * ((2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(2 * x), t ^ n * Real.exp (-t)) := by ring
            _ = 2 * (2 ^ n * ∫ u in (0 : ℝ)..x, u ^ n * Real.exp (-(2 * u))) := by rw [← hsub]
            _ = 2 ^ (n + 1) * ∫ u in (0 : ℝ)..x, u ^ n * Real.exp (-(2 * u)) := by ring
        rw [hint_eq]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
        have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        rw [show 1 / (2 : ℝ) ^ (n + 1) * ((2 ^ (n + 1) * ∫ u in (0 : ℝ)..x,
              u ^ n * Real.exp (-(2 * u))) / n.factorial) =
            (n.factorial : ℝ)⁻¹ * ∫ u in (0 : ℝ)..x, u ^ n * Real.exp (-(2 * u)) by
              field_simp [hfac, h2],
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hreg, intervalIntegral.integral_of_le hx_pos.le]
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ n / n.factorial * Real.exp (-(2 * u)))
          (Icc 0 x) := by fun_prop
      have hint : IntegrableOn (fun u : ℝ ↦ u ^ n / n.factorial * Real.exp (-(2 * u)))
          (Ioc 0 x) :=
        (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hae_nn : ∀ᵐ u ∂(volume.restrict (Ioc 0 x)),
          0 ≤ u ^ n / n.factorial * Real.exp (-(2 * u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact mul_nonneg (div_nonneg (pow_nonneg hu.1.le n) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hae_nn)
    have hmeas_u : ∀ n : ℕ, Measurable fun u : ℝ ↦
        ENNReal.ofReal (u ^ n / n.factorial * Real.exp (-(2 * u))) := fun n ↦
      (by fun_prop : Continuous fun u : ℝ ↦
        u ^ n / n.factorial * Real.exp (-(2 * u))).measurable.ennreal_ofReal
    have hae_sum : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) x)),
        (∑' n : ℕ, ENNReal.ofReal (u ^ n / n.factorial * Real.exp (-(2 * u)))) =
          ENNReal.ofReal (Real.exp (-u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnn : ∀ n : ℕ, 0 ≤ u ^ n / n.factorial * Real.exp (-(2 * u)) := fun n ↦
        mul_nonneg (div_nonneg (pow_nonneg hu.1.le n) (Nat.cast_nonneg _)) (Real.exp_pos _).le
      have hsum : Summable fun n : ℕ ↦ u ^ n / n.factorial * Real.exp (-(2 * u)) :=
        (Real.summable_pow_div_factorial u).mul_right _
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_right]
      have hexp_u : (∑' n : ℕ, u ^ n / (n.factorial : ℝ)) = Real.exp u := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        refine tsum_congr fun n ↦ ?_
        rw [smul_eq_mul, inv_mul_eq_div]
      rw [hexp_u, ← Real.exp_add]
      congr 2
      ring
    have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioc 0 x) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hae_exp : ∀ᵐ u ∂(volume.restrict (Ioc 0 x)), 0 ≤ Real.exp (-u) :=
      ae_of_all _ fun u ↦ (Real.exp_pos _).le
    have hftc : ∫ u in (0 : ℝ)..x, Real.exp (-u) = 1 - Real.exp (-x) := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) x,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u := fun u _ ↦
        ((((hasDerivAt_id u).neg).exp).neg).congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x)]
      simp [sub_eq_add_neg, add_comm]
    have hP_val : (P.map (fun ω : Fin 2 → ℝ ↦ ω 1)) (Iic x) =
        ENNReal.ofReal (1 - Real.exp (-x)) := by
      rw [hP_sum]
      simp_rw [hterm_int]
      rw [← lintegral_tsum (fun n ↦ (hmeas_u n).aemeasurable), lintegral_congr_ae hae_sum,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_exp hae_exp,
        ← intervalIntegral.integral_of_le hx_pos.le, hftc]
    rw [cdf_eq_real, measureReal_def, hP_val, TauCeti.Probability.cdf_gammaMeasure_eq one_pos
      one_pos x, one_mul, TauCeti.regularizedGamma_one hx_pos.le, ENNReal.toReal_ofReal]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_pos.le)]

/-- Marginal verification for Discrepancy 3: under the correlated 2-port Nakagami-`1` measure
`P = fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2)` (correlation `ρ² = 1 / 2`), both
1-port sub-FAS branches `g j ω _ = ω j` have exact marginal law
`fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0)`. -/
theorem correlatedBranches_marginal_eq (j : Fin 2) :
    (fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        (fun (ω : Fin 2 → ℝ) (_ : Fin 1) ↦ ω j) =
      fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hmeas_emb : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hmap_eval : ∀ μ : Measure (Fin 1 → ℝ),
      μ = (μ.map (fun u : Fin 1 → ℝ ↦ u 0)).map (fun (x : ℝ) (_ : Fin 1) ↦ x) := fun μ ↦ by
    rw [Measure.map_map hmeas_emb (measurable_pi_apply 0)]
    have hcomp : (fun (x : ℝ) (_ : Fin 1) ↦ x) ∘ (fun u : Fin 1 → ℝ ↦ u 0) = id := by
      ext u k
      fin_cases k
      rfl
    rw [hcomp, Measure.map_id]
  rw [hmap_eval (fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0)),
    fasBranchPortMeasure_one_map_eval_zero]
  have hcomp_j : (fun (ω : Fin 2 → ℝ) (_ : Fin 1) ↦ ω j) =
      (fun (x : ℝ) (_ : Fin 1) ↦ x) ∘ (fun ω : Fin 2 → ℝ ↦ ω j) := rfl
  rw [hcomp_j, ← Measure.map_map hmeas_emb (measurable_pi_apply j)]
  fin_cases j
  · simpa using congrArg (Measure.map fun (x : ℝ) (_ : Fin 1) ↦ x)
      correlated_branch_zero_map_eval_zero
  · simpa using congrArg (Measure.map fun (x : ℝ) (_ : Fin 1) ↦ x)
      correlated_branch_one_map_eval_one

private lemma correlatedBranches_cdf_lower {x : ℝ} (hx : 0 < x) :
    Real.exp (-2 * x) * x ^ 2 ≤
      cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) x := by
  let P := fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))
  let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun j ω _ ↦ ω j
  have hmeas_gain : Measurable fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k) := by
    have hsimp : (fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k)) =
        fun ω ↦ |ω 0| + |ω 1| := by
      ext ω
      simp [mgcFasGain_def, Fin.sum_univ_two, mgcBranchGain_def, fasGain_def, g]
    rw [hsimp]
    exact (continuous_abs.measurable.comp (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 0)).add
      (continuous_abs.measurable.comp (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 1))
  have : IsProbabilityMeasure (P.map fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_gain.aemeasurable).mpr inferInstance
  let low : ℝ → ℝ := fun r ↦
    Real.exp (-r ^ 2) * Real.exp (-(2 * (x - r ^ 2))) * (2 * (x - r ^ 2))
  have hcond_low : ∀ r ∈ Ioo 0 (Real.sqrt x),
      ENNReal.ofReal (low r) ≤
        fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) r
          ((fun ω ↦ mgcFasGain (fun j k ↦ g j ω k)) ⁻¹' Iic x) := by
    intro r hr
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def]
    have hr_pos : 0 < r := hr.1
    have hr2_lt : r ^ 2 < x := by
      calc r ^ 2 < (Real.sqrt x) ^ 2 := pow_lt_pow_left₀ hr.2 hr_pos.le (by norm_num)
        _ = x := Real.sq_sqrt hx.le
    let S : Fin 2 → Set ℝ := fun i ↦ if i = 0 then {r ^ 2} else Icc 0 (x - r ^ 2)
    have hS_sub : Set.pi Set.univ S ⊆
        (fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k)) ⁻¹' Iic x := by
      intro ω hω
      simp only [mem_univ_pi, S] at hω
      have h0 : ω 0 = r ^ 2 := by simpa using hω 0
      have h1 : 0 ≤ ω 1 ∧ ω 1 ≤ x - r ^ 2 := by simpa using hω 1
      have hgain : mgcFasGain (fun j k ↦ g j ω k) = |ω 0| + |ω 1| := by
        simp [mgcFasGain_def, Fin.sum_univ_two, mgcBranchGain_def, fasGain_def, g]
      change mgcFasGain (fun j k ↦ g j ω k) ≤ x
      rw [hgain, h0, abs_of_nonneg (sq_nonneg r), abs_of_nonneg h1.1]
      linarith [h1.2]
    have hmono : (fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1)
          (fun _ ↦ (1 / 2 : ℝ)) r).real (Set.pi Set.univ S) ≤
        (fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) r).real
          ((fun ω ↦ mgcFasGain (fun j k ↦ g j ω k)) ⁻¹' Iic x) :=
      measureReal_mono hS_sub
    have hpi_eval : (fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1)
          (fun _ ↦ (1 / 2 : ℝ)) r).real (Set.pi Set.univ S) =
        1 - Real.marcumQReal 1 (Real.sqrt (2 * r ^ 2)) (Real.sqrt (4 * (x - r ^ 2))) := by
      rw [fasCondPortMeasure_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        Fin.prod_univ_two]
      have h0_val : (fasSingleCondMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1)
          (fun _ ↦ (1 / 2 : ℝ)) 0 r (S 0)).toReal = 1 := by
        have hz : (0 : Fin 2) = ⟨0, by norm_num⟩ := rfl
        have hS0 : S 0 = {r ^ 2} := by simp [S]
        rw [hS0, fasSingleCondMeasure_def, ite_eq_left one_pos, ite_eq_left hz,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      have h1_val : (fasSingleCondMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1)
          (fun _ ↦ (1 / 2 : ℝ)) 1 r (S 1)).toReal =
          1 - Real.marcumQReal 1 (Real.sqrt (2 * r ^ 2)) (Real.sqrt (4 * (x - r ^ 2))) := by
        have hS1 : S 1 = Icc 0 (x - r ^ 2) := by simp [S]
        let ν := TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * r ^ 2))
        have : IsProbabilityMeasure ν :=
          TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) _
        have hae_nn : Icc (0 : ℝ) (x - r ^ 2) =ᵐ[fasSingleCondMeasure (by norm_num : 0 < 2) 1
            (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) 1 r] Iic (x - r ^ 2) := by
          have hsupp : ∀ᵐ y ∂(fasSingleCondMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1)
              (fun _ ↦ (1 / 2 : ℝ)) 1 r), 0 ≤ y := by
            have hne : (1 : Fin 2) ≠ ⟨0, by norm_num⟩ := by decide
            have hscale : (1 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) / (2 * 1) = (1 / 4 : ℝ) := by norm_num
            have hncp : 2 * 1 * (1 / 2 : ℝ) * r ^ 2 / ((1 : ℝ) ^ 2 * (1 - 1 / 2)) =
                2 * r ^ 2 := by ring
            have hmul2 : (2 : ℝ) * 1 = 2 := by norm_num
            have hmeas : Measurable (fun y : ℝ ↦ (1 / 4 : ℝ) * y) := by fun_prop
            rw [fasSingleCondMeasure_def, ite_eq_left one_pos, ite_eq_right hne,
              hscale, hncp, hmul2]
            change ∀ᵐ y ∂(Measure.map (fun y : ℝ ↦ (1 / 4 : ℝ) * y) ν), 0 ≤ y
            rw [ae_map_iff hmeas.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
            filter_upwards [TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure 2
              (Real.toNNReal (2 * r ^ 2))] with y hy
            exact mul_nonneg (by norm_num) hy
          filter_upwards [hsupp] with z hz
          exact ⟨fun (h : z ∈ Icc 0 (x - r ^ 2)) ↦ h.2,
            fun (h : z ∈ Iic (x - r ^ 2)) ↦ ⟨hz, h⟩⟩
        rw [hS1, ← measureReal_def, measureReal_congr hae_nn, measureReal_def,
          fasSingleCond_branch_one_Iic r (x - r ^ 2), ← measureReal_def, ← cdf_eq_real]
        have hb_pos : 0 < Real.sqrt (4 * (x - r ^ 2)) := Real.sqrt_pos.mpr (by linarith)
        have hmul2 : (2 : ℝ) * 1 = 2 := by norm_num
        rw [Real.marcumQReal_def, ite_eq_left one_pos, ite_eq_right (not_le.mpr hb_pos),
          sub_sub_cancel, hmul2, Real.sq_sqrt (by nlinarith [sq_nonneg r]),
          Real.sq_sqrt (by linarith [hr2_lt])]
      rw [h0_val, h1_val, one_mul]
    have hmarcum := Real.exp_mul_rpow_le_one_sub_marcumQReal one_pos
      (Real.sqrt (2 * r ^ 2)) (Real.sqrt_nonneg (4 * (x - r ^ 2)))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith [hr2_lt]),
      show 2 * r ^ 2 / 2 = r ^ 2 by ring,
      show 4 * (x - r ^ 2) / 2 = 2 * (x - r ^ 2) by ring,
      Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at hmarcum
    exact hmarcum.trans (hpi_eval ▸ hmono)
  have hmap_eq : (P.map fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k)) (Iic x) =
      ∫⁻ r : ℝ, fasCondPortMeasure (by norm_num : 0 < 2) 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) r
        ((fun ω ↦ mgcFasGain (fun j k ↦ g j ω k)) ⁻¹' Iic x)
        ∂TauCeti.Probability.nakagamiMeasure 1 1 := by
    rw [Measure.map_apply hmeas_gain measurableSet_Iic]
    dsimp only [P]
    rw [fasBranchPortMeasure_def, dite_eq_left (by norm_num : 0 < 2),
      ite_eq_left ⟨one_pos, one_pos⟩,
      Measure.bind_apply (hmeas_gain measurableSet_Iic)
        (measurable_fasCondPortMeasure_local (by norm_num : 0 < 2) 1 _ _).aemeasurable]
    simp only [one_pow]
  have hle_ind : ∫⁻ r : ℝ, (Ioo 0 (Real.sqrt x)).indicator
        (fun r ↦ ENNReal.ofReal (low r)) r ∂TauCeti.Probability.nakagamiMeasure 1 1 ≤
      (P.map fun ω : Fin 2 → ℝ ↦ mgcFasGain (fun j k ↦ g j ω k)) (Iic x) := by
    rw [hmap_eq]
    refine lintegral_mono fun r ↦ ?_
    by_cases hr : r ∈ Ioo 0 (Real.sqrt x)
    · rw [indicator_of_mem hr]
      exact hcond_low r hr
    · rw [indicator_of_notMem hr]
      exact bot_le
  have hmeas_ind : Measurable fun r : ℝ ↦
      (Ioo 0 (Real.sqrt x)).indicator (fun r ↦ ENNReal.ofReal (low r)) r := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    have hcont : Continuous low := by unfold low; fun_prop
    exact hcont.measurable.ennreal_ofReal
  have hlow_eval : ∫⁻ r : ℝ, (Ioo 0 (Real.sqrt x)).indicator
        (fun r ↦ ENNReal.ofReal (low r)) r ∂TauCeti.Probability.nakagamiMeasure 1 1 =
      ENNReal.ofReal (Real.exp (-2 * x) * x ^ 2) := by
    rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_nakagamiPDF 1 1)
        hmeas_ind]
    simp_rw [Pi.mul_apply]
    have hint_eq : (fun r : ℝ ↦ TauCeti.Probability.nakagamiPDF 1 1 r *
          (Ioo 0 (Real.sqrt x)).indicator (fun r ↦ ENNReal.ofReal (low r)) r) =
        (Ioo 0 (Real.sqrt x)).indicator
          (fun r ↦ ENNReal.ofReal (4 * Real.exp (-2 * x) * (r * (x - r ^ 2)))) := by
      ext r
      by_cases hr : r ∈ Ioo 0 (Real.sqrt x)
      · rw [indicator_of_mem hr, indicator_of_mem hr,
          TauCeti.Probability.nakagamiPDF_eq_ofReal,
          ← ENNReal.ofReal_mul (TauCeti.Probability.nakagamiPDFReal_nonneg 1 1 r)]
        congr 1
        rw [TauCeti.Probability.nakagamiPDFReal_of_pos one_pos one_pos hr.1]
        dsimp only [low]
        have hrpow : r ^ (2 * (1 : ℝ) - 1) = r := by norm_num
        have hexp_cancel : Real.exp (-(1 / 1 * r ^ 2)) *
            (Real.exp (-r ^ 2) * Real.exp (-(2 * (x - r ^ 2)))) = Real.exp (-2 * x) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        calc 2 * (1 / 1) ^ (1 : ℝ) / Real.Gamma 1 * r ^ (2 * (1 : ℝ) - 1) *
              Real.exp (-(1 / 1 * r ^ 2)) *
              (Real.exp (-r ^ 2) * Real.exp (-(2 * (x - r ^ 2))) * (2 * (x - r ^ 2)))
            = (2 * r) * (Real.exp (-(1 / 1 * r ^ 2)) *
                (Real.exp (-r ^ 2) * Real.exp (-(2 * (x - r ^ 2))))) * (2 * (x - r ^ 2)) := by
                rw [hrpow]; simp [Real.Gamma_one]; ring
          _ = (2 * r) * Real.exp (-2 * x) * (2 * (x - r ^ 2)) := by rw [hexp_cancel]
          _ = 4 * Real.exp (-2 * x) * (r * (x - r ^ 2)) := by ring
      · simp [indicator_of_notMem hr]
    rw [hint_eq, lintegral_indicator measurableSet_Ioo,
      setLIntegral_congr Ioo_ae_eq_Ioc]
    have hint_poly : IntegrableOn (fun r : ℝ ↦ 4 * Real.exp (-2 * x) * (r * (x - r ^ 2)))
        (Ioc 0 (Real.sqrt x)) :=
      (by fun_prop : Continuous fun r : ℝ ↦
        4 * Real.exp (-2 * x) * (r * (x - r ^ 2))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hae_poly : ∀ᵐ r ∂(volume.restrict (Ioc 0 (Real.sqrt x))),
        0 ≤ 4 * Real.exp (-2 * x) * (r * (x - r ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr2 : r ^ 2 ≤ x := by
        calc r ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hr.1.le hr.2 2
          _ = x := Real.sq_sqrt hx.le
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (mul_nonneg hr.1.le (sub_nonneg.mpr hr2))
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_poly hae_poly,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg x)]
    have hftc : ∫ r in (0 : ℝ)..Real.sqrt x, 4 * Real.exp (-2 * x) * (r * (x - r ^ 2)) =
        Real.exp (-2 * x) * x ^ 2 := by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) (Real.sqrt x),
          HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * x) * (2 * t ^ 2 * x - t ^ 4))
            (4 * Real.exp (-2 * x) * (r * (x - r ^ 2))) r := fun r _ ↦ by
        have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * x - t ^ 4) (4 * (r * (x - r ^ 2))) r := by
          have hd1 := ((hasDerivAt_pow 2 r).const_mul 2).mul_const x
          have hd2 := hasDerivAt_pow 4 r
          convert hd1.sub hd2 using 1
          ring
        convert hpoly.const_mul (Real.exp (-2 * x)) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun r : ℝ ↦
          4 * Real.exp (-2 * x) * (r * (x - r ^ 2))).intervalIntegrable 0 (Real.sqrt x))]
      have hsq4 : (Real.sqrt x) ^ 4 = x ^ 2 := by
        calc (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 := by ring
          _ = x ^ 2 := by rw [Real.sq_sqrt hx.le]
      simp [Real.sq_sqrt hx.le, hsq4]
      ring
    rw [hftc]
  rw [hlow_eval] at hle_ind
  rw [cdf_eq_real, measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact hle_ind

private lemma correlatedBranches_mgcApproxCDF_upper {x : ℝ} (hx : 0 < x) :
    0 < mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x ∧
      mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x ≤ x ^ 2 / 2 := by
  have hm : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hΩ : ∀ (_ : Fin 2) (_ : Fin 1), (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have hμ1 : ∀ (_ : Fin 2) (_ : Fin 1), (0 : ℝ) < 1 := fun _ _ ↦ zero_lt_one
  have hα : alphaMGC 1 (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 := by
    have h := alphaMGC_const_eq_mul (M := 2) (K := 1) (L := 2) rfl 1
    norm_num at h
    exact h
  have hβ_branch : betaBranch 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
    have ha0 : a0Branch 1 1 (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
      rw [a0Branch_def, dite_eq_left one_pos]
      simp [Real.Gamma_one]
    have hα1 : alphaBranch 1 1 = 1 := by simp [alphaBranch_def]
    have hinv := inv_gamma_add_one_mul_betaBranch_rpow one_pos one_pos
      (fun _ : Fin 1 ↦ one_pos) (fun _ : Fin 1 ↦ zero_lt_one)
    rw [ha0, hα1, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, one_mul,
      Real.rpow_one, inv_eq_one] at hinv
    exact hinv
  have hβ : betaMGC 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) = 1 := by
    have hpow := betaMGC_rpow_alphaMGC (M := 2) (K := 1) (by norm_num) one_pos hm hΩ hμ1
    simp_rw [hβ_branch, one_rpow, Finset.prod_const_one] at hpow
    rw [hα, Real.rpow_two] at hpow
    have hβ_pos := betaMGC_pos (M := 2) (K := 1) one_pos hm hΩ hμ1
    nlinarith [sq_nonneg (betaMGC 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) - 1)]
  have hcdf_eq : mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x =
      TauCeti.lowerIncompleteGamma 2 x := by
    rw [mgcApproxCDF_def, hα, hβ, div_one, Real.Gamma_two, div_one]
  rw [hcdf_eq]
  refine ⟨?_, ?_⟩
  · have hlow := Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma (by norm_num : (0 : ℝ) < 2) hx.le
    exact lt_of_lt_of_le (by positivity) hlow
  · rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le]
    have hpow_simp : (fun t : ℝ ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-t)) =
        fun t : ℝ ↦ t * Real.exp (-t) := by
      ext t
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hpow_simp]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-t)) volume 0 x :=
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 x :=
      continuous_id.intervalIntegrable 0 x
    have hmono : ∫ t in (0 : ℝ)..x, t * Real.exp (-t) ≤ ∫ t in (0 : ℝ)..x, t :=
      intervalIntegral.integral_mono_on hx.le hint1 hint2 fun t ht ↦
        mul_le_of_le_one_right ht.1 (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have heval : ∫ t in (0 : ℝ)..x, t = x ^ 2 / 2 := by
      rw [integral_id]
      ring
    linarith

/-- **Discrepancy 3 counterexample (Eq. (8), Proposition 1, and Appendix A)**:
on the genuine correlated Nakagami-`1` measure
`P = fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2)` (correlation `ρ² = 1 / 2 ∈ (0, 1)`),
each 1-port branch `g j ω _ = ω j` satisfies `P.map (g j) = fasBranchPortMeasure 1 1 1 0`
(`correlatedBranches_marginal_eq`), yet without inter-branch independence (`iIndepFun g P`),
the combined gain `mgcFasGain` is NOT asymptotically equivalent at `0⁺` to `mgcApproxCDF`
(the true CDF is at least `exp (-2 * x) * x² ~ 2 * (x² / 2)` while `mgcApproxCDF ≤ x² / 2`). -/
theorem correlatedBranches_not_isEquivalent_mgcApproxCDF :
    let P := fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun j ω _ ↦ ω j
    (∀ j, Measurable (g j)) ∧
      (∀ j, P.map (g j) = fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0)) ∧
      ¬ (cdf (P.map fun ω ↦ mgcFasGain (fun j k ↦ g j ω k)) ~[𝓝[>] 0]
          mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0)) := by
  dsimp only
  refine ⟨fun j ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply j,
    correlatedBranches_marginal_eq, fun heqv ↦ ?_⟩
  have hbound : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ‖cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
          fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) x -
        mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x‖ ≤
        (1 / 4 : ℝ) *
          ‖mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x‖ :=
    heqv.isLittleO.bound (by norm_num)
  have hIoo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) (1 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x, ⟨hx_pos, hx_lt⟩, hx_bd⟩ := (hIoo.and hbound).exists
  have hlow := correlatedBranches_cdf_lower hx_pos
  obtain ⟨happrox_pos, happrox_le⟩ := correlatedBranches_mgcApproxCDF_upper hx_pos
  have hexp : 3 / 4 < Real.exp (-2 * x) := by
    linarith [Real.add_one_le_exp (-2 * x)]
  have hgt : (3 / 2 : ℝ) *
      mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x <
      cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) x := by
    calc (3 / 2 : ℝ) *
          mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x
        ≤ (3 / 2 : ℝ) * (x ^ 2 / 2) := by linarith
      _ = (3 / 4 : ℝ) * x ^ 2 := by ring
      _ < Real.exp (-2 * x) * x ^ 2 := mul_lt_mul_of_pos_right hexp (sq_pos_of_pos hx_pos)
      _ ≤ _ := hlow
  have hle_bd : cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) x ≤
      (5 / 4 : ℝ) *
        mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos happrox_pos] at hx_bd
    linarith [(abs_le.mp hx_bd).2]
  linarith

/-- **Discrepancy 3 outage counterexample (Eq. (8), Proposition 1, and Eq. (9))**:
without `hind : iIndepFun g P`, `mgcIndependentTubes_outageProb_isEquivalent_mgcApproxOP_atTop`
fails for correlated Nakagami-`1` branches (`ρ² = 1 / 2`). -/
theorem correlatedBranches_not_isEquivalent_mgcApproxOP :
    let P := fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun j ω _ ↦ ω j
    (∀ j, Measurable (g j)) ∧
      (∀ j, P.map (g j) = fasBranchPortMeasure 1 1 (fun _ ↦ 1) (fun _ ↦ 0)) ∧
      ¬ ((fun γBar : ℝ ↦ P.real {ω | mgcFasSNR γBar (mgcFasGain (fun j k ↦ g j ω k)) ≤ 1})
          ~[atTop]
          (fun γBar : ℝ ↦
            mgcApproxOP 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) γBar 1)) := by
  dsimp only
  have hg_meas : ∀ j : Fin 2, Measurable (fun (ω : Fin 2 → ℝ) (_ : Fin 1) ↦ ω j) := fun j ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply j
  refine ⟨hg_meas, correlatedBranches_marginal_eq, fun heqv ↦ ?_⟩
  have hbound : ∀ᶠ γBar : ℝ in atTop,
      ‖(fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).real
          {ω | mgcFasSNR γBar (mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) ≤ 1} -
        mgcApproxOP 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) γBar 1‖ ≤
        (1 / 4 : ℝ) *
          ‖mgcApproxOP 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) γBar 1‖ :=
    heqv.isLittleO.bound (by norm_num)
  obtain ⟨γBar, hγ_gt, hγ_bd⟩ := ((eventually_gt_atTop (8 : ℝ)).and hbound).exists
  have hγ_pos : 0 < γBar := by linarith
  have hx_pos : 0 < 1 / γBar := one_div_pos.mpr hγ_pos
  have hx_lt : 1 / γBar < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) hγ_gt
  have hprob_eq : (fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).real
        {ω | mgcFasSNR γBar (mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) ≤ 1} =
      cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) (1 / γBar) :=
    mgcOutageProb_eq_cdf_mgcFasGain (fun j _ ↦ measurable_pi_apply j) hγ_pos 1
  have hop_eq : mgcApproxOP 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) γBar 1 =
      mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (1 / γBar) :=
    mgcApproxOP_eq_mgcApproxCDF 1 _ _ _ γBar 1
  rw [hprob_eq, hop_eq] at hγ_bd
  have hlow := correlatedBranches_cdf_lower hx_pos
  obtain ⟨happrox_pos, happrox_le⟩ := correlatedBranches_mgcApproxCDF_upper hx_pos
  have hexp : 3 / 4 < Real.exp (-2 * (1 / γBar)) := by
    linarith [Real.add_one_le_exp (-2 * (1 / γBar))]
  have hgt : (3 / 2 : ℝ) *
      mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (1 / γBar) <
      cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) (1 / γBar) := by
    calc (3 / 2 : ℝ) *
          mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (1 / γBar)
        ≤ (3 / 2 : ℝ) * ((1 / γBar) ^ 2 / 2) := by linarith
      _ = (3 / 4 : ℝ) * (1 / γBar) ^ 2 := by ring
      _ < Real.exp (-2 * (1 / γBar)) * (1 / γBar) ^ 2 :=
          mul_lt_mul_of_pos_right hexp (sq_pos_of_pos hx_pos)
      _ ≤ _ := hlow
  have hle_bd : cdf ((fasBranchPortMeasure 2 1 (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ))).map
        fun ω ↦ mgcFasGain (fun j (_ : Fin 1) ↦ ω j)) (1 / γBar) ≤
      (5 / 4 : ℝ) *
        mgcApproxCDF 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (1 / γBar) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos happrox_pos] at hγ_bd
    linarith [(abs_le.mp hγ_bd).2]
  linarith

end Papers.arxiv_2309_08441

end
