module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.LagrangianFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Covering.Besicovitch

/-!
# Blandin–Goatin Maximum Principle for `arXiv:2311.14528`

This module proves the Blandin–Goatin maximum principle on `[0, T₀]` (`\eqref{e:mp2}`,
`\eqref{e:mp}`): for any local Lagrangian solution constructed in `exists_local_lagrangian_step`
with antitone Lipschitz velocity `V` (`\eqref{e:V}`) and admissible look-ahead kernel `η`
(`\eqref{e:eta}`), we have `0 ≤ u(t, x) ≤ 1` a.e. and `0 ≤ w(t, x) ≤ 1` everywhere.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped Topology

section MaxPrinciple

private lemma ae_le_of_intervalIntegral_le {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_bd : ∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 2) {M : ℝ}
    (hInt : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, u x ≤ M * (b - a)) :
    ∀ᵐ x ∂volume, u x ≤ M := by
  have hu_mem : MemLp u ⊤ volume := memLp_top_of_bound hu_meas 2 (hu_bd.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hloc : LocallyIntegrable u volume := hu_mem.locallyIntegrable le_top
  have hbes := Besicovitch.ae_tendsto_average_closedBall volume hloc
  filter_upwards [hbes] with x hx
  refine le_of_tendsto hx (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
  rw [Real.closedBall_eq_Icc, MeasureTheory.setAverage_eq,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - r ≤ x + r)]
  have hvol : volume.real (Icc (x - r) (x + r)) = 2 * r := by
    rw [Measure.real_def, Real.volume_Icc, show x + r - (x - r) = 2 * r by ring,
      ENNReal.toReal_ofReal (by linarith)]
  rw [hvol, smul_eq_mul]
  have hle := hInt (x - r) (x + r) (by linarith)
  rw [show (x + r) - (x - r) = 2 * r by ring] at hle
  calc (2 * r)⁻¹ * ∫ ξ in (x - r)..(x + r), u ξ
      ≤ (2 * r)⁻¹ * (M * (2 * r)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity))
    _ = M := by field_simp

private lemma nonlocalKernel_eq_zero_of_pos {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    nonlocalKernel ε η z = 0 := by
  have hnot : z / ε ∉ tsupport η := fun hm ↦ by
    have hle : z / ε ≤ 0 := hη.tsupport_subset hm
    have hpos : 0 < z / ε := div_pos hz hε
    linarith
  rw [nonlocalKernel_apply, image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private lemma nonlocalKernel_le_bound_of_neg {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε z : ℝ} (hε : 0 < ε) (hz : z < 0) :
    nonlocalKernel ε η z ≤ kernelBound η / ε := by
  rw [nonlocalKernel_apply, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (hη.le_kernelBound_of_neg (div_neg_of_neg_of_pos hz hε)) hε.le

private lemma nonlocalKernel_monotoneOn_Iio {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ}
    (hε : 0 < ε) :
    MonotoneOn (nonlocalKernel ε η) (Iio 0) := by
  intro a ha b hb hab
  rw [nonlocalKernel_apply, nonlocalKernel_apply]
  exact mul_le_mul_of_nonneg_left
    (hη.monotoneOn (div_neg_of_neg_of_pos ha hε) (div_neg_of_neg_of_pos hb hε)
      (div_le_div_of_nonneg_right hab hε.le))
    (one_div_nonneg.mpr hε.le)

private lemma nonlocalConv_sub_le_of_bounds {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ}
    (hε : 0 < ε) {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    (hu_nn : ∀ᵐ ξ ∂volume, 0 ≤ u ξ) {M : ℝ} (_hM : 0 ≤ M) (hu_ub : ∀ᵐ ξ ∂volume, u ξ ≤ M)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    nonlocalConv ε η u x₂ - nonlocalConv ε η u x₁ ≤
      (kernelBound η / ε) * (M * (x₂ - x₁) - ∫ ξ in x₁..x₂, u ξ) := by
  obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  have hk_int : Integrable (nonlocalKernel ε η) volume := hη.integrable_nonlocalKernel hε
  have hk_one : ∫ z : ℝ, nonlocalKernel ε η z = 1 := hη.integral_nonlocalKernel hε
  have hk_nn : ∀ z : ℝ, 0 ≤ nonlocalKernel ε η z := hη.nonlocalKernel_nonneg hε
  have hk1_int : Integrable (fun ξ : ℝ ↦ nonlocalKernel ε η (x₁ - ξ)) volume := by
    simpa [sub_eq_add_neg] using Integrable.comp_sub_left hk_int x₁
  have hk2_int : Integrable (fun ξ : ℝ ↦ nonlocalKernel ε η (x₂ - ξ)) volume := by
    simpa [sub_eq_add_neg] using Integrable.comp_sub_left hk_int x₂
  have hk1_one : ∫ ξ : ℝ, nonlocalKernel ε η (x₁ - ξ) = 1 := by
    simpa [sub_eq_add_neg] using
      (integral_sub_left_eq_self (nonlocalKernel ε η) volume x₁).trans hk_one
  have hk2_one : ∫ ξ : ℝ, nonlocalKernel ε η (x₂ - ξ) = 1 := by
    simpa [sub_eq_add_neg] using
      (integral_sub_left_eq_self (nonlocalKernel ε η) volume x₂).trans hk_one
  have hne1 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x₁ := ae_iff.mpr (by simp)
  have hne2 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x₂ := ae_iff.mpr (by simp)
  have hrep_meas : ∀ x : ℝ, AEStronglyMeasurable (fun ξ ↦ nonlocalKernel ε η (x - ξ)) volume :=
    fun x ↦ by
      have hm : AEStronglyMeasurable (fun ξ ↦ kernelMeasRep ε η (x - ξ)) volume :=
        ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      refine hm.congr ?_
      have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x := ae_iff.mpr (by simp)
      filter_upwards [hne] with ξ hξ
      exact (hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hξ))).symm
  have hu_int1 : Integrable (fun ξ ↦ nonlocalKernel ε η (x₁ - ξ) * u ξ) volume := by
    refine (hk1_int.const_mul M).mono' ((hrep_meas x₁).mul hu_meas) ?_
    filter_upwards [hu_nn, hu_ub] with ξ h0 hMξ
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn _), abs_of_nonneg h0]
    nlinarith [hk_nn (x₁ - ξ)]
  have hu_int2 : Integrable (fun ξ ↦ nonlocalKernel ε η (x₂ - ξ) * u ξ) volume := by
    refine (hk2_int.const_mul M).mono' ((hrep_meas x₂).mul hu_meas) ?_
    filter_upwards [hu_nn, hu_ub] with ξ h0 hMξ
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn _), abs_of_nonneg h0]
    nlinarith [hk_nn (x₂ - ξ)]
  let d : ℝ → ℝ := fun ξ ↦ nonlocalKernel ε η (x₂ - ξ) - nonlocalKernel ε η (x₁ - ξ)
  have hd_int : Integrable d volume := hk2_int.sub hk1_int
  have hd_zero : ∫ ξ : ℝ, d ξ * M = 0 := by
    dsimp [d]
    rw [integral_mul_const, integral_sub hk2_int hk1_int, hk2_one, hk1_one, sub_self, zero_mul]
  have hint_sub : Integrable
      (fun ξ : ℝ ↦ nonlocalKernel ε η (x₂ - ξ) * u ξ - nonlocalKernel ε η (x₁ - ξ) * u ξ)
      volume := hu_int2.sub hu_int1
  have hdiff_eq : nonlocalConv ε η u x₂ - nonlocalConv ε η u x₁ =
      ∫ ξ : ℝ, d ξ * (u ξ - M) := by
    rw [nonlocalConv_apply, nonlocalConv_apply, ← integral_sub hu_int2 hu_int1,
      ← sub_zero (∫ ξ, nonlocalKernel ε η (x₂ - ξ) * u ξ - nonlocalKernel ε η (x₁ - ξ) * u ξ),
      ← hd_zero, ← integral_sub hint_sub (hd_int.mul_const M)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp [d]; ring
  let C_η : ℝ := kernelBound η / ε
  have hC_nn : 0 ≤ C_η := div_nonneg (kernelBound_nonneg η) hε.le
  let rhsFn : ℝ → ℝ := (Ioc x₁ x₂).indicator (fun ξ ↦ C_η * (M - u ξ))
  have hrhs_int : Integrable rhsFn volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ C_η * M) (Ioc x₁ x₂) volume :=
      integrableOn_const (measure_Ioc_lt_top (a := x₁) (b := x₂)).ne
    have hbase : Integrable ((Ioc x₁ x₂).indicator (fun _ : ℝ ↦ C_η * M)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hconst
    have hrhs_meas : Measurable
        ((Ioc x₁ x₂).indicator (fun ξ : ℝ ↦ C_η * (M - hu_meas.mk u ξ))) :=
      (measurable_const.mul
        (measurable_const.sub hu_meas.stronglyMeasurable_mk.measurable)).indicator
        measurableSet_Ioc
    refine hbase.mono' (hrhs_meas.aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [hu_meas.ae_eq_mk] with ξ hξ
      dsimp only [rhsFn]
      by_cases hmem : ξ ∈ Ioc x₁ x₂
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hξ]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    · filter_upwards [hu_nn, hu_ub] with ξ h0 hMξ
      dsimp [rhsFn]
      by_cases hmem : ξ ∈ Ioc x₁ x₂
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          abs_of_nonneg (mul_nonneg hC_nn (sub_nonneg.mpr hMξ))]
        nlinarith [hC_nn, h0]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, abs_zero]
  have hp_ae : (fun ξ ↦ d ξ * (u ξ - M)) ≤ᵐ[volume] rhsFn := by
    filter_upwards [hu_nn, hu_ub, hne1, hne2] with ξ h0 hMξ hξ1 hξ2
    rcases lt_or_gt_of_ne hξ1 with hlt1 | hgt1
    · have hk1z : nonlocalKernel ε η (x₁ - ξ) = 0 :=
        nonlocalKernel_eq_zero_of_pos hη hε (by linarith)
      have hk2z : nonlocalKernel ε η (x₂ - ξ) = 0 :=
        nonlocalKernel_eq_zero_of_pos hη hε (by linarith)
      have hd0 : d ξ = 0 := by dsimp [d]; rw [hk1z, hk2z, sub_zero]
      rw [hd0, zero_mul]
      dsimp [rhsFn]
      rw [Set.indicator_of_notMem (fun (h : ξ ∈ Ioc x₁ x₂) ↦ not_lt.mpr hlt1.le h.1)]
    · rcases lt_or_gt_of_ne hξ2 with hlt2 | hgt2
      · have hmem : ξ ∈ Ioc x₁ x₂ := ⟨hgt1, hlt2.le⟩
        have hk2z : nonlocalKernel ε η (x₂ - ξ) = 0 :=
          nonlocalKernel_eq_zero_of_pos hη hε (by linarith)
        have hd_eq : d ξ = - nonlocalKernel ε η (x₁ - ξ) := by dsimp [d]; rw [hk2z, zero_sub]
        have heq_mul : d ξ * (u ξ - M) = nonlocalKernel ε η (x₁ - ξ) * (M - u ξ) := by
          rw [hd_eq]; ring
        rw [heq_mul]
        dsimp [rhsFn]
        rw [Set.indicator_of_mem hmem]
        exact mul_le_mul_of_nonneg_right
          (nonlocalKernel_le_bound_of_neg hη hε (sub_neg.mpr hgt1)) (sub_nonneg.mpr hMξ)
      · have hnot : ξ ∉ Ioc x₁ x₂ := fun (h : ξ ∈ Ioc x₁ x₂) ↦ not_lt.mpr h.2 hgt2
        have hd_nn : 0 ≤ d ξ := by
          dsimp [d]
          have hsub_le : nonlocalKernel ε η (x₁ - ξ) ≤ nonlocalKernel ε η (x₂ - ξ) :=
            nonlocalKernel_monotoneOn_Iio hη hε (sub_neg.mpr hgt1) (sub_neg.mpr hgt2)
              (by linarith)
          linarith
        dsimp [rhsFn]
        rw [Set.indicator_of_notMem hnot]
        exact mul_nonpos_of_nonneg_of_nonpos hd_nn (sub_nonpos.mpr hMξ)
  have hle_int := integral_mono_ae ((hint_sub.sub (hd_int.mul_const M)).congr
    (Eventually.of_forall fun ξ ↦ by dsimp [d]; ring)) hrhs_int hp_ae
  rw [hdiff_eq]
  refine hle_int.trans_eq ?_
  dsimp [rhsFn, C_η]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_const_mul]
  have hu_ii : IntervalIntegrable u volume x₁ x₂ := by
    refine IntegrableOn.intervalIntegrable ?_
    refine (integrableOn_const (C := M) isCompact_uIcc.measure_lt_top.ne).mono'
      hu_meas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [hu_nn, hu_ub] with ξ h0 hMξ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hMξ
  rw [intervalIntegral.integral_sub intervalIntegrable_const hu_ii]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (x₂ - x₁) M]

private lemma caseB_monotone_aux {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {u₀ : ℝ → ℝ}
    {T₀ M_V t_star s δ lam C_cap eta2 m₀ y₁ y₂ : ℝ}
    {X w u : ℝ → ℝ → ℝ}
    (hT₀ : 0 < T₀)
    (ht_mem : t_star ∈ Icc 0 T₀) (hs_mem : s ∈ Icc 0 T₀) (ht_lt_s : t_star < s)
    (hδ : 0 < δ)
    (hlam_def : lam = 2 * ((K_V : ℝ) * (kernelBound η / ε)) + 1)
    (hC_def : C_cap = 1 + δ * Real.exp (lam * T₀))
    (heta2_def : eta2 = 1 / (8 * C_cap))
    (hKh : 3 * (K_V : ℝ) * (8 * kernelBound η / ε) * (s - t_star) ≤ 1 / 4)
    (hKgap : 3 * (K_V : ℝ) * (8 * kernelBound η / ε) * (s - t_star) * C_cap ≤
      (3 / 8) * eta2 * δ * Real.exp (lam * t_star))
    (hy12 : y₁ < y₂) (hm₀_def : m₀ = ∫ z in y₁..y₂, u₀ z)
    (hCaseB : (1 + (1 - eta2) * δ * Real.exp (lam * t_star)) * (X t_star y₂ - X t_star y₁) < m₀)
    (hht_star : ∀ y₁' y₂' : ℝ, y₁' < y₂' →
      ∫ z in y₁'..y₂', u₀ z ≤ (1 + δ * Real.exp (lam * t_star)) * (X t_star y₂' - X t_star y₁'))
    (hX_exp : ∀ t ∈ Icc 0 T₀, ∀ a b : ℝ, a ≤ b →
      (1 / 2 : ℝ) * (b - a) ≤ X t b - X t a ∧ X t b - X t a ≤ (3 / 2 : ℝ) * (b - a))
    (hX_time : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ y : ℝ, |X t₁ y - X t₂ y| ≤ M_V * |t₁ - t₂|)
    (hX_bij : ∀ t ∈ Icc 0 T₀, ∀ y : ℝ, Function.invFun (X t) (X t y) = y)
    (hV_cont : ∀ y : ℝ, ContinuousOn (fun τ ↦ V (w τ (X τ y))) (Icc 0 T₀))
    (hX_ode : ∀ y : ℝ, ∀ t ∈ Icc 0 T₀, X t y = y + ∫ τ in (0 : ℝ)..t, V (w τ (X τ y)))
    (hX_mult : ∀ τ ∈ Icc t_star s, ∀ a b : ℝ, a ≤ b →
      |(X τ b - X τ a) - (X t_star b - X t_star a)| ≤
        3 * (K_V : ℝ) * (8 * kernelBound η / ε) * (τ - t_star) * (X t_star b - X t_star a))
    (hu_le_cap : ∀ τ ∈ Icc 0 T₀, ∀ {C : ℝ}, 0 ≤ C →
      (∀ a b : ℝ, a < b → ∫ z in a..b, u₀ z ≤ C * (X τ b - X τ a)) →
      ∀ᵐ ξ ∂volume, u τ ξ ≤ C)
    (hu_props : ∀ t ∈ Icc 0 T₀, AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 2) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (Function.invFun (X t) a)..(Function.invFun (X t) b), u₀ y)) :
    (1 + δ * Real.exp (lam * t_star)) * (X t_star y₂ - X t_star y₁) ≤
      (1 + δ * Real.exp (lam * s)) * (X s y₂ - X s y₁) := by
  let L₀ : ℝ := (K_V : ℝ) * (kernelBound η / ε)
  let K_exp : ℝ := 3 * (K_V : ℝ) * (8 * kernelBound η / ε)
  let M_cap : ℝ → ℝ := fun τ ↦ 1 + δ * Real.exp (lam * τ)
  let F : ℝ → ℝ := fun τ ↦ M_cap τ * (X τ y₂ - X τ y₁)
  have hL₀_nn : 0 ≤ L₀ := mul_nonneg K_V.coe_nonneg (div_nonneg (kernelBound_nonneg η) hε.le)
  have hKexp_nn : 0 ≤ K_exp := by
    have := kernelBound_nonneg η
    dsimp [K_exp]; positivity
  have hlam_pos : 0 < lam := by rw [hlam_def]; positivity
  have hC_pos : 0 < C_cap := by rw [hC_def]; positivity
  have heta2_pos : 0 < eta2 := by rw [heta2_def]; positivity
  have hM_star_le : M_cap t_star ≤ C_cap := by
    dsimp [M_cap]; rw [hC_def]; gcongr; exact ht_mem.2
  have hM_star_pos : 0 < M_cap t_star := by dsimp [M_cap]; positivity
  let Δx_star : ℝ := X t_star y₂ - X t_star y₁
  have hΔx_pos : 0 < Δx_star := by
    have h := (hX_exp t_star ht_mem y₁ y₂ hy12.le).1
    have : 0 < (1 / 2 : ℝ) * (y₂ - y₁) := by linarith
    linarith
  have hd_X : ∀ τ ∈ Ioo t_star s, ∀ y : ℝ,
      HasDerivAt (fun σ ↦ X σ y) (V (w τ (X τ y))) τ := fun τ hτ y ↦ by
    have hτ_mem : τ ∈ Icc 0 T₀ := ⟨ht_mem.1.trans hτ.1.le, hτ.2.le.trans hs_mem.2⟩
    have hIoo : τ ∈ Ioo 0 T₀ := ⟨ht_mem.1.trans_lt hτ.1, hτ.2.trans_le hs_mem.2⟩
    have hsub := hV_cont y
    have hii : IntervalIntegrable (fun σ ↦ V (w σ (X σ y))) volume 0 τ :=
      (hsub.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT₀.le) hτ_mem)).intervalIntegrable
    have hstf : StronglyMeasurableAtFilter (fun σ ↦ V (w σ (X σ y))) (𝓝 τ) :=
      (hsub.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hIoo
    have hcat : ContinuousAt (fun σ ↦ V (w σ (X σ y))) τ :=
      (hsub.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hIoo)
    have hd_int := intervalIntegral.integral_hasDerivAt_right hii hstf hcat
    have heq : (fun σ ↦ X σ y) =ᶠ[𝓝 τ]
        (fun σ ↦ y + ∫ ρ in (0 : ℝ)..σ, V (w ρ (X ρ y))) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo)
        fun σ hσ ↦ hX_ode y σ (Ioo_subset_Icc_self hσ)
    exact (hd_int.const_add y).congr_of_eventuallyEq heq
  have hF_mono : MonotoneOn F (Icc t_star s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t_star s) ?_ ?_ ?_
    · have hX_cont : ∀ y, ContinuousOn (fun τ ↦ X τ y) (Icc t_star s) := fun y ↦
        Metric.continuousOn_iff.mpr fun τ₀ hτ₀ ε₁ hε₁ ↦ by
          have hM_nn : 0 ≤ M_V := by
            have h := hX_time 0 (left_mem_Icc.mpr hT₀.le) T₀ (right_mem_Icc.mpr hT₀.le) 0
            have hpos : 0 ≤ M_V * |0 - T₀| := (abs_nonneg _).trans h
            rw [zero_sub, abs_neg, abs_of_pos hT₀] at hpos
            exact (mul_nonneg_iff_of_pos_right hT₀).mp hpos
          refine ⟨ε₁ / (M_V + 1), by positivity, fun τ hτ hdt ↦ ?_⟩
          rw [Real.dist_eq] at hdt ⊢
          have hτ_mem : τ ∈ Icc 0 T₀ := ⟨ht_mem.1.trans hτ.1, hτ.2.trans hs_mem.2⟩
          have hτ₀_mem : τ₀ ∈ Icc 0 T₀ := ⟨ht_mem.1.trans hτ₀.1, hτ₀.2.trans hs_mem.2⟩
          calc |X τ y - X τ₀ y| ≤ M_V * |τ - τ₀| := hX_time τ hτ_mem τ₀ hτ₀_mem y
            _ ≤ (M_V + 1) * |τ - τ₀| := by gcongr; linarith
            _ < (M_V + 1) * (ε₁ / (M_V + 1)) := by gcongr
            _ = ε₁ := mul_div_cancel₀ ε₁ (by positivity)
      exact (Continuous.continuousOn (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).mul
        ((hX_cont y₂).sub (hX_cont y₁))
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hd_M : HasDerivAt M_cap (lam * δ * Real.exp (lam * τ)) τ := by
        have hexp := ((hasDerivAt_id τ).const_mul lam).exp
        simpa [M_cap, mul_comm, mul_assoc, mul_left_comm] using (hexp.const_mul δ).const_add 1
      exact (hd_M.mul ((hd_X τ hτ y₂).sub (hd_X τ hτ y₁))).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_mem : τ ∈ Icc 0 T₀ := ⟨ht_mem.1.trans hτ.1.le, hτ.2.le.trans hs_mem.2⟩
      have hd_M : HasDerivAt M_cap (lam * δ * Real.exp (lam * τ)) τ := by
        have hexp := ((hasDerivAt_id τ).const_mul lam).exp
        simpa [M_cap, mul_comm, mul_assoc, mul_left_comm] using (hexp.const_mul δ).const_add 1
      have hd_F : HasDerivAt F
          ((lam * δ * Real.exp (lam * τ)) * (X τ y₂ - X τ y₁) +
            M_cap τ * (V (w τ (X τ y₂)) - V (w τ (X τ y₁)))) τ :=
        hd_M.mul ((hd_X τ hτ y₂).sub (hd_X τ hτ y₁))
      rw [hd_F.deriv]
      have hK_τ : K_exp * (τ - t_star) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hKexp_nn).trans hKh
      have hden_pos : 0 < 1 - K_exp * (τ - t_star) := by linarith
      have hden_ge : 3 / 4 ≤ 1 - K_exp * (τ - t_star) := by linarith
      let M_bnd : ℝ := M_cap t_star / (1 - K_exp * (τ - t_star))
      have hM_bnd_nn : 0 ≤ M_bnd := div_nonneg hM_star_pos.le hden_pos.le
      have hcap_τ : ∀ a b : ℝ, a < b → ∫ z in a..b, u₀ z ≤ M_bnd * (X τ b - X τ a) := by
        intro a b hab
        have hm_s := hX_mult τ ⟨hτ.1.le, hτ.2.le⟩ a b hab.le
        have hlow : (1 - K_exp * (τ - t_star)) * (X t_star b - X t_star a) ≤ X τ b - X τ a := by
          linarith [(abs_le.mp hm_s).1]
        have hgood' := hht_star a b hab
        calc ∫ z in a..b, u₀ z ≤ M_cap t_star * (X t_star b - X t_star a) := hgood'
          _ = M_bnd * ((1 - K_exp * (τ - t_star)) * (X t_star b - X t_star a)) := by
              dsimp [M_bnd]; field_simp
          _ ≤ M_bnd * (X τ b - X τ a) := mul_le_mul_of_nonneg_left hlow hM_bnd_nn
      have hu_bnd_ae : ∀ᵐ ξ ∂volume, u τ ξ ≤ M_bnd := hu_le_cap τ hτ_mem hM_bnd_nn hcap_τ
      obtain ⟨hu_τ_meas, hu_τ_bd, hu_τ_conv, hu_τ_id⟩ := hu_props τ hτ_mem
      have hX_τ_lt : X τ y₁ ≤ X τ y₂ := by
        have h := (hX_exp τ hτ_mem y₁ y₂ hy12.le).1; linarith
      have hw_sub_le := nonlocalConv_sub_le_of_bounds hη hε hu_τ_meas
        (hu_τ_bd.mono fun _ h ↦ h.1) hM_bnd_nn hu_bnd_ae hX_τ_lt
      rw [hu_τ_conv (X τ y₁), hu_τ_conv (X τ y₂),
        hu_τ_id (X τ y₁) (X τ y₂) hX_τ_lt, hX_bij τ hτ_mem y₁,
        hX_bij τ hτ_mem y₂, ← hm₀_def] at hw_sub_le
      have hMb_nonneg : 0 ≤ M_bnd * (X τ y₂ - X τ y₁) - m₀ := by
        rw [hm₀_def]; linarith [hcap_τ y₁ y₂ hy12]
      have hV_lb : - L₀ * (M_bnd * (X τ y₂ - X τ y₁) - m₀) ≤
          V (w τ (X τ y₂)) - V (w τ (X τ y₁)) := by
        rcases le_or_gt (w τ (X τ y₂)) (w τ (X τ y₁)) with hwle | hwgt
        · have hanti : 0 ≤ V (w τ (X τ y₂)) - V (w τ (X τ y₁)) := sub_nonneg.mpr (hV_anti hwle)
          have hrhs : - L₀ * (M_bnd * (X τ y₂ - X τ y₁) - m₀) ≤ 0 := by
            nlinarith [hL₀_nn, hMb_nonneg]
          exact hrhs.trans hanti
        · have hV_d := hV_lip.dist_le_mul (w τ (X τ y₂)) (w τ (X τ y₁))
          rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hwgt)] at hV_d
          have hV_neg : - (K_V : ℝ) * (w τ (X τ y₂) - w τ (X τ y₁)) ≤
              V (w τ (X τ y₂)) - V (w τ (X τ y₁)) := by
            linarith [(abs_le.mp hV_d).1]
          have hL₀_d : (K_V : ℝ) * (w τ (X τ y₂) - w τ (X τ y₁)) ≤
              L₀ * (M_bnd * (X τ y₂ - X τ y₁) - m₀) := by
            calc (K_V : ℝ) * (w τ (X τ y₂) - w τ (X τ y₁))
                ≤ (K_V : ℝ) * ((kernelBound η / ε) * (M_bnd * (X τ y₂ - X τ y₁) - m₀)) :=
                  mul_le_mul_of_nonneg_left hw_sub_le K_V.coe_nonneg
              _ = L₀ * (M_bnd * (X τ y₂ - X τ y₁) - m₀) := by dsimp [L₀]; ring
          linarith
      have hm_τ := hX_mult τ ⟨hτ.1.le, hτ.2.le⟩ y₁ y₂ hy12.le
      have hΔ_lo : (1 - K_exp * (τ - t_star)) * Δx_star ≤ X τ y₂ - X τ y₁ := by
        linarith [(abs_le.mp hm_τ).1]
      have hΔ_hi : X τ y₂ - X τ y₁ ≤ (1 + K_exp * (τ - t_star)) * Δx_star := by
        linarith [(abs_le.mp hm_τ).2]
      have hMb_gap : M_bnd * (X τ y₂ - X τ y₁) - m₀ ≤
          (2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star := by
        have hratio : M_bnd * (X τ y₂ - X τ y₁) ≤
            M_cap t_star * ((1 + K_exp * (τ - t_star)) /
              (1 - K_exp * (τ - t_star))) * Δx_star := by
          have h1 : M_bnd * (X τ y₂ - X τ y₁) ≤ M_bnd * ((1 + K_exp * (τ - t_star)) * Δx_star) :=
            mul_le_mul_of_nonneg_left hΔ_hi hM_bnd_nn
          exact h1.trans_eq (by dsimp [M_bnd]; ring)
        have hrat_diff : M_cap t_star * ((1 + K_exp * (τ - t_star)) /
              (1 - K_exp * (τ - t_star)) - 1) ≤ eta2 * δ * Real.exp (lam * t_star) := by
          have heq : (1 + K_exp * (τ - t_star)) / (1 - K_exp * (τ - t_star)) - 1 =
              2 * K_exp * (τ - t_star) / (1 - K_exp * (τ - t_star)) := by field_simp; ring
          rw [heq]
          have hτ_nn : 0 ≤ τ - t_star := sub_nonneg.mpr hτ.1.le
          have hdiv_le : 2 * K_exp * (τ - t_star) / (1 - K_exp * (τ - t_star)) ≤
              (8 / 3 : ℝ) * (K_exp * (τ - t_star)) := by
            rw [div_le_iff₀ hden_pos]
            calc 2 * K_exp * (τ - t_star)
                = (8 / 3 : ℝ) * (K_exp * (τ - t_star)) * (3 / 4) := by ring
              _ ≤ (8 / 3 : ℝ) * (K_exp * (τ - t_star)) * (1 - K_exp * (τ - t_star)) := by
                  exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
          have hsub_gap : K_exp * (τ - t_star) * M_cap t_star ≤
              (3 / 8) * eta2 * δ * Real.exp (lam * t_star) := by
            calc K_exp * (τ - t_star) * M_cap t_star
                ≤ K_exp * (s - t_star) * C_cap := by
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2.le _) hKexp_nn)
                    hM_star_le hM_star_pos.le (mul_nonneg hKexp_nn (sub_nonneg.mpr ht_lt_s.le))
              _ ≤ (3 / 8) * eta2 * δ * Real.exp (lam * t_star) := hKgap
          calc M_cap t_star * (2 * K_exp * (τ - t_star) / (1 - K_exp * (τ - t_star)))
              ≤ M_cap t_star * ((8 / 3 : ℝ) * (K_exp * (τ - t_star))) :=
                mul_le_mul_of_nonneg_left hdiv_le hM_star_pos.le
            _ = (8 / 3 : ℝ) * (K_exp * (τ - t_star) * M_cap t_star) := by ring
            _ ≤ (8 / 3 : ℝ) * ((3 / 8) * eta2 * δ * Real.exp (lam * t_star)) := by
                exact mul_le_mul_of_nonneg_left hsub_gap (by norm_num)
            _ = eta2 * δ * Real.exp (lam * t_star) := by ring
        have hm₀_lo : (M_cap t_star - eta2 * δ * Real.exp (lam * t_star)) * Δx_star < m₀ := by
          have heq : M_cap t_star - eta2 * δ * Real.exp (lam * t_star) =
              1 + (1 - eta2) * δ * Real.exp (lam * t_star) := by dsimp [M_cap]; ring
          rwa [heq]
        calc M_bnd * (X τ y₂ - X τ y₁) - m₀
            ≤ M_cap t_star * ((1 + K_exp * (τ - t_star)) /
                (1 - K_exp * (τ - t_star))) * Δx_star -
              (M_cap t_star - eta2 * δ * Real.exp (lam * t_star)) * Δx_star := by linarith
          _ = (M_cap t_star * ((1 + K_exp * (τ - t_star)) /
                (1 - K_exp * (τ - t_star)) - 1) +
                eta2 * δ * Real.exp (lam * t_star)) * Δx_star := by ring
          _ ≤ (eta2 * δ * Real.exp (lam * t_star) +
                eta2 * δ * Real.exp (lam * t_star)) * Δx_star :=
              mul_le_mul_of_nonneg_right (add_le_add hrat_diff le_rfl) hΔx_pos.le
          _ = (2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star := by ring
      have hM_τ_le : M_cap τ ≤ C_cap := by
        dsimp [M_cap]; rw [hC_def]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.le.trans hs_mem.2) hlam_pos.le))
          hδ.le) 1
      have hM_τ_nn : 0 ≤ M_cap τ := by dsimp [M_cap]; positivity
      have hexp_ge : Real.exp (lam * t_star) ≤ Real.exp (lam * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.1.le hlam_pos.le)
      have hΔ_ge : (3 / 4 : ℝ) * Δx_star ≤ X τ y₂ - X τ y₁ := by
        calc (3 / 4 : ℝ) * Δx_star ≤ (1 - K_exp * (τ - t_star)) * Δx_star :=
              mul_le_mul_of_nonneg_right hden_ge hΔx_pos.le
          _ ≤ X τ y₂ - X τ y₁ := hΔ_lo
      have hterm1 : (2 * L₀ + 1) * (3 / 4 : ℝ) * δ * Real.exp (lam * t_star) * Δx_star ≤
          (lam * δ * Real.exp (lam * τ)) * (X τ y₂ - X τ y₁) := by
        have h1 : lam * δ * Real.exp (lam * t_star) ≤ lam * δ * Real.exp (lam * τ) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hlam_pos.le hδ.le)
        have h2 : (lam * δ * Real.exp (lam * t_star)) * ((3 / 4 : ℝ) * Δx_star) ≤
            (lam * δ * Real.exp (lam * τ)) * (X τ y₂ - X τ y₁) :=
          mul_le_mul h1 hΔ_ge (by positivity) (by positivity)
        calc (2 * L₀ + 1) * (3 / 4 : ℝ) * δ * Real.exp (lam * t_star) * Δx_star
            = (lam * δ * Real.exp (lam * t_star)) * ((3 / 4 : ℝ) * Δx_star) := by
                rw [hlam_def]; dsimp [L₀]; ring
          _ ≤ (lam * δ * Real.exp (lam * τ)) * (X τ y₂ - X τ y₁) := h2
      have hterm2 : -(C_cap * L₀ * (2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star) ≤
          M_cap τ * (V (w τ (X τ y₂)) - V (w τ (X τ y₁))) := by
        have h1 : -(L₀ * ((2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star)) ≤
            V (w τ (X τ y₂)) - V (w τ (X τ y₁)) := by
          have h2 := mul_le_mul_of_nonneg_left hMb_gap hL₀_nn
          linarith
        have h3 := mul_le_mul_of_nonneg_left h1 hM_τ_nn
        have h4 : M_cap τ * (L₀ * ((2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star)) ≤
            C_cap * (L₀ * ((2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star)) :=
          mul_le_mul_of_nonneg_right hM_τ_le (by positivity)
        linarith
      have heta2_prod : C_cap * (2 * eta2) = 1 / 4 := by rw [heta2_def]; field_simp; ring
      have hcomb : ((5 / 4 : ℝ) * L₀ + 3 / 4) * δ * Real.exp (lam * t_star) * Δx_star =
          (2 * L₀ + 1) * (3 / 4 : ℝ) * δ * Real.exp (lam * t_star) * Δx_star -
          C_cap * L₀ * (2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star := by
        have h0 : C_cap * L₀ * (2 * eta2 * δ * Real.exp (lam * t_star)) * Δx_star =
            (C_cap * (2 * eta2)) * L₀ * δ * Real.exp (lam * t_star) * Δx_star := by ring
        rw [h0, heta2_prod]; ring
      have hpos_final :
          0 ≤ ((5 / 4 : ℝ) * L₀ + 3 / 4) * δ * Real.exp (lam * t_star) * Δx_star := by positivity
      linarith
  exact hF_mono (left_mem_Icc.mpr ht_lt_s.le) (right_mem_Icc.mpr ht_lt_s.le) ht_lt_s.le

/-- **Blandin–Goatin maximum principle** (`\eqref{e:mp2}`, `\eqref{e:mp}`): on `[0, T₀]`, any
local Lagrangian solution constructed in `exists_local_lagrangian_step` with antitone Lipschitz
velocity `V` (`\eqref{e:V}`) and admissible look-ahead kernel `η` (`\eqref{e:eta}`) satisfies
`0 ≤ u(t, x) ≤ 1` a.e. and `0 ≤ w(t, x) ≤ 1` everywhere. -/
theorem local_max_principle {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1)
    {T₀ M_V : ℝ} (hT₀ : 0 < T₀)
    {X w u : ℝ → ℝ → ℝ}
    (hX_exp : ∀ t ∈ Icc 0 T₀, ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      (1 / 2 : ℝ) * (y₂ - y₁) ≤ X t y₂ - X t y₁ ∧ X t y₂ - X t y₁ ≤ (3 / 2 : ℝ) * (y₂ - y₁))
    (hX_time : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ y : ℝ, |X t₁ y - X t₂ y| ≤ M_V * |t₁ - t₂|)
    (hX₀ : ∀ y : ℝ, X 0 y = y)
    (hw_lip : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ x₁ x₂ : ℝ,
      |w t₁ x₁ - w t₂ x₂| ≤ (8 * kernelBound η / ε) * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hX_ode : ∀ y : ℝ, ∀ t ∈ Icc 0 T₀, X t y = y + ∫ τ in (0 : ℝ)..t, V (w τ (X τ y)))
    (hu_joint_meas : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Icc 0 T₀ ×ˢ univ)))
    (hu_props : ∀ t ∈ Icc 0 T₀, AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 2) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (Function.invFun (X t) a)..(Function.invFun (X t) b), u₀ y)) :
    (∀ t ∈ Icc 0 T₀, ∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
    (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) ∧
    (∀ᵐ p ∂(volume.restrict (Icc 0 T₀ ×ˢ univ)), 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 1) := by
  let L_w : ℝ := 8 * kernelBound η / ε
  let L₀ : ℝ := (K_V : ℝ) * (kernelBound η / ε)
  let lam : ℝ := 2 * L₀ + 1
  let K_exp : ℝ := 3 * (K_V : ℝ) * L_w
  have hLw_nn : 0 ≤ L_w := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  have hL₀_nn : 0 ≤ L₀ := mul_nonneg K_V.coe_nonneg (div_nonneg (kernelBound_nonneg η) hε.le)
  have hKexp_nn : 0 ≤ K_exp := mul_nonneg (mul_nonneg (by norm_num) K_V.coe_nonneg) hLw_nn
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hX_bij : ∀ t ∈ Icc 0 T₀, (∀ x, X t (Function.invFun (X t) x) = x) ∧
      (∀ y, Function.invFun (X t) (X t y) = y) ∧ StrictMono (Function.invFun (X t)) :=
    fun t ht ↦ by
      have hcont : Continuous (X t) := Metric.continuous_iff.mpr fun y₀ δ hδ ↦ by
        refine ⟨δ / 2, by positivity, fun y hy ↦ ?_⟩
        rw [Real.dist_eq] at hy ⊢
        have hbd := abs_lt.mp hy
        rcases le_total y₀ y with h12 | h21
        · have h := (hX_exp t ht y₀ y h12).2
          have hnn : 0 ≤ X t y - X t y₀ := by linarith [(hX_exp t ht y₀ y h12).1]
          rw [abs_of_nonneg hnn]
          linarith
        · have h := (hX_exp t ht y y₀ h21).2
          have hnn : 0 ≤ X t y₀ - X t y := by linarith [(hX_exp t ht y y₀ h21).1]
          rw [abs_sub_comm, abs_of_nonneg hnn]
          linarith
      have hp := invFun_expanding_and_lipschitz (c := 1 / 2) (by norm_num) hcont
        (fun y₁ y₂ h12 ↦ (hX_exp t ht y₁ y₂ h12).1)
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hV_cont : ∀ y : ℝ, ContinuousOn (fun τ ↦ V (w τ (X τ y))) (Icc 0 T₀) := fun y ↦ by
    refine Metric.continuousOn_iff.mpr fun τ₀ hτ₀ δ hδ ↦ ?_
    have hM_nn : 0 ≤ M_V := by
      have h := hX_time 0 (left_mem_Icc.mpr hT₀.le) T₀ (right_mem_Icc.mpr hT₀.le) 0
      have hpos : 0 ≤ M_V * |0 - T₀| := (abs_nonneg _).trans h
      rw [zero_sub, abs_neg, abs_of_pos hT₀] at hpos
      exact (mul_nonneg_iff_of_pos_right hT₀).mp hpos
    let C : ℝ := (K_V : ℝ) * L_w * (2 * M_V) + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, fun τ hτ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hV_d := hV_lip.dist_le_mul (w τ (X τ y)) (w τ₀ (X τ₀ y))
    rw [Real.dist_eq, Real.dist_eq] at hV_d
    have hw_d := hw_lip τ hτ τ₀ hτ₀ (X τ y) (X τ₀ y)
    have hX_d := hX_time τ hτ τ₀ hτ₀ y
    calc |V (w τ (X τ y)) - V (w τ₀ (X τ₀ y))|
        ≤ (K_V : ℝ) * |w τ (X τ y) - w τ₀ (X τ₀ y)| := hV_d
      _ ≤ (K_V : ℝ) * (L_w * (|X τ y - X τ₀ y| + M_V * |τ - τ₀|)) := by gcongr
      _ ≤ (K_V : ℝ) * (L_w * (M_V * |τ - τ₀| + M_V * |τ - τ₀|)) := by gcongr
      _ = (K_V : ℝ) * L_w * (2 * M_V) * |τ - τ₀| := by ring
      _ ≤ C * |τ - τ₀| := by gcongr; dsimp [C]; linarith
      _ < C * (δ / C) := mul_lt_mul_of_pos_left hdist hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  have hX_mult_diff : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, t₁ ≤ t₂ →
      ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      |(X t₂ y₂ - X t₂ y₁) - (X t₁ y₂ - X t₁ y₁)| ≤
        K_exp * (t₂ - t₁) * (X t₁ y₂ - X t₁ y₁) := by
    intro t₁ ht₁ t₂ ht₂ h12 y₁ y₂ hy12
    have hinc : ∀ y : ℝ, X t₂ y - X t₁ y = ∫ τ in t₁..t₂, V (w τ (X τ y)) := fun y ↦ by
      rw [hX_ode y t₂ ht₂, hX_ode y t₁ ht₁]
      have hi1 : IntervalIntegrable (fun τ ↦ V (w τ (X τ y))) volume 0 t₁ :=
        ((hV_cont y).mono (uIcc_subset_Icc (left_mem_Icc.mpr hT₀.le) ht₁)).intervalIntegrable
      have hi12 : IntervalIntegrable (fun τ ↦ V (w τ (X τ y))) volume t₁ t₂ :=
        ((hV_cont y).mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
    have hrew : (X t₂ y₂ - X t₂ y₁) - (X t₁ y₂ - X t₁ y₁) =
        ∫ τ in t₁..t₂, (V (w τ (X τ y₂)) - V (w τ (X τ y₁))) := by
      have hi₂ : IntervalIntegrable (fun τ ↦ V (w τ (X τ y₂))) volume t₁ t₂ :=
        ((hV_cont y₂).mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable
      have hi₁ : IntervalIntegrable (fun τ ↦ V (w τ (X τ y₁))) volume t₁ t₂ :=
        ((hV_cont y₁).mono (uIcc_subset_Icc ht₁ ht₂)).intervalIntegrable
      have hi_sub := intervalIntegral.integral_sub hi₂ hi₁
      have := hinc y₂; have := hinc y₁
      linarith
    rw [hrew]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (C := K_exp * (X t₁ y₂ - X t₁ y₁)) fun τ hτ ↦ by
        have hτ_mem : τ ∈ Icc 0 T₀ := uIcc_subset_Icc ht₁ ht₂ (uIoc_subset_uIcc hτ)
        rw [Real.norm_eq_abs]
        have hV_d := hV_lip.dist_le_mul (w τ (X τ y₂)) (w τ (X τ y₁))
        rw [Real.dist_eq, Real.dist_eq] at hV_d
        have hw_d := hw_lip τ hτ_mem τ hτ_mem (X τ y₂) (X τ y₁)
        rw [sub_self, abs_zero, mul_zero, add_zero] at hw_d
        have hX_τ := (hX_exp τ hτ_mem y₁ y₂ hy12).2
        have hX_t1 := (hX_exp t₁ ht₁ y₁ y₂ hy12).1
        have hX_nn : 0 ≤ X τ y₂ - X τ y₁ := by linarith [(hX_exp τ hτ_mem y₁ y₂ hy12).1]
        rw [abs_of_nonneg hX_nn] at hw_d
        calc |V (w τ (X τ y₂)) - V (w τ (X τ y₁))|
            ≤ (K_V : ℝ) * (L_w * (X τ y₂ - X τ y₁)) :=
              hV_d.trans (mul_le_mul_of_nonneg_left hw_d K_V.coe_nonneg)
          _ ≤ (K_V : ℝ) * (L_w * ((3 / 2 : ℝ) * (y₂ - y₁))) := by gcongr
          _ = K_exp * ((1 / 2 : ℝ) * (y₂ - y₁)) := by dsimp [K_exp]; ring
          _ ≤ K_exp * (X t₁ y₂ - X t₁ y₁) := by gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at hnorm
    exact hnorm.trans_eq (by ring)
  have hu_le_of_cap : ∀ t ∈ Icc 0 T₀, ∀ {C : ℝ}, 0 ≤ C →
      (∀ y₁ y₂ : ℝ, y₁ < y₂ → ∫ z in y₁..y₂, u₀ z ≤ C * (X t y₂ - X t y₁)) →
      ∀ᵐ x ∂volume, u t x ≤ C := by
    intro t ht C hC hcap
    obtain ⟨hu_meas, hu_bd, _, hu_id⟩ := hu_props t ht
    refine ae_le_of_intervalIntegral_le hu_meas hu_bd fun a b hab ↦ ?_
    rw [hu_id a b hab]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hinv_lt : Function.invFun (X t) a < Function.invFun (X t) b :=
        (hX_bij t ht).2.2 hlt
      have hle := hcap _ _ hinv_lt
      rwa [(hX_bij t ht).1 a, (hX_bij t ht).1 b] at hle
  have hu_int_le : ∀ t ∈ Icc 0 T₀, ∀ y₁ y₂ : ℝ, y₁ < y₂ →
      ∫ z in y₁..y₂, u₀ z ≤ X t y₂ - X t y₁ := by
    have hstep_delta : ∀ δ : ℝ, 0 < δ → ∀ t ∈ Icc 0 T₀, ∀ y₁ y₂ : ℝ, y₁ < y₂ →
        ∫ z in y₁..y₂, u₀ z ≤ (1 + δ * Real.exp (lam * T₀)) * (X t y₂ - X t y₁) := by
      intro δ hδ
      let M_cap : ℝ → ℝ := fun t ↦ 1 + δ * Real.exp (lam * t)
      let Good : Set ℝ := { t ∈ Icc 0 T₀ | ∀ s ∈ Icc 0 t, ∀ y₁ y₂ : ℝ, y₁ < y₂ →
        ∫ z in y₁..y₂, u₀ z ≤ M_cap s * (X s y₂ - X s y₁) }
      have h0_mem : (0 : ℝ) ∈ Good := by
        refine ⟨left_mem_Icc.mpr hT₀.le, fun s hs y₁ y₂ hy12 ↦ ?_⟩
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        subst hs0
        rw [hX₀ y₂, hX₀ y₁]
        have hu_ii : IntervalIntegrable u₀ volume y₁ y₂ := by
          refine IntegrableOn.intervalIntegrable ?_
          refine (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_lt_top.ne).mono'
            hu₀_meas.restrict (ae_restrict_of_ae ?_)
          filter_upwards [hu₀_bd] with z hz
          rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
          exact hz.2
        have hle_one : ∫ z in y₁..y₂, u₀ z ≤ ∫ _ in y₁..y₂, (1 : ℝ) :=
          intervalIntegral.integral_mono_ae hy12.le hu_ii intervalIntegrable_const
            (hu₀_bd.mono fun _ h ↦ h.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle_one
        have hpos : 0 < y₂ - y₁ := sub_pos.mpr hy12
        have hM0 : 1 ≤ M_cap 0 := by
          dsimp [M_cap]; have := Real.exp_pos (lam * 0); linarith [mul_pos hδ this]
        exact hle_one.trans (by nlinarith)
      have hGood_bdd : BddAbove Good := ⟨T₀, fun _ h ↦ h.1.2⟩
      let t_star : ℝ := sSup Good
      have ht_mem_Icc : t_star ∈ Icc 0 T₀ :=
        ⟨le_csSup hGood_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ h ↦ h.1.2⟩
      have ht_good : t_star ∈ Good := by
        refine ⟨ht_mem_Icc, fun s hs y₁ y₂ hy12 ↦ ?_⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · have h_cont_rhs : ContinuousOn (fun t ↦ M_cap t * (X t y₂ - X t y₁)) (Icc 0 T₀) := by
            have hX_cont : ∀ y, ContinuousOn (fun t ↦ X t y) (Icc 0 T₀) := fun y ↦
              Metric.continuousOn_iff.mpr fun t₀ ht₀ ε₁ hε₁ ↦ by
                refine ⟨ε₁ / (|M_V| + 1), by positivity, fun t ht hdt ↦ ?_⟩
                rw [Real.dist_eq] at hdt ⊢
                calc |X t y - X t₀ y| ≤ M_V * |t - t₀| := hX_time t ht t₀ ht₀ y
                  _ ≤ (|M_V| + 1) * |t - t₀| :=
                      mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (by linarith))
                        (abs_nonneg _)
                  _ < (|M_V| + 1) * (ε₁ / (|M_V| + 1)) := by
                      gcongr
                  _ = ε₁ := mul_div_cancel₀ ε₁ (by positivity)
            exact (Continuous.continuousOn (continuous_const.add
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))))).mul ((hX_cont y₂).sub (hX_cont y₁))
          have hseq : ∀ n : ℕ, ∃ tₙ ∈ Good, t_star - 1 / ((n : ℝ) + 1) < tₙ ∧ tₙ ≤ t_star := by
            intro n
            have hlt_s : t_star - 1 / ((n : ℝ) + 1) < t_star := by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith
            obtain ⟨tₙ, htₙ, hgt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt_s
            exact ⟨tₙ, htₙ, hgt, le_csSup hGood_bdd htₙ⟩
          choose tSeq htSeq_mem htSeq_gt htSeq_le using hseq
          have htSeq_lim : Tendsto tSeq atTop (𝓝 t_star) := by
            have hsub : Tendsto (fun n : ℕ ↦ t_star - 1 / ((n : ℝ) + 1)) atTop (𝓝 t_star) := by
              simpa [one_div] using
                (tendsto_const_nhds (x := t_star)).sub tendsto_one_div_add_atTop_nhds_zero_nat
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le
              hsub tendsto_const_nhds (fun n ↦ (htSeq_gt n).le) htSeq_le
          have htSeq_within : Tendsto tSeq atTop (𝓝[Icc 0 T₀] t_star) :=
            tendsto_nhdsWithin_iff.mpr ⟨htSeq_lim, Eventually.of_forall fun n ↦ (htSeq_mem n).1⟩
          have hlim := (h_cont_rhs t_star ht_mem_Icc).tendsto.comp htSeq_within
          refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
          exact (htSeq_mem n).2 (tSeq n) (right_mem_Icc.mpr (htSeq_mem n).1.1) y₁ y₂ hy12
        · obtain ⟨tₙ, htₙ, hgt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt
          exact htₙ.2 s ⟨hs.1, hgt.le⟩ y₁ y₂ hy12
      have ht_eq_T0 : t_star = T₀ := by
        by_contra hne
        have hlt_T0 : t_star < T₀ := lt_of_le_of_ne ht_mem_Icc.2 hne
        let C_cap : ℝ := M_cap T₀
        have hC_gt_one : 1 < C_cap := by
          dsimp [C_cap, M_cap]; linarith [mul_pos hδ (Real.exp_pos (lam * T₀))]
        let eta2 : ℝ := 1 / (8 * C_cap)
        have heta2_pos : 0 < eta2 := by dsimp [eta2]; positivity
        let h : ℝ := min (T₀ - t_star) (min (1 / (4 * (K_exp + 1)))
          ((3 / 8) * eta2 * δ * Real.exp (lam * t_star) / ((K_exp + 1) * C_cap)))
        have hh_pos : 0 < h := by
          dsimp [h]
          refine lt_min (sub_pos.mpr hlt_T0) (lt_min (by positivity) ?_)
          have : 0 < Real.exp (lam * t_star) := Real.exp_pos _
          positivity
        have hth_le : t_star + h ≤ T₀ := by
          have : h ≤ T₀ - t_star := min_le_left _ _
          linarith
        have hK_h1 : K_exp * h ≤ 1 / 4 := by
          have h1 : h ≤ 1 / (4 * (K_exp + 1)) := (min_le_right _ _).trans (min_le_left _ _)
          calc K_exp * h ≤ (K_exp + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
            _ ≤ (K_exp + 1) * (1 / (4 * (K_exp + 1))) := by gcongr
            _ = 1 / 4 := by field_simp
        have hK_h2 : (K_exp + 1) * h ≤ (3 / 8) * eta2 * δ * Real.exp (lam * t_star) / C_cap := by
          have h2 : h ≤ (3 / 8) * eta2 * δ * Real.exp (lam * t_star) / ((K_exp + 1) * C_cap) :=
            (min_le_right _ _).trans (min_le_right _ _)
          calc (K_exp + 1) * h
              ≤ (K_exp + 1) * ((3 / 8) * eta2 * δ * Real.exp (lam * t_star) /
                  ((K_exp + 1) * C_cap)) := by gcongr
            _ = (3 / 8) * eta2 * δ * Real.exp (lam * t_star) / C_cap := by field_simp
        have hM_star_le : M_cap t_star ≤ C_cap := by
          dsimp [C_cap, M_cap]; gcongr
        have h_next_mem : t_star + h ∈ Good := by
          refine ⟨⟨by linarith [ht_mem_Icc.1], hth_le⟩, fun s hs y₁ y₂ hy12 ↦ ?_⟩
          by_cases hst : s ≤ t_star
          · exact ht_good.2 s ⟨hs.1, hst⟩ y₁ y₂ hy12
          · have ht_lt_s : t_star < s := lt_of_not_ge hst
            have hs_mem : s ∈ Icc 0 T₀ := ⟨hs.1, hs.2.trans hth_le⟩
            let m₀ : ℝ := ∫ z in y₁..y₂, u₀ z
            let Δx_star : ℝ := X t_star y₂ - X t_star y₁
            have hΔx_pos : 0 < Δx_star := by
              have h := (hX_exp t_star ht_mem_Icc y₁ y₂ hy12.le).1
              linarith
            have hKh_s : K_exp * (s - t_star) ≤ 1 / 4 := by
              calc K_exp * (s - t_star) ≤ K_exp * h := by gcongr; linarith [hs.2]
                _ ≤ 1 / 4 := hK_h1
            have hKgap_s : K_exp * (s - t_star) * C_cap ≤
                (3 / 8) * eta2 * δ * Real.exp (lam * t_star) := by
              calc K_exp * (s - t_star) * C_cap
                  ≤ (K_exp + 1) * h * C_cap := by gcongr <;> linarith [hs.2]
                _ ≤ ((3 / 8) * eta2 * δ * Real.exp (lam * t_star) / C_cap) * C_cap := by gcongr
                _ = (3 / 8) * eta2 * δ * Real.exp (lam * t_star) := by field_simp
            by_cases hCaseA : m₀ ≤ (1 + (1 - eta2) * δ * Real.exp (lam * t_star)) * Δx_star
            · have hmul_s := hX_mult_diff t_star ht_mem_Icc s hs_mem ht_lt_s.le y₁ y₂ hy12.le
              have hlow_s : (1 - K_exp * (s - t_star)) * Δx_star ≤ X s y₂ - X s y₁ := by
                have := (abs_le.mp hmul_s).1
                dsimp [Δx_star] at this ⊢; linarith
              have hgap_s : K_exp * (s - t_star) * M_cap t_star ≤
                  eta2 * δ * Real.exp (lam * t_star) := by
                calc K_exp * (s - t_star) * M_cap t_star
                    ≤ K_exp * (s - t_star) * C_cap := by gcongr
                  _ ≤ (3 / 8) * eta2 * δ * Real.exp (lam * t_star) := hKgap_s
                  _ ≤ eta2 * δ * Real.exp (lam * t_star) := by
                      have : 0 ≤ eta2 * δ * Real.exp (lam * t_star) := by positivity
                      linarith
              have hM_step : 1 + (1 - eta2) * δ * Real.exp (lam * t_star) ≤
                  M_cap t_star * (1 - K_exp * (s - t_star)) := by
                have heq : 1 + (1 - eta2) * δ * Real.exp (lam * t_star) =
                    M_cap t_star - eta2 * δ * Real.exp (lam * t_star) := by dsimp [M_cap]; ring
                linarith
              have hM_mono : M_cap t_star ≤ M_cap s := by
                dsimp [M_cap]; gcongr
              have hM_nn : 0 ≤ M_cap t_star := by dsimp [M_cap]; positivity
              calc m₀ ≤ (1 + (1 - eta2) * δ * Real.exp (lam * t_star)) * Δx_star := hCaseA
                _ ≤ M_cap t_star * (1 - K_exp * (s - t_star)) * Δx_star := by gcongr
                _ = M_cap t_star * ((1 - K_exp * (s - t_star)) * Δx_star) := by ring
                _ ≤ M_cap t_star * (X s y₂ - X s y₁) := by gcongr
                _ ≤ M_cap s * (X s y₂ - X s y₁) := by
                    gcongr
                    have := (hX_exp s hs_mem y₁ y₂ hy12.le).1
                    linarith
            · have hCaseB : (1 + (1 - eta2) * δ * Real.exp (lam * t_star)) * Δx_star < m₀ :=
                lt_of_not_ge hCaseA
              have hmono := caseB_monotone_aux hε hV_lip hV_anti hη hT₀ ht_mem_Icc hs_mem ht_lt_s
                hδ rfl rfl rfl hKh_s hKgap_s hy12 rfl hCaseB
                (ht_good.2 t_star (right_mem_Icc.mpr ht_mem_Icc.1))
                hX_exp hX_time (fun t ht y ↦ (hX_bij t ht).2.1 y) hV_cont hX_ode
                (fun τ hτ a b hab ↦ hX_mult_diff t_star ht_mem_Icc τ
                  ⟨ht_mem_Icc.1.trans hτ.1, hτ.2.trans hs_mem.2⟩ hτ.1 a b hab)
                hu_le_of_cap hu_props
              exact (ht_good.2 t_star (right_mem_Icc.mpr ht_mem_Icc.1) y₁ y₂ hy12).trans hmono
        have hbad : t_star + h ≤ t_star := le_csSup hGood_bdd h_next_mem
        linarith
      intro t ht y₁ y₂ hy12
      have ht_good' : T₀ ∈ Good := ht_eq_T0 ▸ ht_good
      have hle := ht_good'.2 t ht y₁ y₂ hy12
      have hM_le : M_cap t ≤ 1 + δ * Real.exp (lam * T₀) := by
        dsimp [M_cap]; gcongr; exact ht.2
      have hX_nn : 0 ≤ X t y₂ - X t y₁ := by
        have := (hX_exp t ht y₁ y₂ hy12.le).1; linarith
      exact hle.trans (mul_le_mul_of_nonneg_right hM_le hX_nn)
    intro t ht y₁ y₂ hy12
    have htend : Tendsto (fun n : ℕ ↦
        (1 + (1 / ((n : ℝ) + 1)) * Real.exp (lam * T₀)) * (X t y₂ - X t y₁))
        atTop (𝓝 ((1 + 0 * Real.exp (lam * T₀)) * (X t y₂ - X t y₁))) :=
      (tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)).mul tendsto_const_nhds
    have hlim : Tendsto (fun n : ℕ ↦
        (1 + (1 / ((n : ℝ) + 1)) * Real.exp (lam * T₀)) * (X t y₂ - X t y₁))
        atTop (𝓝 (X t y₂ - X t y₁)) := by
      simpa using htend
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    exact hstep_delta (1 / ((n : ℝ) + 1)) (by positivity) t ht y₁ y₂ hy12
  have hu_ae_bd : ∀ t ∈ Icc 0 T₀, ∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1 := fun t ht ↦ by
    have hu_upper : ∀ᵐ x ∂volume, u t x ≤ 1 :=
      hu_le_of_cap t ht zero_le_one fun y₁ y₂ hy ↦ by
        simpa using hu_int_le t ht y₁ y₂ hy
    filter_upwards [(hu_props t ht).2.1, hu_upper] with x hx1 hx2
    exact ⟨hx1.1, hx2⟩
  have hw_bd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1 := by
    intro t ht x
    obtain ⟨hu_meas, _, hu_conv, _⟩ := hu_props t ht
    obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
    have hk_int : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int x
    have hk_one : ∫ ξ : ℝ, kernelMeasRep ε η (x - ξ) = 1 := by
      simpa [sub_eq_add_neg] using
        (integral_sub_left_eq_self (kernelMeasRep ε η) volume x).trans hkm_one
    have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x := ae_iff.mpr (by simp)
    have hae : (fun ξ : ℝ ↦ nonlocalKernel ε η (x - ξ) * u t ξ) =ᵐ[volume]
        (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u t ξ) :=
      hne.mono fun ξ hξ ↦ by
        simp only [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hξ))]
    have hprod_int : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u t ξ) volume := by
      have hrep_m : AEStronglyMeasurable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume :=
        ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      refine hk_int.mono' (hrep_m.mul hu_meas) ?_
      filter_upwards [hu_ae_bd t ht] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), abs_of_nonneg hξ.1]
      exact mul_le_of_le_one_right (hkm_nn _) hξ.2
    rw [← hu_conv x, nonlocalConv_apply, integral_congr_ae hae]
    refine ⟨integral_nonneg_of_ae ((hu_ae_bd t ht).mono fun ξ hξ ↦
      mul_nonneg (hkm_nn _) hξ.1), ?_⟩
    have hle : ∫ ξ : ℝ, kernelMeasRep ε η (x - ξ) * u t ξ ≤
        ∫ ξ : ℝ, kernelMeasRep ε η (x - ξ) :=
      integral_mono_ae hprod_int hk_int ((hu_ae_bd t ht).mono fun ξ hξ ↦
        mul_le_of_le_one_right (hkm_nn _) hξ.2)
    exact hle.trans_eq hk_one
  refine ⟨hu_ae_bd, hw_bd, ?_⟩
  let uMk : ℝ × ℝ → ℝ := hu_joint_meas.mk (Function.uncurry u)
  have huMk_meas : Measurable uMk := hu_joint_meas.stronglyMeasurable_mk.measurable
  have hu_eq_mk : Function.uncurry u =ᵐ[volume.restrict (Icc 0 T₀ ×ˢ univ)] uMk :=
    hu_joint_meas.ae_eq_mk
  have hvol_eq : (volume : Measure (ℝ × ℝ)).restrict (Icc 0 T₀ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc 0 T₀)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hprod_mk : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Icc 0 T₀)).prod (volume : Measure ℝ),
      0 ≤ uMk p ∧ uMk p ≤ 1 := by
    have hset : MeasurableSet { p : ℝ × ℝ | 0 ≤ uMk p ∧ uMk p ≤ 1 } :=
      (measurableSet_le measurable_const huMk_meas).inter
        (measurableSet_le huMk_meas measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hset]
    have hae_slice : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T₀)),
        ∀ᵐ x ∂volume, Function.uncurry u (t, x) = uMk (t, x) :=
      Measure.ae_ae_of_ae_prod (hvol_eq ▸ hu_eq_mk)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_slice] with t ht htslice
    filter_upwards [hu_ae_bd t ht, htslice] with x hx heq
    rw [← heq]
    exact hx
  rw [hvol_eq]
  filter_upwards [hvol_eq ▸ hu_eq_mk, hprod_mk] with p heq hbd
  dsimp only [Function.uncurry] at heq
  rw [heq]
  exact hbd

end MaxPrinciple

end Papers.arxiv_2311_14528
