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

public import Papers.arxiv_2311_14528.CharPushforward
public import Papers.arxiv_2311_14528.KernelBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Linear Transport Pushforward Solution along Lipschitz Velocity (`arXiv:2311.14528`)

This module constructs the Lagrangian pushforward density `u_b` solving the Cauchy problem for
the linear transport equation $\partial_t u_b + \partial_x (b(t, x) u_b) = 0$ with initial datum
`u₀ ∈ [0, 1]` along the characteristic flow of a continuous, bounded, spatially Lipschitz
velocity field `b`:

* `exists_linear_pushforward`: constructs `u_b(t, x) = u₀(X_b(0, x, t)) * ∂_x X_b(0, x, t)`
  satisfying uniform `L^∞` bounds `0 ≤ u_b ≤ exp(L_b T)` on `[0, T]`, the characteristic
  convolution representation `(u_b * η_ε)(t, x) = ∫ η_ε(x - X_b(t, y, 0)) u₀(y) dy`, and the
  distributional weak formulation on `[0, T) × ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section LinearPushforward

private lemma charLine_inv_joint_continuous {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b L_b : ℝ} (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b) (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|) :
    Continuous (fun p : ℝ × ℝ ↦ charLine id b 0 p.2 p.1) := by
  have hMb : 0 ≤ M_b := (abs_nonneg _).trans (hb_bd 0 0)
  have hV_id : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  refine continuous_iff_continuousAt.mpr fun (t₀, x₀) ↦ ?_
  refine Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  let E : ℝ := Real.exp (L_b * (|t₀| + 1))
  let C : ℝ := E * (M_b + 1) + 1
  have hE_pos : 0 < E := Real.exp_pos _
  have hC : 0 < C := by positivity
  refine ⟨min 1 (δ / C), lt_min zero_lt_one (div_pos hδ hC), fun (t, x) hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  have hexp := (charLine_exp_bounds_of_lip hV_id hb_cont hLb hb_lip 0 t₀).2
  have hE_le : Real.exp (((1 : NNReal) : ℝ) * L_b * |0 - t₀|) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    rw [NNReal.coe_one, one_mul, zero_sub, abs_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hLb
  have hlip_t₀ : ∀ y₁ y₂ : ℝ, |charLine id b 0 y₁ t₀ - charLine id b 0 y₂ t₀| ≤ E * |y₁ - y₂| := by
    intro y₁ y₂
    rcases le_total y₁ y₂ with hle | hle
    · have h := hexp y₁ y₂ hle
      have hnn : 0 ≤ charLine id b 0 y₂ t₀ - charLine id b 0 y₁ t₀ :=
        le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h.1
      rw [abs_sub_comm (charLine id b 0 y₁ t₀), abs_of_nonneg hnn, abs_sub_comm y₁,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.2.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr hle))
    · have h := hexp y₂ y₁ hle
      have hnn : 0 ≤ charLine id b 0 y₁ t₀ - charLine id b 0 y₂ t₀ :=
        le_trans (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hle)) h.1
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.2.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr hle))
  have hcomp : charLine id b 0 x t = charLine id b 0 (charLine id b t₀ x t) t₀ :=
    (charLine_comp_of_lip hV_id hb_cont hb_lip t t₀ 0 x).symm
  have htm : |charLine id b t₀ x t - x| ≤ M_b * |t₀ - t| :=
    charLine_time_diff_le hV_id hb_cont hb_lip hb_bd t₀ x t
  have htime : |charLine id b 0 x t - charLine id b 0 x t₀| ≤ E * (M_b * |t - t₀|) := by
    rw [hcomp]
    refine (hlip_t₀ _ _).trans ?_
    rw [abs_sub_comm t t₀]
    exact mul_le_mul_of_nonneg_left htm hE_pos.le
  have hspace : |charLine id b 0 x t₀ - charLine id b 0 x₀ t₀| ≤ E * |x - x₀| := hlip_t₀ x x₀
  have hm1 : |t - t₀| < δ / C := hdist.1.trans_le (min_le_right _ _)
  have hm2 : |x - x₀| < δ / C := hdist.2.trans_le (min_le_right _ _)
  calc |charLine id b 0 x t - charLine id b 0 x₀ t₀|
      ≤ |charLine id b 0 x t - charLine id b 0 x t₀| +
          |charLine id b 0 x t₀ - charLine id b 0 x₀ t₀| := abs_sub_le _ _ _
    _ ≤ E * (M_b * |t - t₀|) + E * |x - x₀| := add_le_add htime hspace
    _ ≤ E * (M_b * (δ / C)) + E * (δ / C) := by gcongr
    _ = (E * (M_b + 1)) * (δ / C) := by ring
    _ < C * (δ / C) := by gcongr; dsimp [C]; linarith
    _ = δ := mul_div_cancel₀ δ hC.ne'

/-- Constructs the linear transport pushforward density `u_b` of `u₀` along the characteristic
flow `charLine id b` for a continuous, bounded, uniformly spatially Lipschitz velocity `b`. -/
theorem exists_linear_pushforward {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {b : ℝ → ℝ → ℝ} (hb_cont : Continuous (uncurry b))
    {M_b L_b : ℝ} (hb_bd : ∀ t x : ℝ, |b t x| ≤ M_b) (hLb : 0 ≤ L_b)
    (hb_lip : ∀ t x₁ x₂ : ℝ, |b t x₁ - b t x₂| ≤ L_b * |x₁ - x₂|)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x : ℝ ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    let K : ℝ := Real.exp (L_b * T)
    ∃ u_b : ℝ → ℝ → ℝ,
      AEStronglyMeasurable (uncurry u_b) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
      (∀ t : ℝ, t ∈ Icc 0 T → AEStronglyMeasurable (u_b t) volume) ∧
      (∀ t : ℝ, t ∈ Icc 0 T → ∀ x : ℝ, 0 ≤ u_b t x ∧ u_b t x ≤ K) ∧
      (∀ t : ℝ, t ∈ Icc 0 T → ∀ x : ℝ,
        nonlocalConv ε η (u_b t) x =
          ∫ y : ℝ, nonlocalKernel ε η (x - charLine id b t y 0) * u₀ y) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Iio T ×ˢ univ →
        (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u_b t x *
            (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) +
          ∫ x : ℝ, u₀ x * φ (0, x) = 0) := by
  intro K
  have hMb : 0 ≤ M_b := (abs_nonneg _).trans (hb_bd 0 0)
  have hK_ge : 1 ≤ K := Real.one_le_exp (mul_nonneg hLb hT.le)
  have hK_pos : 0 < K := Real.exp_pos _
  have hV_id : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  let u₀Clamped : ℝ → ℝ := fun z ↦ max 0 (min 1 (hu₀_meas.mk u₀ z))
  have hu₀_cl_ae : u₀ =ᵐ[volume] u₀Clamped := by
    filter_upwards [hu₀_meas.ae_eq_mk, hu₀_bd] with z hz hbd
    dsimp [u₀Clamped]; rw [← hz, min_eq_right hbd.2, max_eq_right hbd.1]
  have hu₀_cl_meas : Measurable u₀Clamped :=
    measurable_const.max (measurable_const.min hu₀_meas.stronglyMeasurable_mk.measurable)
  have hu₀_cl_bd : ∀ z : ℝ, 0 ≤ u₀Clamped z ∧ u₀Clamped z ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let gFwd : ℝ → ℝ → ℝ := fun t y ↦ charLine id b t y 0
  let gInv : ℝ → ℝ → ℝ := fun t x ↦ charLine id b 0 x t
  let u_b : ℝ → ℝ → ℝ := fun t x ↦ u₀Clamped (gInv t x) * deriv (gInv t) x
  have hgInv_cont : Continuous (fun p : ℝ × ℝ ↦ gInv p.1 p.2) :=
    charLine_inv_joint_continuous hb_cont hb_bd hLb hb_lip
  have hg_invs : ∀ t : ℝ, (∀ x : ℝ, gFwd t (gInv t x) = x) ∧ (∀ y : ℝ, gInv t (gFwd t y) = y) :=
    fun t ↦
      ⟨fun x ↦ charLine_inv_of_lip hV_id hb_cont hb_lip t 0 x,
       fun y ↦ charLine_inv_of_lip hV_id hb_cont hb_lip 0 t y⟩
  have hgFwd_props : ∀ t ∈ Icc (0 : ℝ) T,
      StrictMono (gFwd t) ∧ LipschitzWith ⟨K, hK_pos.le⟩ (gFwd t) ∧
      (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → K⁻¹ * (y₂ - y₁) ≤ gFwd t y₂ - gFwd t y₁) := by
    intro t ht
    have hexp := charLine_exp_bounds_of_lip hV_id hb_cont hLb hb_lip t 0
    have hE_le : Real.exp (((1 : NNReal) : ℝ) * L_b * |t - 0|) ≤ K := by
      refine Real.exp_le_exp.mpr ?_
      rw [NNReal.coe_one, one_mul, sub_zero, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hLb
    have hE_lo : K⁻¹ ≤ Real.exp (-(((1 : NNReal) : ℝ) * L_b) * |t - 0|) := by
      rw [← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      rw [NNReal.coe_one, one_mul, sub_zero, abs_of_nonneg ht.1]
      nlinarith [ht.2, hLb]
    have hbd_ord : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
        K⁻¹ * (y₂ - y₁) ≤ gFwd t y₂ - gFwd t y₁ ∧ gFwd t y₂ - gFwd t y₁ ≤ K * (y₂ - y₁) := by
      intro y₁ y₂ h12
      have h := hexp.2 y₁ y₂ h12
      refine ⟨le_trans (mul_le_mul_of_nonneg_right hE_lo (sub_nonneg.mpr h12)) h.1,
        le_trans h.2 (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr h12))⟩
    refine ⟨hexp.1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_,
      fun y₁ y₂ h12 ↦ (hbd_ord y₁ y₂ h12).1⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y₁ y₂ with h12 | h21
    · rw [abs_sub_comm (gFwd t y₁), abs_of_nonneg (sub_nonneg.mpr (hexp.1.monotone h12)),
        abs_sub_comm y₁, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact (hbd_ord y₁ y₂ h12).2
    · rw [abs_of_nonneg (sub_nonneg.mpr (hexp.1.monotone h21)),
        abs_of_nonneg (sub_nonneg.mpr h21)]
      exact (hbd_ord y₂ y₁ h21).2
  have hgInv_props : ∀ t ∈ Icc (0 : ℝ) T,
      StrictMono (gInv t) ∧ LipschitzWith ⟨K, hK_pos.le⟩ (gInv t) := by
    intro t ht
    have hexp := charLine_exp_bounds_of_lip hV_id hb_cont hLb hb_lip 0 t
    have hE_le : Real.exp (((1 : NNReal) : ℝ) * L_b * |0 - t|) ≤ K := by
      refine Real.exp_le_exp.mpr ?_
      rw [NNReal.coe_one, one_mul, zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 hLb
    refine ⟨hexp.1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x₁ x₂ with h12 | h21
    · have h := (hexp.2 x₁ x₂ h12).2
      rw [abs_sub_comm (gInv t x₁), abs_of_nonneg (sub_nonneg.mpr (hexp.1.monotone h12)),
        abs_sub_comm x₁, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact h.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr h12))
    · have h := (hexp.2 x₂ x₁ h21).2
      rw [abs_of_nonneg (sub_nonneg.mpr (hexp.1.monotone h21)),
        abs_of_nonneg (sub_nonneg.mpr h21)]
      exact h.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr h21))
  have hu_joint_meas : AEStronglyMeasurable (uncurry u_b)
      (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ u₀Clamped (gInv p.1 p.2)) :=
      hu₀_cl_meas.comp hgInv_cont.measurable
    have hm2 : StronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (gInv p.1) p.2) :=
      stronglyMeasurable_deriv_with_param hgInv_cont
    exact (hm1.stronglyMeasurable.mul hm2).aestronglyMeasurable.restrict
  have hu_slice_meas : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (u_b t) volume := fun t ht ↦
    ((hu₀_cl_meas.comp ((hgInv_props t ht).2.continuous.measurable)).mul
      (measurable_deriv (gInv t))).aestronglyMeasurable
  have hu_pt_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, 0 ≤ u_b t x ∧ u_b t x ≤ K := fun t ht x ↦ by
    have hd_nn : 0 ≤ deriv (gInv t) x := (hgInv_props t ht).1.monotone.deriv_nonneg
    have hd_le : deriv (gInv t) x ≤ K := by
      have hn := norm_deriv_le_of_lipschitz (hgInv_props t ht).2 (x₀ := x)
      rwa [Real.norm_eq_abs, abs_of_nonneg hd_nn] at hn
    have hcl := hu₀_cl_bd (gInv t x)
    exact ⟨mul_nonneg hcl.1 hd_nn, (mul_le_mul hcl.2 hd_le hd_nn zero_le_one).trans_eq (one_mul _)⟩
  have hu_int_id : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, u_b t x = ∫ y in (gInv t a)..(gInv t b), u₀ y := by
    intro t ht a b hab
    have hAC : AbsolutelyContinuousOnInterval (gInv t) a b :=
      ((hgInv_props t ht).2.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
    have hu_on : IntegrableOn u₀Clamped (uIcc (gInv t a) (gInv t b)) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_lt_top.ne).mono'
        hu₀_cl_meas.aestronglyMeasurable.restrict (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_cl_bd y).1]
      exact (hu₀_cl_bd y).2
    have hsub := hAC.integral_deriv_smul_comp_of_monotoneOn hab
      ((hgInv_props t ht).1.monotone.monotoneOn _) hu_on.intervalIntegrable
    simp only [smul_eq_mul] at hsub
    have hcomm : ∫ x in a..b, u_b t x = ∫ x in a..b, deriv (gInv t) x * u₀Clamped (gInv t x) :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm, hsub]
    exact intervalIntegral.integral_congr_ae (hu₀_cl_ae.symm.mono fun _ h _ ↦ h)
  have hu_conv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      nonlocalConv ε η (u_b t) x = ∫ y : ℝ, nonlocalKernel ε η (x - gFwd t y) * u₀ y := by
    intro t ht x
    obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
    have hk_int : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int x
    have hne_x : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ x := ae_iff.mpr (by simp)
    have hae_lhs : (fun ξ : ℝ ↦ nonlocalKernel ε η (x - ξ) * u_b t ξ) =ᵐ[volume]
        (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u_b t ξ) := by
      filter_upwards [hne_x] with ξ hξ
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hξ))]
    have hsub_ae : (fun z : ℝ ↦ kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z) =ᵐ[volume]
        (fun z : ℝ ↦ nonlocalKernel ε η (x - gFwd t z) * u₀ z) := by
      have hne_g : ∀ᵐ z : ℝ ∂volume, gFwd t z ≠ x := by
        have hsub : ({z : ℝ | gFwd t z = x} : Set ℝ).Subsingleton := fun z₁ hz₁ z₂ hz₂ ↦
          (hgFwd_props t ht).1.injective (hz₁.trans hz₂.symm)
        simp only [ae_iff, not_not]; exact hsub.measure_zero volume
      filter_upwards [hne_g, hu₀_cl_ae] with z hz hzu
      rw [← hzu, hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hz))]
    have hint_rhs : Integrable (fun z : ℝ ↦ nonlocalKernel ε η (x - gFwd t z) * u₀ z) volume :=
      (hη.integral_nonlocalKernel_comp_bounds_of_expanding hε
        (c := K⁻¹) (inv_pos.mpr hK_pos) (hgFwd_props t ht).2.1 (hgFwd_props t ht).2.2
        hu₀_meas hu₀_bd x).1
    have hint_rhs_cl : Integrable (fun z : ℝ ↦ kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z)
        volume := hint_rhs.congr hsub_ae.symm
    have hint_lhs_rep : Integrable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ) * u_b t ξ) volume := by
      have hm_rep : AEStronglyMeasurable (fun ξ : ℝ ↦ kernelMeasRep ε η (x - ξ)) volume :=
        ((hη.measurable_kernelMeasRep ε).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      refine (hk_int.const_mul K).mono' (hm_rep.mul (hu_slice_meas t ht))
        (Eventually.of_forall fun ξ ↦ ?_)
      have hbd := hu_pt_bd t ht ξ
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), abs_of_nonneg hbd.1]
      calc kernelMeasRep ε η (x - ξ) * u_b t ξ ≤ kernelMeasRep ε η (x - ξ) * K :=
            mul_le_mul_of_nonneg_left hbd.2 (hkm_nn _)
        _ = K * kernelMeasRep ε η (x - ξ) := mul_comm _ _
    have hstep_n : ∀ n : ℕ,
        ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u_b t ξ =
        ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z := fun n ↦ by
      have hAC : AbsolutelyContinuousOnInterval (gInv t) (-(n : ℝ)) n :=
        ((hgInv_props t ht).2.lipschitzOnWith
          (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
      have hsub := hAC.integral_deriv_smul_comp_of_monotoneOn (neg_le_self (Nat.cast_nonneg n))
        ((hgInv_props t ht).1.monotone.monotoneOn _) hint_rhs_cl.intervalIntegrable
      simp only [smul_eq_mul] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [(hg_invs t).1 ξ]
      dsimp [u_b]
      ring
    have htend_lhs : Tendsto (fun n : ℕ ↦
        ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u_b t ξ) atTop
        (𝓝 (∫ ξ : ℝ, kernelMeasRep ε η (x - ξ) * u_b t ξ)) := by
      have hrew : (fun n : ℕ ↦ ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u_b t ξ) =
          fun n : ℕ ↦ ∫ ξ : ℝ,
            (Ioc (-(n : ℝ)) n).indicator (fun ξ ↦ kernelMeasRep ε η (x - ξ) * u_b t ξ) ξ := by
        ext n
        rw [intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg n)),
          integral_indicator measurableSet_Ioc]
      rw [hrew]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ ↦ |kernelMeasRep ε η (x - ξ) * u_b t ξ|)
        (Eventually.of_forall fun n ↦
          (hint_lhs_rep.indicator measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]
          by_cases h : ξ ∈ Ioc (-(n : ℝ)) n
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
        hint_lhs_rep.norm (Eventually.of_forall fun ξ ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
      have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have hmem : ξ ∈ Ioc (-(n : ℝ)) n :=
        ⟨by linarith [neg_le_abs ξ], (le_abs_self ξ).trans (by linarith)⟩
      dsimp only; rw [Set.indicator_of_mem hmem]
    have htend_rhs : Tendsto (fun n : ℕ ↦
        ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z) atTop
        (𝓝 (∫ z : ℝ, kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z)) := by
      have hrew : (fun n : ℕ ↦
          ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
            kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z) =
          fun n : ℕ ↦ ∫ z : ℝ,
            (Ioc (gInv t (-(n : ℝ))) (gInv t n)).indicator
              (fun z ↦ kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z) z := by
        ext n
        rw [intervalIntegral.integral_of_le
            ((hgInv_props t ht).1.monotone (neg_le_self (Nat.cast_nonneg n))),
          integral_indicator measurableSet_Ioc]
      rw [hrew]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ |kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z|)
        (Eventually.of_forall fun n ↦
          (hint_rhs_cl.indicator measurableSet_Ioc).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          by_cases h : z ∈ Ioc (gInv t (-(n : ℝ))) (gInv t n)
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
        hint_rhs_cl.norm (Eventually.of_forall fun z ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt |gFwd t z|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩)
      have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have hlt1 : -(n : ℝ) < gFwd t z := by linarith [neg_le_abs (gFwd t z)]
      have hle2 : gFwd t z ≤ (n : ℝ) := (le_abs_self (gFwd t z)).trans (by linarith)
      have hmem : z ∈ Ioc (gInv t (-(n : ℝ))) (gInv t n) := by
        rw [mem_Ioc]
        refine ⟨?_, ?_⟩
        · have hs := (hgInv_props t ht).1 hlt1; rwa [(hg_invs t).2 z] at hs
        · have hs := (hgInv_props t ht).1.monotone hle2; rwa [(hg_invs t).2 z] at hs
      dsimp only; rw [Set.indicator_of_mem hmem]
    have heq_step : (fun n : ℕ ↦ ∫ ξ in (-(n : ℝ))..(n : ℝ), kernelMeasRep ε η (x - ξ) * u_b t ξ) =
        fun n : ℕ ↦ ∫ z in (gInv t (-(n : ℝ)))..(gInv t (n : ℝ)),
          kernelMeasRep ε η (x - gFwd t z) * u₀Clamped z := funext hstep_n
    rw [heq_step] at htend_lhs
    have hlim_eq := tendsto_nhds_unique htend_lhs htend_rhs
    rw [nonlocalConv_apply, integral_congr_ae hae_lhs, hlim_eq]
    exact integral_congr_ae hsub_ae
  refine ⟨u_b, hu_joint_meas, hu_slice_meas, hu_pt_bd, hu_conv, fun φ hφ hsupp hsub_T ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Iio T ×ˢ Ioo (-R) R := by
    obtain ⟨C, hC⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max C 0 + 1, by positivity, fun p hp ↦ ?_⟩
    have hcb := hC hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs] at hcb
    exact ⟨(hsub_T hp).1,
      ⟨by linarith [(abs_le.mp hcb.2).1, le_max_left C 0],
       by linarith [(abs_le.mp hcb.2).2, le_max_left C 0]⟩⟩
  let M : ℝ := R + M_b * T
  have hM_ge : R ≤ M := by dsimp [M]; linarith [mul_nonneg hMb hT.le]
  let φ_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  let φ_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hφ_t_cont : Continuous φ_t :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_x_cont : Continuous φ_x :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ_deriv_t : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = φ_t (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hφ_deriv_x : ∀ t x : ℝ, deriv (fun y ↦ φ (t, y)) x = φ_x (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hd).deriv
  have hφ_out : ∀ p : ℝ × ℝ, p ∉ Iio T ×ˢ Ioo (-R) R →
      φ p = 0 ∧ φ_t p = 0 ∧ φ_x p = 0 := fun p hp ↦ by
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hp (hR_sub hm)]
        with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]; exact fderiv_const_apply (0 : ℝ)
    refine ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hR_sub hm), ?_, ?_⟩ <;>
      simp [φ_t, φ_x, hf0]
  let F : ℝ × ℝ → ℝ := fun (t, y) ↦
    φ_t (t, gFwd t y) + b t (gFwd t y) * φ_x (t, gFwd t y)
  have hX_cont : Continuous (fun p : ℝ × ℝ ↦ gFwd p.1 p.2) :=
    continuous_charLine_of_lip hV_id hb_cont hb_lip hb_bd hLb
  have hF_cont : Continuous F := by
    have hb_comp : Continuous (fun p : ℝ × ℝ ↦ b p.1 (gFwd p.1 p.2)) :=
      hb_cont.comp (continuous_fst.prodMk hX_cont)
    exact (hφ_t_cont.comp (continuous_fst.prodMk hX_cont)).add
      (hb_comp.mul (hφ_x_cont.comp (continuous_fst.prodMk hX_cont)))
  have hF_deriv : ∀ t y : ℝ, HasDerivAt (fun s ↦ φ (s, gFwd s y)) (F (t, y)) t := fun t y ↦ by
    have hdγ : HasDerivAt (fun s ↦ (s, gFwd s y)) (1, b t (gFwd t y)) t :=
      (hasDerivAt_id t).prodMk (charLine_hasDerivAt_of_lip hV_id hb_cont hb_lip y 0 t)
    have hcomp := (hφ.differentiable (by simp) (t, gFwd t y)).hasFDerivAt.comp_hasDerivAt t hdγ
    have hlin : (fderiv ℝ φ (t, gFwd t y)) (1, b t (gFwd t y)) = F (t, y) := by
      have hvec : ((1, b t (gFwd t y)) : ℝ × ℝ) =
          ((1, 0) : ℝ × ℝ) + b t (gFwd t y) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul]
    exact hlin ▸ hcomp
  let u₀_sc : ℝ → ℝ := fun y ↦ K⁻¹ * u₀ y
  let u_sc : ℝ → ℝ → ℝ := fun t x ↦ K⁻¹ * u_b t x
  have hu₀_sc_meas : AEStronglyMeasurable u₀_sc volume := hu₀_meas.const_mul K⁻¹
  have hu₀_sc_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀_sc y ∧ u₀_sc y ≤ 1 := by
    filter_upwards [hu₀_bd] with y hy
    refine ⟨mul_nonneg (inv_nonneg.mpr hK_pos.le) hy.1, ?_⟩
    calc K⁻¹ * u₀ y ≤ K⁻¹ * 1 := mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr hK_pos.le)
      _ = K⁻¹ := mul_one _
      _ ≤ 1 := inv_le_one_of_one_le₀ hK_ge
  have hslice_eq : ∀ t ∈ Ioc (0 : ℝ) T,
      (∫ x : ℝ, u_b t x *
          (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ y in (-M)..M, u₀ y * F (t, y) := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    let ψ_t : ℝ → ℝ := fun x ↦ φ_t (t, x) + b t x * φ_x (t, x)
    have hψ_cont : Continuous ψ_t :=
      (hφ_t_cont.comp (continuous_const.prodMk continuous_id)).add
        ((hb_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hφ_x_cont.comp (continuous_const.prodMk continuous_id)))
    have hψ_supp : HasCompactSupport ψ_t := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro x hx; by_contra hnot
      have hnot_prod : (t, x) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦ hnot (Ioo_subset_Icc_self hm.2)
      obtain ⟨_, ht0, hx0⟩ := hφ_out (t, x) hnot_prod
      exact hx (by dsimp [ψ_t]; rw [ht0, hx0, mul_zero, add_zero])
    have hint_rewrite : (∫ x : ℝ, u_b t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ x : ℝ, K * (u_sc t x * ψ_t x) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u_sc, ψ_t]
      rw [hφ_deriv_t, hφ_deriv_x]
      have heq : K * (K⁻¹ * u_b t x * (φ_t (t, x) + b t x * φ_x (t, x))) =
          u_b t x * (φ_t (t, x) + b t x * φ_x (t, x)) := by
        rw [← mul_assoc K (K⁻¹ * u_b t x), ← mul_assoc K K⁻¹, mul_inv_cancel₀ hK_pos.ne', one_mul]
      rw [heq]
    have hut_sc_bd : ∀ᵐ x : ℝ ∂volume, 0 ≤ u_sc t x ∧ u_sc t x ≤ 1 :=
      Eventually.of_forall fun x ↦ by
        have h := hu_pt_bd t ht_icc x
        exact ⟨mul_nonneg (inv_nonneg.mpr hK_pos.le) h.1,
          by calc K⁻¹ * u_b t x
                ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hK_pos.le)
              _ = 1 := inv_mul_cancel₀ hK_pos.ne'⟩
    have hut_sc_id : ∀ c d : ℝ, c ≤ d →
        ∫ x in c..d, u_sc t x = ∫ y in (charLine id b 0 c t)..(charLine id b 0 d t), u₀_sc y := by
      intro c d hcd
      dsimp [u_sc, u₀_sc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hu_int_id t ht_icc c d hcd]
    have hpush := integral_mul_eq_integral_comp_charLine hV_id hb_cont hLb hb_lip
      hu₀_sc_meas hu₀_sc_bd ((hu_slice_meas t ht_icc).const_mul K⁻¹) hut_sc_bd hut_sc_id
      hψ_cont hψ_supp
    rw [hint_rewrite, integral_const_mul, hpush, ← integral_const_mul]
    have hcongr_K : (∫ y : ℝ, K * (u₀_sc y * ψ_t (gFwd t y))) =
        ∫ y : ℝ, u₀ y * F (t, y) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [u₀_sc, ψ_t, F, gFwd]
      rw [← mul_assoc K (K⁻¹ * u₀ y), ← mul_assoc K K⁻¹, mul_inv_cancel₀ hK_pos.ne', one_mul]
    rw [hcongr_K]
    have hF_out : ∀ y : ℝ, y ∉ Ioc (-M) M → F (t, y) = 0 := fun y hy ↦ by
      have hnot : (t, gFwd t y) ∉ Iio T ×ˢ Ioo (-R) R := by
        intro hm
        have hX := charLine_time_diff_le hV_id hb_cont hb_lip hb_bd t y 0
        rw [sub_zero, abs_of_nonneg ht.1.le] at hX
        have h1 : |gFwd t y| < R := abs_lt.mpr hm.2
        have h2 : |y| - |gFwd t y| ≤ |gFwd t y - y| := by
          simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub y (gFwd t y)
        have hlt_M : |y| < M := by
          calc |y| ≤ |gFwd t y| + |gFwd t y - y| := by linarith
            _ < R + M_b * T := by nlinarith [ht.2]
        exact hy ⟨(abs_lt.mp hlt_M).1, (abs_lt.mp hlt_M).2.le⟩
      obtain ⟨_, ht0, hx0⟩ := hφ_out (t, gFwd t y) hnot
      dsimp [F]; rw [ht0, hx0, mul_zero, add_zero]
    have heq_ind : (fun y : ℝ ↦ u₀ y * F (t, y)) =
        (Ioc (-M) M).indicator (fun y ↦ u₀ y * F (t, y)) := by
      ext y; by_cases hy : y ∈ Ioc (-M) M
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hF_out y hy, mul_zero]
    have hint_ind : ∫ y : ℝ, u₀ y * F (t, y) =
        ∫ y : ℝ, (Ioc (-M) M).indicator (fun y ↦ u₀ y * F (t, y)) y :=
      congrArg (fun f ↦ ∫ y : ℝ, f y) heq_ind
    rw [hint_ind, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith [hM_ge, hR_pos])]
  have houter_eq : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u_b t x *
        (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x)) =
      ∫ t in Ioc (0 : ℝ) T, ∫ y in Ioc (-M) M, u₀ y * F (t, y) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u_b t x *
          (deriv (fun s ↦ φ (s, x)) t + b t x * deriv (fun y ↦ φ (t, y)) x) =
        ∫ t in Ioi (0 : ℝ),
          (Ioc (0 : ℝ) T).indicator (fun t ↦ ∫ y in Ioc (-M) M, u₀ y * F (t, y)) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      by_cases ht_le : t ≤ T
      · rw [Set.indicator_of_mem (⟨ht, ht_le⟩ : t ∈ Ioc 0 T), hslice_eq t ⟨ht, ht_le⟩,
          intervalIntegral.integral_of_le (by linarith [hM_ge, hR_pos])]
      · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc 0 T ↦ ht_le hm.2)]
        have htT : T ≤ t := (lt_of_not_ge ht_le).le
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        have hnot : (t, x) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦ by linarith [mem_Iio.mp hm.1, htT]
        obtain ⟨_, ht0, hx0⟩ := hφ_out (t, x) hnot
        dsimp only
        rw [hφ_deriv_t, hφ_deriv_x, ht0, hx0, mul_zero, add_zero, mul_zero]
        rfl
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  rw [houter_eq]
  have hprod_int : Integrable (uncurry fun t y ↦ u₀ y * F (t, y))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-M) M))) := by
    let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
    let μM : Measure ℝ := volume.restrict (Ioc (-M) M)
    have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
    have : IsFiniteMeasure μM := ⟨by simp [μM]⟩
    obtain ⟨C_F, hC_F⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T) |>.prod
        (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn
        (f := F) hF_cont.continuousOn
    refine (integrable_const C_F).mono'
      (((hu₀_meas.restrict (s := Ioc (-M) M)).comp_snd (μ := μT)).mul
        hF_cont.aestronglyMeasurable) ?_
    have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μM), p ∈ Icc 0 T ×ˢ Icc (-M) M := by
      have h1 : ∀ᵐ t ∂μT, t ∈ Icc 0 T :=
        (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ Ioc_subset_Icc_self h
      have h2 : ∀ᵐ y ∂μM, y ∈ Icc (-M) M :=
        (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ Ioc_subset_Icc_self h
      exact (Measure.ae_prod_iff_ae_ae
        ((measurableSet_Icc.prod measurableSet_Icc) :
          MeasurableSet (Icc 0 T ×ˢ Icc (-M) M))).mpr
        (h1.mono fun _ ht ↦ h2.mono fun _ hy ↦ ⟨ht, hy⟩)
    have hu₀_prod : ∀ᵐ p : ℝ × ℝ ∂(μT.prod μM), 0 ≤ u₀ p.2 ∧ u₀ p.2 ≤ 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μM)).ae (ae_restrict_of_ae hu₀_bd)
    filter_upwards [hprod_mem, hu₀_prod] with p hp hbd
    have hFb : |F p| ≤ C_F := by simpa [Real.norm_eq_abs] using hC_F p hp
    change |u₀ p.2 * F (p.1, p.2)| ≤ C_F
    rw [abs_mul, abs_of_nonneg hbd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbd.2).trans hFb
  rw [integral_integral_swap hprod_int]
  have hinner_ftc : ∀ y ∈ Ioc (-M) M,
      ∫ t in Ioc (0 : ℝ) T, u₀ y * F (t, y) = -(u₀ y * φ (0, y)) := by
    intro y _
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
      (f := fun s ↦ φ (s, gFwd s y)) (f' := fun s ↦ F (s, y)) (fun s _ ↦ hF_deriv s y)
      ((hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable)
    have hftc' : ∫ s in (0 : ℝ)..T, F (s, y) = φ (T, gFwd T y) - φ (0, gFwd 0 y) := hftc
    have h0_eq : gFwd 0 y = y := charLine_self id b 0 y
    have hT0 : φ (T, gFwd T y) = 0 := by
      have hnot : (T, gFwd T y) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦ lt_irrefl T hm.1
      exact (hφ_out (T, gFwd T y) hnot).1
    rw [hftc', h0_eq, hT0, zero_sub, mul_neg]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner_ftc, integral_neg]
  have h0_eq : ∫ y in Ioc (-M) M, u₀ y * φ (0, y) = ∫ y : ℝ, u₀ y * φ (0, y) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc (-M) M
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hnot : (0, y) ∉ Iio T ×ˢ Ioo (-R) R := fun hm ↦
        hy ⟨by linarith [hm.2.1, hM_ge], by linarith [hm.2.2, hM_ge]⟩
      dsimp only; rw [(hφ_out (0, y) hnot).1, mul_zero]
  rw [h0_eq, neg_add_cancel]

end LinearPushforward

end Papers.arxiv_2311_14528
