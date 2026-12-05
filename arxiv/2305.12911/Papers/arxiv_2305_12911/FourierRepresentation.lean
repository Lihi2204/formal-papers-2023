module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2305_12911.FourierInversion
public import Papers.arxiv_2305_12911.FourierKernelTerms
public import Papers.arxiv_2305_12911.FourierTransform
public import Papers.arxiv_2305_12911.Problem

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Fourier Integral Representation, Green Function, and Duhamel Principle

Formalization under standard Lean axioms of the spatial Fourier integral representation of
solutions to bounded-interval reaction--diffusion problems, the heat Green kernel and initial-datum
trace limit, and the Duhamel nonhomogeneous integral representation in Section 3 (`\label{sec:3}`,
eqs. 17--20) of Kwassi Anani (2023).

## Main declarations

* `Papers.arxiv_2305_12911.tendsto_gaussian_integral_Icc_nhdsGT`,
  `Papers.arxiv_2305_12911.tendsto_gaussianDampedInv_spatialFIT`,
  `Papers.arxiv_2305_12911.homogPDE_eq_homogIntegralRep`: Gaussian approximate identity on
  bounded intervals, Gaussian-regularized Fourier inversion of `spatialFIT`, and eq. (17)
  representing classical homogeneous PDE solutions via `homogIntegralRep` without assuming
  frequency-domain `L¹(ℝ)` integrability.
* `Papers.arxiv_2305_12911.heatGreenKernel`: reaction--diffusion Green kernel `G(x, ξ, t)` with
  `heatGreenKernel_def`, `@[simp]` vanishing lemmas, `heatGreenKernel_eq_heatSingleLayerKernel`,
  full-line mass `integral_heatGreenKernel_univ`, unit mass limit
  `tendsto_integral_heatGreenKernel_nhdsGT`, and off-diagonal vanishing
  `tendsto_heatGreenKernel_off_diag_nhdsGT`.
* `Papers.arxiv_2305_12911.tendsto_fitInitialTerm_nhdsGT`,
  `Papers.arxiv_2305_12911.tendsto_fitSingleLayerTerm_nhdsGT`,
  `Papers.arxiv_2305_12911.tendsto_fitDoubleLayerTerm_nhdsGT`,
  `Papers.arxiv_2305_12911.tendsto_homogIntegralRep_nhdsGT`: initial-datum trace limit eq. (18)
  and boundary-layer vanishing as `t → 0⁺`.
The Duhamel volume potential, remainder term, and full nonhomogeneous integral representation
(eqs. 19--20) are formalized in `Papers/arxiv_2305_12911/DuhamelPrinciple.lean`.

## Source correspondence

* Compiled `template.tex`, Section 3 (`\label{sec:3}`, eqs. 17--20),
  `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

/-! ### Section 1: Gaussian Approximate Identity and Homogeneous PDE Representation (Eq. 17) -/

/-- Right-hand limit `f t → f 0` as `t → 0⁺` for a function continuous at `0`. -/
lemma tendsto_nhdsGT_zero_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    Filter.Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma integrable_gaussian_kernel (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s))) := by
  have h : (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s))) =
      fun xi : ℝ ↦ Real.exp (-(4 * s)⁻¹ * (xi - x) ^ 2) := by
    ext xi
    congr 1
    ring
  rw [h]
  exact (integrable_exp_neg_mul_sq (inv_pos.mpr (mul_pos (by norm_num) hs))).comp_sub_right x

private lemma integral_gaussian_kernel (x s : ℝ) :
    (∫ xi : ℝ, Real.exp (-((xi - x) ^ 2) / (4 * s))) = 2 * Real.sqrt (Real.pi * s) := by
  have h : (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s))) =
      fun xi : ℝ ↦ Real.exp (-(4 * s)⁻¹ * (xi - x) ^ 2) := by
    ext xi
    congr 1
    ring
  rw [h, integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ Real.exp (-(4 * s)⁻¹ * y ^ 2)) x,
    integral_gaussian (4 * s)⁻¹, div_inv_eq_mul,
    show Real.pi * (4 * s) = 4 * (Real.pi * s) by ring,
    Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma tendsto_gaussian_norm_Icc_nhdsGT {l₁ l₂ x : ℝ} (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) :
    Filter.Tendsto
      (fun s : ℝ ↦ (2 * Real.sqrt (Real.pi * s))⁻¹ *
        ∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)))
      (𝓝[>] 0) (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun s u ↦
    (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + 2 * Real.sqrt s * u) * Real.exp (-u ^ 2)
  have h_eval : ∀ s : ℝ, 0 < s →
      (2 * Real.sqrt (Real.pi * s))⁻¹ *
        (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s))) =
      (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ, F s u := by
    intro s hs
    let σ : ℝ := 2 * Real.sqrt s
    have hσ_pos : 0 < σ := by positivity
    have h_ind : (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s))) =
        ∫ xi : ℝ,
          (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) xi *
            Real.exp (-(xi - x) ^ 2 / (4 * s)) := by
      rw [intervalIntegral.integral_of_le hl.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun xi ↦ ?_)
      by_cases hxi : xi ∈ Set.Ioc l₁ l₂ <;> simp [hxi]
    have h_shift : (∫ xi : ℝ,
        (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) xi *
          Real.exp (-(xi - x) ^ 2 / (4 * s))) =
        ∫ y : ℝ,
          (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + y) *
            Real.exp (-y ^ 2 / (4 * s)) := by
      simpa only [add_sub_cancel] using
        integral_sub_right_eq_self (μ := volume)
          (fun y : ℝ ↦
            (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + y) *
              Real.exp (-y ^ 2 / (4 * s))) x
    have h_scale : (∫ y : ℝ,
        (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + y) *
          Real.exp (-y ^ 2 / (4 * s))) =
        σ * ∫ u : ℝ, F s u := by
      have hcomp := Measure.integral_comp_mul_left
        (fun y : ℝ ↦
          (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + y) * Real.exp (-y ^ 2 / (4 * s)))
        σ
      rw [abs_inv, abs_of_pos hσ_pos, smul_eq_mul] at hcomp
      have hcomp' : (∫ y : ℝ,
          (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + y) * Real.exp (-y ^ 2 / (4 * s))) =
          σ * ∫ u : ℝ,
            (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + σ * u) *
              Real.exp (-(σ * u) ^ 2 / (4 * s)) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
      rw [hcomp']
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [F, σ]
      have hsq : -(2 * Real.sqrt s * u) ^ 2 / (4 * s) = -u ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
        field_simp [hs.ne']
        ring
      rw [hsq]
    rw [h_ind, h_shift, h_scale]
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hss_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    rw [Real.sqrt_mul Real.pi_pos.le s]
    dsimp only [σ]
    field_simp [hspi_ne, hss_ne]
  have h_lim : Filter.Tendsto (fun s : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ, F s u)
      (𝓝[>] 0) (𝓝 1) := by
    have hint_lim : Filter.Tendsto (fun s : ℝ ↦ ∫ u : ℝ, F s u)
        (𝓝[>] 0) (𝓝 (∫ u : ℝ, Real.exp (-u ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun u : ℝ ↦ Real.exp (-u ^ 2)) ?_ ?_
        (by simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos) ?_
      · filter_upwards [self_mem_nhdsWithin] with s _
        have h_ind_meas : Measurable
            (fun u : ℝ ↦ (Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ)) (x + 2 * Real.sqrt s * u)) :=
          measurable_const.indicator measurableSet_Ioc |>.comp (by fun_prop)
        exact (h_ind_meas.mul (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2)).measurable
          ).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with s _
        filter_upwards with u
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hind_le : |(Set.Ioc l₁ l₂).indicator (fun _ ↦ (1 : ℝ))
            (x + 2 * Real.sqrt s * u)| ≤ 1 := by
          by_cases hmem : x + 2 * Real.sqrt s * u ∈ Set.Ioc l₁ l₂ <;> simp [hmem]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hind_le
      · filter_upwards with u
        have h_arg : Filter.Tendsto (fun s : ℝ ↦ x + 2 * Real.sqrt s * u) (𝓝[>] 0) (𝓝 x) := by
          simpa using tendsto_nhdsGT_zero_of_continuousAt
            (by fun_prop : ContinuousAt (fun s : ℝ ↦ x + 2 * Real.sqrt s * u) 0)
        have h_ev : ∀ᶠ s in 𝓝[>] 0, x + 2 * Real.sqrt s * u ∈ Set.Ioo l₁ l₂ :=
          h_arg (isOpen_Ioo.mem_nhds hx)
        refine tendsto_const_nhds.congr' (h_ev.mono fun s hs_ioo ↦ ?_)
        dsimp only [F]
        rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hs_ioo), one_mul]
    have hgauss : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian 1
    rw [hgauss] at hint_lim
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simpa only [inv_mul_cancel₀ hspi_ne] using hint_lim.const_mul (Real.sqrt Real.pi)⁻¹
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h_eval s (Set.mem_Ioi.mp hs)).symm

/-- Gaussian approximate identity on a bounded interval `(l₁, l₂)` at any interior point `x`
where `ψ` is continuous and `IntervalIntegrable`. -/
theorem tendsto_gaussian_integral_Icc_nhdsGT {l₁ l₂ x : ℝ} (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ x)
    (hψ_int : IntervalIntegrable ψ volume l₁ l₂) :
    Filter.Tendsto
      (fun s : ℝ ↦ (2 * Real.sqrt (Real.pi * s))⁻¹ *
        ∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ xi)
      (𝓝[>] 0) (𝓝 (ψ x)) := by
  have hnorm := (tendsto_gaussian_norm_Icc_nhdsGT hl hx).const_mul (ψ x)
  rw [mul_one] at hnorm
  suffices hdiff : Filter.Tendsto
      (fun s : ℝ ↦ (2 * Real.sqrt (Real.pi * s))⁻¹ *
        ∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * (ψ xi - ψ x))
      (𝓝[>] 0) (𝓝 0) by
    have hsum := hdiff.add hnorm
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    have hi1 : IntervalIntegrable
        (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s)) * (ψ xi - ψ x)) volume l₁ l₂ :=
      (hψ_int.sub intervalIntegrable_const).continuousOn_mul
        (by fun_prop : Continuous fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s))).continuousOn
    have hi2 : IntervalIntegrable
        (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ x) volume l₁ l₂ :=
      (by fun_prop : Continuous fun xi : ℝ ↦
        Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ x).intervalIntegrable l₁ l₂
    have h_add : (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ xi) =
        (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * (ψ xi - ψ x)) +
        (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ x) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun xi _ ↦ by ring
    have h_const : (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) * ψ x) =
        ψ x * ∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * s)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun xi _ ↦ by ring
    rw [h_add, h_const]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hψ_cont (ε / 2) (half_pos hε)
  let η : ℝ := min (δ₀ / 2) (min ((x - l₁) / 2) ((l₂ - x) / 2))
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos (sub_pos.mpr hx.1)) (half_pos (sub_pos.mpr hx.2)))
  have hl₁_le : l₁ ≤ x - η := by
    have h1 : η ≤ (x - l₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hx.1]
  have hl₂_le : x + η ≤ l₂ := by
    have h2 : η ≤ (l₂ - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hx.2]
  have h_mid_le : x - η ≤ x + η := by linarith
  let Mψ : ℝ := ∫ xi in l₁..l₂, |ψ xi - ψ x|
  have hMψ_nn : 0 ≤ Mψ := intervalIntegral.integral_nonneg hl.le fun _ _ ↦ abs_nonneg _
  have hMψ_int : IntervalIntegrable (fun xi : ℝ ↦ |ψ xi - ψ x|) volume l₁ l₂ :=
    (hψ_int.sub intervalIntegrable_const).abs
  have h_tail_lim : Filter.Tendsto
      (fun s : ℝ ↦ (2 * Mψ + 1) *
        ((2 * Real.sqrt Real.pi)⁻¹ * ((s⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-(η ^ 2 / 4) * s⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) (η ^ 2 / 4)
      (div_pos (sq_pos_of_pos hη_pos) (by norm_num))).comp tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, mul_zero] using
      (h0.const_mul (2 * Real.sqrt Real.pi)⁻¹).const_mul (2 * Mψ + 1)
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_tail_lim (ε / 2) (half_pos hε)
  refine ⟨δ_s, hδ_s_pos, fun s hs_ioi hs_dist ↦ ?_⟩
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs_ioi
  let g : ℝ → ℝ := fun xi ↦ Real.exp (-((xi - x) ^ 2) / (4 * s)) * (ψ xi - ψ x)
  have hg_int : IntervalIntegrable g volume l₁ l₂ :=
    (hψ_int.sub intervalIntegrable_const).continuousOn_mul
      (by fun_prop : Continuous fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * s))).continuousOn
  have hg_left : IntervalIntegrable g volume l₁ (x - η) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hl₁_le (by linarith)))
  have hg_mid : IntervalIntegrable g volume (x - η) (x + η) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hl₁_le (by linarith))
      (Set.mem_uIcc_of_le (by linarith) hl₂_le))
  have hg_right : IntervalIntegrable g volume (x + η) l₂ :=
    hg_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (by linarith) hl₂_le))
  have h_split : (∫ xi in l₁..l₂, g xi) =
      (∫ xi in l₁..(x - η), g xi) + (∫ xi in (x - η)..(x + η), g xi) +
        (∫ xi in (x + η)..l₂, g xi) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_left.trans hg_mid) hg_right,
      ← intervalIntegral.integral_add_adjacent_intervals hg_left hg_mid]
  have h_mid_bound : ‖∫ xi in (x - η)..(x + η), g xi‖ ≤
      (ε / 2) * (2 * Real.sqrt (Real.pi * s)) := by
    have hk_int_mid : IntervalIntegrable
        (fun xi : ℝ ↦ (ε / 2) * Real.exp (-((xi - x) ^ 2) / (4 * s))) volume (x - η) (x + η) :=
      (by fun_prop : Continuous fun xi : ℝ ↦
        (ε / 2) * Real.exp (-((xi - x) ^ 2) / (4 * s))).intervalIntegrable (x - η) (x + η)
    calc ‖∫ xi in (x - η)..(x + η), g xi‖
        ≤ ∫ xi in (x - η)..(x + η), ‖g xi‖ :=
          intervalIntegral.norm_integral_le_integral_norm h_mid_le
      _ ≤ ∫ xi in (x - η)..(x + η), (ε / 2) * Real.exp (-((xi - x) ^ 2) / (4 * s)) := by
          refine intervalIntegral.integral_mono_on h_mid_le hg_mid.norm hk_int_mid fun xi hxi ↦ ?_
          have hη_lt_δ₀ : η < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
          have hxi_abs : |xi - x| < δ₀ :=
            abs_sub_lt_iff.mpr ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hδ₀ hxi_abs).le (Real.exp_pos _).le
      _ = (ε / 2) * ∫ xi in (x - η)..(x + η), Real.exp (-((xi - x) ^ 2) / (4 * s)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ xi : ℝ, Real.exp (-((xi - x) ^ 2) / (4 * s)) := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
          rw [intervalIntegral.integral_of_le h_mid_le]
          exact setIntegral_le_integral (integrable_gaussian_kernel x hs_pos)
            (Eventually.of_forall fun xi ↦ (Real.exp_pos _).le)
      _ = (ε / 2) * (2 * Real.sqrt (Real.pi * s)) := by rw [integral_gaussian_kernel x s]
  have h_outer_bound : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ →
      (∀ xi ∈ Set.Icc a₁ b₁, η ≤ |xi - x|) →
      IntervalIntegrable (fun xi : ℝ ↦ |ψ xi - ψ x|) volume a₁ b₁ →
      ‖∫ xi in a₁..b₁, g xi‖ ≤ Real.exp (-η ^ 2 / (4 * s)) * ∫ xi in a₁..b₁, |ψ xi - ψ x| := by
    intro a₁ b₁ hab hη_dist h_abs_int
    have hnorm_int : IntervalIntegrable (fun xi : ℝ ↦ ‖g xi‖) volume a₁ b₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (h_abs_int.continuousOn_mul (by fun_prop : Continuous fun xi : ℝ ↦
          Real.exp (-((xi - x) ^ 2) / (4 * s))).continuousOn)).congr_fun
        (fun xi _ ↦ ?_) measurableSet_Ioc
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    calc ‖∫ xi in a₁..b₁, g xi‖
        ≤ ∫ xi in a₁..b₁, ‖g xi‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ xi in a₁..b₁, Real.exp (-η ^ 2 / (4 * s)) * |ψ xi - ψ x| := by
          refine intervalIntegral.integral_mono_on hab hnorm_int (h_abs_int.const_mul _)
            fun xi hxi ↦ ?_
          have hsq_le : η ^ 2 ≤ (xi - x) ^ 2 := by
            simpa only [sq_abs] using sq_le_sq' (by linarith [hη_dist xi hxi]) (hη_dist xi hxi)
          have hexp_le : Real.exp (-((xi - x) ^ 2) / (4 * s)) ≤ Real.exp (-η ^ 2 / (4 * s)) :=
            Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_le_neg_iff]; gcongr)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
      _ = Real.exp (-η ^ 2 / (4 * s)) * ∫ xi in a₁..b₁, |ψ xi - ψ x| :=
          intervalIntegral.integral_const_mul _ _
  have h_left_bound : ‖∫ xi in l₁..(x - η), g xi‖ ≤ Real.exp (-η ^ 2 / (4 * s)) * Mψ := by
    have h1 := h_outer_bound l₁ (x - η) hl₁_le
      (fun xi hxi ↦ by rw [abs_of_nonpos (by linarith [hxi.2])]; linarith [hxi.2])
      (hMψ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hl₁_le (by linarith))))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    dsimp only [Mψ]
    rw [intervalIntegral.integral_of_le hl₁_le, intervalIntegral.integral_of_le hl.le]
    refine setIntegral_mono_set hMψ_int.1 (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    exact (Set.Ioc_subset_Ioc_right (by linarith)).eventuallySubset
  have h_right_bound : ‖∫ xi in (x + η)..l₂, g xi‖ ≤ Real.exp (-η ^ 2 / (4 * s)) * Mψ := by
    have h1 := h_outer_bound (x + η) l₂ hl₂_le
      (fun xi hxi ↦ by rw [abs_of_nonneg (by linarith [hxi.1])]; linarith [hxi.1])
      (hMψ_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (by linarith) hl₂_le)))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    dsimp only [Mψ]
    rw [intervalIntegral.integral_of_le hl₂_le, intervalIntegral.integral_of_le hl.le]
    refine setIntegral_mono_set hMψ_int.1 (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    exact (Set.Ioc_subset_Ioc_left (by linarith)).eventuallySubset
  have h_pref_eq : (2 * Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-η ^ 2 / (4 * s)) =
      (2 * Real.sqrt Real.pi)⁻¹ * ((s⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-(η ^ 2 / 4) * s⁻¹)) := by
    rw [Real.sqrt_mul Real.pi_pos.le s, Real.inv_rpow hs_pos.le, ← Real.sqrt_eq_rpow]
    have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hss_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    rw [show -(η ^ 2 / 4) * s⁻¹ = -η ^ 2 / (4 * s) by ring]
    field_simp [hspi_ne, hss_ne]
  have h_tail_lt : (2 * Mψ + 1) *
      ((2 * Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-η ^ 2 / (4 * s))) < ε / 2 := by
    rw [h_pref_eq]
    have hd := hδ_s hs_ioi hs_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have h_pref_pos : 0 < 2 * Real.sqrt (Real.pi * s) := by positivity
  have h_tri : ‖((∫ xi in l₁..(x - η), g xi) + (∫ xi in (x - η)..(x + η), g xi)) +
      (∫ xi in (x + η)..l₂, g xi)‖ ≤
      ‖∫ xi in (x - η)..(x + η), g xi‖ +
        (‖∫ xi in l₁..(x - η), g xi‖ + ‖∫ xi in (x + η)..l₂, g xi‖) :=
    (norm_add_le _ _).trans (by
      linarith [norm_add_le (∫ xi in l₁..(x - η), g xi) (∫ xi in (x - η)..(x + η), g xi)])
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr h_pref_pos),
    ← Real.norm_eq_abs, h_split]
  calc (2 * Real.sqrt (Real.pi * s))⁻¹ *
        ‖((∫ xi in l₁..(x - η), g xi) + (∫ xi in (x - η)..(x + η), g xi)) +
          (∫ xi in (x + η)..l₂, g xi)‖
      ≤ (2 * Real.sqrt (Real.pi * s))⁻¹ *
          ((ε / 2) * (2 * Real.sqrt (Real.pi * s)) +
            (Real.exp (-η ^ 2 / (4 * s)) * Mψ + Real.exp (-η ^ 2 / (4 * s)) * Mψ)) :=
          mul_le_mul_of_nonneg_left
            (h_tri.trans (add_le_add h_mid_bound (add_le_add h_left_bound h_right_bound)))
            (inv_pos.mpr h_pref_pos).le
    _ = ε / 2 + (2 * Mψ) * ((2 * Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-η ^ 2 / (4 * s))) := by
          field_simp [h_pref_pos.ne']; ring
    _ ≤ ε / 2 + (2 * Mψ + 1) *
          ((2 * Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-η ^ 2 / (4 * s))) := by
          gcongr; linarith
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- Gaussian-regularized Fourier inversion of the finite-interval spatial FIT `spatialFIT l₁ l₂ ψ`
converges to `ψ x` as `ε → 0⁺` at any interior continuity point `x ∈ (l₁, l₂)`. -/
theorem tendsto_gaussianDampedInv_spatialFIT {l₁ l₂ x : ℝ} (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ x)
    (hψ_int : IntervalIntegrable ψ volume l₁ l₂) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ ψ lam)
      (𝓝[>] 0) (𝓝 (ψ x : ℂ)) := by
  have h_eval : ∀ ε : ℝ, 0 < ε →
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ ψ lam) =
      (((2 * Real.sqrt (Real.pi * ε))⁻¹ *
        ∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * ε)) * ψ xi : ℝ) : ℂ) := by
    intro ε hε
    let μ : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
    let H : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp (-ε * p.1 ^ 2) * Complex.exp (Complex.I * p.1 * x) *
        (Complex.exp (-Complex.I * p.1 * p.2) * (ψ p.2 : ℂ))
    have hH_meas : AEStronglyMeasurable H (volume.prod μ) := by
      have hψC : IntervalIntegrable (fun xi : ℝ ↦ (ψ xi : ℂ)) volume l₁ l₂ :=
        ⟨hψ_int.1.ofReal, hψ_int.2.ofReal⟩
      have hψ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (ψ p.2 : ℂ)) (volume.prod μ) :=
        hψC.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-ε * p.1 ^ 2) * Complex.exp (Complex.I * p.1 * x) *
          Complex.exp (-Complex.I * p.1 * p.2)).aestronglyMeasurable.mul hψ_meas).congr
        (Eventually.of_forall fun p ↦ by dsimp only [H, Pi.mul_apply]; ring)
    have hH_prod : Integrable H (volume.prod μ) := by
      have hlam : Integrable (fun lam : ℝ ↦ Real.exp (-ε * lam ^ 2)) := by
        simpa only [neg_mul] using integrable_exp_neg_mul_sq hε
      have hxi : Integrable (fun xi : ℝ ↦ |ψ xi|) μ :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mp hψ_int).norm
      refine (hlam.mul_prod hxi).mono' hH_meas (Eventually.of_forall fun p ↦ ?_)
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
        Complex.norm_real, Real.norm_eq_abs,
        show (-(ε : ℂ) * (p.1 : ℂ) ^ 2).re = -ε * p.1 ^ 2 by simp [← Complex.ofReal_pow],
        show (Complex.I * (p.1 : ℂ) * (x : ℂ)).re = 0 by simp,
        show (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, mul_one]
    have h_outer : ∀ lam : ℝ,
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ ψ lam =
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ xi : ℝ, H (lam, xi) ∂μ := fun lam ↦ by
      rw [spatialFIT_def, intervalIntegral.integral_of_le hl.le,
        mul_left_comm (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x)),
        ← integral_const_mul]
    have h_swap : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ ψ lam) =
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
            ∫ xi : ℝ, (∫ lam : ℝ, H (lam, xi)) ∂μ) := by
      simp_rw [h_outer]
      rw [integral_const_mul ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹, integral_integral_swap hH_prod]
    have h_inner : ∀ xi : ℝ,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ lam : ℝ, H (lam, xi)) =
        (((2 * Real.sqrt (Real.pi * ε))⁻¹ *
          (Real.exp (-((xi - x) ^ 2) / (4 * ε)) * ψ xi) : ℝ) : ℂ) := by
      intro xi
      have h_pull : (∫ lam : ℝ, H (lam, xi)) =
          (ψ xi : ℂ) *
            ∫ lam : ℝ, Complex.exp (-Complex.I * lam * (xi - x) - ε * lam ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only [H]
        rw [show Complex.exp (-Complex.I * (lam : ℂ) * ((xi : ℂ) - (x : ℂ)) -
            (ε : ℂ) * (lam : ℂ) ^ 2) =
            Complex.exp (-(ε : ℂ) * (lam : ℂ) ^ 2) *
              Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
              Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ)) by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]
        ring
      have hgauss := LaplaceTransform.integral_cexp_neg_I_mul_sub_sq hε (xi - x)
      simp only [Complex.ofReal_sub] at hgauss
      have hpref : (Real.sqrt (2 * Real.pi))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ε)) =
          (2 * Real.sqrt (Real.pi * ε))⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_div Real.pi_pos.le]
        have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hε0 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp [h2, hpi, hε0]
        rw [Real.sq_sqrt (by norm_num)]
      have hprefC : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * (Real.sqrt (Real.pi / ε) : ℂ)) =
          (2 * (Real.sqrt (Real.pi * ε) : ℂ))⁻¹ := by
        simpa using congrArg Complex.ofReal hpref
      rw [h_pull, hgauss]
      push_cast
      rw [← hprefC]
      ring
    rw [h_swap]
    dsimp only [μ]
    rw [← integral_const_mul, ← integral_const_mul, ← intervalIntegral.integral_of_le hl.le]
    have hcongr : (∫ xi in l₁..l₂,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ∫ lam : ℝ, H (lam, xi))) =
        ∫ xi in l₁..l₂,
          (((2 * Real.sqrt (Real.pi * ε))⁻¹ *
            (Real.exp (-((xi - x) ^ 2) / (4 * ε)) * ψ xi) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun xi _ ↦ h_inner xi
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_gaussian_integral_Icc_nhdsGT hl hx hψ_cont hψ_int)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (h_eval ε (Set.mem_Ioi.mp hε)).symm

/-- Spatial slice continuity at an interior point `(x, t) ∈ (l₁, l₂) × (0, T)`. -/
lemma continuousAt_slice_of_continuousOn_prod {l₁ l₂ T x t : ℝ}
    (hx : x ∈ Set.Ioo l₁ l₂) (ht : t ∈ Set.Ioo 0 T) {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    ContinuousAt (fun xi : ℝ ↦ u xi t) x := by
  have hopen : IsOpen (Set.Ioo l₁ l₂ ×ˢ Set.Ioo 0 T) := isOpen_Ioo.prod isOpen_Ioo
  have hca : ContinuousAt (Function.uncurry u) (x, t) :=
    (hu.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self) (x, t)
      ⟨hx, ht⟩).continuousAt (hopen.mem_nhds ⟨hx, ht⟩)
  exact ContinuousAt.comp (g := Function.uncurry u) (f := fun xi : ℝ ↦ (xi, t))
    hca (by fun_prop)

/-- Interval integrability of a spatial slice `ξ ↦ u ξ t` on `[l₁, l₂]`. -/
lemma intervalIntegrable_slice_of_continuousOn_prod {l₁ l₂ T t : ℝ}
    (hl : l₁ ≤ l₂) (ht : t ∈ Set.Icc 0 T) {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    IntervalIntegrable (fun xi : ℝ ↦ u xi t) volume l₁ l₂ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
  exact (hu.comp (Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : ℝ ↦ t)
    ).continuousOn (fun xi hxi ↦ ⟨hxi, ht⟩)).integrableOn_Icc

/-- Interval integrability of the initial datum `φ` on `[l₁, l₂]`. -/
lemma intervalIntegrable_init_of_continuousOn_prod {l₁ l₂ T : ℝ}
    (hl : l₁ ≤ l₂) (hT : 0 < T) {φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hinit : HasInitialCondition l₁ l₂ φ u)
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    IntervalIntegrable φ volume l₁ l₂ := by
  have hu0 := intervalIntegrable_slice_of_continuousOn_prod hl ⟨le_rfl, hT.le⟩ hu
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl] at hu0 ⊢
  exact hu0.congr_fun (fun xi hxi ↦ hinit xi (Set.Ioc_subset_Icc_self hxi))
    measurableSet_Ioc

/-- Integral representation eq. (17) for classical solutions of the homogeneous
reaction--diffusion PDE on `[l₁, l₂] × [0, T]`, proved via Gaussian-regularized Fourier
inversion without requiring `fitHomogSolution` to be integrable on `ℝ`. -/
theorem homogPDE_eq_homogIntegralRep {a b l₁ l₂ T : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hT : 0 < T)
    {φ : ℝ → ℝ} {u₁ ux uxx ut : ℝ → ℝ → ℝ}
    (hpde : IsReactionDiffusionPDE a b (fun _ _ ↦ 0) l₁ l₂ T u₁)
    (hinit : HasInitialCondition l₁ l₂ φ u₁)
    (hu_cont : ContinuousOn (Function.uncurry u₁) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ u₁ ξ t) (ux x t) x)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ ux x t) (Set.Icc l₁ l₂))
    (hux_l1 : ContinuousOn (ux l₁) (Set.Icc 0 T))
    (hux_l2 : ContinuousOn (ux l₂) (Set.Icc 0 T))
    (huxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ ux ξ t) (uxx x t) x)
    (huxx_int : ∀ t ∈ Set.Ioo 0 T, IntervalIntegrable (fun x ↦ uxx x t) volume l₁ l₂)
    (hut : ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ u₁ x τ) (ut x t) t)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    {x : ℝ} (hx : x ∈ Set.Ioo l₁ l₂) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    u₁ x t = homogIntegralRep a b l₁ l₂ φ (u₁ l₁) (u₁ l₂) (ux l₁) (ux l₂) x t := by
  have hfit_eq : ∀ lam : ℝ,
      spatialFIT l₁ l₂ (fun ξ ↦ u₁ ξ t) lam =
        fitHomogSolution a b l₁ l₂ φ (u₁ l₁) (u₁ l₂) (ux l₁) (ux l₂) lam t := fun lam ↦
    spatialFIT_homogPDE_eq_fitHomogSolution hl.le hT hpde hinit hu_cont hux hux_cont_x
      hux_l1 hux_l2 huxx huxx_int hut hut_cont lam t (Set.Ioo_subset_Icc_self ht)
  have hφ_int := intervalIntegrable_init_of_continuousOn_prod hl.le hT hinit hu_cont
  have hu_slice_cont := continuousAt_slice_of_continuousOn_prod hx ht hu_cont
  have hu_slice_int :=
    intervalIntegrable_slice_of_continuousOn_prod hl.le (Set.Ioo_subset_Icc_self ht) hu_cont
  have hu_l1_t : ContinuousOn (u₁ l₁) (Set.Icc 0 t) :=
    (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ ↦ ⟨⟨le_rfl, hl.le⟩, hτ⟩)).mono (Set.Icc_subset_Icc_right ht.2.le)
  have hu_l2_t : ContinuousOn (u₁ l₂) (Set.Icc 0 t) :=
    (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ ↦ ⟨⟨hl.le, le_rfl⟩, hτ⟩)).mono (Set.Icc_subset_Icc_right ht.2.le)
  have hux_l1_t : ContinuousOn (ux l₁) (Set.Icc 0 t) :=
    hux_l1.mono (Set.Icc_subset_Icc_right ht.2.le)
  have hux_l2_t : ContinuousOn (ux l₂) (Set.Icc 0 t) :=
    hux_l2.mono (Set.Icc_subset_Icc_right ht.2.le)
  have hlim_lhs := tendsto_gaussianDampedInv_spatialFIT hl hx hu_slice_cont hu_slice_int
  have hlim_rhs := tendsto_gaussianDampedInv_fitHomogSolution (b := b) ha ht.1 hl.le
    hx.1.ne' hx.2.ne hφ_int hu_l1_t hu_l2_t hux_l1_t hux_l2_t
  have hlim_rhs' : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ (fun ξ ↦ u₁ ξ t) lam)
      (𝓝[>] 0)
      (𝓝 (homogIntegralRep a b l₁ l₂ φ (u₁ l₁) (u₁ l₂) (ux l₁) (ux l₂) x t : ℂ)) := by
    refine hlim_rhs.congr fun ε ↦ ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [hfit_eq lam]
  exact Complex.ofReal_injective (tendsto_nhds_unique hlim_lhs hlim_rhs')

/-- Variant of `homogPDE_eq_homogIntegralRep` expressed with named boundary-trace functions
`u_l1, u_l2, ux_l1, ux_l2` agreeing with `u₁` and `ux` at the endpoints `l₁` and `l₂`. -/
theorem homogPDE_eq_homogIntegralRep_of_traces {a b l₁ l₂ T : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hT : 0 < T)
    {φ : ℝ → ℝ} {u₁ ux uxx ut : ℝ → ℝ → ℝ} {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hpde : IsReactionDiffusionPDE a b (fun _ _ ↦ 0) l₁ l₂ T u₁)
    (hinit : HasInitialCondition l₁ l₂ φ u₁)
    (hu_cont : ContinuousOn (Function.uncurry u₁) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ u₁ ξ t) (ux x t) x)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ ux x t) (Set.Icc l₁ l₂))
    (hux_l1 : ContinuousOn (ux l₁) (Set.Icc 0 T))
    (hux_l2 : ContinuousOn (ux l₂) (Set.Icc 0 T))
    (huxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ ux ξ t) (uxx x t) x)
    (huxx_int : ∀ t ∈ Set.Ioo 0 T, IntervalIntegrable (fun x ↦ uxx x t) volume l₁ l₂)
    (hut : ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ u₁ x τ) (ut x t) t)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hu_tr1 : ∀ t ∈ Set.Icc 0 T, u₁ l₁ t = u_l1 t)
    (hu_tr2 : ∀ t ∈ Set.Icc 0 T, u₁ l₂ t = u_l2 t)
    (hux_tr1 : ∀ t ∈ Set.Icc 0 T, ux l₁ t = ux_l1 t)
    (hux_tr2 : ∀ t ∈ Set.Icc 0 T, ux l₂ t = ux_l2 t)
    {x : ℝ} (hx : x ∈ Set.Ioo l₁ l₂) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    u₁ x t = homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t := by
  have hs : fitSingleLayerTerm a b l₁ l₂ (ux l₁) (ux l₂) x t =
      fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t := by
    rw [fitSingleLayerTerm_def, fitSingleLayerTerm_def]
    refine intervalIntegral.integral_congr fun eta heta ↦ ?_
    rw [Set.uIcc_of_le ht.1.le] at heta
    have hsub : t - eta ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr heta.2, by linarith [heta.1, ht.2]⟩
    rw [hux_tr2 (t - eta) hsub, hux_tr1 (t - eta) hsub]
  have hd : fitDoubleLayerTerm a b l₁ l₂ (u₁ l₁) (u₁ l₂) x t =
      fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t := by
    rw [fitDoubleLayerTerm_def, fitDoubleLayerTerm_def]
    refine intervalIntegral.integral_congr fun eta heta ↦ ?_
    rw [Set.uIcc_of_le ht.1.le] at heta
    have hsub : t - eta ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr heta.2, by linarith [heta.1, ht.2]⟩
    rw [hu_tr2 (t - eta) hsub, hu_tr1 (t - eta) hsub]
  rw [homogPDE_eq_homogIntegralRep ha hl hT hpde hinit hu_cont hux hux_cont_x hux_l1 hux_l2
    huxx huxx_int hut hut_cont hx ht, homogIntegralRep_def, homogIntegralRep_def, hs, hd]

/-! ### Section 2: Green Function Properties and Initial Condition Trace Limit (Eq. 18) -/

/-- Heat/reaction--diffusion Green function `G(x, ξ, t)` on `ℝ × ℝ × (0, ∞)`. -/
def heatGreenKernel (a b x xi t : ℝ) : ℝ :=
  (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
    Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))

/-- Unfolding lemma for `heatGreenKernel`. -/
theorem heatGreenKernel_def (a b x xi t : ℝ) :
    heatGreenKernel a b x xi t =
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) :=
  rfl

@[simp]
theorem heatGreenKernel_zero_left (b x xi t : ℝ) :
    heatGreenKernel 0 b x xi t = 0 := by
  simp [heatGreenKernel_def]

@[simp]
theorem heatGreenKernel_of_nonpos (a b x xi : ℝ) {t : ℝ} (ht : t ≤ 0) :
    heatGreenKernel a b x xi t = 0 := by
  simp [heatGreenKernel_def,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)]

theorem heatGreenKernel_zero_right (a b x xi : ℝ) :
    heatGreenKernel a b x xi 0 = 0 :=
  heatGreenKernel_of_nonpos a b x xi le_rfl

theorem heatGreenKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (b x xi t : ℝ) :
    0 ≤ heatGreenKernel a b x xi t := by
  rw [heatGreenKernel_def]
  positivity

theorem heatGreenKernel_comm (a b x xi t : ℝ) :
    heatGreenKernel a b x xi t = heatGreenKernel a b xi x t := by
  rw [heatGreenKernel_def, heatGreenKernel_def, show (xi - x) ^ 2 = (x - xi) ^ 2 by ring]

/-- Relation between `heatGreenKernel` and `LaplaceTransform.heatSingleLayerKernel`. -/
theorem heatGreenKernel_eq_heatSingleLayerKernel (a b x xi t : ℝ) :
    heatGreenKernel a b x xi t =
      LaplaceTransform.heatSingleLayerKernel a b (xi - x) t / a ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases ht : t ≤ 0
  · simp [ht]
  have ht_pos : 0 < t := lt_of_not_ge ht
  rw [heatGreenKernel_def, LaplaceTransform.heatSingleLayerKernel_def,
    Real.sqrt_mul Real.pi_pos.le t,
    show -b * t - (xi - x) ^ 2 / (4 * a ^ 2 * t) =
      -b * t + -((xi - x) ^ 2) / (4 * a ^ 2 * t) by ring, Real.exp_add]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  field_simp [ha, hpi, hst]

/-- Kernel integral representation of the initial-condition term `I₃(x, t)`. -/
theorem fitInitialTerm_eq_integral_heatGreenKernel (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (x t : ℝ) :
    fitInitialTerm a b l₁ l₂ φ x t =
      ∫ xi in l₁..l₂, φ xi * heatGreenKernel a b x xi t := by
  rw [fitInitialTerm_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun xi _ ↦ ?_
  rw [heatGreenKernel_def]
  ring

/-- Whole-line integrability of `ξ ↦ heatGreenKernel a b x xi t` for `a > 0` and `t > 0`. -/
theorem integrable_heatGreenKernel {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b x : ℝ) :
    Integrable (fun xi : ℝ ↦ heatGreenKernel a b x xi t) := by
  have h_eq : (fun xi : ℝ ↦ heatGreenKernel a b x xi t) =
      fun xi : ℝ ↦
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          Real.exp (-((xi - x) ^ 2) / (4 * (a ^ 2 * t))) := by
    ext xi
    rw [heatGreenKernel_def]
    ring_nf
  rw [h_eq]
  exact (integrable_gaussian_kernel x (mul_pos (sq_pos_of_pos ha) ht)).const_mul _

/-- Whole-line spatial mass of the Green kernel: `∫ ξ, G(x, ξ, t) = exp(-b t)` for `a, t > 0`. -/
theorem integral_heatGreenKernel_univ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b x : ℝ) :
    ∫ xi : ℝ, heatGreenKernel a b x xi t = Real.exp (-b * t) := by
  have h_eq : (fun xi : ℝ ↦ heatGreenKernel a b x xi t) =
      fun xi : ℝ ↦
        (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
          Real.exp (-((xi - x) ^ 2) / (4 * (a ^ 2 * t))) := by
    ext xi
    rw [heatGreenKernel_def]
    ring_nf
  rw [h_eq, integral_const_mul, integral_gaussian_kernel x (a ^ 2 * t),
    show Real.pi * (a ^ 2 * t) = a ^ 2 * (Real.pi * t) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hpi : Real.sqrt (Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)).ne'
  field_simp [ha.ne', hpi]

/-- Total spatial mass of `heatGreenKernel` converges to `1` as `t → 0⁺`. -/
theorem tendsto_integral_heatGreenKernel_nhdsGT {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ xi : ℝ, heatGreenKernel a b x xi t) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-b * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ Real.exp (-b * t)) 0)
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_heatGreenKernel_univ ha (Set.mem_Ioi.mp ht) b x).symm

/-- Super-polynomial right-hand vanishing of `heatGreenKernel a b x xi` off the diagonal
`ξ ≠ x` as `t → 0⁺`. -/
theorem isLittleO_heatGreenKernel_off_diag_nhdsGT {a : ℝ} (ha : 0 < a) (b : ℝ)
    {x xi : ℝ} (hxi : xi ≠ x) (n : ℕ) :
    (fun t : ℝ ↦ heatGreenKernel a b x xi t) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) := by
  have h_eq : (fun t : ℝ ↦ heatGreenKernel a b x xi t) =
      fun t : ℝ ↦ (a ^ 2)⁻¹ * LaplaceTransform.heatSingleLayerKernel a b |xi - x| t := by
    ext t
    rw [heatGreenKernel_eq_heatSingleLayerKernel, LaplaceTransform.heatSingleLayerKernel_def,
      LaplaceTransform.heatSingleLayerKernel_def, sq_abs]
    ring
  rw [h_eq]
  exact (LaplaceTransform.isLittleO_heatSingleLayerKernel_nhdsGT ha
    (abs_pos.mpr (sub_ne_zero.mpr hxi)) n).const_mul_left (a ^ 2)⁻¹

/-- Pointwise vanishing of `heatGreenKernel a b x xi t` as `t → 0⁺` for `ξ ≠ x`. -/
theorem tendsto_heatGreenKernel_off_diag_nhdsGT {a : ℝ} (ha : 0 < a) (b : ℝ)
    {x xi : ℝ} (hxi : xi ≠ x) :
    Filter.Tendsto (fun t : ℝ ↦ heatGreenKernel a b x xi t) (𝓝[>] 0) (𝓝 0) := by
  have ho := isLittleO_heatGreenKernel_off_diag_nhdsGT ha b hxi 0
  simpa only [pow_zero] using ho.tendsto_zero_of_tendsto tendsto_const_nhds

/-- Initial-condition trace limit eq. (18): `fitInitialTerm a b l₁ l₂ φ x t → φ x` as
`t → 0⁺` for any interior continuity point `x ∈ (l₁, l₂)`. -/
theorem tendsto_fitInitialTerm_nhdsGT {a l₁ l₂ x : ℝ} (ha : 0 < a) (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) (b : ℝ) {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x)
    (hφ_int : IntervalIntegrable φ volume l₁ l₂) :
    Filter.Tendsto (fun t : ℝ ↦ fitInitialTerm a b l₁ l₂ φ x t) (𝓝[>] 0) (𝓝 (φ x)) := by
  have hscale : Filter.Tendsto (fun t : ℝ ↦ a ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_nhdsGT_zero_of_continuousAt
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ a ^ 2 * t) 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (sq_pos_of_pos ha) (Set.mem_Ioi.mp ht)
  have hgauss := (tendsto_gaussian_integral_Icc_nhdsGT hl hx hφ_cont hφ_int).comp hscale
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-b * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ Real.exp (-b * t)) 0)
  have hprod := hexp.mul hgauss
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  dsimp only [Function.comp_apply]
  rw [fitInitialTerm_def,
    show Real.pi * (a ^ 2 * t) = a ^ 2 * (Real.pi * t) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hcongr : (∫ xi in l₁..l₂, Real.exp (-((xi - x) ^ 2) / (4 * (a ^ 2 * t))) * φ xi) =
      ∫ xi in l₁..l₂, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) := by
    refine intervalIntegral.integral_congr fun xi _ ↦ ?_
    ring_nf
  rw [hcongr]
  ring

private lemma abs_heatDoubleLayerKernel_le_uncond {a b c eta t : ℝ}
    (ha : 0 < a) (heta : 0 < eta) (ht : eta ≤ t) :
    |LaplaceTransform.heatDoubleLayerKernel a b c eta| ≤
      (8 * a ^ 2 / (Real.sqrt Real.pi * c ^ 2)) * Real.exp (|b| * t) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · exact abs_heatDoubleLayerKernel_le ha hc heta ht

/-- Single-layer boundary-flux integral `fitSingleLayerTerm` vanishes as `t → 0⁺` for
locally bounded boundary fluxes on `[0, T₀]`. -/
theorem tendsto_fitSingleLayerTerm_nhdsGT {a T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀)
    (b l₁ l₂ : ℝ) {ux_l1 ux_l2 : ℝ → ℝ}
    (hux1 : ∃ M₁, ∀ s ∈ Set.Icc 0 T₀, |ux_l1 s| ≤ M₁)
    (hux2 : ∃ M₂, ∀ s ∈ Set.Icc 0 T₀, |ux_l2 s| ≤ M₂) (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := hux1
  obtain ⟨M₂, hM₂⟩ := hux2
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT₀.le⟩)
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT₀.le⟩)
  let C : ℝ := (M₂ + M₁) * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * T₀))
  have hC_nonneg : 0 ≤ C := by positivity
  have hlim : Filter.Tendsto (fun t : ℝ ↦ 2 * C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 2 * C * Real.sqrt t) 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [Ioo_mem_nhdsGT hT₀] with t ht
  rw [Real.norm_eq_abs, fitSingleLayerTerm_def]
  let F : ℝ → ℝ := fun eta ↦
    ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta -
      ux_l1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta
  have hF_bound : ∀ eta ∈ Set.Ioc 0 t, |F eta| ≤ C * eta ^ (-1 / 2 : ℝ) := by
    intro eta heta
    have hsub : t - eta ∈ Set.Icc 0 T₀ :=
      ⟨sub_nonneg.mpr heta.2, by linarith [heta.1, ht.2]⟩
    have hk2 := abs_heatSingleLayerKernel_le (a := a) (b := b) (c := l₂ - x)
      ha heta.1 (heta.2.trans ht.2.le)
    have hk1 := abs_heatSingleLayerKernel_le (a := a) (b := b) (c := x - l₁)
      ha heta.1 (heta.2.trans ht.2.le)
    calc |F eta|
        ≤ |ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta| +
            |ux_l1 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta| :=
          abs_sub _ _
      _ = |ux_l2 (t - eta)| * |LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta| +
            |ux_l1 (t - eta)| * |LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta| := by
          rw [abs_mul, abs_mul]
      _ ≤ M₂ * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * T₀) * eta ^ (-1 / 2 : ℝ)) +
            M₁ * ((a / (2 * Real.sqrt Real.pi)) * Real.exp (|b| * T₀) * eta ^ (-1 / 2 : ℝ)) :=
          add_le_add
            (mul_le_mul (hM₂ (t - eta) hsub) hk2 (abs_nonneg _) hM₂_nonneg)
            (mul_le_mul (hM₁ (t - eta) hsub) hk1 (abs_nonneg _) hM₁_nonneg)
      _ = C * eta ^ (-1 / 2 : ℝ) := by dsimp [C]; ring
  by_cases hInt : IntervalIntegrable F volume 0 t
  · have hrpow : IntervalIntegrable (fun eta : ℝ ↦ C * eta ^ (-1 / 2 : ℝ)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)).const_mul C
    calc ‖∫ eta in (0 : ℝ)..t, F eta‖
        ≤ ∫ eta in (0 : ℝ)..t, ‖F eta‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1.le
      _ ≤ ∫ eta in (0 : ℝ)..t, C * eta ^ (-1 / 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on ht.1.le hInt.norm hrpow fun eta heta ↦ ?_
          rcases eq_or_lt_of_le heta.1 with rfl | heta_pos
          · simp [F]
          · exact hF_bound eta ⟨heta_pos, heta.2⟩
      _ = 2 * C * Real.sqrt t := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
            Real.zero_rpow (by norm_num), sub_zero,
            show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          ring
  · rw [intervalIntegral.integral_undef hInt, abs_zero]
    positivity

/-- Double-layer boundary-trace integral `fitDoubleLayerTerm` vanishes as `t → 0⁺` for
locally bounded boundary traces on `[0, T₀]`. -/
theorem tendsto_fitDoubleLayerTerm_nhdsGT {a T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀)
    (b l₁ l₂ : ℝ) {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ s ∈ Set.Icc 0 T₀, |u_l1 s| ≤ M₁)
    (hu2 : ∃ M₂, ∀ s ∈ Set.Icc 0 T₀, |u_l2 s| ≤ M₂) (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M₁, hM₁⟩ := hu1
  obtain ⟨M₂, hM₂⟩ := hu2
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT₀.le⟩)
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT₀.le⟩)
  let C : ℝ :=
    M₂ * ((8 * a ^ 2 / (Real.sqrt Real.pi * (l₂ - x) ^ 2)) * Real.exp (|b| * T₀)) +
      M₁ * ((8 * a ^ 2 / (Real.sqrt Real.pi * (x - l₁) ^ 2)) * Real.exp (|b| * T₀))
  have hC_nonneg : 0 ≤ C := by positivity
  have hlim : Filter.Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ C * t) 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [Ioo_mem_nhdsGT hT₀] with t ht
  rw [Real.norm_eq_abs, fitDoubleLayerTerm_def]
  have h_le : ‖∫ eta in (0 : ℝ)..t,
      (u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta +
        u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta)‖ ≤
      C * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun eta heta ↦ ?_
    rw [Set.uIoc_of_le ht.1.le] at heta
    have hsub : t - eta ∈ Set.Icc 0 T₀ :=
      ⟨sub_nonneg.mpr heta.2, by linarith [heta.1, ht.2]⟩
    have hk2 := abs_heatDoubleLayerKernel_le_uncond (a := a) (b := b) (c := l₂ - x)
      ha heta.1 (heta.2.trans ht.2.le)
    have hk1 := abs_heatDoubleLayerKernel_le_uncond (a := a) (b := b) (c := x - l₁)
      ha heta.1 (heta.2.trans ht.2.le)
    rw [Real.norm_eq_abs]
    calc |u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta +
          u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta|
        ≤ |u_l2 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta| +
            |u_l1 (t - eta) * LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta| :=
          abs_add_le _ _
      _ = |u_l2 (t - eta)| * |LaplaceTransform.heatDoubleLayerKernel a b (l₂ - x) eta| +
            |u_l1 (t - eta)| * |LaplaceTransform.heatDoubleLayerKernel a b (x - l₁) eta| := by
          rw [abs_mul, abs_mul]
      _ ≤ M₂ * ((8 * a ^ 2 / (Real.sqrt Real.pi * (l₂ - x) ^ 2)) * Real.exp (|b| * T₀)) +
            M₁ * ((8 * a ^ 2 / (Real.sqrt Real.pi * (x - l₁) ^ 2)) * Real.exp (|b| * T₀)) :=
          add_le_add
            (mul_le_mul (hM₂ (t - eta) hsub) hk2 (abs_nonneg _) hM₂_nonneg)
            (mul_le_mul (hM₁ (t - eta) hsub) hk1 (abs_nonneg _) hM₁_nonneg)
      _ = C := rfl
  rwa [Real.norm_eq_abs, sub_zero, abs_of_pos ht.1] at h_le

/-- Initial trace convergence of `homogIntegralRep` to `φ x` as `t → 0⁺` for any interior
continuity point `x ∈ (l₁, l₂)` and locally bounded boundary traces on `[0, T₀]`. -/
theorem tendsto_homogIntegralRep_nhdsGT {a l₁ l₂ x T₀ : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hx : x ∈ Set.Ioo l₁ l₂) (hT₀ : 0 < T₀)
    (b : ℝ) {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x)
    (hφ_int : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ s ∈ Set.Icc 0 T₀, |u_l1 s| ≤ M₁)
    (hu2 : ∃ M₂, ∀ s ∈ Set.Icc 0 T₀, |u_l2 s| ≤ M₂)
    (hux1 : ∃ N₁, ∀ s ∈ Set.Icc 0 T₀, |ux_l1 s| ≤ N₁)
    (hux2 : ∃ N₂, ∀ s ∈ Set.Icc 0 T₀, |ux_l2 s| ≤ N₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  have h1 := tendsto_fitSingleLayerTerm_nhdsGT ha hT₀ b l₁ l₂ hux1 hux2 x
  have h2 := tendsto_fitDoubleLayerTerm_nhdsGT ha hT₀ b l₁ l₂ hu1 hu2 x
  have h3 := tendsto_fitInitialTerm_nhdsGT ha hl hx b hφ_cont hφ_int
  simpa only [homogIntegralRep_def, zero_add] using (h1.add h2).add h3

/-- Initial trace convergence of `homogIntegralRep` to `φ x` as `t → 0⁺` when boundary traces
are continuous on `[0, T₀]`. -/
theorem tendsto_homogIntegralRep_nhdsGT_of_continuousOn {a l₁ l₂ x T₀ : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hx : x ∈ Set.Ioo l₁ l₂) (hT₀ : 0 < T₀)
    (b : ℝ) {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ x)
    (hφ_int : IntervalIntegrable φ volume l₁ l₂)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 T₀)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 T₀))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 T₀)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 T₀)) :
    Filter.Tendsto
      (fun t : ℝ ↦ homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t)
      (𝓝[>] 0) (𝓝 (φ x)) :=
  tendsto_homogIntegralRep_nhdsGT ha hl hx hT₀ b hφ_cont hφ_int
    (isCompact_Icc.exists_bound_of_continuousOn hu1)
    (isCompact_Icc.exists_bound_of_continuousOn hu2)
    (isCompact_Icc.exists_bound_of_continuousOn hux1)
    (isCompact_Icc.exists_bound_of_continuousOn hux2)


end Papers.arxiv_2305_12911
