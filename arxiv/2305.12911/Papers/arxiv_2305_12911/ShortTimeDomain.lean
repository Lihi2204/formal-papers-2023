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

public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_12911.DuhamelPrinciple
public import Papers.arxiv_2305_12911.FourierKernelTerms
public import Papers.arxiv_2305_12911.Problem
public import Papers.arxiv_2305_12911.ShortTimeBoundaryApprox
public import Papers.arxiv_2305_12911.ShortTimeLaplace

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.OrderClosed

/-!
# Time-Domain Short-Time Interior and Boundary Approximations

Formalization under standard Lean axioms of the time-domain short-time interior expansion,
Cases 1--4 time-domain boundary value and flux approximations, and operational Laplace matching
in Section 5 of Kwassi Anani's paper on reaction--diffusion problems on
bounded intervals.

## Main declarations

* `Papers.arxiv_2305_12911.timeInteriorApprox`,
  `Papers.arxiv_2305_12911.timeInteriorApprox_eq_remainderTerm`,
  `Papers.arxiv_2305_12911.timeInteriorApprox_isLittleO`,
  `Papers.arxiv_2305_12911.fullIntegralRep_sub_timeInteriorApprox_isLittleO`,
  `Papers.arxiv_2305_12911.exists_abs_fullIntegralRep_sub_timeInteriorApprox_le_of_pow`,
  `Papers.arxiv_2305_12911.exists_abs_homogIntegralRep_sub_le_of_pow`,
  `Papers.arxiv_2305_12911.exists_abs_homogIntegralRep_sub_timeInteriorApprox_le_of_pow`:
  time-domain interior approximation $r(x, t)$ (eq. 20), super-polynomial interior remainder
  estimate $u^a(x, t) = r(x, t) + o((\Delta t)^n)$ (eq. 43) for general nonhomogeneous and
  homogeneous representations, and uniform horizon bounds on $(0, \Delta t)$.
* `Papers.arxiv_2305_12911.timeApproxUL1`,
  `Papers.arxiv_2305_12911.timeApproxUL1_dirichlet`,
  `Papers.arxiv_2305_12911.timeApproxUL2`,
  `Papers.arxiv_2305_12911.timeApproxUL2_dirichlet`,
  `Papers.arxiv_2305_12911.timeApproxUxL1`,
  `Papers.arxiv_2305_12911.timeApproxUxL1_dirichlet`,
  `Papers.arxiv_2305_12911.timeApproxUxL2`,
  `Papers.arxiv_2305_12911.timeApproxUxL2_dirichlet`: time-domain boundary value and flux
  approximations across Cases 1--4, with `_def`, `@[simp]`, `_eq_intervalIntegral`, and exact
  `realLaplaceTransform` operational matching theorems (`realLaplaceTransform_timeApproxUL1`
  through `realLaplaceTransform_timeApproxUxL2_dirichlet`).

## Source correspondence

* Compiled `template.tex`, Section 5 (`\label{sec:5}`,
  eq. 43 and Cases 1--4 time-domain boundary approximations), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Section 1: Interior Short-Time Approximation (Eq. 43) -/

/-- Time-domain short-time interior approximation $u^a(x, t) \simeq r(x, t)$ combining the
initial-condition Gaussian integral and the Duhamel source integral. -/
def timeInteriorApprox (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fitInitialTerm a b l₁ l₂ φ x t +
    (1 / (2 * a * Real.sqrt Real.pi)) *
      ∫ theta in (0 : ℝ)..t,
        ∫ xi in l₁..l₂,
          (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
            Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta

theorem timeInteriorApprox_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox a b l₁ l₂ φ f x t =
      fitInitialTerm a b l₁ l₂ φ x t +
        (1 / (2 * a * Real.sqrt Real.pi)) *
          ∫ theta in (0 : ℝ)..t,
            ∫ xi in l₁..l₂,
              (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
                Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta := rfl

@[simp] theorem timeInteriorApprox_zero_a (b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox 0 b l₁ l₂ φ f x t = 0 := by simp [timeInteriorApprox_def]

@[simp] theorem timeInteriorApprox_self (a b l : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox a b l l φ f x t = 0 := by simp [timeInteriorApprox_def]

@[simp] theorem timeInteriorApprox_zero_t (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    timeInteriorApprox a b l₁ l₂ φ f x 0 = 0 := by simp [timeInteriorApprox_def]

@[simp] theorem timeInteriorApprox_zero_source (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox a b l₁ l₂ φ (fun _ _ ↦ 0) x t = fitInitialTerm a b l₁ l₂ φ x t := by
  simp [timeInteriorApprox_def]

/-- Decomposition of `timeInteriorApprox` into `fitInitialTerm` plus an iterated Duhamel
integral of `fitInitialTerm` applied to the source slices. -/
theorem timeInteriorApprox_eq_fitInitialTerm_add (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox a b l₁ l₂ φ f x t =
      fitInitialTerm a b l₁ l₂ φ x t +
        ∫ theta in (0 : ℝ)..t, fitInitialTerm a b l₁ l₂ (fun xi ↦ f xi theta) x (t - theta) := by
  rw [timeInteriorApprox_def, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun theta _ ↦ ?_
  rw [fitInitialTerm_def,
    show (fun xi ↦
        (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
          Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta) =
      fun xi ↦ (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
        (f xi theta * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta)))) from
      funext fun xi ↦ by ring,
    intervalIntegral.integral_const_mul]
  rcases le_total (t - theta) 0 with hle | hpos
  · have hs : Real.sqrt (t - theta) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    have hps : Real.sqrt (Real.pi * (t - theta)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hle)
    simp only [hs, hps, div_zero, zero_mul, mul_zero]
  · rw [Real.sqrt_mul Real.pi_pos.le (t - theta)]; ring

private lemma mem_nhdsGT_zero_iff {P : ℝ → Prop} :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), P x) ↔ ∃ δ > 0, ∀ ⦃x : ℝ⦄, x ∈ Ioo (0 : ℝ) δ → P x := by
  rw [eventually_iff, Metric.mem_nhdsWithin_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ h ⟨?_, hx.1⟩⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ h ⟨hx.2, ?_⟩⟩⟩
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (mem_Ioi.mp hx.2)] using hx.1

private lemma isLittleO_intervalIntegral_mul_kernel_nhdsGT
    {T₀ : ℝ} (hT₀ : 0 < T₀) {K₁ K₂ g₁ g₂ : ℝ → ℝ} {n : ℕ}
    (hK₁ : K₁ =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n))
    (hK₂ : K₂ =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n))
    (hg₁ : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |g₁ t| ≤ M₁)
    (hg₂ : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |g₂ t| ≤ M₂) :
    (fun t : ℝ ↦
      ∫ eta in (0 : ℝ)..t, (g₁ (t - eta) * K₁ eta + g₂ (t - eta) * K₂ eta)) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ n) := by
  obtain ⟨M₁, hM₁⟩ := hg₁
  obtain ⟨M₂, hM₂⟩ := hg₂
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg (g₁ 0)).trans (hM₁ 0 ⟨le_rfl, hT₀.le⟩)
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg (g₂ 0)).trans (hM₂ 0 ⟨le_rfl, hT₀.le⟩)
  let M : ℝ := M₁ + M₂ + 1
  have hM_pos : 0 < M := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' : ℝ := ε / M
  have hε' : 0 < ε' := div_pos hε hM_pos
  obtain ⟨δ₁, hδ₁, hK₁_sub⟩ := mem_nhdsGT_zero_iff.mp (hK₁.bound hε')
  obtain ⟨δ₂, hδ₂, hK₂_sub⟩ := mem_nhdsGT_zero_iff.mp (hK₂.bound hε')
  let δ : ℝ := min (min δ₁ δ₂) (min T₀ 1)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hT₀ zero_lt_one)
  refine mem_nhdsGT_zero_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_δ₁ : t < δ₁ := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_δ₂ : t < δ₂ := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_T₀ : t ≤ T₀ := (ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have ht_one : t ≤ 1 := (ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  let F : ℝ → ℝ := fun eta ↦ g₁ (t - eta) * K₁ eta + g₂ (t - eta) * K₂ eta
  have hF_bdd : ∀ eta ∈ Ioo (0 : ℝ) t, |F eta| ≤ ε * eta ^ n := fun eta heta ↦ by
    have hk1 : |K₁ eta| ≤ ε' * eta ^ n := by
      have h := hK₁_sub ⟨heta.1, heta.2.trans ht_δ₁⟩
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg heta.1.le n)] at h
    have hk2 : |K₂ eta| ≤ ε' * eta ^ n := by
      have h := hK₂_sub ⟨heta.1, heta.2.trans ht_δ₂⟩
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg heta.1.le n)] at h
    have hsub_mem : t - eta ∈ Icc (0 : ℝ) T₀ :=
      ⟨sub_nonneg.mpr heta.2.le, by linarith [heta.1]⟩
    calc |F eta|
        ≤ |g₁ (t - eta)| * |K₁ eta| + |g₂ (t - eta)| * |K₂ eta| := by
          simpa only [abs_mul] using abs_add_le (g₁ (t - eta) * K₁ eta) (g₂ (t - eta) * K₂ eta)
      _ ≤ M₁ * (ε' * eta ^ n) + M₂ * (ε' * eta ^ n) := by
          gcongr
          · exact hM₁ (t - eta) hsub_mem
          · exact hM₂ (t - eta) hsub_mem
      _ ≤ (M₁ + M₂ + 1) * ε' * eta ^ n := by
          have hnonneg : 0 ≤ ε' * eta ^ n := mul_nonneg hε'.le (pow_nonneg heta.1.le n)
          nlinarith
      _ = ε * eta ^ n := by dsimp only [M, ε']; field_simp [hM_pos.ne']
  by_cases hF : IntervalIntegrable F volume 0 t
  · have h_ae : ∀ᵐ eta ∂volume.restrict (Ioc 0 t), ‖F eta‖ ≤ ε * eta ^ n := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Ioo_ae_eq_Ioc] with eta h_eq hIoc
      rw [Real.norm_eq_abs]; exact hF_bdd eta (h_eq.mpr hIoc)
    have hrpow : IntervalIntegrable (fun eta : ℝ ↦ ε * eta ^ n) volume 0 t :=
      (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t
    have hint_le : ∫ eta in (0 : ℝ)..t, ‖F eta‖ ≤ ∫ eta in (0 : ℝ)..t, ε * eta ^ n := by
      rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
      exact integral_mono_ae hF.norm.1 hrpow.1 h_ae
    have hrpow_val :
        (∫ eta in (0 : ℝ)..t, ε * eta ^ n) = (ε / ((n : ℝ) + 1)) * t ^ (n + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero]
      ring
    calc ‖∫ eta in (0 : ℝ)..t, F eta‖
        ≤ ∫ eta in (0 : ℝ)..t, ‖F eta‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht_pos.le
      _ ≤ (ε / ((n : ℝ) + 1)) * t ^ (n + 1) := hint_le.trans_eq hrpow_val
      _ ≤ ε * t ^ (n + 1) := mul_le_mul_of_nonneg_right
          (div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_nonneg ht_pos.le _)
      _ = ε * t ^ n * t := by ring
      _ ≤ ε * t ^ n * 1 := mul_le_mul_of_nonneg_left ht_one (by positivity)
      _ = ε * ‖t ^ n‖ := by rw [mul_one, Real.norm_of_nonneg (pow_nonneg ht_pos.le n)]
  · rw [intervalIntegral.integral_undef hF, norm_zero,
      Real.norm_of_nonneg (pow_nonneg ht_pos.le n)]
    positivity

/-- Super-polynomial right-hand vanishing of `fitSingleLayerTerm` relative to $t^n$ as
$t \to 0^+$ for any interior point $x \in (l_1, l_2)$ and bounded boundary fluxes on
$[0, T_0]$. -/
theorem fitSingleLayerTerm_isLittleO {a b l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀)
    {ux_l1 ux_l2 : ℝ → ℝ}
    (hux1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₁)
    (hux2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₂)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) :
    (fun t : ℝ ↦ fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ n) := by
  obtain ⟨M₁, hM₁⟩ := hux1
  have hneg : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |-ux_l1 t| ≤ M₁ :=
    ⟨M₁, fun t ht ↦ by rw [abs_neg]; exact hM₁ t ht⟩
  have h_eq : (fun t : ℝ ↦ fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t) =
      fun t : ℝ ↦ ∫ eta in (0 : ℝ)..t,
        (ux_l2 (t - eta) * LaplaceTransform.heatSingleLayerKernel a b (l₂ - x) eta +
          (-ux_l1 (t - eta)) * LaplaceTransform.heatSingleLayerKernel a b (x - l₁) eta) := by
    ext t; rw [fitSingleLayerTerm_def]
    exact intervalIntegral.integral_congr fun eta _ ↦ by ring
  rw [h_eq]
  exact isLittleO_intervalIntegral_mul_kernel_nhdsGT hT₀
    (LaplaceTransform.isLittleO_heatSingleLayerKernel_nhdsGT ha (sub_pos.mpr hx.2) n)
    (LaplaceTransform.isLittleO_heatSingleLayerKernel_nhdsGT ha (sub_pos.mpr hx.1) n)
    hux2 hneg

/-- Super-polynomial right-hand vanishing of `fitDoubleLayerTerm` relative to $t^n$ as
$t \to 0^+$ for any interior point $x \in (l_1, l_2)$ and bounded boundary traces on
$[0, T_0]$. -/
theorem fitDoubleLayerTerm_isLittleO {a b l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀)
    {u_l1 u_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) :
    (fun t : ℝ ↦ fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ n) :=
  isLittleO_intervalIntegral_mul_kernel_nhdsGT hT₀
    (LaplaceTransform.isLittleO_heatDoubleLayerKernel_nhdsGT ha (sub_pos.mpr hx.2) n)
    (LaplaceTransform.isLittleO_heatDoubleLayerKernel_nhdsGT ha (sub_pos.mpr hx.1) n)
    hu2 hu1

/-- Interior short-time asymptotic expansion $u^a(x, t) = r(x, t) + o((\Delta t)^n)$
(eq. 43). -/
theorem timeInteriorApprox_isLittleO {a b l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) :
    (fun t : ℝ ↦
      fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
        fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ n) :=
  (fitSingleLayerTerm_isLittleO ha hT₀ hux1 hux2 hx n).add
    (fitDoubleLayerTerm_isLittleO ha hT₀ hu1 hu2 hx n)

/-- Super-polynomial right-hand vanishing of `homogIntegralRep - timeInteriorApprox` (eq. 43). -/
theorem homogIntegralRep_sub_timeInteriorApprox_isLittleO {a b l₁ l₂ T₀ : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) (φ : ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) :
    (fun t : ℝ ↦
      homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ (fun _ _ ↦ 0) x t) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ n) := by
  have h_eq : (fun t : ℝ ↦
      homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ (fun _ _ ↦ 0) x t) =
      fun t : ℝ ↦
        fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
          fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t := by
    ext t; rw [homogIntegralRep_def, timeInteriorApprox_zero_source]; ring
  rw [h_eq]
  exact timeInteriorApprox_isLittleO ha hT₀ hu1 hu2 hux1 hux2 hx n

/-- Uniform short-time step bound (eq. 43) on the boundary-layer remainder on
$0 < t < \Delta t < \delta$. -/
theorem exists_abs_homogIntegralRep_sub_le_of_pow {a b l₁ l₂ T₀ : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Δt ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioo (0 : ℝ) Δt,
      |fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
        fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t| ≤ ε * Δt ^ n := by
  have ho := (timeInteriorApprox_isLittleO (b := b) ha hT₀ hu1 hu2 hux1 hux2 hx n).bound hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_zero_iff.mp ho
  refine ⟨δ, hδ, fun Δt hΔt t ht ↦ ?_⟩
  have hle := hsub ⟨ht.1, ht.2.trans hΔt.2⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht.1.le n)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le n) hε.le)

/-- Uniform short-time step bound (eq. 43) comparing `homogIntegralRep` against
`timeInteriorApprox` on $0 < t < \Delta t < \delta$. -/
theorem exists_abs_homogIntegralRep_sub_timeInteriorApprox_le_of_pow
    {a b l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀) (φ : ℝ → ℝ)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Δt ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioo (0 : ℝ) Δt,
      |homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ (fun _ _ ↦ 0) x t| ≤ ε * Δt ^ n := by
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_abs_homogIntegralRep_sub_le_of_pow ha hT₀ hu1 hu2 hux1 hux2 hx n hε
  refine ⟨δ, hδ, fun Δt hΔt t ht ↦ ?_⟩
  rw [homogIntegralRep_def, timeInteriorApprox_zero_source]
  simpa only [add_sub_cancel_right] using hbound Δt hΔt t ht

/-- Exact identification of `timeInteriorApprox` with the combined initial-datum and Duhamel
remainder `remainderTerm` (eq. 20) for arbitrary source term `f`. -/
theorem timeInteriorApprox_eq_remainderTerm (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeInteriorApprox a b l₁ l₂ φ f x t = remainderTerm a b l₁ l₂ φ f x t := by
  rw [timeInteriorApprox_def, remainderTerm_def, duhamelTerm_def,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun theta _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun xi _ ↦ ?_
  rw [heatGreenKernel_def]
  rcases le_total (t - theta) 0 with hle | hpos
  · have hs : Real.sqrt (t - theta) = 0 := Real.sqrt_eq_zero_of_nonpos hle
    have hps : Real.sqrt (Real.pi * (t - theta)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hle)
    simp only [hs, hps, div_zero, zero_mul, mul_zero]
  · rw [Real.sqrt_mul Real.pi_pos.le (t - theta)]; ring

/-- Super-polynomial right-hand vanishing of `fullIntegralRep - timeInteriorApprox` (eq. 43)
for arbitrary nonhomogeneous source term `f` as $t \to 0^+$. -/
theorem fullIntegralRep_sub_timeInteriorApprox_isLittleO {a b l₁ l₂ T₀ : ℝ}
    (ha : 0 < a) (hT₀ : 0 < T₀) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) :
    (fun t : ℝ ↦
      fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ f x t) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ n) := by
  have h_eq : (fun t : ℝ ↦
      fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ f x t) =
      fun t : ℝ ↦
        fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
          fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t := by
    ext t; rw [fullIntegralRep_def, timeInteriorApprox_eq_remainderTerm]; ring
  rw [h_eq]
  exact timeInteriorApprox_isLittleO ha hT₀ hu1 hu2 hux1 hux2 hx n

/-- Uniform short-time step bound (eq. 43) comparing the full nonhomogeneous representation
`fullIntegralRep` against `timeInteriorApprox` on $0 < t < \Delta t < \delta$ for arbitrary
source term `f`. -/
theorem exists_abs_fullIntegralRep_sub_timeInteriorApprox_le_of_pow
    {a b l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hT₀ : 0 < T₀) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l1 t| ≤ M₁)
    (hu2 : ∃ M₂, ∀ t ∈ Icc (0 : ℝ) T₀, |u_l2 t| ≤ M₂)
    (hux1 : ∃ M₃, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l1 t| ≤ M₃)
    (hux2 : ∃ M₄, ∀ t ∈ Icc (0 : ℝ) T₀, |ux_l2 t| ≤ M₄)
    {x : ℝ} (hx : x ∈ Ioo l₁ l₂) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Δt ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioo (0 : ℝ) Δt,
      |fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t -
        timeInteriorApprox a b l₁ l₂ φ f x t| ≤ ε * Δt ^ n := by
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_abs_homogIntegralRep_sub_le_of_pow ha hT₀ hu1 hu2 hux1 hux2 hx n hε
  refine ⟨δ, hδ, fun Δt hΔt t ht ↦ ?_⟩
  rw [fullIntegralRep_def, timeInteriorApprox_eq_remainderTerm]
  simpa only [add_sub_cancel_right] using hbound Δt hΔt t ht

/-! ### Section 2: Time-Domain Boundary Approximations and Operational Laplace Matching -/

/-- Positive-support convolution with the zero kernel vanishes identically. -/
lemma posConvolution_zero_left (g : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.posConvolution (fun _ : ℝ ↦ (0 : ℝ)) g
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · exact MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht
  · rw [MeasureTheory.posConvolution_mul_apply_of_pos _ _ ht]; simp

/-- Short-time time-domain left-boundary value approximation $u^a(l_1, t)$ when
$\beta_1 \ne 0$. -/
def timeApproxUL1 (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.posConvolution (timeKernelU1L1 a b α₁ β₁) g₁
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution (timeKernelU2L1 a b α₁ β₁) rl1
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl1 t

theorem timeApproxUL1_def (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL1 a b α₁ β₁ g₁ rl1 t =
      MeasureTheory.posConvolution (timeKernelU1L1 a b α₁ β₁) g₁
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution (timeKernelU2L1 a b α₁ β₁) rl1
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl1 t := rfl

@[simp] theorem timeApproxUL1_of_nonpos (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeApproxUL1 a b α₁ β₁ g₁ rl1 t = 2 * rl1 t := by
  simp [timeApproxUL1_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUL1_zero_t (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) :
    timeApproxUL1 a b α₁ β₁ g₁ rl1 0 = 2 * rl1 0 :=
  timeApproxUL1_of_nonpos a b α₁ β₁ g₁ rl1 le_rfl

@[simp] theorem timeApproxUL1_zero_a (b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL1 0 b α₁ β₁ g₁ rl1 t = 2 * rl1 t := by
  simp [timeApproxUL1_def, funext (timeKernelU1L1_zero_a b α₁ β₁),
    funext (timeKernelU2L1_zero_a b α₁ β₁), posConvolution_zero_left]

@[simp] theorem timeApproxUL1_zero_beta (a b α₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL1 a b α₁ 0 g₁ rl1 t = 2 * rl1 t := by
  simp [timeApproxUL1_def, funext (timeKernelU1L1_zero_beta a b α₁),
    funext (timeKernelU2L1_zero_beta a b α₁), posConvolution_zero_left]

theorem timeApproxUL1_eq_intervalIntegral (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUL1 a b α₁ β₁ g₁ rl1 t =
      (∫ τ in (0 : ℝ)..t, timeKernelU1L1 a b α₁ β₁ τ * g₁ (t - τ)) +
        (∫ τ in (0 : ℝ)..t, timeKernelU2L1 a b α₁ β₁ τ * rl1 (t - τ)) + 2 * rl1 t := by
  rw [timeApproxUL1_def, MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-- Short-time time-domain left-boundary Dirichlet value $u^a(l_1, t) = g_1(t) / \alpha_1$. -/
def timeApproxUL1_dirichlet (α₁ : ℝ) (g₁ : ℝ → ℝ) (t : ℝ) : ℝ := g₁ t / α₁

theorem timeApproxUL1_dirichlet_def (α₁ : ℝ) (g₁ : ℝ → ℝ) (t : ℝ) :
    timeApproxUL1_dirichlet α₁ g₁ t = g₁ t / α₁ := rfl

@[simp] theorem timeApproxUL1_dirichlet_zero_alpha (g₁ : ℝ → ℝ) (t : ℝ) :
    timeApproxUL1_dirichlet 0 g₁ t = 0 := by simp [timeApproxUL1_dirichlet_def]

@[simp] theorem timeApproxUL1_dirichlet_zero_fn (α₁ : ℝ) (t : ℝ) :
    timeApproxUL1_dirichlet α₁ 0 t = 0 := by simp [timeApproxUL1_dirichlet_def]

/-- Short-time time-domain right-boundary value approximation $u^a(l_2, t)$ when
$\beta_2 \ne 0$. -/
def timeApproxUL2 (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  MeasureTheory.posConvolution (timeKernelU1L2 a b α₂ β₂) g₂
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution (timeKernelU2L2 a b α₂ β₂) rl2
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl2 t

theorem timeApproxUL2_def (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL2 a b α₂ β₂ g₂ rl2 t =
      MeasureTheory.posConvolution (timeKernelU1L2 a b α₂ β₂) g₂
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution (timeKernelU2L2 a b α₂ β₂) rl2
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t + 2 * rl2 t := rfl

@[simp] theorem timeApproxUL2_of_nonpos (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeApproxUL2 a b α₂ β₂ g₂ rl2 t = 2 * rl2 t := by
  simp [timeApproxUL2_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUL2_zero_t (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) :
    timeApproxUL2 a b α₂ β₂ g₂ rl2 0 = 2 * rl2 0 :=
  timeApproxUL2_of_nonpos a b α₂ β₂ g₂ rl2 le_rfl

@[simp] theorem timeApproxUL2_zero_a (b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL2 0 b α₂ β₂ g₂ rl2 t = 2 * rl2 t := by
  simp [timeApproxUL2_def, funext (timeKernelU1L2_zero_a b α₂ β₂),
    funext (timeKernelU2L2_zero_a b α₂ β₂), posConvolution_zero_left]

@[simp] theorem timeApproxUL2_zero_beta (a b α₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUL2 a b α₂ 0 g₂ rl2 t = 2 * rl2 t := by
  simp [timeApproxUL2_def, funext (timeKernelU1L2_zero_beta a b α₂),
    funext (timeKernelU2L2_zero_beta a b α₂), posConvolution_zero_left]

theorem timeApproxUL2_eq_intervalIntegral (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUL2 a b α₂ β₂ g₂ rl2 t =
      (∫ τ in (0 : ℝ)..t, timeKernelU1L2 a b α₂ β₂ τ * g₂ (t - τ)) +
        (∫ τ in (0 : ℝ)..t, timeKernelU2L2 a b α₂ β₂ τ * rl2 (t - τ)) + 2 * rl2 t := by
  rw [timeApproxUL2_def, MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-- Short-time time-domain right-boundary Dirichlet value $u^a(l_2, t) = g_2(t) / \alpha_2$. -/
def timeApproxUL2_dirichlet (α₂ : ℝ) (g₂ : ℝ → ℝ) (t : ℝ) : ℝ := g₂ t / α₂

theorem timeApproxUL2_dirichlet_def (α₂ : ℝ) (g₂ : ℝ → ℝ) (t : ℝ) :
    timeApproxUL2_dirichlet α₂ g₂ t = g₂ t / α₂ := rfl

@[simp] theorem timeApproxUL2_dirichlet_zero_alpha (g₂ : ℝ → ℝ) (t : ℝ) :
    timeApproxUL2_dirichlet 0 g₂ t = 0 := by simp [timeApproxUL2_dirichlet_def]

@[simp] theorem timeApproxUL2_dirichlet_zero_fn (α₂ : ℝ) (t : ℝ) :
    timeApproxUL2_dirichlet α₂ 0 t = 0 := by simp [timeApproxUL2_dirichlet_def]

/-- Short-time time-domain left-boundary flux approximation $u_x^a(l_1, t)$ when
$\beta_1 \ne 0$. -/
def timeApproxUxL1 (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₁⁻¹ * g₁ t +
    MeasureTheory.posConvolution (timeKernelUx1L1 a b α₁ β₁) g₁
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution (timeKernelUx2L1 a b α₁ β₁) rl1
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₁ / β₁) * rl1 t

theorem timeApproxUxL1_def (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL1 a b α₁ β₁ g₁ rl1 t =
      β₁⁻¹ * g₁ t +
        MeasureTheory.posConvolution (timeKernelUx1L1 a b α₁ β₁) g₁
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution (timeKernelUx2L1 a b α₁ β₁) rl1
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₁ / β₁) * rl1 t := rfl

@[simp] theorem timeApproxUxL1_of_nonpos (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeApproxUxL1 a b α₁ β₁ g₁ rl1 t = β₁⁻¹ * g₁ t - 2 * (α₁ / β₁) * rl1 t := by
  simp [timeApproxUxL1_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUxL1_zero_t (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) :
    timeApproxUxL1 a b α₁ β₁ g₁ rl1 0 = β₁⁻¹ * g₁ 0 - 2 * (α₁ / β₁) * rl1 0 :=
  timeApproxUxL1_of_nonpos a b α₁ β₁ g₁ rl1 le_rfl

@[simp] theorem timeApproxUxL1_zero_a (b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL1 0 b α₁ β₁ g₁ rl1 t = β₁⁻¹ * g₁ t - 2 * (α₁ / β₁) * rl1 t := by
  simp [timeApproxUxL1_def, funext (timeKernelUx1L1_zero_a b α₁ β₁),
    funext (timeKernelUx2L1_zero_a b α₁ β₁), posConvolution_zero_left]

@[simp] theorem timeApproxUxL1_zero_beta (a b α₁ : ℝ) (g₁ rl1 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL1 a b α₁ 0 g₁ rl1 t = 0 := by
  simp [timeApproxUxL1_def, funext (timeKernelUx1L1_zero_beta a b α₁),
    funext (timeKernelUx2L1_zero_beta a b α₁), posConvolution_zero_left]

theorem timeApproxUxL1_eq_intervalIntegral (a b α₁ β₁ : ℝ) (g₁ rl1 : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUxL1 a b α₁ β₁ g₁ rl1 t =
      β₁⁻¹ * g₁ t +
        (∫ τ in (0 : ℝ)..t, timeKernelUx1L1 a b α₁ β₁ τ * g₁ (t - τ)) +
        (∫ τ in (0 : ℝ)..t, timeKernelUx2L1 a b α₁ β₁ τ * rl1 (t - τ)) -
        2 * (α₁ / β₁) * rl1 t := by
  rw [timeApproxUxL1_def, MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-- Short-time time-domain left-boundary Dirichlet flux approximation $u_x^a(l_1, t)$ when
$\beta_1 = 0$. -/
def timeApproxUxL1_dirichlet (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * timeKernelUxL1 b t +
    (1 / a) * MeasureTheory.posConvolution (timeKernelUxL1 b)
      (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t

theorem timeApproxUxL1_dirichlet_def (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t =
      (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * timeKernelUxL1 b t +
        (1 / a) * MeasureTheory.posConvolution (timeKernelUxL1 b)
          (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t := rfl

@[simp] theorem timeApproxUxL1_dirichlet_of_nonpos (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t = 0 := by
  simp [timeApproxUxL1_dirichlet_def, ht, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUxL1_dirichlet_zero_t (a b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) :
    timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' 0 = 0 :=
  timeApproxUxL1_dirichlet_of_nonpos a b α₁ g₁ g₁' rl1 rl1' le_rfl

@[simp] theorem timeApproxUxL1_dirichlet_zero_a (b α₁ : ℝ) (g₁ g₁' rl1 rl1' : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL1_dirichlet 0 b α₁ g₁ g₁' rl1 rl1' t = 0 := by
  simp [timeApproxUxL1_dirichlet_def]

theorem timeApproxUxL1_dirichlet_eq_intervalIntegral (a b α₁ : ℝ)
    (g₁ g₁' rl1 rl1' : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' t =
      (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * timeKernelUxL1 b t +
        (1 / a) * ∫ τ in (0 : ℝ)..t,
          timeKernelUxL1 b τ * (-(g₁' (t - τ) / α₁) + 2 * rl1' (t - τ)) := by
  rw [timeApproxUxL1_dirichlet_def,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-- Short-time time-domain right-boundary flux approximation $u_x^a(l_2, t)$ when
$\beta_2 \ne 0$. -/
def timeApproxUxL2 (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₂⁻¹ * g₂ t +
    MeasureTheory.posConvolution (timeKernelUx1L2 a b α₂ β₂) g₂
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
    MeasureTheory.posConvolution (timeKernelUx2L2 a b α₂ β₂) rl2
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₂ / β₂) * rl2 t

theorem timeApproxUxL2_def (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL2 a b α₂ β₂ g₂ rl2 t =
      β₂⁻¹ * g₂ t +
        MeasureTheory.posConvolution (timeKernelUx1L2 a b α₂ β₂) g₂
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution (timeKernelUx2L2 a b α₂ β₂) rl2
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t - 2 * (α₂ / β₂) * rl2 t := rfl

@[simp] theorem timeApproxUxL2_of_nonpos (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    timeApproxUxL2 a b α₂ β₂ g₂ rl2 t = β₂⁻¹ * g₂ t - 2 * (α₂ / β₂) * rl2 t := by
  simp [timeApproxUxL2_def, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUxL2_zero_t (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) :
    timeApproxUxL2 a b α₂ β₂ g₂ rl2 0 = β₂⁻¹ * g₂ 0 - 2 * (α₂ / β₂) * rl2 0 :=
  timeApproxUxL2_of_nonpos a b α₂ β₂ g₂ rl2 le_rfl

@[simp] theorem timeApproxUxL2_zero_a (b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL2 0 b α₂ β₂ g₂ rl2 t = β₂⁻¹ * g₂ t - 2 * (α₂ / β₂) * rl2 t := by
  simp [timeApproxUxL2_def, funext (timeKernelUx1L2_zero_a b α₂ β₂),
    funext (timeKernelUx2L2_zero_a b α₂ β₂), posConvolution_zero_left]

@[simp] theorem timeApproxUxL2_zero_beta (a b α₂ : ℝ) (g₂ rl2 : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL2 a b α₂ 0 g₂ rl2 t = 0 := by
  simp [timeApproxUxL2_def, funext (timeKernelUx1L2_zero_beta a b α₂),
    funext (timeKernelUx2L2_zero_beta a b α₂), posConvolution_zero_left]

theorem timeApproxUxL2_eq_intervalIntegral (a b α₂ β₂ : ℝ) (g₂ rl2 : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUxL2 a b α₂ β₂ g₂ rl2 t =
      β₂⁻¹ * g₂ t +
        (∫ τ in (0 : ℝ)..t, timeKernelUx1L2 a b α₂ β₂ τ * g₂ (t - τ)) +
        (∫ τ in (0 : ℝ)..t, timeKernelUx2L2 a b α₂ β₂ τ * rl2 (t - τ)) -
        2 * (α₂ / β₂) * rl2 t := by
  rw [timeApproxUxL2_def, MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-- Short-time time-domain right-boundary Dirichlet flux approximation $u_x^a(l_2, t)$ when
$\beta_2 = 0$. -/
def timeApproxUxL2_dirichlet (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * timeKernelUxL2 b t +
    (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b)
      (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t

theorem timeApproxUxL2_dirichlet_def (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t =
      (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * timeKernelUxL2 b t +
        (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b)
          (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t := rfl

@[simp] theorem timeApproxUxL2_dirichlet_of_nonpos (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t = 0 := by
  simp [timeApproxUxL2_dirichlet_def, ht, MeasureTheory.posConvolution_apply_of_nonpos _ _ _ _ ht]

theorem timeApproxUxL2_dirichlet_zero_t (a b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) :
    timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' 0 = 0 :=
  timeApproxUxL2_dirichlet_of_nonpos a b α₂ g₂ g₂' rl2 rl2' le_rfl

@[simp] theorem timeApproxUxL2_dirichlet_zero_a (b α₂ : ℝ) (g₂ g₂' rl2 rl2' : ℝ → ℝ) (t : ℝ) :
    timeApproxUxL2_dirichlet 0 b α₂ g₂ g₂' rl2 rl2' t = 0 := by
  simp [timeApproxUxL2_dirichlet_def]

theorem timeApproxUxL2_dirichlet_eq_intervalIntegral (a b α₂ : ℝ)
    (g₂ g₂' rl2 rl2' : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' t =
      (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * timeKernelUxL2 b t +
        (1 / a) * ∫ τ in (0 : ℝ)..t,
          timeKernelUxL2 b τ * (g₂' (t - τ) / α₂ - 2 * rl2' (t - τ)) := by
  rw [timeApproxUxL2_dirichlet_def,
    MeasureTheory.posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ ht]

/-! #### Operational Laplace Matching for Time-Domain Boundary Approximations -/

/-- Measurability on $(0, \infty)$ of the three-term short-time kernel combination. -/
lemma aestronglyMeasurable_threeTerm (c₁ c₂ c₃ : ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi))
      (volume.restrict (Ioi 0)) :=
  (((measurable_const.div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul measurable_id))).add measurable_const).add
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_id.div_const Real.pi)))).aestronglyMeasurable

private lemma threeTerm_spec {k : ℝ → ℝ} (c₁ c₂ c₃ : ℝ) {p : ℝ} (hp : 0 < p)
    (hk : ∀ t, k t = c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi)) :
    AEStronglyMeasurable k (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * k t) (Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦ c₁ / Real.sqrt (Real.pi * t) + c₂ + 2 * c₃ * Real.sqrt (t / Real.pi)
  have hkf : k = f := funext hk
  let C : ℝ := |c₁| / Real.sqrt Real.pi + |c₂| + 2 * |c₃| * Real.sqrt (2 / p) + 2 * |c₃|
  have hint : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0) := by
    refine LaplaceTransform.integrableOn_exp_neg_mul_of_rpow_Ioi (C := C) (σ := p / 2)
      (aestronglyMeasurable_threeTerm c₁ c₂ c₃) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (half_lt_self hp)
    · have ht0 : 0 < t := ht.1
      have hrpow_ge1 : 1 ≤ t ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht0.le,
          ← Real.sqrt_eq_rpow]
        exact (one_le_inv₀ (Real.sqrt_pos.mpr ht0)).mpr (Real.sqrt_le_one.mpr ht.2.le)
      have hsqrt_le1 : Real.sqrt (t / Real.pi) ≤ 1 :=
        Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr
          (ht.2.le.trans (by linarith [Real.two_le_pi])))
      have hterm1 : |c₁ / Real.sqrt (Real.pi * t)| =
          (|c₁| / Real.sqrt Real.pi) * t ^ (-1 / 2 : ℝ) := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht0)),
          Real.sqrt_mul Real.pi_pos.le t, Real.sqrt_eq_rpow t,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht0.le]; ring
      have h2c3_nn : 0 ≤ 2 * |c₃| := by positivity
      calc |f t| ≤ |c₁ / Real.sqrt (Real.pi * t)| + |c₂| + |2 * c₃ * Real.sqrt (t / Real.pi)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (|c₁| / Real.sqrt Real.pi) * t ^ (-1 / 2 : ℝ) + |c₂| * t ^ (-1 / 2 : ℝ) +
              (2 * |c₃|) * t ^ (-1 / 2 : ℝ) := by
            rw [hterm1, abs_mul, abs_mul, abs_two, abs_of_nonneg (Real.sqrt_nonneg _)]
            refine add_le_add
              (add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg c₂) hrpow_ge1))
              ((mul_le_mul_of_nonneg_left hsqrt_le1 h2c3_nn).trans
                (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_ge1 h2c3_nn))
        _ ≤ C * t ^ (-1 / 2 : ℝ) := by
            have hpow : 0 ≤ t ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
            have h2c3 : 0 ≤ 2 * |c₃| * Real.sqrt (2 / p) := by positivity
            dsimp only [C]; nlinarith [mul_nonneg h2c3 hpow]
    · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hexp_ge1 : 1 ≤ Real.exp ((p / 2) * t) := Real.one_le_exp (by positivity)
      have hterm1 : |c₁ / Real.sqrt (Real.pi * t)| ≤
          (|c₁| / Real.sqrt Real.pi) * Real.exp ((p / 2) * t) := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)),
          Real.sqrt_mul Real.pi_pos.le t, ← div_div]
        exact (div_le_self (by positivity) (Real.one_le_sqrt.mpr ht)).trans
          (le_mul_of_one_le_right (by positivity) hexp_ge1)
      have hsqrt_le : Real.sqrt (t / Real.pi) ≤ Real.sqrt (2 / p) * Real.exp ((p / 2) * t) := by
        have h1 : Real.sqrt (t / Real.pi) ≤ Real.sqrt t :=
          Real.sqrt_le_sqrt (div_le_self ht_pos.le (by linarith [Real.two_le_pi]))
        have h3 : Real.sqrt ((p / 2) * t) ≤ Real.exp ((p / 2) * t) :=
          (Real.sqrt_le_iff.mpr ⟨by positivity,
            by nlinarith [show 0 ≤ (p / 2) * t by positivity]⟩).trans (Real.add_one_le_exp _)
        calc Real.sqrt (t / Real.pi) ≤ Real.sqrt t := h1
          _ = Real.sqrt (2 / p) * Real.sqrt ((p / 2) * t) := by
              rw [← Real.sqrt_mul (by positivity),
                show (2 / p) * ((p / 2) * t) = t by field_simp [hp.ne']]
          _ ≤ Real.sqrt (2 / p) * Real.exp ((p / 2) * t) :=
              mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      calc |f t| ≤ |c₁ / Real.sqrt (Real.pi * t)| + |c₂| + |2 * c₃ * Real.sqrt (t / Real.pi)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (|c₁| / Real.sqrt Real.pi) * Real.exp ((p / 2) * t) +
              |c₂| * Real.exp ((p / 2) * t) +
              (2 * |c₃| * Real.sqrt (2 / p)) * Real.exp ((p / 2) * t) := by
            refine add_le_add
              (add_le_add hterm1 (le_mul_of_one_le_right (abs_nonneg c₂) hexp_ge1)) ?_
            rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (Real.sqrt_nonneg _),
              mul_assoc (2 * |c₃|)]
            exact mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * |c₃| by positivity)
        _ ≤ C * Real.exp ((p / 2) * t) := by
            have hexp : 0 ≤ Real.exp ((p / 2) * t) := (Real.exp_pos _).le
            dsimp only [C]; nlinarith [mul_nonneg (show 0 ≤ 2 * |c₃| by positivity) hexp]
  exact ⟨hkf ▸ aestronglyMeasurable_threeTerm c₁ c₂ c₃, hkf ▸ hint⟩

/-- Exponentially weighted integrability on $(0, \infty)$ is preserved by scalar
multiplication. -/
lemma integrableOn_exp_neg_mul_const_mul {c p : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun t ↦ Real.exp (-p * t) * f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-p * t) * (c * f t)) (Ioi 0) :=
  (hf.const_mul c).congr (Eventually.of_forall fun _ ↦ by ring)

/-- Operational Laplace transform of a Robin boundary-value convolution combination. -/
lemma realLaplaceTransform_robin_value_combo {k₁ k₂ g r : ℝ → ℝ} {p : ℝ}
    (hk₁ : AEStronglyMeasurable k₁ (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * k₁ t) (Ioi 0))
    (hk₂ : AEStronglyMeasurable k₂ (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * k₂ t) (Ioi 0))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hr_meas : AEStronglyMeasurable r (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0))
    (hr_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * r t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
      (fun t ↦
        MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
          MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
          2 * r t) p =
      LaplaceTransform.realLaplaceTransform k₁ p * LaplaceTransform.realLaplaceTransform g p +
        LaplaceTransform.realLaplaceTransform k₂ p * LaplaceTransform.realLaplaceTransform r p +
        2 * LaplaceTransform.realLaplaceTransform r p := by
  obtain ⟨hc1_int, hc1_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hk₁.1 hg_meas hk₁.2 hg_int
  obtain ⟨hc2_int, hc2_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hk₂.1 hr_meas hk₂.2 hr_int
  have h12_int : IntegrableOn (fun t ↦ Real.exp (-p * t) *
      (MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t))
      (Ioi 0) :=
    (hc1_int.add hc2_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [show (fun t ↦
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        2 * r t) =
      (fun t ↦
        MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) +
      (fun t ↦ 2 * r t) from rfl,
    LaplaceTransform.realLaplaceTransform_add h12_int (integrableOn_exp_neg_mul_const_mul hr_int),
    show (fun t ↦
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) =
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume +
        MeasureTheory.posConvolution k₂ r
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume from rfl,
    LaplaceTransform.realLaplaceTransform_add hc1_int hc2_int,
    hc1_eq, hc2_eq, LaplaceTransform.realLaplaceTransform_const_mul]

/-- Operational Laplace transform of a Robin boundary-flux convolution combination. -/
lemma realLaplaceTransform_robin_flux_combo {c₀ c₁ : ℝ} {k₁ k₂ g r : ℝ → ℝ} {p : ℝ}
    (hk₁ : AEStronglyMeasurable k₁ (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * k₁ t) (Ioi 0))
    (hk₂ : AEStronglyMeasurable k₂ (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * k₂ t) (Ioi 0))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hr_meas : AEStronglyMeasurable r (volume.restrict (Ioi 0)))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Ioi 0))
    (hr_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * r t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
      (fun t ↦ c₀ * g t +
        MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
        c₁ * r t) p =
      c₀ * LaplaceTransform.realLaplaceTransform g p +
        LaplaceTransform.realLaplaceTransform k₁ p * LaplaceTransform.realLaplaceTransform g p +
        LaplaceTransform.realLaplaceTransform k₂ p * LaplaceTransform.realLaplaceTransform r p -
        c₁ * LaplaceTransform.realLaplaceTransform r p := by
  obtain ⟨hc1_int, hc1_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hk₁.1 hg_meas hk₁.2 hg_int
  obtain ⟨hc2_int, hc2_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hk₂.1 hr_meas hk₂.2 hr_int
  have hg0 := integrableOn_exp_neg_mul_const_mul (c := c₀) hg_int
  have h01 : IntegrableOn (fun t ↦ Real.exp (-p * t) * (c₀ * g t +
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t))
      (Ioi 0) :=
    (hg0.add hc1_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have h012 : IntegrableOn (fun t ↦ Real.exp (-p * t) * (c₀ * g t +
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
      MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t))
      (Ioi 0) :=
    (h01.add hc2_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [show (fun t ↦ c₀ * g t +
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
      MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t -
      c₁ * r t) =
      (fun t ↦ c₀ * g t +
        MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
        MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) -
      (fun t ↦ c₁ * r t) from rfl,
    LaplaceTransform.realLaplaceTransform_sub h012 (integrableOn_exp_neg_mul_const_mul hr_int),
    show (fun t ↦ c₀ * g t +
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t +
      MeasureTheory.posConvolution k₂ r (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) =
      (fun t ↦ c₀ * g t +
        MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) +
      MeasureTheory.posConvolution k₂ r
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume from rfl,
    LaplaceTransform.realLaplaceTransform_add h01 hc2_int,
    show (fun t ↦ c₀ * g t +
      MeasureTheory.posConvolution k₁ g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) =
      (fun t ↦ c₀ * g t) +
      MeasureTheory.posConvolution k₁ g
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume from rfl,
    LaplaceTransform.realLaplaceTransform_add hg0 hc1_int,
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_const_mul, hc1_eq, hc2_eq]

/-- Exact operational Laplace matching for `timeApproxUL1` when $\beta_1 \ne 0$. -/
theorem realLaplaceTransform_timeApproxUL1 (a b α₁ β₁ : ℝ) (hβ₁ : β₁ ≠ 0)
    {g₁ rl1 : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)))
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioi 0)))
    (hg₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁ t) (Ioi 0))
    (hrl1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (timeApproxUL1 a b α₁ β₁ g₁ rl1) p =
      laplaceApproxUL1 a b α₁ β₁ (LaplaceTransform.realLaplaceTransform g₁)
        (LaplaceTransform.realLaplaceTransform rl1) p := by
  have hk1 := threeTerm_spec (k := timeKernelU1L1 a b α₁ β₁) (-(a / β₁)) (-(a ^ 2 * α₁ / β₁ ^ 2))
    (((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * a / β₁ ^ 3) / 2) hp
    (fun t ↦ by rw [timeKernelU1L1_def]; ring)
  have hk2 := threeTerm_spec (k := timeKernelU2L1 a b α₁ β₁) (2 * (a * α₁ / β₁))
    (2 * (a ^ 2 * α₁ ^ 2 / β₁ ^ 2)) (a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 3) hp
    (fun t ↦ by rw [timeKernelU2L1_def]; ring)
  rw [show timeApproxUL1 a b α₁ β₁ g₁ rl1 = _ from funext (timeApproxUL1_def a b α₁ β₁ g₁ rl1),
    realLaplaceTransform_robin_value_combo hk1 hk2 hg₁_meas hrl1_meas hg₁_int hrl1_int,
    realLaplaceTransform_timeKernelU1L1 a b α₁ β₁ hp,
    realLaplaceTransform_timeKernelU2L1 a b α₁ β₁ hp, laplaceApproxUL1_of_ne_zero hβ₁]
  ring

/-- Exact operational Laplace matching for `timeApproxUL1_dirichlet` ($\beta_1 = 0$). -/
theorem realLaplaceTransform_timeApproxUL1_dirichlet (a b α₁ : ℝ)
    (g₁ : ℝ → ℝ) (R_l1 : ℝ → ℝ) (p : ℝ) :
    LaplaceTransform.realLaplaceTransform (timeApproxUL1_dirichlet α₁ g₁) p =
      laplaceApproxUL1 a b α₁ 0 (LaplaceTransform.realLaplaceTransform g₁) R_l1 p := by
  rw [show timeApproxUL1_dirichlet α₁ g₁ = fun t ↦ α₁⁻¹ * g₁ t from
      funext fun t ↦ by rw [timeApproxUL1_dirichlet_def, div_eq_inv_mul],
    LaplaceTransform.realLaplaceTransform_const_mul, laplaceApproxUL1_zero, div_eq_inv_mul]

/-- Exact operational Laplace matching for `timeApproxUL2` when $\beta_2 \ne 0$. -/
theorem realLaplaceTransform_timeApproxUL2 (a b α₂ β₂ : ℝ) (hβ₂ : β₂ ≠ 0)
    {g₂ rl2 : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)))
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂ t) (Ioi 0))
    (hrl2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (timeApproxUL2 a b α₂ β₂ g₂ rl2) p =
      laplaceApproxUL2 a b α₂ β₂ (LaplaceTransform.realLaplaceTransform g₂)
        (LaplaceTransform.realLaplaceTransform rl2) p := by
  have hk1 := threeTerm_spec (k := timeKernelU1L2 a b α₂ β₂) (a / β₂) (-(a ^ 2 * α₂ / β₂ ^ 2))
    ((a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 3) / 2) hp
    (fun t ↦ by rw [timeKernelU1L2_def]; ring)
  have hk2 := threeTerm_spec (k := timeKernelU2L2 a b α₂ β₂) (-2 * (α₂ * a / β₂))
    (2 * (a ^ 2 * α₂ ^ 2 / β₂ ^ 2)) ((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 3) hp
    (fun t ↦ by rw [timeKernelU2L2_def]; ring)
  rw [show timeApproxUL2 a b α₂ β₂ g₂ rl2 = _ from funext (timeApproxUL2_def a b α₂ β₂ g₂ rl2),
    realLaplaceTransform_robin_value_combo hk1 hk2 hg₂_meas hrl2_meas hg₂_int hrl2_int,
    realLaplaceTransform_timeKernelU1L2 a b α₂ β₂ hp,
    realLaplaceTransform_timeKernelU2L2 a b α₂ β₂ hp, laplaceApproxUL2_of_ne_zero hβ₂]
  ring

/-- Exact operational Laplace matching for `timeApproxUL2_dirichlet` ($\beta_2 = 0$). -/
theorem realLaplaceTransform_timeApproxUL2_dirichlet (a b α₂ : ℝ)
    (g₂ : ℝ → ℝ) (R_l2 : ℝ → ℝ) (p : ℝ) :
    LaplaceTransform.realLaplaceTransform (timeApproxUL2_dirichlet α₂ g₂) p =
      laplaceApproxUL2 a b α₂ 0 (LaplaceTransform.realLaplaceTransform g₂) R_l2 p := by
  rw [show timeApproxUL2_dirichlet α₂ g₂ = fun t ↦ α₂⁻¹ * g₂ t from
      funext fun t ↦ by rw [timeApproxUL2_dirichlet_def, div_eq_inv_mul],
    LaplaceTransform.realLaplaceTransform_const_mul, laplaceApproxUL2_zero, div_eq_inv_mul]

/-- Exact operational Laplace matching for `timeApproxUxL1` when $\beta_1 \ne 0$. -/
theorem realLaplaceTransform_timeApproxUxL1 (a b α₁ β₁ : ℝ) (hβ₁ : β₁ ≠ 0)
    {g₁ rl1 : ℝ → ℝ} (G₁q Rq_l1 : ℝ → ℝ) (g₁0 rl1_0 : ℝ) {p : ℝ} (hp : 0 < p)
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)))
    (hrl1_meas : AEStronglyMeasurable rl1 (volume.restrict (Ioi 0)))
    (hg₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁ t) (Ioi 0))
    (hrl1_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (timeApproxUxL1 a b α₁ β₁ g₁ rl1) p =
      laplaceApproxUxL1 a b α₁ β₁
        (LaplaceTransform.realLaplaceTransform g₁)
        (LaplaceTransform.realLaplaceTransform rl1) G₁q Rq_l1 g₁0 rl1_0 p := by
  have hk1 := threeTerm_spec (k := timeKernelUx1L1 a b α₁ β₁) (a * α₁ / β₁ ^ 2)
    (a ^ 2 * α₁ ^ 2 / β₁ ^ 3) ((a * α₁ * (2 * a ^ 2 * α₁ ^ 2 - b * β₁ ^ 2) / β₁ ^ 4) / 2) hp
    (fun t ↦ by rw [timeKernelUx1L1_def]; ring)
  have hk2 := threeTerm_spec (k := timeKernelUx2L1 a b α₁ β₁) (-2 * (α₁ ^ 2 * a / β₁ ^ 2))
    (-2 * (α₁ ^ 3 * a ^ 2 / β₁ ^ 3))
    ((-2 * a ^ 2 * α₁ ^ 2 + b * β₁ ^ 2) * α₁ ^ 2 * a / β₁ ^ 4) hp
    (fun t ↦ by rw [timeKernelUx2L1_def]; ring)
  rw [show timeApproxUxL1 a b α₁ β₁ g₁ rl1 = _ from funext (timeApproxUxL1_def a b α₁ β₁ g₁ rl1),
    realLaplaceTransform_robin_flux_combo hk1 hk2 hg₁_meas hrl1_meas hg₁_int hrl1_int,
    realLaplaceTransform_timeKernelUx1L1 a b α₁ β₁ hp,
    realLaplaceTransform_timeKernelUx2L1 a b α₁ β₁ hp, laplaceApproxUxL1_of_ne_zero hβ₁]
  ring

/-- Exact operational Laplace matching for `timeApproxUxL2` when $\beta_2 \ne 0$. -/
theorem realLaplaceTransform_timeApproxUxL2 (a b α₂ β₂ : ℝ) (hβ₂ : β₂ ≠ 0)
    {g₂ rl2 : ℝ → ℝ} (G₂q Rq_l2 : ℝ → ℝ) (g₂0 rl2_0 : ℝ) {p : ℝ} (hp : 0 < p)
    (hg₂_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)))
    (hrl2_meas : AEStronglyMeasurable rl2 (volume.restrict (Ioi 0)))
    (hg₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂ t) (Ioi 0))
    (hrl2_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2 t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (timeApproxUxL2 a b α₂ β₂ g₂ rl2) p =
      laplaceApproxUxL2 a b α₂ β₂
        (LaplaceTransform.realLaplaceTransform g₂)
        (LaplaceTransform.realLaplaceTransform rl2) G₂q Rq_l2 g₂0 rl2_0 p := by
  have hk1 := threeTerm_spec (k := timeKernelUx1L2 a b α₂ β₂) (-(α₂ * a / β₂ ^ 2))
    (a ^ 2 * α₂ ^ 2 / β₂ ^ 3) (((-2 * a ^ 2 * α₂ ^ 2 + b * β₂ ^ 2) * α₂ * a / β₂ ^ 4) / 2) hp
    (fun t ↦ by rw [timeKernelUx1L2_def]; ring)
  have hk2 := threeTerm_spec (k := timeKernelUx2L2 a b α₂ β₂) (2 * (α₂ ^ 2 * a / β₂ ^ 2))
    (-2 * (α₂ ^ 3 * a ^ 2 / β₂ ^ 3))
    (α₂ ^ 2 * a * (2 * a ^ 2 * α₂ ^ 2 - b * β₂ ^ 2) / β₂ ^ 4) hp
    (fun t ↦ by rw [timeKernelUx2L2_def]; ring)
  rw [show timeApproxUxL2 a b α₂ β₂ g₂ rl2 = _ from funext (timeApproxUxL2_def a b α₂ β₂ g₂ rl2),
    realLaplaceTransform_robin_flux_combo hk1 hk2 hg₂_meas hrl2_meas hg₂_int hrl2_int,
    realLaplaceTransform_timeKernelUx1L2 a b α₂ β₂ hp,
    realLaplaceTransform_timeKernelUx2L2 a b α₂ β₂ hp, laplaceApproxUxL2_of_ne_zero hβ₂]
  ring

/-- Operational Laplace transform of a Dirichlet boundary-flux convolution combination. -/
lemma realLaplaceTransform_dirichlet_flux_combo (c₀ c₁ : ℝ) {k h : ℝ → ℝ} {p : ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ioi 0)))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hk_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * k t) (Ioi 0))
    (hh_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * h t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
      (fun t ↦ c₀ * c₁ * k t + c₀ * MeasureTheory.posConvolution k h
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) p =
      c₀ * LaplaceTransform.realLaplaceTransform k p *
        (LaplaceTransform.realLaplaceTransform h p + c₁) := by
  obtain ⟨hc_int, hc_eq⟩ :=
    LaplaceTransform.realLaplaceTransform_posConvolution hk_meas hh_meas hk_int hh_int
  rw [show (fun t ↦ c₀ * c₁ * k t + c₀ * MeasureTheory.posConvolution k h
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) =
      (fun t ↦ c₀ * c₁ * k t) + (fun t ↦ c₀ * MeasureTheory.posConvolution k h
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t) from rfl,
    LaplaceTransform.realLaplaceTransform_add
      (integrableOn_exp_neg_mul_const_mul hk_int) (integrableOn_exp_neg_mul_const_mul hc_int),
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_const_mul, hc_eq]
  ring

private lemma timeKernelUxL2_spec (b : ℝ) {p : ℝ} (hp : 0 < p) :
    AEStronglyMeasurable (timeKernelUxL2 b) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * timeKernelUxL2 b t) (Ioi 0) :=
  threeTerm_spec 1 0 (b / 2) hp fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · have h1 : Real.sqrt (Real.pi * t) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le ht)
      have h2 : Real.sqrt (t / Real.pi) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht Real.pi_pos.le)
      simp [timeKernelUxL2_def, h1, h2]
    · rw [timeKernelUxL2_def, Real.sqrt_mul Real.pi_pos.le t, Real.sqrt_div ht.le Real.pi]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']
      rw [Real.sq_sqrt ht.le]; ring

/-- Measurability, weighted integrability, and Laplace linearity for a linear combination of
Dirichlet boundary data derivatives. -/
lemma dirichlet_combo_laplace {c₁ c₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {p : ℝ}
    (hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Ioi 0)))
    (hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (Ioi 0)))
    (hf₁_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * f₁ t) (Ioi 0))
    (hf₂_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * f₂ t) (Ioi 0)) :
    AEStronglyMeasurable (fun τ ↦ c₁ * f₁ τ + c₂ * f₂ τ) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t ↦ Real.exp (-p * t) * (c₁ * f₁ t + c₂ * f₂ t)) (Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform (fun τ ↦ c₁ * f₁ τ + c₂ * f₂ τ) p =
        c₁ * LaplaceTransform.realLaplaceTransform f₁ p +
          c₂ * LaplaceTransform.realLaplaceTransform f₂ p := by
  refine ⟨(hf₁_meas.const_mul c₁).add (hf₂_meas.const_mul c₂),
    ((hf₁_int.const_mul c₁).add (hf₂_int.const_mul c₂)).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring), ?_⟩
  rw [show (fun τ ↦ c₁ * f₁ τ + c₂ * f₂ τ) = (fun τ ↦ c₁ * f₁ τ) + (fun τ ↦ c₂ * f₂ τ) from rfl,
    LaplaceTransform.realLaplaceTransform_add
      (integrableOn_exp_neg_mul_const_mul hf₁_int) (integrableOn_exp_neg_mul_const_mul hf₂_int),
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_const_mul]

/-- Exact operational Laplace matching for `timeApproxUxL1_dirichlet` ($\beta_1 = 0$). -/
theorem realLaplaceTransform_timeApproxUxL1_dirichlet (a b α₁ : ℝ)
    (g₁ g₁' rl1 rl1' G₁ R_l1 : ℝ → ℝ) {p : ℝ} (hp : 0 < p)
    (hg₁'_meas : AEStronglyMeasurable g₁' (volume.restrict (Ioi 0)))
    (hrl1'_meas : AEStronglyMeasurable rl1' (volume.restrict (Ioi 0)))
    (hg₁'_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₁' t) (Ioi 0))
    (hrl1'_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl1' t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
      (timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1') p =
      laplaceApproxUxL1 a b α₁ 0 G₁ R_l1
        (LaplaceTransform.realLaplaceTransform g₁')
        (LaplaceTransform.realLaplaceTransform rl1') (g₁ 0) (rl1 0) p := by
  obtain ⟨hk_meas, hk_int⟩ := timeKernelUxL2_spec b hp
  rw [show timeKernelUxL2 b = timeKernelUxL1 b from
      funext fun t ↦ (timeKernelUxL1_eq_timeKernelUxL2 b t).symm]
    at hk_meas hk_int
  obtain ⟨hh_meas, hh_int, hh_lap⟩ :=
    dirichlet_combo_laplace (c₁ := -α₁⁻¹) (c₂ := 2) hg₁'_meas hrl1'_meas hg₁'_int hrl1'_int
  rw [show timeApproxUxL1_dirichlet a b α₁ g₁ g₁' rl1 rl1' = fun t ↦
      (1 / a) * (-(g₁ 0 / α₁) + 2 * rl1 0) * timeKernelUxL1 b t +
        (1 / a) * MeasureTheory.posConvolution (timeKernelUxL1 b)
          (fun τ ↦ -α₁⁻¹ * g₁' τ + 2 * rl1' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t from
      funext fun t ↦ by
        rw [timeApproxUxL1_dirichlet_def,
          show (fun τ ↦ -(g₁' τ / α₁) + 2 * rl1' τ) =
            (fun τ ↦ -α₁⁻¹ * g₁' τ + 2 * rl1' τ) from
            funext fun τ ↦ by simp only [div_eq_inv_mul]; ring],
    realLaplaceTransform_dirichlet_flux_combo (1 / a) (-(g₁ 0 / α₁) + 2 * rl1 0)
      hk_meas hh_meas hk_int hh_int,
    realLaplaceTransform_timeKernelUxL1 b hp, hh_lap, laplaceApproxUxL1_zero]
  ring

/-- Exact operational Laplace matching for `timeApproxUxL2_dirichlet` ($\beta_2 = 0$). -/
theorem realLaplaceTransform_timeApproxUxL2_dirichlet (a b α₂ : ℝ)
    (g₂ g₂' rl2 rl2' G₂ R_l2 : ℝ → ℝ) {p : ℝ} (hp : 0 < p)
    (hg₂'_meas : AEStronglyMeasurable g₂' (volume.restrict (Ioi 0)))
    (hrl2'_meas : AEStronglyMeasurable rl2' (volume.restrict (Ioi 0)))
    (hg₂'_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g₂' t) (Ioi 0))
    (hrl2'_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * rl2' t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
      (timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2') p =
      laplaceApproxUxL2 a b α₂ 0 G₂ R_l2
        (LaplaceTransform.realLaplaceTransform g₂')
        (LaplaceTransform.realLaplaceTransform rl2') (g₂ 0) (rl2 0) p := by
  obtain ⟨hk_meas, hk_int⟩ := timeKernelUxL2_spec b hp
  obtain ⟨hh_meas, hh_int, hh_lap⟩ :=
    dirichlet_combo_laplace (c₁ := α₂⁻¹) (c₂ := -2) hg₂'_meas hrl2'_meas hg₂'_int hrl2'_int
  rw [show timeApproxUxL2_dirichlet a b α₂ g₂ g₂' rl2 rl2' = fun t ↦
      (1 / a) * (g₂ 0 / α₂ - 2 * rl2 0) * timeKernelUxL2 b t +
        (1 / a) * MeasureTheory.posConvolution (timeKernelUxL2 b)
          (fun τ ↦ α₂⁻¹ * g₂' τ + -2 * rl2' τ)
          (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t from
      funext fun t ↦ by
        rw [timeApproxUxL2_dirichlet_def,
          show (fun τ ↦ g₂' τ / α₂ - 2 * rl2' τ) =
            (fun τ ↦ α₂⁻¹ * g₂' τ + -2 * rl2' τ) from
            funext fun τ ↦ by simp only [div_eq_inv_mul]; ring],
    realLaplaceTransform_dirichlet_flux_combo (1 / a) (g₂ 0 / α₂ - 2 * rl2 0)
      hk_meas hh_meas hk_int hh_int,
    realLaplaceTransform_timeKernelUxL2 b hp, hh_lap, laplaceApproxUxL2_zero]
  ring

end Papers.arxiv_2305_12911
