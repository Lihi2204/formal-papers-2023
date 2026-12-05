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
public import Papers.arxiv_2305_12911.FourierRepresentation
public import Papers.arxiv_2305_12911.FourierTransform
public import Papers.arxiv_2305_12911.Problem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Duhamel Principle, Remainder Term, and Nonhomogeneous Integral Representation

Formalization under standard Lean axioms of the Duhamel volume potential, full remainder term,
and nonhomogeneous reaction--diffusion integral representation in Section 3 (`\label{sec:3}`,
eqs. 19--20) of Kwassi Anani (2023).

## Main declarations

* `Papers.arxiv_2305_12911.duhamelTerm`, `Papers.arxiv_2305_12911.remainderTerm`,
  `Papers.arxiv_2305_12911.fullIntegralRep`: Duhamel volume potential `u₂(x, t)`, full remainder
  `r(x, t)`, and nonhomogeneous integral representation `u(x, t)` with `*_def`, `@[simp]`
  lemmas, explicit integral identities eqs. (19)--(20), short-time limits, and
  `nonhomogPDE_eq_fullIntegralRep`.

## Source correspondence

* Compiled `template.tex`, Section 3 (`\label{sec:3}`, eqs. 19--20),
  `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Asymptotics Filter MeasureTheory Set Topology
open scoped FourierTransform Interval

/-! ### Section 3: Duhamel Principle, Remainder Term, and Full Representation (Eqs. 19--20) -/

/-- Duhamel volume potential `u₂(x, t) = ∫₀ᵗ ∫_{l₁}^{l₂} G(x, ξ, t - θ) f(ξ, θ) dξ dθ`
for the nonhomogeneous source term `f`. -/
def duhamelTerm (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ theta in (0 : ℝ)..t, ∫ xi in l₁..l₂, heatGreenKernel a b x xi (t - theta) * f xi theta

/-- Unfolding lemma for `duhamelTerm`. -/
theorem duhamelTerm_def (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelTerm a b l₁ l₂ f x t =
      ∫ theta in (0 : ℝ)..t, ∫ xi in l₁..l₂, heatGreenKernel a b x xi (t - theta) * f xi theta :=
  rfl

@[simp]
theorem duhamelTerm_zero (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelTerm a b l₁ l₂ f x 0 = 0 := by
  simp [duhamelTerm_def]

@[simp]
theorem duhamelTerm_zero_left (b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelTerm 0 b l₁ l₂ f x t = 0 := by
  simp [duhamelTerm_def]

@[simp]
theorem duhamelTerm_self (a b l : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelTerm a b l l f x t = 0 := by
  simp [duhamelTerm_def]

@[simp]
theorem duhamelTerm_zero_source (a b l₁ l₂ x t : ℝ) :
    duhamelTerm a b l₁ l₂ (fun _ _ ↦ 0) x t = 0 := by
  simp [duhamelTerm_def]

/-- Combined initial-datum and Duhamel volume remainder term `r(x, t)` in eq. (20). -/
def remainderTerm (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  fitInitialTerm a b l₁ l₂ φ x t + duhamelTerm a b l₁ l₂ f x t

/-- Unfolding lemma for `remainderTerm`. -/
theorem remainderTerm_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    remainderTerm a b l₁ l₂ φ f x t =
      fitInitialTerm a b l₁ l₂ φ x t + duhamelTerm a b l₁ l₂ f x t :=
  rfl

@[simp]
theorem remainderTerm_zero (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    remainderTerm a b l₁ l₂ φ f x 0 = 0 := by
  simp [remainderTerm_def]

@[simp]
theorem remainderTerm_zero_left (b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    remainderTerm 0 b l₁ l₂ φ f x t = 0 := by
  simp [remainderTerm_def]

@[simp]
theorem remainderTerm_self (a b l : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    remainderTerm a b l l φ f x t = 0 := by
  simp [remainderTerm_def]

@[simp]
theorem remainderTerm_zero_source (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    remainderTerm a b l₁ l₂ φ (fun _ _ ↦ 0) x t = fitInitialTerm a b l₁ l₂ φ x t := by
  simp [remainderTerm_def]

/-- Full integral representation `u(x, t) = I₁(x, t) + I₂(x, t) + r(x, t)` in eq. (19)
for the nonhomogeneous reaction--diffusion equation. -/
def fullIntegralRep (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
    fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t +
    remainderTerm a b l₁ l₂ φ f x t

/-- Unfolding lemma for `fullIntegralRep`. -/
theorem fullIntegralRep_def (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t =
      fitSingleLayerTerm a b l₁ l₂ ux_l1 ux_l2 x t +
        fitDoubleLayerTerm a b l₁ l₂ u_l1 u_l2 x t +
        remainderTerm a b l₁ l₂ φ f x t :=
  rfl

@[simp]
theorem fullIntegralRep_zero (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x : ℝ) :
    fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x 0 = 0 := by
  simp [fullIntegralRep_def]

@[simp]
theorem fullIntegralRep_zero_left (b l₁ l₂ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fullIntegralRep 0 b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t = 0 := by
  simp [fullIntegralRep_def]

@[simp]
theorem fullIntegralRep_zero_source (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fullIntegralRep a b l₁ l₂ φ (fun _ _ ↦ 0) u_l1 u_l2 ux_l1 ux_l2 x t =
      homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t := by
  simp [fullIntegralRep_def, homogIntegralRep_def]

/-- Explicit double-integral formula eq. (20) for `remainderTerm a b l₁ l₂ φ f x t`. -/
theorem remainderTerm_eq_explicit_integral (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    remainderTerm a b l₁ l₂ φ f x t =
      (Real.exp (-b * t) / (2 * a * Real.sqrt (Real.pi * t))) *
        (∫ xi in l₁..l₂, φ xi * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) +
      (1 / (2 * a * Real.sqrt Real.pi)) *
        ∫ theta in (0 : ℝ)..t, ∫ xi in l₁..l₂,
          (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
            Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta := by
  rw [remainderTerm_def, fitInitialTerm_def, duhamelTerm_def]
  congr 1
  have hcongr : (∫ theta in (0 : ℝ)..t, ∫ xi in l₁..l₂,
      heatGreenKernel a b x xi (t - theta) * f xi theta) =
      ∫ theta in (0 : ℝ)..t, (1 / (2 * a * Real.sqrt Real.pi)) *
        ∫ xi in l₁..l₂,
          (Real.exp (-b * (t - theta)) / Real.sqrt (t - theta)) *
            Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * f xi theta := by
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun xi _ ↦ ?_
    rw [heatGreenKernel_def, Real.sqrt_mul Real.pi_pos.le (t - theta)]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Explicit integral formula eq. (19) for `fullIntegralRep`. -/
theorem fullIntegralRep_eq_explicit_integral {a b l₁ l₂ t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) {x : ℝ} (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ContinuousOn u_l1 (Set.Icc 0 t)) (hu2 : ContinuousOn u_l2 (Set.Icc 0 t))
    (hux1 : ContinuousOn ux_l1 (Set.Icc 0 t)) (hux2 : ContinuousOn ux_l2 (Set.Icc 0 t)) :
    fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t =
      (((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l2 (t - eta) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta)) -
      ((a / (2 * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          ux_l1 (t - eta) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta)) *
            (Real.exp (-b * eta) / Real.sqrt eta))) +
      (((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l2 (t - eta) * ((l₂ - x) * Real.exp (-((l₂ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ))) -
      ((1 / (4 * a * Real.sqrt Real.pi)) *
        ∫ eta in (0 : ℝ)..t,
          u_l1 (t - eta) * ((l₁ - x) * Real.exp (-((l₁ - x) ^ 2) / (4 * a ^ 2 * eta))) *
            (Real.exp (-b * eta) / eta ^ (3 / 2 : ℝ)))) +
      remainderTerm a b l₁ l₂ φ f x t := by
  rw [fullIntegralRep_def, fitSingleLayerTerm_eq_explicit_integral ha ht hux1 hux2 x,
    fitDoubleLayerTerm_eq_explicit_integral ha ht hx1 hx2 hu1 hu2]

/-- Superposition decomposition `u(x, t) = u₁(x, t) + u₂(x, t)` splitting `fullIntegralRep`
into the homogeneous solution `homogIntegralRep` and the Duhamel term `duhamelTerm`. -/
theorem fullIntegralRep_eq_homog_add_duhamel (a b l₁ l₂ : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ) (x t : ℝ) :
    fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t =
      homogIntegralRep a b l₁ l₂ φ u_l1 u_l2 ux_l1 ux_l2 x t +
        duhamelTerm a b l₁ l₂ f x t := by
  rw [fullIntegralRep_def, remainderTerm_def, homogIntegralRep_def]
  ring

/-- Linear-in-`t` bound `|duhamelTerm a b l₁ l₂ f x t| ≤ M * exp(|b| T₀) * t` for bounded
sources `f` on `[l₁, l₂] × [0, T₀]`. -/
theorem abs_duhamelTerm_le {a l₁ l₂ T₀ M : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂) (hM : 0 ≤ M)
    (b : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ∀ xi ∈ Set.Icc l₁ l₂, ∀ theta ∈ Set.Icc 0 T₀, |f xi theta| ≤ M)
    (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T₀) :
    |duhamelTerm a b l₁ l₂ f x t| ≤ M * Real.exp (|b| * T₀) * t := by
  rw [duhamelTerm_def, ← Real.norm_eq_abs]
  have hle : ‖∫ theta in (0 : ℝ)..t,
      ∫ xi in l₁..l₂, heatGreenKernel a b x xi (t - theta) * f xi theta‖ ≤
      (M * Real.exp (|b| * T₀)) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun theta heta ↦ ?_
    rw [Set.uIoc_of_le ht0] at heta
    have htheta_icc : theta ∈ Set.Icc 0 T₀ := ⟨heta.1.le, heta.2.trans htT⟩
    rcases eq_or_lt_of_le heta.2 with rfl | htheta_lt
    · simp only [sub_self, heatGreenKernel_zero_right, zero_mul, intervalIntegral.integral_zero,
        norm_zero]
      positivity
    have hsub_pos : 0 < t - theta := sub_pos.mpr htheta_lt
    let g : ℝ → ℝ := fun xi ↦ heatGreenKernel a b x xi (t - theta) * f xi theta
    by_cases hInt : IntervalIntegrable g volume l₁ l₂
    · have hk_int : IntervalIntegrable
          (fun xi : ℝ ↦ M * heatGreenKernel a b x xi (t - theta)) volume l₁ l₂ :=
        ((integrable_heatGreenKernel ha hsub_pos b x).const_mul M).intervalIntegrable
      have hexp_le : Real.exp (-b * (t - theta)) ≤ Real.exp (|b| * T₀) := by
        refine Real.exp_le_exp.mpr ?_
        calc -b * (t - theta) ≤ |-b * (t - theta)| := le_abs_self _
          _ = |b| * (t - theta) := by rw [abs_mul, abs_neg, abs_of_pos hsub_pos]
          _ ≤ |b| * T₀ := mul_le_mul_of_nonneg_left (by linarith [heta.1, htT]) (abs_nonneg b)
      calc ‖∫ xi in l₁..l₂, g xi‖
          ≤ ∫ xi in l₁..l₂, ‖g xi‖ := intervalIntegral.norm_integral_le_integral_norm hl
        _ ≤ ∫ xi in l₁..l₂, M * heatGreenKernel a b x xi (t - theta) := by
            refine intervalIntegral.integral_mono_on hl hInt.norm hk_int fun xi hxi ↦ ?_
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (heatGreenKernel_nonneg ha.le b x xi (t - theta)), mul_comm]
            exact mul_le_mul_of_nonneg_right (hf xi hxi theta htheta_icc)
              (heatGreenKernel_nonneg ha.le b x xi (t - theta))
        _ = M * ∫ xi in l₁..l₂, heatGreenKernel a b x xi (t - theta) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ M * ∫ xi : ℝ, heatGreenKernel a b x xi (t - theta) := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [intervalIntegral.integral_of_le hl]
            exact setIntegral_le_integral (integrable_heatGreenKernel ha hsub_pos b x)
              (Eventually.of_forall fun xi ↦ heatGreenKernel_nonneg ha.le b x xi (t - theta))
        _ = M * Real.exp (-b * (t - theta)) := by
            rw [integral_heatGreenKernel_univ ha hsub_pos b x]
        _ ≤ M * Real.exp (|b| * T₀) := mul_le_mul_of_nonneg_left hexp_le hM
    · rw [intervalIntegral.integral_undef hInt, norm_zero]
      positivity
  rwa [sub_zero, abs_of_nonneg ht0] at hle

/-- Vanishing of the Duhamel volume potential `duhamelTerm a b l₁ l₂ f x t` as `t → 0⁺`
for bounded sources `f` on `[l₁, l₂] × [0, T₀]`. -/
theorem tendsto_duhamelTerm_nhdsGT {a l₁ l₂ T₀ : ℝ} (ha : 0 < a) (hl : l₁ ≤ l₂)
    (hT₀ : 0 < T₀) (b : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ∃ M, ∀ xi ∈ Set.Icc l₁ l₂, ∀ theta ∈ Set.Icc 0 T₀, |f xi theta| ≤ M)
    (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ duhamelTerm a b l₁ l₂ f x t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM l₁ ⟨le_rfl, hl⟩ 0 ⟨le_rfl, hT₀.le⟩)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp (|b| * T₀) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ M * Real.exp (|b| * T₀) * t) 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [Ioo_mem_nhdsGT hT₀] with t ht
  rw [Real.norm_eq_abs]
  exact abs_duhamelTerm_le ha hl hM_nonneg b hM x ht.1.le ht.2.le

/-- Initial trace limit of `remainderTerm a b l₁ l₂ φ f x t` to `φ x` as `t → 0⁺`. -/
theorem tendsto_remainderTerm_nhdsGT {a l₁ l₂ x T₀ : ℝ} (ha : 0 < a) (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) (hT₀ : 0 < T₀) (b : ℝ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousAt φ x) (hφ_int : IntervalIntegrable φ volume l₁ l₂)
    {f : ℝ → ℝ → ℝ}
    (hf : ∃ M, ∀ xi ∈ Set.Icc l₁ l₂, ∀ theta ∈ Set.Icc 0 T₀, |f xi theta| ≤ M) :
    Filter.Tendsto (fun t : ℝ ↦ remainderTerm a b l₁ l₂ φ f x t) (𝓝[>] 0) (𝓝 (φ x)) := by
  simpa only [remainderTerm_def, add_zero] using
    (tendsto_fitInitialTerm_nhdsGT ha hl hx b hφ_cont hφ_int).add
      (tendsto_duhamelTerm_nhdsGT ha hl.le hT₀ b hf x)

/-- Initial trace limit of `fullIntegralRep` to `φ x` as `t → 0⁺` for locally bounded
source and boundary data on `[0, T₀]`. -/
theorem tendsto_fullIntegralRep_nhdsGT {a l₁ l₂ x T₀ : ℝ} (ha : 0 < a) (hl : l₁ < l₂)
    (hx : x ∈ Set.Ioo l₁ l₂) (hT₀ : 0 < T₀) (b : ℝ) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousAt φ x) (hφ_int : IntervalIntegrable φ volume l₁ l₂)
    {f : ℝ → ℝ → ℝ}
    (hf : ∃ M, ∀ xi ∈ Set.Icc l₁ l₂, ∀ theta ∈ Set.Icc 0 T₀, |f xi theta| ≤ M)
    {u_l1 u_l2 ux_l1 ux_l2 : ℝ → ℝ}
    (hu1 : ∃ M₁, ∀ s ∈ Set.Icc 0 T₀, |u_l1 s| ≤ M₁)
    (hu2 : ∃ M₂, ∀ s ∈ Set.Icc 0 T₀, |u_l2 s| ≤ M₂)
    (hux1 : ∃ N₁, ∀ s ∈ Set.Icc 0 T₀, |ux_l1 s| ≤ N₁)
    (hux2 : ∃ N₂, ∀ s ∈ Set.Icc 0 T₀, |ux_l2 s| ≤ N₂) :
    Filter.Tendsto
      (fun t : ℝ ↦ fullIntegralRep a b l₁ l₂ φ f u_l1 u_l2 ux_l1 ux_l2 x t)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  simpa only [fullIntegralRep_eq_homog_add_duhamel, add_zero] using
    (tendsto_homogIntegralRep_nhdsGT ha hl hx hT₀ b hφ_cont hφ_int hu1 hu2 hux1 hux2).add
      (tendsto_duhamelTerm_nhdsGT ha hl.le hT₀ b hf x)

private lemma continuousOn_spatialFIT_of_continuousOn_prod {l₁ l₂ T : ℝ} (hl : l₁ ≤ l₂)
    {u : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) (lam : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ spatialFIT l₁ l₂ (fun x ↦ u x τ) lam) (Set.Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu
  let Φ : ℝ → ℝ → ℂ := fun τ x ↦ Complex.exp (-Complex.I * lam * x) * (u x τ : ℂ)
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc l₁ l₂) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * lam * p.2)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (hu.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩))
  refine continuousOn_const.mul ?_
  simp_rw [intervalIntegral.integral_of_le hl]
  intro τ₀ hτ₀
  refine continuousWithinAt_of_dominated (F := Φ) (bound := fun _ ↦ M)
    (s := Set.Icc 0 T) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hslice : ContinuousOn (Φ τ) (Set.Icc l₁ l₂) :=
      hΦ_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ τ)
        continuous_id).continuousOn (fun x hx ↦ ⟨hτ, hx⟩)
    exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, Complex.norm_exp,
      show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
      Complex.norm_real]
    exact hM (x, τ) ⟨Set.Ioc_subset_Icc_self hx, hτ⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hΦ_cont.comp (Continuous.prodMk continuous_id
      (continuous_const : Continuous fun _ : ℝ ↦ x)).continuousOn
      (fun τ hτ ↦ ⟨hτ, Set.Ioc_subset_Icc_self hx⟩)) τ₀ hτ₀

private def fitDuhamelTerm (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ) (lam t : ℝ) : ℂ :=
  ∫ theta in (0 : ℝ)..t,
    spatialFIT l₁ l₂ (fun ξ ↦ f ξ theta) lam *
      Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - theta))

private lemma continuousOn_and_hasDerivAt_fitDuhamelTerm (a b l₁ l₂ : ℝ) {T : ℝ}
    (hl : l₁ ≤ l₂) (hT : 0 < T) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) (lam : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ fitDuhamelTerm a b l₁ l₂ f lam τ) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun τ : ℝ ↦ fitDuhamelTerm a b l₁ l₂ f lam τ)
          (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * fitDuhamelTerm a b l₁ l₂ f lam t +
            spatialFIT l₁ l₂ (fun ξ ↦ f ξ t) lam) t := by
  let μ : ℂ := ((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ)
  let gf : ℝ → ℂ := fun theta ↦ spatialFIT l₁ l₂ (fun ξ ↦ f ξ theta) lam
  let Hf : ℝ → ℂ := fun theta ↦ gf theta * Complex.exp (μ * (theta : ℂ))
  have hHf_cont : ContinuousOn Hf (Set.Icc 0 T) :=
    (continuousOn_spatialFIT_of_continuousOn_prod hl hf_cont lam).mul
      (by fun_prop : Continuous fun theta : ℝ ↦ Complex.exp (μ * (theta : ℂ))).continuousOn
  have h_eq : ∀ τ : ℝ, fitDuhamelTerm a b l₁ l₂ f lam τ =
      Complex.exp (-μ * (τ : ℂ)) * ∫ theta in (0 : ℝ)..τ, Hf theta := fun τ ↦ by
    rw [fitDuhamelTerm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    dsimp only [Hf, gf, μ]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hHf_int : IntegrableOn Hf (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact hHf_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun τ : ℝ ↦ ∫ theta in (0 : ℝ)..τ, Hf theta) (Set.Icc 0 T) := by
      simpa only [Set.uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval hHf_int
    simp_rw [h_eq]
    exact (by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (-μ * (τ : ℂ))).continuousOn.mul hprim
  · have hHf_int : IntervalIntegrable Hf volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le]
      exact (hHf_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
    have hHf_ca : ContinuousAt Hf t :=
      (hHf_cont t (Set.Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hint_deriv : HasDerivAt (fun τ : ℝ ↦ ∫ theta in (0 : ℝ)..τ, Hf theta) (Hf t) t :=
      intervalIntegral.integral_hasDerivAt_right hHf_int
        ((hHf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        hHf_ca
    have hexp_deriv : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-μ * (τ : ℂ)))
        (-μ * Complex.exp (-μ * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -μ * (τ : ℂ)) (-μ) t := by
        simpa only [Complex.ofReal_one, mul_one] using
          ((hasDerivAt_id' t).ofReal_comp).const_mul (-μ)
      simpa only [mul_comm (Complex.exp _)] using hlin.cexp
    refine ((hexp_deriv.mul hint_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by rw [Pi.mul_apply]; exact h_eq τ)).congr_deriv ?_
    rw [h_eq t]
    have hexp1 : Complex.exp (-μ * (t : ℂ)) * Complex.exp (μ * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -μ * (t : ℂ) + μ * (t : ℂ) = 0 by ring, Complex.exp_zero]
    dsimp only [Hf, gf, μ]
    linear_combination (spatialFIT l₁ l₂ (fun ξ ↦ f ξ t) lam) * hexp1

private lemma spatialFIT_nonhomogPDE_eq {a b l₁ l₂ T : ℝ} (hl : l₁ ≤ l₂) (hT : 0 < T)
    {φ : ℝ → ℝ} {f u ux uxx ut : ℝ → ℝ → ℝ}
    (hpde : IsReactionDiffusionPDE a b f l₁ l₂ T u)
    (hinit : HasInitialCondition l₁ l₂ φ u)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ u ξ t) (ux x t) x)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ ux x t) (Set.Icc l₁ l₂))
    (hux_l1 : ContinuousOn (ux l₁) (Set.Icc 0 T))
    (hux_l2 : ContinuousOn (ux l₂) (Set.Icc 0 T))
    (huxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ ux ξ t) (uxx x t) x)
    (huxx_int : ∀ t ∈ Set.Ioo 0 T, IntervalIntegrable (fun x ↦ uxx x t) volume l₁ l₂)
    (hut : ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ u x τ) (ut x t) t)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (lam : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    spatialFIT l₁ l₂ (fun x ↦ u x t) lam =
      fitHomogSolution a b l₁ l₂ φ (u l₁) (u l₂) (ux l₁) (ux l₂) lam t +
        fitDuhamelTerm a b l₁ l₂ f lam t := by
  have hu_l1 : ContinuousOn (u l₁) (Set.Icc 0 T) :=
    hu_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ l₁)
      continuous_id).continuousOn (fun τ hτ ↦ ⟨⟨le_rfl, hl⟩, hτ⟩)
  have hu_l2 : ContinuousOn (u l₂) (Set.Icc 0 T) :=
    hu_cont.comp (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ l₂)
      continuous_id).continuousOn (fun τ hτ ↦ ⟨⟨hl, le_rfl⟩, hτ⟩)
  obtain ⟨hD_cont, hD_deriv⟩ :=
    continuousOn_and_hasDerivAt_fitDuhamelTerm a b l₁ l₂ hl hT hf_cont lam
  let G : ℝ → ℂ := fun τ ↦ spatialFIT l₁ l₂ (fun x ↦ u x τ) lam - fitDuhamelTerm a b l₁ l₂ f lam τ
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (continuousOn_spatialFIT_of_continuousOn_prod hl hu_cont lam).sub hD_cont
  have hG_init : G 0 = spatialFIT l₁ l₂ φ lam := by
    dsimp only [G]
    rw [fitDuhamelTerm, intervalIntegral.integral_same, sub_zero, spatialFIT_def, spatialFIT_def]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hl] at hx
    rw [hinit x hx]
  have hG_ode : ∀ τ ∈ Set.Ioo 0 T,
      HasDerivAt G
        (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * G τ +
          fitDiffusionRHS a l₁ l₂ (u l₁ τ) (u l₂ τ) (ux l₁ τ) (ux l₂ τ) lam) τ := by
    intro τ hτ
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hut_cont
    let Φ : ℝ → ℝ → ℂ := fun s x ↦ Complex.exp (-Complex.I * lam * x) * (u x s : ℂ)
    let Φ' : ℝ → ℝ → ℂ := fun s x ↦ Complex.exp (-Complex.I * lam * x) * (ut x s : ℂ)
    have hs_nhds : Set.Ioo 0 T ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
    have hΦ_meas : ∀ᶠ s in 𝓝 τ, AEStronglyMeasurable (Φ s) (volume.restrict (Ι l₁ l₂)) := by
      filter_upwards [hs_nhds] with s hs
      have hslice : ContinuousOn (Φ s) (Set.Icc l₁ l₂) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (hu_cont.comp (Continuous.prodMk continuous_id
              (continuous_const : Continuous fun _ : ℝ ↦ s)).continuousOn
              (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self hs⟩)))
      rw [Set.uIoc_of_le hl]
      exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hΦ_int : IntervalIntegrable (Φ τ) volume l₁ l₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hl]
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * lam * x)).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hu_cont.comp (Continuous.prodMk continuous_id
            (continuous_const : Continuous fun _ : ℝ ↦ τ)).continuousOn
            (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self hτ⟩)))).integrableOn_Icc
    have hΦ'_meas : AEStronglyMeasurable (Φ' τ) (volume.restrict (Ι l₁ l₂)) := by
      have hslice : ContinuousOn (Φ' τ) (Set.Icc l₁ l₂) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * lam * x)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (hut_cont.comp (Continuous.prodMk continuous_id
              (continuous_const : Continuous fun _ : ℝ ↦ τ)).continuousOn
              (fun x hx ↦ ⟨hx, Set.Ioo_subset_Icc_self hτ⟩)))
      rw [Set.uIoc_of_le hl]
      exact (hslice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ x ∂volume, x ∈ Ι l₁ l₂ → ∀ s ∈ Set.Ioo 0 T, ‖Φ' s x‖ ≤ M := by
      filter_upwards with x hx s hs
      rw [Set.uIoc_of_le hl] at hx
      rw [norm_mul, Complex.norm_exp,
        show (-Complex.I * (lam : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Complex.norm_real]
      exact hM (x, s) ⟨Set.Ioc_subset_Icc_self hx, Set.Ioo_subset_Icc_self hs⟩
    have h_diff : ∀ᵐ x ∂volume, x ∈ Ι l₁ l₂ →
        ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ Φ r x) (Φ' s x) s := by
      filter_upwards [Ioo_ae_eq_Ioc] with x hIoo hx s hs
      rw [Set.uIoc_of_le hl] at hx
      exact ((hut x (hIoo.mpr hx) s hs).ofReal_comp).const_mul _
    obtain ⟨_, hleib⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const h_diff
    have hF_deriv : HasDerivAt (fun s ↦ spatialFIT l₁ l₂ (fun x ↦ u x s) lam)
        (spatialFIT l₁ l₂ (fun x ↦ ut x τ) lam) τ := by
      simpa only [spatialFIT_def, Φ, Φ'] using
        hleib.const_mul ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹
    have hfit_eq : spatialFIT l₁ l₂ (fun x ↦ ut x τ) lam =
        spatialFIT l₁ l₂ (fun x ↦ a ^ 2 * uxx x τ - b * u x τ + f x τ) lam := by
      rw [spatialFIT_def, spatialFIT_def]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Ioo_ae_eq_Ioc] with x hIoo hx
      rw [Set.uIoc_of_le hl] at hx
      have hx_ioo : x ∈ Set.Ioo l₁ l₂ := hIoo.mpr hx
      have hτ_icc : τ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hτ
      have hdt : deriv (fun s ↦ u x s) τ = ut x τ := (hut x hx_ioo τ hτ).deriv
      have hdx_ev : (fun ξ ↦ deriv (fun ζ ↦ u ζ τ) ξ) =ᶠ[𝓝 x] (fun ξ ↦ ux ξ τ) := by
        filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with ξ hξ
        exact (hux τ hτ_icc ξ hξ).deriv
      have hdxx : deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ τ) ξ) x = uxx x τ := by
        rw [hdx_ev.deriv_eq]
        exact (huxx τ hτ x (Set.Ioo_subset_Icc_self hx_ioo)).deriv
      have hpde_pt := hpde x hx_ioo τ hτ
      rw [hdt, hdxx] at hpde_pt
      rw [show ut x τ = a ^ 2 * uxx x τ - b * u x τ + f x τ by linarith]
    have hu_int_τ : IntervalIntegrable (fun x ↦ u x τ) volume l₁ l₂ :=
      intervalIntegrable_slice_of_continuousOn_prod hl (Set.Ioo_subset_Icc_self hτ) hu_cont
    have hf_int_τ : IntervalIntegrable (fun x ↦ f x τ) volume l₁ l₂ :=
      intervalIntegrable_slice_of_continuousOn_prod hl (Set.Ioo_subset_Icc_self hτ) hf_cont
    have hsec := spatialFIT_secondDeriv (a := a) hl (hux τ (Set.Ioo_subset_Icc_self hτ))
      (huxx τ hτ) (hux_cont_x τ (Set.Ioo_subset_Icc_self hτ)) (huxx_int τ hτ) lam
    have hlin : spatialFIT l₁ l₂ (fun x ↦ a ^ 2 * uxx x τ - b * u x τ + f x τ) lam =
        (a : ℂ) ^ 2 * spatialFIT l₁ l₂ (fun x ↦ uxx x τ) lam -
          (b : ℂ) * spatialFIT l₁ l₂ (fun x ↦ u x τ) lam +
          spatialFIT l₁ l₂ (fun x ↦ f x τ) lam := by
      rw [spatialFIT_add (((huxx_int τ hτ).const_mul (a ^ 2)).sub (hu_int_τ.const_mul b)) hf_int_τ,
        spatialFIT_sub ((huxx_int τ hτ).const_mul (a ^ 2)) (hu_int_τ.const_mul b),
        spatialFIT_const_mul, spatialFIT_const_mul]
      push_cast
      ring
    refine ((hF_deriv.sub (hD_deriv τ hτ)).congr_deriv ?_)
    rw [hfit_eq, hlin, hsec]
    dsimp only [G]
    push_cast
    ring
  have hG_eq := eq_fitHomogSolution_of_ode a b l₁ l₂ hT.le φ hu_l1 hu_l2 hux_l1 hux_l2 lam
    hG_cont hG_init hG_ode t ht
  exact eq_add_of_sub_eq hG_eq

private lemma gaussianDamped_fitDuhamelTerm_eq_prod {a b l₁ l₂ T x t ε : ℝ}
    (hl : l₁ < l₂) (ht : t ∈ Set.Ioo 0 T) (hε : 0 < ε) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    let ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Ioo 0 t)).prod (volume.restrict (Set.Ioc l₁ l₂))
    let Φ : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
      Complex.exp (-ε * q.1 ^ 2) * Complex.exp (Complex.I * q.1 * (x - q.2.2)) *
        Complex.exp (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1)) * (f q.2.2 q.2.1 : ℂ)
    Integrable Φ (volume.prod ν) ∧
      ∀ lam : ℝ,
        ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            fitDuhamelTerm a b l₁ l₂ f lam t) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ p : ℝ × ℝ, Φ (lam, p) ∂ν := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf_cont
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let μx : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
  let ν : Measure (ℝ × ℝ) := μt.prod μx
  let s : Set (ℝ × ℝ) := Set.Ioo 0 t ×ˢ Set.Ioc l₁ l₂
  have hs_meas : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioc
  have hν : ν = volume.restrict s := Measure.prod_restrict (Set.Ioo 0 t) (Set.Ioc l₁ l₂)
  let Φ : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
    Complex.exp (-ε * q.1 ^ 2) * Complex.exp (Complex.I * q.1 * (x - q.2.2)) *
      Complex.exp (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1)) * (f q.2.2 q.2.1 : ℂ)
  have hf_cont_s : ContinuousOn (fun p : ℝ × ℝ ↦ (f p.2 p.1 : ℂ)) s :=
    Complex.continuous_ofReal.comp_continuousOn
      (hf_cont.comp continuous_swap.continuousOn fun p hp ↦
        ⟨Set.Ioc_subset_Icc_self hp.2, ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩⟩)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod ν) := by
    have hg2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f p.2 p.1 : ℂ)) ν := by
      rw [hν]
      exact hf_cont_s.aestronglyMeasurable hs_meas
    refine ((by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦
      Complex.exp (-ε * q.1 ^ 2) * Complex.exp (Complex.I * q.1 * (x - q.2.2)) *
        Complex.exp (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1))).aestronglyMeasurable.mul
      (hg2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).congr
      (Eventually.of_forall fun q ↦ by
        dsimp only [Φ, Pi.mul_apply, Function.comp_apply])
  have hΦ_int : Integrable Φ (volume.prod ν) := by
    have hlam : Integrable (fun lam : ℝ ↦ Real.exp (-ε * lam ^ 2)) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq hε
    have hp_const : Integrable (fun _ : ℝ × ℝ ↦ Real.exp (|b| * t) * M) ν := by
      simpa only [mul_one] using
        (integrableOn_const (C := Real.exp (|b| * t) * M) (hs := measure_Ioo_lt_top.ne)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    have hp_mem : ∀ᵐ p ∂ν, p ∈ s := by rw [hν]; exact ae_restrict_mem hs_meas
    refine (hlam.mul_prod hp_const).mono' hΦ_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp_mem] with q hq
    have hsub_nonneg : 0 ≤ t - q.2.1 := sub_nonneg.mpr hq.1.2.le
    have hre : (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1)).re ≤ |b| * t := by
      have h1 : (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1)).re =
          -b * (t - q.2.1) - a ^ 2 * q.1 ^ 2 * (t - q.2.1) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      have h2 : -b * (t - q.2.1) ≤ |b| * t := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, abs_of_nonneg hsub_nonneg]
        exact mul_le_mul_of_nonneg_left (by linarith [hq.1.1]) (abs_nonneg b)
      have h3 : 0 ≤ a ^ 2 * q.1 ^ 2 * (t - q.2.1) := by positivity
      linarith
    dsimp only [Φ]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs,
      show (-(ε : ℂ) * (q.1 : ℂ) ^ 2).re = -ε * q.1 ^ 2 by simp [← Complex.ofReal_pow],
      show (Complex.I * (q.1 : ℂ) * ((x : ℂ) - (q.2.2 : ℂ))).re = 0 by simp,
      Real.exp_zero, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.exp_le_exp.mpr hre)
        (hM (q.2.2, q.2.1) ⟨Set.Ioc_subset_Icc_self hq.2,
          ⟨hq.1.1.le, hq.1.2.le.trans ht.2.le⟩⟩)
        (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hΦ_slice : ∀ lam : ℝ, Integrable (fun p : ℝ × ℝ ↦ Φ (lam, p)) ν := by
    intro lam
    rw [hν]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ (lam, p)) (Set.Icc 0 t ×ˢ Set.Icc l₁ l₂) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * (x - p.2)) *
          Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - p.1))).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hf_cont.comp continuous_swap.continuousOn fun p hp ↦
            ⟨hp.2, ⟨hp.1.1, hp.1.2.trans ht.2.le⟩⟩))
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioc_subset_Icc_self)
  have h_outer : ∀ lam : ℝ,
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitDuhamelTerm a b l₁ l₂ f lam t) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ p : ℝ × ℝ, Φ (lam, p) ∂ν := by
    intro lam
    rw [integral_prod _ (hΦ_slice lam)]
    dsimp only [μt, μx]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1.le]
    have h_inner_x : ∀ theta : ℝ, (∫ xi in Set.Ioc l₁ l₂, Φ (lam, (theta, xi))) =
        ∫ xi in l₁..l₂, Φ (lam, (theta, xi)) := fun theta ↦
      (intervalIntegral.integral_of_le hl.le).symm
    simp_rw [h_inner_x]
    rw [fitDuhamelTerm]
    simp_rw [spatialFIT_def]
    have h2pi : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ * ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      have h : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt Real.two_pi_pos.le
      simpa using congrArg (fun r : ℝ ↦ (r : ℂ)⁻¹) h
    rw [← h2pi]
    conv_rhs => rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun xi _ ↦ ?_
    dsimp only [Φ]
    rw [show Complex.exp (Complex.I * (lam : ℂ) * ((x : ℂ) - (xi : ℂ))) =
        Complex.exp (Complex.I * (lam : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (lam : ℂ) * (xi : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
    ring
  exact ⟨hΦ_int, h_outer⟩

private lemma integrable_gaussianDamped_fitDuhamelTerm {a b l₁ l₂ T x t ε : ℝ}
    (hl : l₁ < l₂) (ht : t ∈ Set.Ioo 0 T) (hε : 0 < ε) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    Integrable (fun lam : ℝ ↦
      Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
        fitDuhamelTerm a b l₁ l₂ f lam t) := by
  obtain ⟨hΦ_int, h_outer⟩ := gaussianDamped_fitDuhamelTerm_eq_prod hl ht hε hf_cont
  have hint_prod : Integrable (fun lam : ℝ ↦
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitDuhamelTerm a b l₁ l₂ f lam t)) :=
    (hΦ_int.integral_prod_left.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr
      (Eventually.of_forall fun lam ↦ (h_outer lam).symm)
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  refine (hint_prod.const_mul (Real.sqrt (2 * Real.pi) : ℂ)).congr
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]

private lemma tendsto_gaussianDampedInv_fitDuhamelTerm {a b l₁ l₂ T x t : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (ht : t ∈ Set.Ioo 0 T) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitDuhamelTerm a b l₁ l₂ f lam t)
      (𝓝[>] 0) (𝓝 (duhamelTerm a b l₁ l₂ f x t : ℂ)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf_cont
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg _).trans (hM (l₁, 0) ⟨⟨le_rfl, hl.le⟩, ⟨le_rfl, ht.1.le.trans ht.2.le⟩⟩)
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 t)
  let μx : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
  let ν : Measure (ℝ × ℝ) := μt.prod μx
  let s : Set (ℝ × ℝ) := Set.Ioo 0 t ×ˢ Set.Ioc l₁ l₂
  have hs_meas : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioc
  have hν : ν = volume.restrict s := Measure.prod_restrict (Set.Ioo 0 t) (Set.Ioc l₁ l₂)
  have h_eval : ∀ ε : ℝ, 0 < ε →
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitDuhamelTerm a b l₁ l₂ f lam t) =
      ((Real.exp (b * (ε / a ^ 2)) *
        ∫ p : ℝ × ℝ, heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1 ∂ν : ℝ) : ℂ) := by
    intro ε hε
    let Φ : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
      Complex.exp (-ε * q.1 ^ 2) * Complex.exp (Complex.I * q.1 * (x - q.2.2)) *
        Complex.exp (-((b + a ^ 2 * q.1 ^ 2 : ℝ) : ℂ) * (t - q.2.1)) * (f q.2.2 q.2.1 : ℂ)
    obtain ⟨hΦ_int, h_outer⟩ := gaussianDamped_fitDuhamelTerm_eq_prod hl ht hε hf_cont
    dsimp only at hΦ_int h_outer
    have h_swap : ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          fitDuhamelTerm a b l₁ l₂ f lam t) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ p : ℝ × ℝ, (∫ lam : ℝ, Φ (lam, p)) ∂ν := by
      have hcongr : (∫ lam : ℝ, ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          (Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            fitDuhamelTerm a b l₁ l₂ f lam t)) =
          ∫ lam : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ p : ℝ × ℝ, Φ (lam, p) ∂ν :=
        integral_congr_ae (Eventually.of_forall h_outer)
      rw [← integral_const_mul, hcongr, integral_const_mul, integral_integral_swap hΦ_int]
    have h_inner_lam : ∀ p ∈ s,
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ lam : ℝ, Φ (lam, p)) =
        ((Real.exp (b * (ε / a ^ 2)) *
          (heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) : ℝ) : ℂ) := by
      intro p hp
      let sε : ℝ := ε + a ^ 2 * (t - p.1)
      have hsε : 0 < sε :=
        add_pos_of_pos_of_nonneg hε (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hp.1.2.le))
      have h_pull : (∫ lam : ℝ, Φ (lam, p)) =
          (Complex.exp (-(b : ℂ) * (t - p.1)) * (f p.2 p.1 : ℂ)) *
            ∫ lam : ℝ, Complex.exp (-Complex.I * lam * (p.2 - x) - sε * lam ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        dsimp only [Φ, sε]
        have hexp :
            Complex.exp (-(ε : ℂ) * (lam : ℂ) ^ 2) *
              Complex.exp (Complex.I * (lam : ℂ) * ((x : ℂ) - (p.2 : ℂ))) *
              Complex.exp (-((b + a ^ 2 * lam ^ 2 : ℝ) : ℂ) * (t - p.1)) =
            Complex.exp (-(b : ℂ) * (t - p.1)) *
              Complex.exp (-Complex.I * (lam : ℂ) * ((p.2 : ℂ) - (x : ℂ)) -
                ((ε + a ^ 2 * (t - p.1) : ℝ) : ℂ) * (lam : ℂ) ^ 2) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      have hgauss := LaplaceTransform.integral_cexp_neg_I_mul_sub_sq hsε (p.2 - x)
      simp only [Complex.ofReal_sub] at hgauss
      rw [h_pull, hgauss]
      have h_real_id : (2 * Real.pi)⁻¹ *
          (Real.exp (-b * (t - p.1)) * (Real.sqrt (Real.pi / sε) *
            Real.exp (-((p.2 - x) ^ 2) / (4 * sε))) * f p.2 p.1) =
          Real.exp (b * (ε / a ^ 2)) *
            (heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) := by
        rw [heatGreenKernel_def]
        have hsε_eq : a ^ 2 * (t - p.1 + ε / a ^ 2) = sε := by
          dsimp only [sε]; field_simp [ha.ne']; ring
        have h4sε_eq : 4 * a ^ 2 * (t - p.1 + ε / a ^ 2) = 4 * sε := by
          rw [mul_assoc, hsε_eq]
        have hsqrt_eq :
            a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)) = Real.sqrt (Real.pi * sε) := by
          calc a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2))
              = Real.sqrt (a ^ 2) * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)) := by
                  rw [Real.sqrt_sq ha.le]
            _ = Real.sqrt (a ^ 2 * (Real.pi * (t - p.1 + ε / a ^ 2))) :=
                  (Real.sqrt_mul (sq_nonneg a) _).symm
            _ = Real.sqrt (Real.pi * sε) := by
                  rw [show a ^ 2 * (Real.pi * (t - p.1 + ε / a ^ 2)) = Real.pi * sε by
                    rw [← hsε_eq]; ring]
        rw [h4sε_eq]
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hsε_ne : Real.sqrt sε ≠ 0 := (Real.sqrt_pos.mpr hsε).ne'
        have hpref : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / sε) =
            (2 * (a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2))))⁻¹ := by
          rw [hsqrt_eq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          have hpi2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
            Real.mul_self_sqrt Real.pi_pos.le
          calc (2 * Real.pi)⁻¹ * (Real.sqrt Real.pi / Real.sqrt sε)
              = (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi))⁻¹ *
                  (Real.sqrt Real.pi / Real.sqrt sε) := by rw [hpi2]
            _ = (2 * (Real.sqrt Real.pi * Real.sqrt sε))⁻¹ := by field_simp [hpi_ne, hsε_ne]
        have hexp_b : Real.exp (-b * (t - p.1)) =
            Real.exp (b * (ε / a ^ 2)) * Real.exp (-b * (t - p.1 + ε / a ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (2 * Real.pi)⁻¹ *
              (Real.exp (-b * (t - p.1)) * (Real.sqrt (Real.pi / sε) *
                Real.exp (-((p.2 - x) ^ 2) / (4 * sε))) * f p.2 p.1)
            = ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / sε)) * Real.exp (-b * (t - p.1)) *
                Real.exp (-((p.2 - x) ^ 2) / (4 * sε)) * f p.2 p.1 := by ring
          _ = (2 * (a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2))))⁻¹ *
                (Real.exp (b * (ε / a ^ 2)) * Real.exp (-b * (t - p.1 + ε / a ^ 2))) *
                Real.exp (-((p.2 - x) ^ 2) / (4 * sε)) * f p.2 p.1 := by rw [hpref, hexp_b]
          _ = Real.exp (b * (ε / a ^ 2)) *
                ((Real.exp (-b * (t - p.1 + ε / a ^ 2)) /
                  (2 * a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))) *
                  Real.exp (-((p.2 - x) ^ 2) / (4 * sε)) * f p.2 p.1) := by ring
      have h_real_idC := congrArg Complex.ofReal h_real_id
      push_cast at h_real_idC ⊢
      linear_combination h_real_idC
    rw [h_swap, ← integral_const_mul]
    have hcongr : (∫ p : ℝ × ℝ, (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam : ℝ, Φ (lam, p)) ∂ν) =
        ∫ p : ℝ × ℝ, ((Real.exp (b * (ε / a ^ 2)) *
          (heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) : ℝ) : ℂ) ∂ν := by
      rw [hν]
      exact setIntegral_congr_fun hs_meas h_inner_lam
    have hreal : (∫ p : ℝ × ℝ, ((Real.exp (b * (ε / a ^ 2)) *
          (heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) : ℝ) : ℂ) ∂ν) =
        ((∫ p : ℝ × ℝ, Real.exp (b * (ε / a ^ 2)) *
          (heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) ∂ν : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcongr, hreal, integral_const_mul]
  let C : ℝ := M * Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a * Real.sqrt Real.pi)
  let bound : ℝ × ℝ → ℝ := fun p ↦ C * (t - p.1) ^ (-1 / 2 : ℝ)
  have hbound_int : Integrable bound ν := by
    have hrpow_ii : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)
    have hsub_ii : IntervalIntegrable (fun theta : ℝ ↦ (t - theta) ^ (-1 / 2 : ℝ)) volume 0 t := by
      simpa only [sub_zero, sub_self] using (hrpow_ii.comp_sub_left t).symm
    have hsub_int : Integrable (fun theta : ℝ ↦ C * (t - theta) ^ (-1 / 2 : ℝ)) μt :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hsub_ii).mono_set
        Set.Ioo_subset_Ioc_self).const_mul C
    have hone_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μx :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    simpa only [bound, mul_one] using hsub_int.mul_prod hone_int
  have h_pt_bound : ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ p ∈ s,
      ‖heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1‖ ≤ bound p := by
    intro ε hε0 hε1 p hp
    have hτ : 0 < t - p.1 := sub_pos.mpr hp.1.2
    have hs_ge : t - p.1 ≤ t - p.1 + ε / a ^ 2 := le_add_of_nonneg_right (by positivity)
    have hs_pos : 0 < t - p.1 + ε / a ^ 2 := hτ.trans_le hs_ge
    have hs_le : t - p.1 + ε / a ^ 2 ≤ t + 1 / a ^ 2 := by
      have h1 : ε / a ^ 2 ≤ 1 / a ^ 2 := div_le_div_of_nonneg_right hε1.le (sq_nonneg a)
      linarith [hp.1.1]
    have hexp_b : Real.exp (-b * (t - p.1 + ε / a ^ 2)) ≤ Real.exp (|b| * (t + 1 / a ^ 2)) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_neg, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_left hs_le (abs_nonneg b)))
    have hexp_g : Real.exp (-((p.2 - x) ^ 2) / (4 * a ^ 2 * (t - p.1 + ε / a ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hsqrt_inv : (Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))⁻¹ ≤
        (Real.sqrt Real.pi)⁻¹ * (t - p.1) ^ (-1 / 2 : ℝ) := by
      have h1 : Real.sqrt (Real.pi * (t - p.1)) ≤ Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs_ge Real.pi_pos.le)
      have h2 : (Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))⁻¹ ≤
          (Real.sqrt (Real.pi * (t - p.1)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)) h1
      have h3 : (Real.sqrt (Real.pi * (t - p.1)))⁻¹ =
          (Real.sqrt Real.pi)⁻¹ * (t - p.1) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_mul Real.pi_pos.le, mul_inv, Real.sqrt_eq_rpow (t - p.1),
          ← Real.rpow_neg hτ.le (1 / 2 : ℝ)]
        ring_nf
      rwa [h3] at h2
    have hker_le : heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) ≤
        (Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a * Real.sqrt Real.pi)) *
          (t - p.1) ^ (-1 / 2 : ℝ) := by
      rw [heatGreenKernel_def]
      calc (Real.exp (-b * (t - p.1 + ε / a ^ 2)) /
              (2 * a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))) *
            Real.exp (-((p.2 - x) ^ 2) / (4 * a ^ 2 * (t - p.1 + ε / a ^ 2)))
          ≤ (Real.exp (|b| * (t + 1 / a ^ 2)) /
              (2 * a * Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))) * 1 := by
              gcongr
        _ = (Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a)) *
              (Real.sqrt (Real.pi * (t - p.1 + ε / a ^ 2)))⁻¹ := by ring
        _ ≤ (Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a)) *
              ((Real.sqrt Real.pi)⁻¹ * (t - p.1) ^ (-1 / 2 : ℝ)) := by
              gcongr
        _ = (Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a * Real.sqrt Real.pi)) *
              (t - p.1) ^ (-1 / 2 : ℝ) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le _ _ _ _)]
    calc heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * |f p.2 p.1|
        ≤ ((Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a * Real.sqrt Real.pi)) *
            (t - p.1) ^ (-1 / 2 : ℝ)) * M :=
          mul_le_mul hker_le
            (hM (p.2, p.1) ⟨Set.Ioc_subset_Icc_self hp.2,
              ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩⟩)
            (abs_nonneg _) (by positivity)
      _ = bound p := by dsimp only [bound, C]; ring
  have h_dom : Filter.Tendsto
      (fun ε : ℝ ↦ ∫ p : ℝ × ℝ, heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1 ∂ν)
      (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × ℝ, heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) s := by
        simp_rw [heatGreenKernel_def]
        refine (((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_))).mul
          (hf_cont.comp continuous_swap.continuousOn fun p hp ↦
            ⟨Set.Ioc_subset_Icc_self hp.2, ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩⟩))
        · have hs_pos : 0 < t - p.1 + ε / a ^ 2 := by
            linarith [hp.1.2, div_pos hε_pos (sq_pos_of_pos ha)]
          exact mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hs_pos)).ne'
        · have hs_pos : 0 < t - p.1 + ε / a ^ 2 := by
            linarith [hp.1.2, div_pos hε_pos (sq_pos_of_pos ha)]
          positivity
      rw [hν]
      exact hcont.aestronglyMeasurable hs_meas
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hν]
      filter_upwards [ae_restrict_mem hs_meas] with p hp
      exact h_pt_bound hε.1 hε.2 p hp
    · rw [hν]
      filter_upwards [ae_restrict_mem hs_meas] with p hp
      have hτ : 0 < t - p.1 := sub_pos.mpr hp.1.2
      have hca : ContinuousAt
          (fun ε : ℝ ↦ heatGreenKernel a b x p.2 (t - p.1 + ε / a ^ 2) * f p.2 p.1) 0 := by
        simp_rw [heatGreenKernel_def]
        have h0 : t - p.1 + (0 : ℝ) / a ^ 2 = t - p.1 := by ring
        refine ContinuousAt.mul ?_ continuousAt_const
        refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
          (Real.continuous_exp.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
        · rw [h0]
          exact mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)).ne'
        · rw [h0]
          positivity
      simpa using tendsto_nhdsGT_zero_of_continuousAt hca
  have h_duh_int :
      Integrable (fun p : ℝ × ℝ ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1) ν := by
    refine hbound_int.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1) s := by
        simp_rw [heatGreenKernel_def]
        refine (((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_))).mul
          (hf_cont.comp continuous_swap.continuousOn fun p hp ↦
            ⟨Set.Ioc_subset_Icc_self hp.2, ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩⟩))
        · exact mul_ne_zero (by positivity)
            (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (sub_pos.mpr hp.1.2))).ne'
        · have hτ : 0 < t - p.1 := sub_pos.mpr hp.1.2
          positivity
      rw [hν]
      exact hcont.aestronglyMeasurable hs_meas
    · rw [hν]
      filter_upwards [ae_restrict_mem hs_meas] with p hp
      have hτ : 0 < t - p.1 := sub_pos.mpr hp.1.2
      have hτ_le : t - p.1 ≤ t + 1 / a ^ 2 := by
        linarith [hp.1.1, div_nonneg zero_le_one (sq_nonneg a)]
      have hexp_b : Real.exp (-b * (t - p.1)) ≤ Real.exp (|b| * (t + 1 / a ^ 2)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_neg, abs_of_pos hτ]
          exact mul_le_mul_of_nonneg_left hτ_le (abs_nonneg b)))
      have hexp_g : Real.exp (-((p.2 - x) ^ 2) / (4 * a ^ 2 * (t - p.1))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hsqrt : (Real.sqrt (Real.pi * (t - p.1)))⁻¹ =
          (Real.sqrt Real.pi)⁻¹ * (t - p.1) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_mul Real.pi_pos.le, mul_inv, Real.sqrt_eq_rpow (t - p.1),
          ← Real.rpow_neg hτ.le (1 / 2 : ℝ)]
        ring_nf
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatGreenKernel_nonneg ha.le _ _ _ _)]
      calc heatGreenKernel a b x p.2 (t - p.1) * |f p.2 p.1|
          ≤ ((Real.exp (-b * (t - p.1)) / (2 * a * Real.sqrt (Real.pi * (t - p.1)))) * 1) * M := by
              rw [heatGreenKernel_def]
              gcongr
              exact hM (p.2, p.1)
                ⟨Set.Ioc_subset_Icc_self hp.2, ⟨hp.1.1.le, hp.1.2.le.trans ht.2.le⟩⟩
        _ = (Real.exp (-b * (t - p.1)) / (2 * a)) * (Real.sqrt (Real.pi * (t - p.1)))⁻¹ * M := by
              ring
        _ ≤ (Real.exp (|b| * (t + 1 / a ^ 2)) / (2 * a)) *
              ((Real.sqrt Real.pi)⁻¹ * (t - p.1) ^ (-1 / 2 : ℝ)) * M := by
              rw [hsqrt]
              gcongr
        _ = bound p := by dsimp only [bound, C]; ring
  have h_duh_eq : (∫ p : ℝ × ℝ, heatGreenKernel a b x p.2 (t - p.1) * f p.2 p.1 ∂ν) =
      duhamelTerm a b l₁ l₂ f x t := by
    rw [integral_prod _ h_duh_int]
    dsimp only [μt, μx]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.1.le,
      duhamelTerm_def]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    exact (intervalIntegral.integral_of_le hl.le).symm
  have hexp_lim : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (b * (ε / a ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun ε : ℝ ↦ Real.exp (b * (ε / a ^ 2))) 0)
  have h_real_lim := hexp_lim.mul h_dom
  rw [one_mul, h_duh_eq] at h_real_lim
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h_real_lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (h_eval ε (Set.mem_Ioi.mp hε)).symm

/-- Full integral representation eqs. (19)--(20) for classical solutions of the nonhomogeneous
reaction--diffusion PDE on `[l₁, l₂] × [0, T]` via Duhamel's principle. -/
theorem nonhomogPDE_eq_fullIntegralRep {a b l₁ l₂ T : ℝ}
    (ha : 0 < a) (hl : l₁ < l₂) (hT : 0 < T)
    {φ : ℝ → ℝ} {f u ux uxx ut : ℝ → ℝ → ℝ}
    (hpde : IsReactionDiffusionPDE a b f l₁ l₂ T u)
    (hinit : HasInitialCondition l₁ l₂ φ u)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hux : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ u ξ t) (ux x t) x)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x ↦ ux x t) (Set.Icc l₁ l₂))
    (hux_l1 : ContinuousOn (ux l₁) (Set.Icc 0 T))
    (hux_l2 : ContinuousOn (ux l₂) (Set.Icc 0 T))
    (huxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc l₁ l₂, HasDerivAt (fun ξ ↦ ux ξ t) (uxx x t) x)
    (huxx_int : ∀ t ∈ Set.Ioo 0 T, IntervalIntegrable (fun x ↦ uxx x t) volume l₁ l₂)
    (hut : ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun τ ↦ u x τ) (ut x t) t)
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc l₁ l₂ ×ˢ Set.Icc 0 T))
    {x : ℝ} (hx : x ∈ Set.Ioo l₁ l₂) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    u x t = fullIntegralRep a b l₁ l₂ φ f (u l₁) (u l₂) (ux l₁) (ux l₂) x t := by
  have hfit_eq : ∀ lam : ℝ,
      spatialFIT l₁ l₂ (fun ξ ↦ u ξ t) lam =
        fitHomogSolution a b l₁ l₂ φ (u l₁) (u l₂) (ux l₁) (ux l₂) lam t +
          fitDuhamelTerm a b l₁ l₂ f lam t := fun lam ↦
    spatialFIT_nonhomogPDE_eq hl.le hT hpde hinit hu_cont hux hux_cont_x
      hux_l1 hux_l2 huxx huxx_int hut hut_cont hf_cont lam (Set.Ioo_subset_Icc_self ht)
  have hφ_int := intervalIntegrable_init_of_continuousOn_prod hl.le hT hinit hu_cont
  have hu_slice_cont := continuousAt_slice_of_continuousOn_prod hx ht hu_cont
  have hu_slice_int :=
    intervalIntegrable_slice_of_continuousOn_prod hl.le (Set.Ioo_subset_Icc_self ht) hu_cont
  have hu_l1_t : ContinuousOn (u l₁) (Set.Icc 0 t) :=
    (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ ↦ ⟨⟨le_rfl, hl.le⟩, hτ⟩)).mono (Set.Icc_subset_Icc_right ht.2.le)
  have hu_l2_t : ContinuousOn (u l₂) (Set.Icc 0 t) :=
    (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ ↦ ⟨⟨hl.le, le_rfl⟩, hτ⟩)).mono (Set.Icc_subset_Icc_right ht.2.le)
  have hux_l1_t : ContinuousOn (ux l₁) (Set.Icc 0 t) :=
    hux_l1.mono (Set.Icc_subset_Icc_right ht.2.le)
  have hux_l2_t : ContinuousOn (ux l₂) (Set.Icc 0 t) :=
    hux_l2.mono (Set.Icc_subset_Icc_right ht.2.le)
  have hlim_lhs := tendsto_gaussianDampedInv_spatialFIT hl hx hu_slice_cont hu_slice_int
  have hlim_h := tendsto_gaussianDampedInv_fitHomogSolution (b := b) ha ht.1 hl.le
    hx.1.ne' hx.2.ne hφ_int hu_l1_t hu_l2_t hux_l1_t hux_l2_t
  have hlim_d := tendsto_gaussianDampedInv_fitDuhamelTerm (b := b) ha hl ht hf_cont (x := x)
  have hlim_sum := hlim_h.add hlim_d
  have hlim_rhs : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        ∫ lam : ℝ, Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ (fun ξ ↦ u ξ t) lam)
      (𝓝[>] 0)
      (𝓝 (fullIntegralRep a b l₁ l₂ φ f (u l₁) (u l₂) (ux l₁) (ux l₂) x t : ℂ)) := by
    rw [fullIntegralRep_eq_homog_add_duhamel, Complex.ofReal_add]
    refine hlim_sum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hint_h := integrable_gaussianDamped_fitHomogSolution (b := b) ha ht.1 hl.le hε_pos
      hφ_int hu_l1_t hu_l2_t hux_l1_t hux_l2_t x
    have hint_d := integrable_gaussianDamped_fitDuhamelTerm (a := a) (b := b) hl ht hε_pos
      hf_cont (x := x)
    have hcongr : (fun lam : ℝ ↦
        Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
          spatialFIT l₁ l₂ (fun ξ ↦ u ξ t) lam) =
        fun lam : ℝ ↦
          Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            fitHomogSolution a b l₁ l₂ φ (u l₁) (u l₂) (ux l₁) (ux l₂) lam t +
          Complex.exp (-ε * lam ^ 2) * Complex.exp (Complex.I * lam * x) *
            fitDuhamelTerm a b l₁ l₂ f lam t := by
      ext lam
      rw [hfit_eq lam]
      ring
    rw [hcongr, integral_add hint_h hint_d, mul_add]
  exact Complex.ofReal_injective (tendsto_nhds_unique hlim_lhs hlim_rhs)

end Papers.arxiv_2305_12911
