module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Sourdis, "Uniqueness for the
   Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic
   conservation laws", arXiv:2303.06713, https://arxiv.org/abs/2303.06713. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06713/README.md.
-/

public import Papers.arxiv_2303_06713.Basic

import TauCeti.Analysis.Convex.SchauderFixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.ProjIcc

/-!
# Dafermos Regularization Profiles: Existence and Uniqueness

This module proves existence of classical `C^2` self-similar viscous wave fan profiles
`IsDafermosProfile f ε uL uR u` for any `f ∈ C^1(ℝ)` and `ε > 0`, and combines this with the
uniqueness theorem `eq_of_isDafermosProfile` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2303_06713.exists_isDafermosProfile`: existence of a `C^2` Dafermos viscous
  wave fan profile for `f ∈ C^1(ℝ)` and `ε > 0`.
* `Papers.arxiv_2303_06713.existsUnique_isDafermosProfile`: existence and uniqueness of a `C^2`
  Dafermos viscous wave fan profile for `f ∈ C^1(ℝ)` and `ε > 0`.
* `Papers.arxiv_2303_06713.exists_isBurgersDafermosProfile`,
  `Papers.arxiv_2303_06713.existsUnique_isBurgersDafermosProfile`: existence and uniqueness for
  the Burgers flux `f(u) = u^2 / 2`.

## Source correspondence

* `main.tex`: Theorem `\ref{thmMain}` (existence and uniqueness
  of solutions to `\eqref{eqEq}` and `\eqref{eqEqBurger}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06713

open Filter MeasureTheory Set
open scoped Topology intervalIntegral BoundedContinuousFunction

/-! ### Clamped kernel, Gaussian upper bound, and mass lower bound -/

private noncomputable def dafermosClamp (uL uR : ℝ) (u : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  (Set.projIcc (min uL uR) (max uL uR) min_le_max (u s) : ℝ)

private noncomputable def dafermosIntegrand (f : ℝ → ℝ) (ε uL uR : ℝ)
    (u : ℝ →ᵇ ℝ) (s : ℝ) : ℝ :=
  (deriv f (dafermosClamp uL uR u s) - s) / ε

private noncomputable def dafermosKernel (f : ℝ → ℝ) (ε uL uR : ℝ)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..ξ, dafermosIntegrand f ε uL uR u s)

private noncomputable def dafermosMass (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ →ᵇ ℝ) : ℝ :=
  ∫ s : ℝ, dafermosKernel f ε uL uR u s

private noncomputable def dafermosMapFun (f : ℝ → ℝ) (ε uL uR : ℝ)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) : ℝ :=
  uL + (uR - uL) * (∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s) / dafermosMass f ε uL uR u

private noncomputable def gaussianDom (ε B ξ : ℝ) : ℝ :=
  Real.exp (B ^ 2 / ε) * Real.exp (-(1 / (4 * ε)) * ξ ^ 2)

private theorem dafermosClamp_mem (uL uR : ℝ) (u : ℝ →ᵇ ℝ) (s : ℝ) :
    dafermosClamp uL uR u s ∈ Set.Icc (min uL uR) (max uL uR) :=
  (Set.projIcc (min uL uR) (max uL uR) min_le_max (u s)).2

private theorem dafermosClamp_eq_of_mem {uL uR : ℝ} {u : ℝ →ᵇ ℝ}
    (hu : ∀ s : ℝ, u s ∈ Set.Icc (min uL uR) (max uL uR)) (s : ℝ) :
    dafermosClamp uL uR u s = u s := by
  simp [dafermosClamp, Set.projIcc_of_mem min_le_max (hu s)]

private theorem continuous_dafermosClamp (uL uR : ℝ) (u : ℝ →ᵇ ℝ) :
    Continuous (dafermosClamp uL uR u) :=
  continuous_subtype_val.comp (continuous_projIcc.comp u.continuous)

private theorem continuous_dafermosIntegrand {f : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (u : ℝ →ᵇ ℝ) :
    Continuous (dafermosIntegrand f ε uL uR u) := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  exact ((hf'.comp (continuous_dafermosClamp uL uR u)).sub continuous_id).div_const ε

private theorem hasDerivAt_dafermosKernel {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    HasDerivAt (dafermosKernel f ε uL uR u)
      (dafermosIntegrand f ε uL uR u ξ * dafermosKernel f ε uL uR u ξ) ξ := by
  have hk : Continuous (dafermosIntegrand f ε uL uR u) := continuous_dafermosIntegrand hf u
  have hint := (hk.integral_hasStrictDerivAt 0 ξ).hasDerivAt.exp
  change HasDerivAt (fun x ↦ Real.exp (∫ s in (0 : ℝ)..x, dafermosIntegrand f ε uL uR u s))
    (dafermosIntegrand f ε uL uR u ξ * dafermosKernel f ε uL uR u ξ) ξ
  exact hint.congr_deriv (by dsimp [dafermosKernel]; ring)

private theorem continuous_dafermosKernel {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (u : ℝ →ᵇ ℝ) :
    Continuous (dafermosKernel f ε uL uR u) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_dafermosKernel ε uL uR hf u ξ).continuousAt

private theorem exists_deriv_bound_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (uL uR : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuousOn : ContinuousOn (deriv f) (Set.Icc (min uL uR) (max uL uR)))
  exact ⟨max C 0, le_max_right _ _, fun y hy ↦ (hC y hy).trans (le_max_left _ _)⟩

private theorem integral_dafermosIntegrand_le {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    ∫ s in (0 : ℝ)..ξ, dafermosIntegrand f ε uL uR u s ≤
      B ^ 2 / ε - (1 / (4 * ε)) * ξ ^ 2 := by
  have hk_cont : Continuous (dafermosIntegrand f ε uL uR u) :=
    continuous_dafermosIntegrand hf u
  have hbound : ∀ s : ℝ, |deriv f (dafermosClamp uL uR u s)| ≤ B :=
    fun s ↦ hB _ (dafermosClamp_mem uL uR u s)
  rcases le_total 0 ξ with hξ | hξ
  · have hmono : ∫ s in (0 : ℝ)..ξ, dafermosIntegrand f ε uL uR u s ≤
        ∫ s in (0 : ℝ)..ξ, (B - s) / ε := by
      refine intervalIntegral.integral_mono_on hξ (hk_cont.intervalIntegrable 0 ξ)
        (((continuous_const.sub continuous_id).div_const ε).intervalIntegrable 0 ξ)
        fun s _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right ((le_abs_self _).trans (hbound s)) s) hε.le
    have hftc : ∫ s in (0 : ℝ)..ξ, (B - s) / ε = (B * ξ - ξ ^ 2 / 2) / ε := by
      let F : ℝ → ℝ := fun x ↦ (B * x - x ^ 2 / 2) / ε
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) ξ, HasDerivAt F ((B - x) / ε) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ B * t) B x := by
          simpa using (hasDerivAt_id x).const_mul B
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
          simpa using (hasDerivAt_pow 2 x).div_const 2
        exact (h1.sub h2).div_const ε
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub continuous_id).div_const ε).intervalIntegrable 0 ξ)]
      simp [F]
    have hquad : (B * ξ - ξ ^ 2 / 2) / ε ≤ B ^ 2 / ε - (1 / (4 * ε)) * ξ ^ 2 := by
      rw [← sub_nonneg]
      have hsq : B ^ 2 / ε - 1 / (4 * ε) * ξ ^ 2 - (B * ξ - ξ ^ 2 / 2) / ε =
          (ξ - 2 * B) ^ 2 / (4 * ε) := by
        field_simp [hε.ne']
        ring
      rw [hsq]
      positivity
    exact hmono.trans (hftc ▸ hquad)
  · rw [intervalIntegral.integral_symm ξ 0, neg_le]
    have hmono : ∫ s in ξ..0, (-B - s) / ε ≤
        ∫ s in ξ..0, dafermosIntegrand f ε uL uR u s := by
      refine intervalIntegral.integral_mono_on hξ
        (((continuous_const.sub continuous_id).div_const ε).intervalIntegrable ξ 0)
        (hk_cont.intervalIntegrable ξ 0) fun s _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (neg_le_of_abs_le (hbound s)) s) hε.le
    have hftc : ∫ s in ξ..0, (-B - s) / ε = (B * ξ + ξ ^ 2 / 2) / ε := by
      let F : ℝ → ℝ := fun x ↦ (-B * x - x ^ 2 / 2) / ε
      have hF : ∀ x ∈ Set.uIcc ξ (0 : ℝ), HasDerivAt F ((-B - x) / ε) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ -B * t) (-B) x := by
          simpa using (hasDerivAt_id x).const_mul (-B)
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
          simpa using (hasDerivAt_pow 2 x).div_const 2
        exact (h1.sub h2).div_const ε
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub continuous_id).div_const ε).intervalIntegrable ξ 0)]
      dsimp [F]
      ring
    have hquad : -(B ^ 2 / ε - 1 / (4 * ε) * ξ ^ 2) ≤ (B * ξ + ξ ^ 2 / 2) / ε := by
      rw [← sub_nonneg]
      have hsq : (B * ξ + ξ ^ 2 / 2) / ε - -(B ^ 2 / ε - 1 / (4 * ε) * ξ ^ 2) =
          (ξ + 2 * B) ^ 2 / (4 * ε) := by
        field_simp [hε.ne']
        ring
      rw [hsq]
      positivity
    exact hquad.trans (hftc ▸ hmono)

private theorem dafermosKernel_pos (f : ℝ → ℝ) (ε uL uR : ℝ) (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    0 < dafermosKernel f ε uL uR u ξ :=
  Real.exp_pos _

private theorem dafermosKernel_le_gaussianDom {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    dafermosKernel f ε uL uR u ξ ≤ gaussianDom ε B ξ := by
  have hle := integral_dafermosIntegrand_le hf hε hB u ξ
  have hexp := Real.exp_le_exp.mpr hle
  rw [sub_eq_add_neg, Real.exp_add] at hexp
  simpa [dafermosKernel, gaussianDom, neg_mul] using hexp

private theorem integrable_gaussianDom {ε B : ℝ} (hε : 0 < ε) :
    Integrable (gaussianDom ε B) := by
  have hbase : Integrable (fun ξ : ℝ ↦ Real.exp (-(1 / (4 * ε)) * ξ ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * ε))
  have hmul := hbase.const_mul (Real.exp (B ^ 2 / ε))
  refine hmul.congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp [gaussianDom]

private theorem integrable_dafermosKernel {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) :
    Integrable (dafermosKernel f ε uL uR u) := by
  obtain ⟨B, _, hB⟩ := exists_deriv_bound_Icc hf uL uR
  refine (integrable_gaussianDom (B := B) hε).mono'
    (continuous_dafermosKernel ε uL uR hf u).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (dafermosKernel_pos f ε uL uR u ξ).le]
  exact dafermosKernel_le_gaussianDom hf hε hB u ξ

private theorem dafermosKernel_lower_on_unit {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-(B + 1) / ε) ≤ dafermosKernel f ε uL uR u s := by
  refine Real.exp_le_exp.mpr ?_
  have hk_cont : Continuous (dafermosIntegrand f ε uL uR u) :=
    continuous_dafermosIntegrand hf u
  have hbound : ∀ τ : ℝ, |deriv f (dafermosClamp uL uR u τ)| ≤ B :=
    fun τ ↦ hB _ (dafermosClamp_mem uL uR u τ)
  rcases le_total 0 s with hs0 | hs0
  · have hmono : ∫ τ in (0 : ℝ)..s, -(B + 1) / ε ≤
        ∫ τ in (0 : ℝ)..s, dafermosIntegrand f ε uL uR u τ := by
      refine intervalIntegral.integral_mono_on hs0 intervalIntegrable_const
        (hk_cont.intervalIntegrable 0 s) fun τ hτ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ hε.le
      have h1 : -B ≤ deriv f (dafermosClamp uL uR u τ) := neg_le_of_abs_le (hbound τ)
      linarith [hτ.2, hs.2]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hle : -(B + 1) / ε ≤ s * (-(B + 1) / ε) := by
      have hneg : -(B + 1) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      nlinarith [hs.2]
    exact hle.trans hmono
  · rw [intervalIntegral.integral_symm s 0, neg_div, neg_le_neg_iff]
    have hmono : ∫ τ in s..0, dafermosIntegrand f ε uL uR u τ ≤
        ∫ τ in s..0, (B + 1) / ε := by
      refine intervalIntegral.integral_mono_on hs0 (hk_cont.intervalIntegrable s 0)
        intervalIntegrable_const fun τ hτ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ hε.le
      have h1 : deriv f (dafermosClamp uL uR u τ) ≤ B := (le_abs_self _).trans (hbound τ)
      linarith [hτ.1, hs.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hmono
    have hle : (-s) * ((B + 1) / ε) ≤ (B + 1) / ε := by
      have hpos : 0 ≤ (B + 1) / ε := div_nonneg (by linarith) hε.le
      nlinarith [hs.1]
    exact hmono.trans (by linarith)

private theorem dafermosMass_ge {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) :
    2 * Real.exp (-(B + 1) / ε) ≤ dafermosMass f ε uL uR u := by
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  have h1 : ∫ s in (-1 : ℝ)..1, Real.exp (-(B + 1) / ε) ≤
      ∫ s in (-1 : ℝ)..1, dafermosKernel f ε uL uR u s := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((continuous_dafermosKernel ε uL uR hf u).intervalIntegrable (-1) 1) fun s hs ↦
        dafermosKernel_lower_on_unit hf hε hB₀ hB u hs
  have h2 : ∫ s in (-1 : ℝ)..1, dafermosKernel f ε uL uR u s ≤
      dafermosMass f ε uL uR u := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint
  have hconst : ∫ s in (-1 : ℝ)..1, Real.exp (-(B + 1) / ε) = 2 * Real.exp (-(B + 1) / ε) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact hconst ▸ h1.trans h2

private theorem dafermosMass_pos {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) :
    0 < dafermosMass f ε uL uR u := by
  obtain ⟨B, hB₀, hB⟩ := exists_deriv_bound_Icc hf uL uR
  exact lt_of_lt_of_le (by positivity) (dafermosMass_ge hf hε hB₀ hB u)

/-! ### Schauder fixed-point operator `dafermosMap` -/

private theorem dafermosMapFun_mem_Icc {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    dafermosMapFun f ε uL uR u ξ ∈ Set.Icc (min uL uR) (max uL uR) := by
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  have hZpos : 0 < dafermosMass f ε uL uR u := dafermosMass_pos ε uL uR hf hε u
  have hIic_nonneg : 0 ≤ ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
  have hIoi_nonneg : 0 ≤ ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  have hsplit : (∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s) +
      (∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s) = dafermosMass f ε uL uR u :=
    intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn
  have hIic_le : ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s ≤ dafermosMass f ε uL uR u := by
    linarith
  set θ := (∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s) / dafermosMass f ε uL uR u
  have hθ0 : 0 ≤ θ := div_nonneg hIic_nonneg hZpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hZpos).mpr hIic_le
  have hconv : dafermosMapFun f ε uL uR u ξ = (1 - θ) * uL + θ * uR := by
    dsimp [dafermosMapFun, θ]
    ring
  rw [hconv]
  exact ⟨by nlinarith [min_le_left uL uR, min_le_right uL uR],
    by nlinarith [le_max_left uL uR, le_max_right uL uR]⟩

private theorem hasDerivAt_dafermosMapFun {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    HasDerivAt (dafermosMapFun f ε uL uR u)
      (((uR - uL) / dafermosMass f ε uL uR u) * dafermosKernel f ε uL uR u ξ) ξ := by
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  have hker_cont : Continuous (dafermosKernel f ε uL uR u) :=
    continuous_dafermosKernel ε uL uR hf u
  have hsplit : ∀ x : ℝ, ∫ s in Set.Iic x, dafermosKernel f ε uL uR u s =
      (∫ s in Set.Iic (0 : ℝ), dafermosKernel f ε uL uR u s) +
        ∫ s in (0 : ℝ)..x, dafermosKernel f ε uL uR u s := by
    intro x
    have hsub := intervalIntegral.integral_Iic_sub_Iic (a := (0 : ℝ)) (b := x)
      hint.integrableOn hint.integrableOn
    linarith
  have hd_int : HasDerivAt (fun x ↦ ∫ s in Set.Iic x, dafermosKernel f ε uL uR u s)
      (dafermosKernel f ε uL uR u ξ) ξ := by
    have hd0 := ((hker_cont.integral_hasStrictDerivAt 0 ξ).hasDerivAt).const_add
      (∫ s in Set.Iic (0 : ℝ), dafermosKernel f ε uL uR u s)
    exact hd0.congr_of_eventuallyEq (Eventually.of_forall hsplit)
  have hd_mul := (hd_int.const_mul (uR - uL)).div_const (dafermosMass f ε uL uR u)
  have hfinal := hd_mul.const_add uL
  refine hfinal.congr_deriv ?_
  ring

private theorem continuous_dafermosMapFun {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) :
    Continuous (dafermosMapFun f ε uL uR u) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_dafermosMapFun ε uL uR hf hε u ξ).continuousAt

private noncomputable def dafermosMap (f : ℝ → ℝ) (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (dafermosMapFun f ε uL uR u)
    (continuous_dafermosMapFun ε uL uR hf hε u) (max |uL| |uR|) fun ξ ↦ by
      have hm := dafermosMapFun_mem_Icc ε uL uR hf hε u ξ
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -max |uL| |uR| ≤ min uL uR :=
          le_min (by linarith [neg_abs_le uL, le_max_left |uL| |uR|])
            (by linarith [neg_abs_le uR, le_max_right |uL| |uR|])
        exact h1.trans hm.1
      · have h2 : max uL uR ≤ max |uL| |uR| :=
          max_le (by linarith [le_abs_self uL, le_max_left |uL| |uR|])
            (by linarith [le_abs_self uR, le_max_right |uL| |uR|])
        exact hm.2.trans h2

@[simp]
private theorem dafermosMap_apply (f : ℝ → ℝ) (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    dafermosMap f ε uL uR hf hε u ξ = dafermosMapFun f ε uL uR u ξ :=
  rfl

/-! ### Continuity of the Schauder operator -/

private theorem tendsto_dafermosKernel_of_seq {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) {v : ℕ → ℝ →ᵇ ℝ} {u : ℝ →ᵇ ℝ}
    (hv : Tendsto v atTop (𝓝 u)) (ξ : ℝ) :
    Tendsto (fun n ↦ dafermosKernel f ε uL uR (v n) ξ) atTop
      (𝓝 (dafermosKernel f ε uL uR u ξ)) := by
  obtain ⟨B, _, hB⟩ := exists_deriv_bound_Icc hf uL uR
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  have hint_tend : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..ξ, dafermosIntegrand f ε uL uR (v n) s)
      atTop (𝓝 (∫ s in (0 : ℝ)..ξ, dafermosIntegrand f ε uL uR u s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ (B + |s|) / ε) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n ↦
        ((continuous_dafermosIntegrand hf (v n)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)
    · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun s _ ↦ ?_
      rw [Real.norm_eq_abs, dafermosIntegrand, abs_div, abs_of_pos hε]
      refine div_le_div_of_nonneg_right ?_ hε.le
      calc |deriv f (dafermosClamp uL uR (v n) s) - s|
          ≤ |deriv f (dafermosClamp uL uR (v n) s)| + |s| := abs_sub _ _
        _ ≤ B + |s| := add_le_add (hB _ (dafermosClamp_mem uL uR (v n) s)) le_rfl
    · exact (((continuous_const.add continuous_abs).div_const ε).intervalIntegrable 0 ξ)
    · refine Eventually.of_forall fun s _ ↦ ?_
      have heval : Tendsto (fun n ↦ v n s) atTop (𝓝 (u s)) :=
        (BoundedContinuousFunction.lipschitz_eval_const s).continuous.continuousAt.tendsto.comp hv
      have hcl : Tendsto (fun n ↦ dafermosClamp uL uR (v n) s) atTop
          (𝓝 (dafermosClamp uL uR u s)) :=
        (continuous_subtype_val.comp continuous_projIcc).continuousAt.tendsto.comp heval
      exact ((hf'.continuousAt.tendsto.comp hcl).sub tendsto_const_nhds).div_const ε
  exact (Real.continuous_exp.continuousAt.tendsto.comp hint_tend)

private theorem continuous_dafermosMap {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) :
    Continuous (dafermosMap f ε uL uR hf hε) := by
  refine continuous_iff_seqContinuous.mpr fun v u hv ↦ ?_
  obtain ⟨B, hB₀, hB⟩ := exists_deriv_bound_Icc hf uL uR
  set Zmin := 2 * Real.exp (-(B + 1) / ε)
  have hZmin_pos : 0 < Zmin := by positivity
  have hZ_ge : ∀ w : ℝ →ᵇ ℝ, Zmin ≤ dafermosMass f ε uL uR w :=
    fun w ↦ dafermosMass_ge hf hε hB₀ hB w
  have hint_u := integrable_dafermosKernel ε uL uR hf hε u
  have hint_v : ∀ n, Integrable (dafermosKernel f ε uL uR (v n)) :=
    fun n ↦ integrable_dafermosKernel ε uL uR hf hε (v n)
  let D : ℕ → ℝ → ℝ := fun n s ↦
    |dafermosKernel f ε uL uR (v n) s - dafermosKernel f ε uL uR u s|
  have hD_lim : Tendsto (fun n ↦ ∫ s : ℝ, D n s) atTop (𝓝 0) := by
    have hD_meas : ∀ n, AEStronglyMeasurable (D n) := fun n ↦
      ((continuous_dafermosKernel ε uL uR hf (v n)).sub
        (continuous_dafermosKernel ε uL uR hf u)).abs.aestronglyMeasurable
    have hD_bound : ∀ n, ∀ᵐ s ∂volume, ‖D n s‖ ≤ 2 * gaussianDom ε B s := by
      intro n
      refine Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc |dafermosKernel f ε uL uR (v n) s - dafermosKernel f ε uL uR u s|
          ≤ |dafermosKernel f ε uL uR (v n) s| + |dafermosKernel f ε uL uR u s| := abs_sub _ _
        _ = dafermosKernel f ε uL uR (v n) s + dafermosKernel f ε uL uR u s := by
            rw [abs_of_pos (dafermosKernel_pos f ε uL uR (v n) s),
              abs_of_pos (dafermosKernel_pos f ε uL uR u s)]
        _ ≤ gaussianDom ε B s + gaussianDom ε B s :=
            add_le_add (dafermosKernel_le_gaussianDom hf hε hB (v n) s)
              (dafermosKernel_le_gaussianDom hf hε hB u s)
        _ = 2 * gaussianDom ε B s := by ring
    have hD_pt : ∀ᵐ s ∂volume, Tendsto (fun n ↦ D n s) atTop (𝓝 0) := by
      refine Eventually.of_forall fun s ↦ ?_
      simpa [D, sub_self, abs_zero] using
        ((tendsto_dafermosKernel_of_seq ε uL uR hf hε hv s).sub
          (tendsto_const_nhds (x := dafermosKernel f ε uL uR u s))).abs
    simpa using tendsto_integral_of_dominated_convergence (fun s ↦ 2 * gaussianDom ε B s)
      hD_meas ((integrable_gaussianDom (B := B) hε).const_mul 2) hD_bound hD_pt
  set Zu := dafermosMass f ε uL uR u
  have hZu_pos : 0 < Zu := lt_of_lt_of_le hZmin_pos (hZ_ge u)
  set K : ℝ := |uR - uL| * (1 / Zmin + Zu / Zmin ^ 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have hdist : ∀ n, dist (dafermosMap f ε uL uR hf hε (v n))
      (dafermosMap f ε uL uR hf hε u) ≤ K * ∫ s : ℝ, D n s := by
    intro n
    have hD_int : Integrable (D n) := ((hint_v n).sub hint_u).abs
    have hDn_nonneg : 0 ≤ ∫ s : ℝ, D n s := integral_nonneg fun _ ↦ abs_nonneg _
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hK_nonneg hDn_nonneg)).2 fun ξ ↦ ?_
    rw [dafermosMap_apply, dafermosMap_apply, Real.dist_eq]
    set In := ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR (v n) s
    set I0 := ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s
    set Zn := dafermosMass f ε uL uR (v n)
    have hZn_ge : Zmin ≤ Zn := hZ_ge (v n)
    have hZu_ge : Zmin ≤ Zu := hZ_ge u
    have hZn_pos : 0 < Zn := lt_of_lt_of_le hZmin_pos hZn_ge
    have hI0_nonneg : 0 ≤ I0 :=
      setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
    have hI0_le : I0 ≤ Zu := by
      have hIoi : 0 ≤ ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
      have hsp := intervalIntegral.integral_Iic_add_Ioi hint_u.integrableOn
        hint_u.integrableOn (b := ξ)
      dsimp [Zu, I0, dafermosMass]
      linarith
    have hI_diff : |In - I0| ≤ ∫ s : ℝ, D n s := by
      have hsub : In - I0 =
          ∫ s in Set.Iic ξ, (dafermosKernel f ε uL uR (v n) s - dafermosKernel f ε uL uR u s) :=
        (integral_sub (hint_v n).integrableOn hint_u.integrableOn).symm
      rw [hsub]
      calc |∫ s in Set.Iic ξ, (dafermosKernel f ε uL uR (v n) s - dafermosKernel f ε uL uR u s)|
          ≤ ∫ s in Set.Iic ξ, D n s := abs_integral_le_integral_abs
        _ ≤ ∫ s : ℝ, D n s :=
            integral_mono_measure Measure.restrict_le_self
              (Eventually.of_forall fun _ ↦ abs_nonneg _) hD_int
    have hZ_diff : |Zu - Zn| ≤ ∫ s : ℝ, D n s := by
      rw [abs_sub_comm]
      have hsub : Zn - Zu =
          ∫ s : ℝ, (dafermosKernel f ε uL uR (v n) s - dafermosKernel f ε uL uR u s) :=
        (integral_sub (hint_v n) hint_u).symm
      rw [hsub]
      exact abs_integral_le_integral_abs
    have hquot : |In / Zn - I0 / Zu| ≤ (1 / Zmin + Zu / Zmin ^ 2) * ∫ s : ℝ, D n s := by
      have hid : In / Zn - I0 / Zu = (In - I0) / Zn + I0 * (Zu - Zn) / (Zn * Zu) := by
        field_simp [hZn_pos.ne', hZu_pos.ne']
        ring
      rw [hid]
      calc |(In - I0) / Zn + I0 * (Zu - Zn) / (Zn * Zu)|
          ≤ |(In - I0) / Zn| + |I0 * (Zu - Zn) / (Zn * Zu)| := abs_add_le _ _
        _ = |In - I0| / Zn + I0 * |Zu - Zn| / (Zn * Zu) := by
            rw [abs_div, abs_div, abs_mul, abs_of_pos hZn_pos, abs_of_nonneg hI0_nonneg,
              abs_of_pos (mul_pos hZn_pos hZu_pos)]
        _ ≤ (∫ s : ℝ, D n s) / Zmin + Zu * (∫ s : ℝ, D n s) / (Zmin * Zmin) := by
            refine add_le_add (div_le_div₀ hDn_nonneg hI_diff hZmin_pos hZn_ge)
              (div_le_div₀ (by positivity) (mul_le_mul hI0_le hZ_diff (abs_nonneg _) hZu_pos.le)
                (mul_pos hZmin_pos hZmin_pos) (mul_le_mul hZn_ge hZu_ge hZmin_pos.le hZn_pos.le))
        _ = (1 / Zmin + Zu / Zmin ^ 2) * ∫ s : ℝ, D n s := by ring
    have hdiff_eq : dafermosMapFun f ε uL uR (v n) ξ - dafermosMapFun f ε uL uR u ξ =
        (uR - uL) * (In / Zn - I0 / Zu) := by
      dsimp [dafermosMapFun, In, I0, Zn, Zu]
      ring
    rw [hdiff_eq, abs_mul]
    calc |uR - uL| * |In / Zn - I0 / Zu|
        ≤ |uR - uL| * ((1 / Zmin + Zu / Zmin ^ 2) * ∫ s : ℝ, D n s) :=
          mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
      _ = K * ∫ s : ℝ, D n s := by ring
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_)
  simpa using tendsto_const_nhds.mul hD_lim

/-! ### Compactness of `closure (T '' C)` via Arzelà–Ascoli on `[-1, 1]` -/

private noncomputable def compactLiftFun (f : ℝ → ℝ) (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ)
    (t : Set.Icc (-1 : ℝ) 1) : ℝ :=
  if t.1 = -1 then uL else if t.1 = 1 then uR else
    dafermosMap f ε uL uR hf hε u (t.1 / (1 - |t.1|))

private theorem dist_dafermosMap_le_lip {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) (ξ₁ ξ₂ : ℝ) :
    dist (dafermosMap f ε uL uR hf hε u ξ₁) (dafermosMap f ε uL uR hf hε u ξ₂) ≤
      (|uR - uL| / (2 * Real.exp (-(B + 1) / ε)) * Real.exp (B ^ 2 / ε)) * |ξ₁ - ξ₂| := by
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  set Zmin := 2 * Real.exp (-(B + 1) / ε)
  have hZmin_pos : 0 < Zmin := by positivity
  have hZ_ge : Zmin ≤ dafermosMass f ε uL uR u := dafermosMass_ge hf hε hB₀ hB u
  have hZ_pos : 0 < dafermosMass f ε uL uR u := lt_of_lt_of_le hZmin_pos hZ_ge
  rw [Real.dist_eq, dafermosMap_apply, dafermosMap_apply]
  have hdiff : dafermosMapFun f ε uL uR u ξ₁ - dafermosMapFun f ε uL uR u ξ₂ =
      ((uR - uL) / dafermosMass f ε uL uR u) *
        ∫ s in ξ₂..ξ₁, dafermosKernel f ε uL uR u s := by
    have hint_sub := intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn
      (a := ξ₂) (b := ξ₁)
    dsimp [dafermosMapFun]
    rw [← hint_sub]
    ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hZ_pos]
  have hker_le : ∀ s ∈ Set.uIoc ξ₂ ξ₁, ‖dafermosKernel f ε uL uR u s‖ ≤ Real.exp (B ^ 2 / ε) := by
    intro s _
    rw [Real.norm_of_nonneg (dafermosKernel_pos f ε uL uR u s).le]
    have hg := dafermosKernel_le_gaussianDom hf hε hB u s
    have hexp1 : Real.exp (-(1 / (4 * ε)) * s ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg s)
    calc dafermosKernel f ε uL uR u s
        ≤ gaussianDom ε B s := hg
      _ = Real.exp (B ^ 2 / ε) * Real.exp (-(1 / (4 * ε)) * s ^ 2) := rfl
      _ ≤ Real.exp (B ^ 2 / ε) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
      _ = Real.exp (B ^ 2 / ε) := mul_one _
  have hint_le : |∫ s in ξ₂..ξ₁, dafermosKernel f ε uL uR u s| ≤
      Real.exp (B ^ 2 / ε) * |ξ₁ - ξ₂| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hker_le
  calc |uR - uL| / dafermosMass f ε uL uR u * |∫ s in ξ₂..ξ₁, dafermosKernel f ε uL uR u s|
      ≤ (|uR - uL| / Zmin) * (Real.exp (B ^ 2 / ε) * |ξ₁ - ξ₂|) :=
        mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hZmin_pos hZ_ge)
          hint_le (abs_nonneg _) (div_nonneg (abs_nonneg _) hZmin_pos.le)
    _ = (|uR - uL| / Zmin * Real.exp (B ^ 2 / ε)) * |ξ₁ - ξ₂| := by ring

private theorem dist_dafermosMap_sub_uL_le {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    dist uL (dafermosMap f ε uL uR hf hε u ξ) ≤
      (|uR - uL| / (2 * Real.exp (-(B + 1) / ε))) *
        ∫ s in Set.Iic ξ, gaussianDom ε B s := by
  set Zmin := 2 * Real.exp (-(B + 1) / ε)
  have hZmin_pos : 0 < Zmin := by positivity
  have hZ_ge : Zmin ≤ dafermosMass f ε uL uR u := dafermosMass_ge hf hε hB₀ hB u
  have hZ_pos : 0 < dafermosMass f ε uL uR u := lt_of_lt_of_le hZmin_pos hZ_ge
  rw [Real.dist_eq, dafermosMap_apply]
  have hdiff : uL - dafermosMapFun f ε uL uR u ξ =
      -((uR - uL) / dafermosMass f ε uL uR u) *
        ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s := by
    dsimp [dafermosMapFun]
    ring
  rw [hdiff, abs_mul, abs_neg, abs_div, abs_of_pos hZ_pos]
  have hIic_nonneg : 0 ≤ ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
  have hIic_le : ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s ≤
      ∫ s in Set.Iic ξ, gaussianDom ε B s := by
    refine setIntegral_mono_on (integrable_dafermosKernel ε uL uR hf hε u).integrableOn
      (integrable_gaussianDom (B := B) hε).integrableOn measurableSet_Iic fun s _ ↦ ?_
    exact dafermosKernel_le_gaussianDom hf hε hB u s
  rw [abs_of_nonneg hIic_nonneg]
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hZmin_pos hZ_ge)
    hIic_le hIic_nonneg (div_nonneg (abs_nonneg _) hZmin_pos.le)

private theorem dist_dafermosMap_sub_uR_le {f : ℝ → ℝ} {ε uL uR B : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (hB₀ : 0 ≤ B)
    (hB : ∀ y ∈ Set.Icc (min uL uR) (max uL uR), |deriv f y| ≤ B)
    (u : ℝ →ᵇ ℝ) (ξ : ℝ) :
    dist uR (dafermosMap f ε uL uR hf hε u ξ) ≤
      (|uR - uL| / (2 * Real.exp (-(B + 1) / ε))) *
        ∫ s in Set.Ioi ξ, gaussianDom ε B s := by
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  set Zmin := 2 * Real.exp (-(B + 1) / ε)
  have hZmin_pos : 0 < Zmin := by positivity
  have hZ_ge : Zmin ≤ dafermosMass f ε uL uR u := dafermosMass_ge hf hε hB₀ hB u
  have hZ_pos : 0 < dafermosMass f ε uL uR u := lt_of_lt_of_le hZmin_pos hZ_ge
  rw [Real.dist_eq, dafermosMap_apply]
  have hsplit := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn
    hint.integrableOn (b := ξ)
  have hdiff : uR - dafermosMapFun f ε uL uR u ξ =
      ((uR - uL) / dafermosMass f ε uL uR u) *
        ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s := by
    have hIic : ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s =
        dafermosMass f ε uL uR u - ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s := by
      dsimp [dafermosMass]
      linarith
    dsimp [dafermosMapFun]
    rw [hIic]
    field_simp [hZ_pos.ne']
    ring
  rw [hdiff, abs_mul, abs_div, abs_of_pos hZ_pos]
  have hIoi_nonneg : 0 ≤ ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  have hIoi_le : ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s ≤
      ∫ s in Set.Ioi ξ, gaussianDom ε B s := by
    refine setIntegral_mono_on hint.integrableOn
      (integrable_gaussianDom (B := B) hε).integrableOn measurableSet_Ioi fun s _ ↦ ?_
    exact dafermosKernel_le_gaussianDom hf hε hB u s
  rw [abs_of_nonneg hIoi_nonneg]
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hZmin_pos hZ_ge)
    hIoi_le hIoi_nonneg (div_nonneg (abs_nonneg _) hZmin_pos.le)

private theorem equicontinuous_compactLiftFun {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) :
    Equicontinuous (fun u : ℝ →ᵇ ℝ ↦ compactLiftFun f ε uL uR hf hε u) := by
  obtain ⟨B, hB₀, hB⟩ := exists_deriv_bound_Icc hf uL uR
  set Zmin := 2 * Real.exp (-(B + 1) / ε)
  have hZmin_pos : 0 < Zmin := by positivity
  intro t₀
  rw [Metric.equicontinuousAt_iff_right]
  intro η hη
  by_cases hm1 : t₀.1 = -1
  · have hlim0 : Tendsto (fun ξ : ℝ ↦ ∫ s in Set.Iic ξ, gaussianDom ε B s) atBot (𝓝 0) :=
      tendsto_integral_Iic_zero (f := gaussianDom ε B) (μ := volume) tendsto_id
    have hlim : Tendsto (fun ξ : ℝ ↦ (|uR - uL| / Zmin) * ∫ s in Set.Iic ξ, gaussianDom ε B s)
        atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |uR - uL| / Zmin)).mul hlim0
    obtain ⟨R, hR⟩ := eventually_atBot.mp (hlim.eventually (gt_mem_nhds hη))
    set M : ℝ := max (-R) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hm1_lt : (-1 : ℝ) < -M / (1 + M) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hnhds : {t : Set.Icc (-1 : ℝ) 1 | t.1 < -M / (1 + M)} ∈ 𝓝 t₀ :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (by simpa [hm1] using hm1_lt)
    filter_upwards [hnhds] with t ht u
    have hlift0 : compactLiftFun f ε uL uR hf hε u t₀ = uL := by simp [compactLiftFun, hm1]
    rw [hlift0]
    by_cases ht1 : t.1 = -1
    · simp [compactLiftFun, ht1, hη]
    · have ht_gt : -1 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht1)
      have ht_neg : t.1 < 0 := lt_of_lt_of_le ht (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity))
      have ht_ne1 : t.1 ≠ 1 := by linarith
      have h1mt : 1 - |t.1| = 1 + t.1 := by rw [abs_of_neg ht_neg]; ring
      have h1pt_pos : 0 < 1 + t.1 := by linarith
      have hpsi_lt : t.1 / (1 - |t.1|) < -M := by
        rw [h1mt, div_lt_iff₀ h1pt_pos]
        have hlt1 : t.1 * (1 + M) < -M := (lt_div_iff₀ (by positivity : 0 < 1 + M)).mp ht
        linarith
      have hpsi_leR : t.1 / (1 - |t.1|) ≤ R := hpsi_lt.le.trans (by linarith [le_max_left (-R) 1])
      have hlift_t : compactLiftFun f ε uL uR hf hε u t =
          dafermosMap f ε uL uR hf hε u (t.1 / (1 - |t.1|)) := by
        simp [compactLiftFun, ht1, ht_ne1]
      rw [hlift_t]
      exact (dist_dafermosMap_sub_uL_le hf hε hB₀ hB u (t.1 / (1 - |t.1|))).trans_lt
        (hR _ hpsi_leR)
  · by_cases hp1 : t₀.1 = 1
    · have hlim0 : Tendsto (fun ξ : ℝ ↦ ∫ s in Set.Ioi ξ, gaussianDom ε B s) atTop (𝓝 0) :=
        tendsto_integral_Ioi_zero (f := gaussianDom ε B) (μ := volume) tendsto_id
      have hlim : Tendsto (fun ξ : ℝ ↦ (|uR - uL| / Zmin) * ∫ s in Set.Ioi ξ, gaussianDom ε B s)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := |uR - uL| / Zmin)).mul hlim0
      obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
      set M : ℝ := max R 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hp1_gt : M / (1 + M) < (1 : ℝ) := by
        rw [div_lt_one (by positivity)]
        linarith
      have hnhds : {t : Set.Icc (-1 : ℝ) 1 | M / (1 + M) < t.1} ∈ 𝓝 t₀ :=
        (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds (by simpa [hp1] using hp1_gt)
      filter_upwards [hnhds] with t ht u
      have hlift0 : compactLiftFun f ε uL uR hf hε u t₀ = uR := by
        simp [compactLiftFun, hp1, show (1 : ℝ) ≠ -1 by norm_num]
      rw [hlift0]
      by_cases ht1 : t.1 = 1
      · have hlift_t : compactLiftFun f ε uL uR hf hε u t = uR := by
          simp [compactLiftFun, ht1, show (1 : ℝ) ≠ -1 by norm_num]
        rw [hlift_t, dist_self]
        exact hη
      · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
        have ht_pos : 0 < t.1 := lt_of_le_of_lt (div_nonneg hM_pos.le (by positivity)) ht
        have ht_nem1 : t.1 ≠ -1 := by linarith
        have h1mt : 1 - |t.1| = 1 - t.1 := by rw [abs_of_pos ht_pos]
        have h1mt_pos : 0 < 1 - t.1 := by linarith
        have hpsi_gt : M < t.1 / (1 - |t.1|) := by
          rw [h1mt, lt_div_iff₀ h1mt_pos]
          have hgt1 : M < t.1 * (1 + M) := (div_lt_iff₀ (by positivity : 0 < 1 + M)).mp ht
          linarith
        have hpsi_geR : R ≤ t.1 / (1 - |t.1|) :=
          (le_max_left R 1).trans hpsi_gt.le
        have hlift_t : compactLiftFun f ε uL uR hf hε u t =
            dafermosMap f ε uL uR hf hε u (t.1 / (1 - |t.1|)) := by
          simp [compactLiftFun, ht_nem1, ht1]
        rw [hlift_t]
        exact (dist_dafermosMap_sub_uR_le hf hε hB₀ hB u (t.1 / (1 - |t.1|))).trans_lt
          (hR _ hpsi_geR)
    · have ht₀_Ioo : t₀.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t₀.2.1 (Ne.symm hm1), lt_of_le_of_ne t₀.2.2 hp1⟩
      have hnhds_Ioo : {t : Set.Icc (-1 : ℝ) 1 | t.1 ∈ Set.Ioo (-1 : ℝ) 1} ∈ 𝓝 t₀ :=
        (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ht₀_Ioo
      let psi : Set.Icc (-1 : ℝ) 1 → ℝ := fun t ↦ t.1 / (1 - |t.1|)
      have hpsi_cont : ContinuousAt psi t₀ := by
        refine continuous_subtype_val.continuousAt.div
          (continuous_const.sub (continuous_abs.comp continuous_subtype_val)).continuousAt ?_
        have habs : |t₀.1| < 1 := abs_lt.mpr ht₀_Ioo
        linarith
      set L : ℝ := |uR - uL| / Zmin * Real.exp (B ^ 2 / ε)
      have hL_nonneg : 0 ≤ L := by positivity
      have hlim_mod : Tendsto (fun t : Set.Icc (-1 : ℝ) 1 ↦ L * |psi t₀ - psi t|)
          (𝓝 t₀) (𝓝 0) := by
        simpa [sub_self, abs_zero, mul_zero] using
          (tendsto_const_nhds (x := L)).mul
            ((tendsto_const_nhds (x := psi t₀)).sub hpsi_cont.tendsto).abs
      filter_upwards [hnhds_Ioo, hlim_mod.eventually (gt_mem_nhds hη)] with t ht hmod u
      have ht_nem1 : t.1 ≠ -1 := ne_of_gt ht.1
      have ht_ne1 : t.1 ≠ 1 := ne_of_lt ht.2
      have hlift0 : compactLiftFun f ε uL uR hf hε u t₀ =
          dafermosMap f ε uL uR hf hε u (psi t₀) := by
        simp [compactLiftFun, hm1, hp1, psi]
      have hlift_t : compactLiftFun f ε uL uR hf hε u t =
          dafermosMap f ε uL uR hf hε u (psi t) := by
        simp [compactLiftFun, ht_nem1, ht_ne1, psi]
      rw [hlift0, hlift_t]
      exact (dist_dafermosMap_le_lip hf hε hB₀ hB u (psi t₀) (psi t)).trans_lt hmod

private noncomputable def compactLiftBC (f : ℝ → ℝ) (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) :
    Set.Icc (-1 : ℝ) 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨compactLiftFun f ε uL uR hf hε u,
      continuous_iff_continuousAt.mpr fun t₀ ↦
        (equicontinuous_compactLiftFun ε uL uR hf hε t₀).continuousAt u⟩

private theorem compactLiftBC_mem_Icc {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) (t : Set.Icc (-1 : ℝ) 1) :
    compactLiftBC f ε uL uR hf hε u t ∈ Set.Icc (min uL uR) (max uL uR) := by
  change compactLiftFun f ε uL uR hf hε u t ∈ Set.Icc (min uL uR) (max uL uR)
  dsimp [compactLiftFun]
  split_ifs
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · exact dafermosMapFun_mem_Icc ε uL uR hf hε u _

private noncomputable def compactEmbed : C(ℝ, Set.Icc (-1 : ℝ) 1) where
  toFun ξ := ⟨ξ / (1 + |ξ|), by
    have hpos : 0 < 1 + |ξ| := by positivity
    rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith [neg_abs_le ξ, le_abs_self ξ]⟩
  continuous_toFun :=
    (continuous_id.div (continuous_const.add continuous_abs) fun ξ ↦
      (by positivity : (0 : ℝ) < 1 + |ξ|).ne').subtype_mk fun ξ ↦ by
        dsimp
        have hpos : 0 < 1 + |ξ| := by positivity
        rw [Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
        constructor <;> linarith [neg_abs_le ξ, le_abs_self ξ]

private theorem compactLiftBC_comp_compactEmbed {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (u : ℝ →ᵇ ℝ) :
    (compactLiftBC f ε uL uR hf hε u).compContinuous compactEmbed =
      dafermosMap f ε uL uR hf hε u := by
  ext ξ
  change compactLiftFun f ε uL uR hf hε u (compactEmbed ξ) = dafermosMap f ε uL uR hf hε u ξ
  have hcoe : (compactEmbed ξ : ℝ) = ξ / (1 + |ξ|) := rfl
  have hpos : 0 < 1 + |ξ| := by positivity
  have habs_lt : |ξ / (1 + |ξ|)| < 1 := by
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
    linarith
  have hnem1 : (compactEmbed ξ : ℝ) ≠ -1 := by
    intro h
    have : |(compactEmbed ξ : ℝ)| = 1 := by simp [h]
    rw [hcoe] at this
    linarith
  have hne1 : (compactEmbed ξ : ℝ) ≠ 1 := by
    intro h
    have : |(compactEmbed ξ : ℝ)| = 1 := by simp [h]
    rw [hcoe] at this
    linarith
  have hinv : (compactEmbed ξ : ℝ) / (1 - |(compactEmbed ξ : ℝ)|) = ξ := by
    rw [hcoe, abs_div, abs_of_pos hpos]
    field_simp [hpos.ne']
    ring
  simp [compactLiftFun, hnem1, hne1, hinv]

private theorem isCompact_closure_image_dafermosMap {f : ℝ → ℝ} (ε uL uR : ℝ)
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) (C : Set (ℝ →ᵇ ℝ)) :
    IsCompact (closure (dafermosMap f ε uL uR hf hε '' C)) := by
  let A : Set (Set.Icc (-1 : ℝ) 1 →ᵇ ℝ) :=
    Set.range (fun u : C ↦ compactLiftBC f ε uL uR hf hε u.1)
  have hA_eq : Equicontinuous ((↑) : A → Set.Icc (-1 : ℝ) 1 → ℝ) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro η hη
    have heq := (Metric.equicontinuousAt_iff_right.mp
      (equicontinuous_compactLiftFun ε uL uR hf hε t₀)) η hη
    filter_upwards [heq] with t ht g
    obtain ⟨u, hu⟩ := g.2
    rw [← hu]
    exact ht u.1
  have hA_compact : IsCompact (closure A) := by
    have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (min uL uR) (max uL uR))
      isCompact_Icc A (fun g t hg ↦ ?_) hA_eq
    obtain ⟨u, rfl⟩ := hg
    exact compactLiftBC_mem_Icc ε uL uR hf hε u.1 t
  let Φ : (Set.Icc (-1 : ℝ) 1 →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun g ↦ g.compContinuous compactEmbed
  have hΦ_cont : Continuous Φ := BoundedContinuousFunction.continuous_compContinuous compactEmbed
  have hK_compact : IsCompact (Φ '' closure A) := hA_compact.image hΦ_cont
  have hsub : dafermosMap f ε uL uR hf hε '' C ⊆ Φ '' closure A := by
    rintro _ ⟨u, huC, rfl⟩
    refine ⟨compactLiftBC f ε uL uR hf hε u, subset_closure ⟨⟨u, huC⟩, rfl⟩, ?_⟩
    exact compactLiftBC_comp_compactEmbed ε uL uR hf hε u
  exact hK_compact.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hK_compact.isClosed)

/-! ### Main existence and uniqueness theorems (Theorem `\ref{thmMain}`) -/

/-- Existence of a classical `C^2` self-similar Dafermos viscous wave fan profile for any
flux `f ∈ C^1(ℝ)`, viscosity `ε > 0`, and far-field states `uL, uR : ℝ`. -/
theorem exists_isDafermosProfile {f : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, IsDafermosProfile f ε uL uR u := by
  let C : Set (ℝ →ᵇ ℝ) := {u | ∀ ξ : ℝ, u ξ ∈ Set.Icc (min uL uR) (max uL uR)}
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ ξ : ℝ, (fun u : ℝ →ᵇ ℝ ↦ u ξ) ⁻¹' Set.Icc (min uL uR) (max uL uR) := by
      ext u
      simp [C]
    rw [heq]
    exact isClosed_iInter fun ξ ↦
      isClosed_Icc.preimage (BoundedContinuousFunction.lipschitz_eval_const ξ).continuous
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab ξ
    exact convex_Icc (min uL uR) (max uL uR) (hu ξ) (hv ξ) ha hb hab
  have hC_ne : C.Nonempty :=
    ⟨BoundedContinuousFunction.const ℝ uL, fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
  let T := dafermosMap f ε uL uR hf hε
  have hT_cont : ContinuousOn T C := (continuous_dafermosMap ε uL uR hf hε).continuousOn
  have hT_maps : MapsTo T C C :=
    fun u _ ξ ↦ dafermosMapFun_mem_Icc ε uL uR hf hε u ξ
  have hT_compact : IsCompact (closure (T '' C)) :=
    isCompact_closure_image_dafermosMap ε uL uR hf hε C
  obtain ⟨u, huC, huFix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hC_closed hC_conv hC_ne hT_cont hT_maps hT_compact
  have hu_eq : ∀ ξ : ℝ, (u : ℝ → ℝ) ξ = dafermosMapFun f ε uL uR u ξ := fun ξ ↦ by
    have h := DFunLike.congr_fun huFix.eq ξ
    simpa [T, dafermosMap_apply] using h.symm
  have hint := integrable_dafermosKernel ε uL uR hf hε u
  have hZpos : 0 < dafermosMass f ε uL uR u := dafermosMass_pos ε uL uR hf hε u
  let c : ℝ := (uR - uL) / dafermosMass f ε uL uR u
  have hdu : ∀ ξ : ℝ, HasDerivAt (u : ℝ → ℝ) (c * dafermosKernel f ε uL uR u ξ) ξ := fun ξ ↦
    (hasDerivAt_dafermosMapFun ε uL uR hf hε u ξ).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (hu_eq x))
  have hu_diff : Differentiable ℝ (u : ℝ → ℝ) := fun ξ ↦ (hdu ξ).differentiableAt
  have hderiv_eq : deriv (u : ℝ → ℝ) = fun ξ ↦ c * dafermosKernel f ε uL uR u ξ :=
    funext fun ξ ↦ (hdu ξ).deriv
  have hddu : ∀ ξ : ℝ, HasDerivAt (deriv (u : ℝ → ℝ))
      (c * (dafermosIntegrand f ε uL uR u ξ * dafermosKernel f ε uL uR u ξ)) ξ := by
    intro ξ
    rw [hderiv_eq]
    exact (hasDerivAt_dafermosKernel ε uL uR hf u ξ).const_mul c
  have hdu_diff : Differentiable ℝ (deriv (u : ℝ → ℝ)) := fun ξ ↦ (hddu ξ).differentiableAt
  have hdderiv_eq : deriv (deriv (u : ℝ → ℝ)) =
      fun ξ ↦ c * (dafermosIntegrand f ε uL uR u ξ * dafermosKernel f ε uL uR u ξ) :=
    funext fun ξ ↦ (hddu ξ).deriv
  have hc2 : ContDiff ℝ 2 (u : ℝ → ℝ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hu_diff, fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨hdu_diff, ?_⟩
    rw [hdderiv_eq]
    exact continuous_const.mul
      ((continuous_dafermosIntegrand hf u).mul (continuous_dafermosKernel ε uL uR hf u))
  have hode : ∀ ξ : ℝ, ε * iteratedDeriv 2 (u : ℝ → ℝ) ξ =
      (deriv f (u ξ) - ξ) * deriv (u : ℝ → ℝ) ξ := by
    intro ξ
    have h2 : iteratedDeriv 2 (u : ℝ → ℝ) ξ = deriv (deriv (u : ℝ → ℝ)) ξ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hclamp : dafermosClamp uL uR u ξ = u ξ := dafermosClamp_eq_of_mem huC ξ
    rw [h2, hdderiv_eq, hderiv_eq]
    dsimp only [dafermosIntegrand]
    rw [hclamp]
    field_simp [hε.ne']
  have hbot : Tendsto (u : ℝ → ℝ) atBot (𝓝 uL) := by
    have hlim : Tendsto (fun ξ ↦ ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s) atBot (𝓝 0) :=
      tendsto_integral_Iic_zero tendsto_id
    have hlim' : Tendsto (fun ξ ↦ uL + c * ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s)
        atBot (𝓝 uL) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)
    refine hlim'.congr fun ξ ↦ ?_
    rw [hu_eq ξ]
    dsimp [dafermosMapFun, c]
    ring
  have htop : Tendsto (u : ℝ → ℝ) atTop (𝓝 uR) := by
    have hlim0 : Tendsto (fun ξ ↦ ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s) atTop (𝓝 0) :=
      tendsto_integral_Ioi_zero tendsto_id
    have hsplit : ∀ ξ : ℝ, ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s =
        dafermosMass f ε uL uR u - ∫ s in Set.Ioi ξ, dafermosKernel f ε uL uR u s := by
      intro ξ
      have hsp := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn
        hint.integrableOn (b := ξ)
      dsimp [dafermosMass]
      linarith
    have hlimIic : Tendsto (fun ξ ↦ ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s)
        atTop (𝓝 (dafermosMass f ε uL uR u)) := by
      simpa [hsplit] using tendsto_const_nhds.sub hlim0
    have hlim' : Tendsto (fun ξ ↦ uL + c * ∫ s in Set.Iic ξ, dafermosKernel f ε uL uR u s)
        atTop (𝓝 (uL + c * dafermosMass f ε uL uR u)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlimIic)
    have hval : uL + c * dafermosMass f ε uL uR u = uR := by
      dsimp [c]
      field_simp [hZpos.ne']
      ring
    rw [hval] at hlim'
    refine hlim'.congr fun ξ ↦ ?_
    rw [hu_eq ξ]
    dsimp [dafermosMapFun, c]
    ring
  exact ⟨u, hc2, hode, hbot, htop⟩

/-- Existence and uniqueness of a classical `C^2` self-similar Dafermos viscous wave fan profile
for any flux `f ∈ C^1(ℝ)`, viscosity `ε > 0`, and far-field states `uL, uR : ℝ`. -/
theorem existsUnique_isDafermosProfile {f : ℝ → ℝ} {ε uL uR : ℝ}
    (hf : ContDiff ℝ 1 f) (hε : 0 < ε) :
    ∃! u : ℝ → ℝ, IsDafermosProfile f ε uL uR u := by
  obtain ⟨u, hu⟩ := exists_isDafermosProfile hf hε
  exact ⟨u, hu, fun _ hv ↦ eq_of_isDafermosProfile hf hε hv hu⟩

/-- Existence of a classical `C^2` Dafermos viscous wave fan profile for the inviscid Burgers
flux `f(u) = u^2 / 2` and any `ε > 0`, `uL, uR : ℝ`. -/
theorem exists_isBurgersDafermosProfile {ε uL uR : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u := by
  have hf : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  obtain ⟨u, hu⟩ := exists_isDafermosProfile hf hε
  exact ⟨u, (isBurgersDafermosProfile_iff ε uL uR u).mpr hu⟩

/-- Existence and uniqueness of a classical `C^2` Dafermos viscous wave fan profile for the
inviscid Burgers flux `f(u) = u^2 / 2` and any `ε > 0`, `uL, uR : ℝ`. -/
theorem existsUnique_isBurgersDafermosProfile {ε uL uR : ℝ} (hε : 0 < ε) :
    ∃! u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u := by
  have hf : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  obtain ⟨u, hu, huniq⟩ := existsUnique_isDafermosProfile hf hε
  exact ⟨u, (isBurgersDafermosProfile_iff ε uL uR u).mpr hu,
    fun v hv ↦ huniq v ((isBurgersDafermosProfile_iff ε uL uR v).mp hv)⟩

end Papers.arxiv_2303_06713
