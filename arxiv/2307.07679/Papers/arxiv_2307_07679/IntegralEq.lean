module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.Equations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Nonlinear Integral Equation and Schauder Fixed-Point Solver for Matching Pursuit

This file formalizes the nonlinear integral equation and Schauder fixed-point existence theory for
Klusowski and Siegel's sharp lower bound for matching pursuit (`arXiv:2307.07679v3`), under
standard Lean axioms:
1. `integralEqLHS`, `integralOpTG`, `integralOpTGMod`, `integralIter`, and `rGConst`.
2. `mem_Icc_of_scaled`, `integralIter_lipschitz_and_bounds`, and
   `sub_super_of_integralIter_three_pos` for the monotone modified iteration `f_k`.
3. `schauder_integralEq_solution`: under `rGConst τ G < 1` and ordered sub/supersolutions
   `0 ≤ g₁ ≤ g₂ ≤ G`, `integralEqLHS τ f a = G a` admits a `C¹` solution `f` on `[τ, 1]`.

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `differential-integral-equation` (line 1211): `integralEqLHS`.
* `schauder-lemma` (lines 1215–1263): `rGConst`, `integralOpTG`, `schauder_integralEq_solution`.
* `definition-of-rg` and `f_3 > 0` (lines 1218, 1270–1276): `integralOpTGMod`, `integralIter`,
  `integralIter_lipschitz_and_bounds`, `sub_super_of_integralIter_three_pos`.
-/

public section

open Filter Topology MeasureTheory Set Metric
open scoped NNReal

namespace Papers.arxiv_2307_07679

/-! ### 1. Integral Operators, Modified Iterates, and `R_G` Constant -/

/-- Left-hand side `f(a) + a⁻¹ ∫_{x ∈ τ..a} f(x) f(a⁻¹ x)` of the nonlinear integral equation. -/
noncomputable def integralEqLHS (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  f a + a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x)

/-- Definitional equation for `integralEqLHS`. -/
theorem integralEqLHS_def (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    integralEqLHS τ f a = f a + a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x) := by unfold integralEqLHS; rfl

/-- Fixed-point operator `T_G(f)(a) = G(a) - a⁻¹ ∫_{x ∈ τ..a} f(x) f(a⁻¹ x)` on `[τ, 1]`. -/
noncomputable def integralOpTG (τ : ℝ) (G f : ℝ → ℝ) (a : ℝ) : ℝ :=
  G a - a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x)

/-- Definitional equation for `integralOpTG`. -/
theorem integralOpTG_def (τ : ℝ) (G f : ℝ → ℝ) (a : ℝ) :
    integralOpTG τ G f a = G a - a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x) := by unfold integralOpTG; rfl

/-- Nonnegative truncated operator `\tilde{T}_G(f)(a) = max(0, T_G(f)(a))`. -/
noncomputable def integralOpTGMod (τ : ℝ) (G f : ℝ → ℝ) (a : ℝ) : ℝ := max 0 (integralOpTG τ G f a)

/-- Definitional equation for `integralOpTGMod`. -/
theorem integralOpTGMod_def (τ : ℝ) (G f : ℝ → ℝ) (a : ℝ) :
    integralOpTGMod τ G f a = max 0 (integralOpTG τ G f a) := by unfold integralOpTGMod; rfl

/-- Iterates `f_k` of `integralOpTGMod τ G` starting at `f_0 = G`. -/
noncomputable def integralIter (τ : ℝ) (G : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => G
  | k + 1 => integralOpTGMod τ G (integralIter τ G k)

/-- Zero-th iterate of `integralIter`. -/
@[simp] theorem integralIter_zero (τ : ℝ) (G : ℝ → ℝ) : integralIter τ G 0 = G := by
  unfold integralIter; rfl

/-- Successor iterate of `integralIter`. -/
theorem integralIter_succ (τ : ℝ) (G : ℝ → ℝ) (k : ℕ) :
    integralIter τ G (k + 1) = integralOpTGMod τ G (integralIter τ G k) := by
  conv_lhs => unfold integralIter

/-- Contraction constant `R_G = sup_{a ∈ [τ, 1]} a⁻² ∫_{x ∈ τ..a} G(a⁻¹ x) dx`. -/
noncomputable def rGConst (τ : ℝ) (G : ℝ → ℝ) : ℝ :=
  sSup ((fun a : ℝ ↦ a⁻¹ ^ 2 * ∫ x in τ..a, G (a⁻¹ * x)) '' Icc τ 1)

/-- Definitional equation for `rGConst`. -/
theorem rGConst_def (τ : ℝ) (G : ℝ → ℝ) :
    rGConst τ G = sSup ((fun a : ℝ ↦ a⁻¹ ^ 2 * ∫ x in τ..a, G (a⁻¹ * x)) '' Icc τ 1) := by
  unfold rGConst; rfl

/-- Fixed-point characterization: `integralOpTG τ G f a = f a ↔ integralEqLHS τ f a = G a`. -/
theorem integralOpTG_eq_self_iff {τ : ℝ} {G f : ℝ → ℝ} {a : ℝ} :
    integralOpTG τ G f a = f a ↔ integralEqLHS τ f a = G a := by
  rw [integralOpTG_def, integralEqLHS_def]; constructor <;> intro h <;> linarith

/-- Scaling invariance of `[τ, 1]`: if `0 < τ`, `a ∈ [τ, 1]`, and `x ∈ [τ, a]`, then `x ∈ [τ, 1]`
and `a⁻¹ * x ∈ [τ, 1]`. -/
theorem mem_Icc_of_scaled {τ a x : ℝ} (hτ0 : 0 < τ) (ha : a ∈ Icc τ 1) (hx : x ∈ Icc τ a) :
    x ∈ Icc τ 1 ∧ a⁻¹ * x ∈ Icc τ 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  exact ⟨⟨hx.1, hx.2.trans ha.2⟩,
    ⟨(by ring : τ = 1⁻¹ * τ).trans_le (mul_le_mul (inv_anti₀ ha0 ha.2) hx.1 hτ0.le (by positivity)),
     (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq (inv_mul_cancel₀ ha0.ne')⟩⟩

private theorem intervalIntegrable_scaled_prod {τ a : ℝ} (hτ0 : 0 < τ) (ha : a ∈ Icc τ 1)
    {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc τ 1)) (hh : ContinuousOn h (Icc τ 1)) :
    IntervalIntegrable (fun x ↦ g x * h (a⁻¹ * x)) volume τ a := by
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ha.1]
  exact (hg.mono (Icc_subset_Icc_right ha.2)).mul
    (hh.comp (continuousOn_const.mul continuousOn_id) fun x hx ↦ (mem_Icc_of_scaled hτ0 ha hx).2)

private theorem integral_scaled_conv (τ : ℝ) {a : ℝ} (ha0 : 0 < a) (f h : ℝ → ℝ) :
    a⁻¹ * ∫ x in τ..a, f x * h (a⁻¹ * x) = ∫ u in (τ / a)..1, f (a * u) * h u := by
  have key := intervalIntegral.integral_comp_mul_left (a := τ / a) (b := 1)
    (fun x ↦ f x * h (a⁻¹ * x)) ha0.ne'
  simp only [smul_eq_mul, mul_div_cancel₀ _ ha0.ne', mul_one, inv_mul_cancel_left₀ ha0.ne'] at key
  exact key.symm

private theorem integralOpTG_anti_on {τ : ℝ} {G f₁ f₂ : ℝ → ℝ} (hτ0 : 0 < τ)
    (hf₁c : ContinuousOn f₁ (Icc τ 1)) (hf₂c : ContinuousOn f₂ (Icc τ 1))
    (h0 : ∀ x ∈ Icc τ 1, 0 ≤ f₁ x) (hle : ∀ x ∈ Icc τ 1, f₁ x ≤ f₂ x)
    {a : ℝ} (ha : a ∈ Icc τ 1) : integralOpTG τ G f₂ a ≤ integralOpTG τ G f₁ a := by
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  rw [integralOpTG_def, integralOpTG_def]
  suffices h : ∫ x in τ..a, f₁ x * f₁ (a⁻¹ * x) ≤ ∫ x in τ..a, f₂ x * f₂ (a⁻¹ * x) by
    linarith [mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha0.le)]
  refine intervalIntegral.integral_mono_on ha.1 (intervalIntegrable_scaled_prod hτ0 ha hf₁c hf₁c)
    (intervalIntegrable_scaled_prod hτ0 ha hf₂c hf₂c) fun x hx ↦ ?_
  obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
  exact mul_le_mul (hle x hx1) (hle _ hax1) (h0 _ hax1) ((h0 x hx1).trans (hle x hx1))

/-! ### 2. Schauder Fixed-Point Theorem for the Nonlinear Integral Equation -/

private def clampIcc (τ x : ℝ) : ℝ := min 1 (max τ x)

private theorem clampIcc_mem {τ : ℝ} (hτ1 : τ ≤ 1) (x : ℝ) : clampIcc τ x ∈ Icc τ 1 := by
  simp only [clampIcc, mem_Icc, le_min_iff, le_max_iff, min_le_iff]
  exact ⟨⟨hτ1, Or.inl le_rfl⟩, Or.inl le_rfl⟩

private theorem clampIcc_eq_self {τ x : ℝ} (hx : x ∈ Icc τ 1) : clampIcc τ x = x := by
  rw [clampIcc, max_eq_right hx.1, min_eq_right hx.2]

private theorem clampIcc_of_le {τ x : ℝ} (hτ1 : τ ≤ 1) (hx : x ≤ τ) : clampIcc τ x = τ := by
  rw [clampIcc, max_eq_left hx, min_eq_right hτ1]

private theorem lipschitzWith_comp_clampIcc {τ : ℝ} (hτ1 : τ ≤ 1) {M : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith M f (Icc τ 1)) : LipschitzWith M (fun x ↦ f (clampIcc τ x)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  have hcl : dist (clampIcc τ x) (clampIcc τ y) ≤ dist x y := by
    simp only [Real.dist_eq, clampIcc, min_def, max_def]
    rw [abs_le]; constructor <;> split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact (hf.dist_le_mul _ (clampIcc_mem hτ1 x) _ (clampIcc_mem hτ1 y)).trans
    (mul_le_mul_of_nonneg_left hcl M.coe_nonneg)

private noncomputable def globalConvJ (τ : ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  let fClamp := fun x ↦ f (clampIcc τ x)
  (∫ u in (0 : ℝ)..1, fClamp (a * u) * fClamp u) - f τ * ∫ u in (0 : ℝ)..(τ / a), fClamp u

private theorem globalConvJ_eq_on_Icc {τ : ℝ} (hτ0 : 0 < τ) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc τ 1)) {a : ℝ} (ha : a ∈ Icc τ 1) :
    globalConvJ τ f a = a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x) := by
  have hτ1 : τ ≤ 1 := ha.1.trans ha.2; have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  let fClamp := fun x ↦ f (clampIcc τ x)
  have hfc' : Continuous fClamp :=
    hfc.comp_continuous (continuous_const.min (continuous_const.max continuous_id))
      (clampIcc_mem hτ1)
  have hcont_prod : Continuous (fun u ↦ fClamp (a * u) * fClamp u) :=
    (hfc'.comp (continuous_const.mul continuous_id)).mul hfc'
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont_prod.intervalIntegrable (μ := volume) 0 (τ / a))
    (hcont_prod.intervalIntegrable (μ := volume) (τ / a) 1)
  have hlow : (∫ u in (0 : ℝ)..(τ / a), fClamp (a * u) * fClamp u) =
      f τ * ∫ u in (0 : ℝ)..(τ / a), fClamp u := by
    rw [show (∫ u in (0 : ℝ)..(τ / a), fClamp (a * u) * fClamp u) =
        ∫ u in (0 : ℝ)..(τ / a), f τ * fClamp u from intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (div_nonneg hτ0.le ha0.le)] at hu
      simp only [fClamp, clampIcc_of_le hτ1
        ((mul_le_mul_of_nonneg_left hu.2 ha0.le).trans_eq (mul_div_cancel₀ τ ha0.ne'))],
      intervalIntegral.integral_const_mul]
  have hmid : globalConvJ τ f a = ∫ u in (τ / a)..1, fClamp (a * u) * fClamp u := by
    dsimp [globalConvJ, fClamp]; linarith
  rw [hmid, ← integral_scaled_conv τ ha0 fClamp fClamp]; congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le ha.1] at hx; obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
  simp only [fClamp, clampIcc_eq_self hx1, clampIcc_eq_self hax1]

private theorem contDiffOn_globalConvJ {τ : ℝ} (hτ1 : τ ≤ 1)
    {M : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzOnWith M f (Icc τ 1)) :
    ContDiffOn ℝ 1 (globalConvJ τ f) (Ioi 0) := by
  let fClamp := fun x ↦ f (clampIcc τ x)
  have hf_lip : LipschitzWith M fClamp := lipschitzWith_comp_clampIcc hτ1 hf
  have hf_cont : Continuous fClamp := hf_lip.continuous
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |fClamp x| ≤ B := by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hf.continuousOn.norm
    exact ⟨max 0 B₀, le_max_left 0 B₀, fun x ↦
      (le_max_right 0 B₀).trans' (hB₀ ⟨clampIcc τ x, clampIcc_mem hτ1 x, rfl⟩)⟩
  let J₁ : ℝ → ℝ := fun a ↦ ∫ u in (0 : ℝ)..1, fClamp (a * u) * fClamp u
  let J₁' : ℝ → ℝ := fun a ↦ ∫ u in (0 : ℝ)..1, deriv fClamp (a * u) * u * fClamp u
  let J₂ : ℝ → ℝ := fun a ↦ ∫ u in (0 : ℝ)..(τ / a), fClamp u
  let J₂' : ℝ → ℝ := fun a ↦ fClamp (τ / a) * (-(τ / a ^ 2))
  have hJ₁_deriv : ∀ a₀ > 0, HasDerivAt J₁ (J₁' a₀) a₀ := fun a₀ ha₀ ↦ by
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    rw [show J₁ = fun a ↦ ∫ u, fClamp (a * u) * fClamp u ∂μ by
          ext a; exact intervalIntegral.integral_of_le zero_le_one,
        show J₁' a₀ = ∫ u, deriv fClamp (a₀ * u) * u * fClamp u ∂μ from
          intervalIntegral.integral_of_le zero_le_one]
    have hlip_F : ∀ᵐ u ∂μ,
        LipschitzOnWith (Real.nnabs ((M : ℝ) * B)) (fun a ↦ fClamp (a * u) * fClamp u) univ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun a₁ _ a₂ _ ↦ ?_
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg M.coe_nonneg hB.1), Real.dist_eq,
        ← sub_mul, abs_mul, ← Real.dist_eq]
      calc dist (fClamp (a₁ * u)) (fClamp (a₂ * u)) * |fClamp u|
          ≤ ((M : ℝ) * dist (a₁ * u) (a₂ * u)) * B :=
            mul_le_mul (hf_lip.dist_le_mul _ _) (hB.2 u) (abs_nonneg _) (by positivity)
        _ = (M : ℝ) * B * |u| * dist a₁ a₂ := by simp only [Real.dist_eq, ← sub_mul, abs_mul]; ring
        _ ≤ (M : ℝ) * B * 1 * dist a₁ a₂ := by gcongr; exact mul_nonneg M.coe_nonneg hB.1
        _ = (M : ℝ) * B * dist a₁ a₂ := by ring
    have hae_diff : ∀ᵐ u ∂μ, HasDerivAt (fun a ↦ fClamp (a * u) * fClamp u)
        (deriv fClamp (a₀ * u) * u * fClamp u) a₀ := by
      have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a₀ * x) volume volume :=
        ⟨(measurable_const_mul a₀).aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
          rw [Real.map_volume_mul_left ha₀.ne', smul_apply, hs, smul_zero]⟩
      exact (ae_restrict_of_ae (hqmp.ae hf_lip.ae_differentiableAt)).mono fun u hu ↦ by
        simpa using (hu.hasDerivAt.comp a₀ ((hasDerivAt_id a₀).mul_const u)).mul_const (fClamp u)
    exact (hasDerivAt_integral_of_dominated_loc_of_lip univ_mem
      (Eventually.of_forall fun a ↦
        ((hf_cont.comp (continuous_const.mul continuous_id)).mul hf_cont).aestronglyMeasurable)
      (((hf_cont.comp (continuous_const.mul continuous_id)).mul
        hf_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((((stronglyMeasurable_deriv fClamp).comp_measurable (measurable_const_mul a₀)).mul
        stronglyMeasurable_id).mul hf_cont.stronglyMeasurable).aestronglyMeasurable)
      hlip_F (integrable_const ((M : ℝ) * B)) hae_diff).2
  have hJ₁'_cont : ContinuousOn J₁' (Ioi 0) := by
    have hJ₁'_eq : ∀ a > 0,
        J₁' a = a⁻¹ ^ 2 * ∫ x in (0 : ℝ)..a, deriv fClamp x * x * fClamp (a⁻¹ * x) := fun a ha ↦ by
      have key := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun x ↦ deriv fClamp x * (a⁻¹ * x) * fClamp (a⁻¹ * x)) ha.ne'
      simp only [smul_eq_mul, mul_zero, mul_one, inv_mul_cancel_left₀ ha.ne'] at key
      have hpull : (fun x ↦ deriv fClamp x * (a⁻¹ * x) * fClamp (a⁻¹ * x)) =
          fun x ↦ a⁻¹ * (deriv fClamp x * x * fClamp (a⁻¹ * x)) := by ext x; ring
      exact key.trans (by rw [hpull, intervalIntegral.integral_const_mul]; ring)
    let H : ℝ → ℝ := fun a ↦ ∫ x in (0 : ℝ)..a, deriv fClamp x * x * fClamp (a⁻¹ * x)
    have hH_cont : ContinuousOn H (Ioi 0) := by
      intro a₀ ha₀; rw [mem_Ioi] at ha₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hd_le : ∀ x, |deriv fClamp x| ≤ M := fun x ↦ by
        simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := x) hf_lip
      have hint_sub : ∀ c p q : ℝ,
          IntervalIntegrable (fun x ↦ deriv fClamp x * x * fClamp (c * x)) volume p q :=
        fun c p q ↦ by
          let R := max |p| |q| + 1
          refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (M : ℝ) * R * B)
            intervalIntegrable_const
            ((((stronglyMeasurable_deriv fClamp).mul stronglyMeasurable_id).mul
              (hf_cont.comp (continuous_const.mul
                continuous_id)).stronglyMeasurable).aestronglyMeasurable)
            ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun x hx ↦ ?_))
          rw [uIoc, mem_Ioc] at hx
          have hxR : |x| ≤ R := abs_le.mpr
            ⟨by have := le_min (neg_le.mp ((neg_le_abs p).trans (le_max_left _ _)))
                  (neg_le.mp ((neg_le_abs q).trans (le_max_right _ _))); linarith [hx.1],
             by have := max_le_max (le_abs_self p) (le_abs_self q); linarith [hx.2]⟩
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hd_le x) hxR (abs_nonneg x) M.coe_nonneg) (hB.2 _)
            (abs_nonneg _) (mul_nonneg M.coe_nonneg (by positivity))
      let C₁ := 2 * (M : ℝ) ^ 2 * a₀ + 2 * (M : ℝ) * a₀ * B + 1
      have hC₁_pos : 0 < C₁ := by dsimp [C₁]; have := hB.1; positivity
      refine ⟨min (a₀ / 2) (ε / (2 * C₁)), lt_min (half_pos ha₀) (div_pos hε (by positivity)),
        fun a _ hadist ↦ ?_⟩
      have hadist1 : |a - a₀| < a₀ / 2 := (Real.dist_eq a a₀ ▸ hadist).trans_le (min_le_left _ _)
      have hadist2 : |a - a₀| < ε / (2 * C₁) :=
        (Real.dist_eq a a₀ ▸ hadist).trans_le (min_le_right _ _)
      have ha_lb : a₀ / 2 < a := by linarith [(abs_lt.mp hadist1).1]
      have ha_ub : a < 2 * a₀ := by linarith [(abs_lt.mp hadist1).2]
      have ha_pos' : 0 < a := by linarith
      have hsplit : H a - H a₀ =
          (∫ x in (0 : ℝ)..a₀, deriv fClamp x * x * (fClamp (a⁻¹ * x) - fClamp (a₀⁻¹ * x))) +
            ∫ x in a₀..a, deriv fClamp x * x * fClamp (a⁻¹ * x) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_sub a⁻¹ 0 a₀) (hint_sub a⁻¹ a₀ a)
        have h2 := intervalIntegral.integral_sub (hint_sub a⁻¹ 0 a₀) (hint_sub a₀⁻¹ 0 a₀)
        have hcongr : (fun x ↦ deriv fClamp x * x * fClamp (a⁻¹ * x) -
              deriv fClamp x * x * fClamp (a₀⁻¹ * x)) =
            fun x ↦ deriv fClamp x * x * (fClamp (a⁻¹ * x) - fClamp (a₀⁻¹ * x)) := by ext x; ring
        simp only [H]; linarith [h1, hcongr ▸ h2]
      have hb1 : |∫ x in (0 : ℝ)..a₀, deriv fClamp x * x * (fClamp (a⁻¹ * x) - fClamp (a₀⁻¹ * x))| ≤
          2 * (M : ℝ) ^ 2 * a₀ * |a - a₀| := by
        rw [← Real.norm_eq_abs]
        have hinv_diff : |a⁻¹ - a₀⁻¹| ≤ 2 / a₀ ^ 2 * |a - a₀| := by
          rw [show a⁻¹ - a₀⁻¹ = (a₀ - a) / (a * a₀) by field_simp [ha_pos'.ne', ha₀.ne'],
            abs_div, abs_sub_comm a₀ a, abs_of_pos (mul_pos ha_pos' ha₀),
            div_le_iff₀ (mul_pos ha_pos' ha₀)]
          exact (by field_simp [ha₀.ne'] : |a - a₀| = 2 / a₀ ^ 2 * |a - a₀| * (a₀ ^ 2 / 2)).trans_le
            (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          (M : ℝ) * a₀ * ((M : ℝ) * (|a⁻¹ - a₀⁻¹| * a₀))) fun x hx ↦ ?_).trans ?_
        · rw [uIoc_of_le ha₀.le] at hx; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx.1]
          have hlip_pt :
              |fClamp (a⁻¹ * x) - fClamp (a₀⁻¹ * x)| ≤ (M : ℝ) * (|a⁻¹ - a₀⁻¹| * a₀) := by
            have h1 := hf_lip.dist_le_mul (a⁻¹ * x) (a₀⁻¹ * x)
            rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hx.1] at h1
            exact h1.trans (by gcongr; exact hx.2)
          exact mul_le_mul (mul_le_mul (hd_le x) hx.2 hx.1.le M.coe_nonneg) hlip_pt
            (abs_nonneg _) (mul_nonneg M.coe_nonneg ha₀.le)
        · rw [sub_zero, abs_of_pos ha₀, show (M : ℝ) * a₀ * ((M : ℝ) * (|a⁻¹ - a₀⁻¹| * a₀)) * a₀ =
            (M : ℝ) ^ 2 * a₀ ^ 3 * |a⁻¹ - a₀⁻¹| by ring]
          exact (mul_le_mul_of_nonneg_left hinv_diff (by positivity)).trans_eq
            (by field_simp [ha₀.ne'])
      have hb2 : |∫ x in a₀..a, deriv fClamp x * x * fClamp (a⁻¹ * x)| ≤
          2 * (M : ℝ) * a₀ * B * |a - a₀| := by
        rw [← Real.norm_eq_abs, show 2 * (M : ℝ) * a₀ * B = (M : ℝ) * (2 * a₀) * B by ring]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc, mem_Ioc] at hx
        have hx_pos : 0 ≤ x := le_trans (le_min ha₀.le ha_pos'.le) hx.1.le
        have hx_ub : x ≤ 2 * a₀ := hx.2.trans (max_le (by linarith) ha_ub.le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx_pos]
        exact mul_le_mul (mul_le_mul (hd_le x) hx_ub hx_pos M.coe_nonneg) (hB.2 _)
          (abs_nonneg _) (by positivity)
      rw [Real.dist_eq, hsplit]
      refine ((abs_add_le _ _).trans (by dsimp [C₁]; nlinarith [abs_nonneg (a - a₀), hb1, hb2] :
        _ ≤ C₁ * |a - a₀|)).trans_lt ((mul_lt_mul_of_pos_left hadist2 hC₁_pos).trans ?_)
      rw [show C₁ * (ε / (2 * C₁)) = ε / 2 by field_simp [hC₁_pos.ne']]; exact half_lt_self hε
    exact (((continuousOn_id.inv₀ fun a ha ↦ (mem_Ioi.mp ha).ne').pow 2).mul hH_cont).congr
      fun a ha ↦ hJ₁'_eq a ha
  have hJ₂_deriv : ∀ a₀ > 0, HasDerivAt J₂ (J₂' a₀) a₀ := fun a₀ ha₀ ↦
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (μ := volume) _ _)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).comp a₀
      (((hasDerivAt_const a₀ τ).div (hasDerivAt_id a₀) ha₀.ne').congr_deriv (by simp; ring))
  have hJ₂'_cont : ContinuousOn J₂' (Ioi 0) :=
    (hf_cont.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun a ha ↦ (mem_Ioi.mp ha).ne')).mul
      ((continuousOn_const.div (continuousOn_id.pow 2) fun a ha ↦
        pow_ne_zero 2 (mem_Ioi.mp ha).ne').neg)
  have hJ_deriv : ∀ a₀ > 0, HasDerivAt (globalConvJ τ f) (J₁' a₀ - f τ * J₂' a₀) a₀ :=
    fun a₀ ha₀ ↦ (hJ₁_deriv a₀ ha₀).sub ((hJ₂_deriv a₀ ha₀).const_mul (f τ))
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  exact ⟨fun a ha ↦ (hJ_deriv a ha).differentiableAt.differentiableWithinAt,
    (hJ₁'_cont.sub ((continuousOn_const (c := f τ)).mul hJ₂'_cont)).congr fun a ha ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioi ha, (hJ_deriv a ha).deriv]; rfl⟩

private theorem rG_integrand_le_rGConst {τ : ℝ} {G : ℝ → ℝ} (hτ0 : 0 < τ)
    (hGc : ContinuousOn G (Icc τ 1)) {a : ℝ} (ha : a ∈ Icc τ 1) :
    a⁻¹ ^ 2 * ∫ x in τ..a, G (a⁻¹ * x) ≤ rGConst τ G := by
  rw [rGConst_def]; refine le_csSup ?_ ⟨a, ha, rfl⟩
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hGc.norm
  let B := max 0 B₀
  refine ⟨τ⁻¹ ^ 2 * B, ?_⟩; rintro _ ⟨c, hc, rfl⟩
  have hc0 : 0 < c := lt_of_lt_of_le hτ0 hc.1
  have hint_le : ∫ x in τ..c, G (c⁻¹ * x) ≤ B :=
    (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      fun x hx ↦ by
        rw [uIoc_of_le hc.1] at hx
        exact (le_max_right 0 B₀).trans'
          (hB₀ ⟨c⁻¹ * x, (mem_Icc_of_scaled hτ0 hc ⟨hx.1.le, hx.2⟩).2, rfl⟩)).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hc.1)]
          exact (mul_le_mul_of_nonneg_left (by linarith [hc.2]) (le_max_left 0 B₀)).trans_eq
            (mul_one B)))
  exact (mul_le_mul_of_nonneg_left hint_le (pow_nonneg (inv_nonneg.mpr hc0.le) 2)).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hc0.le) (inv_anti₀ hτ0 hc.1) 2) (le_max_left 0 B₀))

private lemma integral_tail_le_rGConst {τ a : ℝ} (hτ0 : 0 < τ) {G : ℝ → ℝ}
    (hGc : ContinuousOn G (Icc τ 1)) (hG0 : ∀ x ∈ Icc τ 1, 0 ≤ G x) (ha : a ∈ Icc τ 1) :
    ∫ u in (τ / a)..1, G u ≤ rGConst τ G := by
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  have hconv := integral_scaled_conv τ ha0 (fun _ ↦ (1 : ℝ)) G
  simp only [one_mul] at hconv
  have hnonneg : 0 ≤ ∫ x in τ..a, G (a⁻¹ * x) :=
    intervalIntegral.integral_nonneg ha.1 fun x hx ↦ hG0 _ (mem_Icc_of_scaled hτ0 ha hx).2
  have hinv_le : a⁻¹ ≤ a⁻¹ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (inv_nonneg.mpr ha0.le) ((one_le_inv₀ ha0).mpr ha.2)
  calc ∫ u in (τ / a)..1, G u
      = a⁻¹ * ∫ x in τ..a, G (a⁻¹ * x) := hconv.symm
    _ ≤ a⁻¹ ^ 2 * ∫ x in τ..a, G (a⁻¹ * x) := mul_le_mul_of_nonneg_right hinv_le hnonneg
    _ ≤ rGConst τ G := rG_integrand_le_rGConst hτ0 hGc ha

private lemma intervalIntegrable_abs_sub_mul {τ a b : ℝ} (hτ0 : 0 < τ) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc τ 1)) (ha : a ∈ Icc τ 1) (hb : b ∈ Icc τ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun u ↦ |f (b * u) - f (a * u)| * f u) volume (τ / a) 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  have hta1 : τ / a ≤ 1 := (div_le_one ha0).mpr ha.1
  have hta_ge : τ ≤ τ / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hτ0.le ha.2)
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hta1]
  have hau : ContinuousOn (fun u ↦ f (a * u)) (Icc (τ / a) 1) :=
    hfc.comp (continuousOn_const.mul continuousOn_id) fun u hu ↦
      ⟨(mul_div_cancel₀ τ ha0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hu.1 ha0.le),
       by nlinarith [ha.2, hu.2, hτ0]⟩
  have hbu : ContinuousOn (fun u ↦ f (b * u)) (Icc (τ / a) 1) :=
    hfc.comp (continuousOn_const.mul continuousOn_id) fun u hu ↦
      ⟨(mul_div_cancel₀ τ ha0.ne').symm.trans_le ((mul_le_mul_of_nonneg_left hu.1 ha0.le).trans
        (mul_le_mul_of_nonneg_right hab (hτ0.le.trans (hta_ge.trans hu.1)))),
       by nlinarith [hb.2, hu.2, hτ0]⟩
  exact (hbu.sub hau).abs.mul (hfc.mono fun u hu ↦ ⟨hta_ge.trans hu.1, hu.2⟩)

private lemma integralOpTG_diff_le_split {τ : ℝ} (hτ0 : 0 < τ) {G f : ℝ → ℝ} {B : ℝ≥0}
    (hG_bdd : ∀ x ∈ Icc τ 1, G x ≤ B) (hfc : ContinuousOn f (Icc τ 1))
    (hf_bounds : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ G x) {a b : ℝ} (ha : a ∈ Icc τ 1)
    (hb : b ∈ Icc τ 1) (hab : a ≤ b) :
    |integralOpTG τ G f b - integralOpTG τ G f a| ≤
      |G b - G a| + (B : ℝ) ^ 2 / τ * (b - a) +
        ∫ u in (τ / a)..1, |f (b * u) - f (a * u)| * f u := by
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1; have hb0 : 0 < b := lt_of_lt_of_le hτ0 hb.1
  have hta_le : τ / b ≤ τ / a := div_le_div_of_nonneg_left hτ0.le ha0 hab
  have hta1 : τ / a ≤ 1 := (div_le_one ha0).mpr ha.1
  have htb_ge : τ ≤ τ / b := (le_div_iff₀ hb0).mpr (mul_le_of_le_one_right hτ0.le hb.2)
  have hint_prod : ∀ c > 0, ∀ p q : ℝ, τ ≤ p → p ≤ q → q ≤ 1 → τ ≤ c * p → c * q ≤ 1 →
      IntervalIntegrable (fun u ↦ f (c * u) * f u) volume p q :=
    fun c hc p q hp hpq hq hcp hcq ↦ (uIcc_of_le hpq ▸
      ((hfc.comp (continuousOn_const.mul continuousOn_id) fun u (hu : u ∈ Icc p q) ↦
        ⟨hcp.trans (mul_le_mul_of_nonneg_left hu.1 hc.le),
         (mul_le_mul_of_nonneg_left hu.2 hc.le).trans hcq⟩).mul
        (hfc.mono fun u hu ↦ ⟨hp.trans hu.1, hu.2.trans hq⟩))).intervalIntegrable
  have hint_b1 := hint_prod b hb0 (τ / b) (τ / a) htb_ge hta_le hta1
    (mul_div_cancel₀ τ hb0.ne').ge (by nlinarith [hb.2, hta1, hb0])
  have hint_b2 := hint_prod b hb0 (τ / a) 1 (htb_ge.trans hta_le) hta1 le_rfl
    ((mul_div_cancel₀ τ ha0.ne').ge.trans
      (mul_le_mul_of_nonneg_right hab (div_nonneg hτ0.le ha0.le)))
    (by linarith [hb.2])
  have hint_a2 := hint_prod a ha0 (τ / a) 1 (htb_ge.trans hta_le) hta1 le_rfl
    (mul_div_cancel₀ τ ha0.ne').ge (by linarith [ha.2])
  have hH_diff : (b⁻¹ * ∫ x in τ..b, f x * f (b⁻¹ * x)) -
      (a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x)) =
      (∫ u in (τ / b)..(τ / a), f (b * u) * f u) +
        ∫ u in (τ / a)..1, (f (b * u) - f (a * u)) * f u := by
    rw [integral_scaled_conv τ ha0 f f, integral_scaled_conv τ hb0 f f,
      ← intervalIntegral.integral_add_adjacent_intervals hint_b1 hint_b2]
    have hsub := intervalIntegral.integral_sub hint_b2 hint_a2
    have hcongr : (fun u ↦ f (b * u) * f u - f (a * u) * f u) =
        fun u ↦ (f (b * u) - f (a * u)) * f u := by ext u; ring
    linarith [hcongr ▸ hsub]
  have hterm1 : |∫ u in (τ / b)..(τ / a), f (b * u) * f u| ≤ (B : ℝ) ^ 2 / τ * (b - a) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (B : ℝ) ^ 2) fun u hu ↦ ?_
      ).trans ?_
    · rw [uIoc_of_le hta_le] at hu
      have hu_mem : u ∈ Icc τ 1 := ⟨htb_ge.trans hu.1.le, hu.2.trans hta1⟩
      have hbu_mem : b * u ∈ Icc τ 1 :=
        ⟨(mul_div_cancel₀ τ hb0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hu.1.le hb0.le),
         (mul_le_mul_of_nonneg_left hu.2 hb0.le).trans (by nlinarith [hb.2, hta1, hb0])⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_bounds _ hbu_mem).1
        (hf_bounds _ hu_mem).1), sq]
      exact mul_le_mul ((hf_bounds _ hbu_mem).2.trans (hG_bdd _ hbu_mem))
        ((hf_bounds _ hu_mem).2.trans (hG_bdd _ hu_mem)) (hf_bounds _ hu_mem).1 B.coe_nonneg
    · rw [abs_of_nonneg (sub_nonneg.mpr hta_le),
        show (B : ℝ) ^ 2 * (τ / a - τ / b) = (B : ℝ) ^ 2 * (τ * (b - a)) / (a * b) by
          field_simp [ha0.ne', hb0.ne'],
        div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos ha0 hb0) hτ0]
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [ha.1, hb.1] : τ ^ 2 ≤ a * b)
        (show 0 ≤ (B : ℝ) ^ 2 * (b - a) by positivity)]
  have hterm2 : |∫ u in (τ / a)..1, (f (b * u) - f (a * u)) * f u| ≤
      ∫ u in (τ / a)..1, |f (b * u) - f (a * u)| * f u := by
    refine (intervalIntegral.abs_integral_le_integral_abs hta1).trans_eq
      (intervalIntegral.integral_congr fun u hu ↦ ?_)
    rw [uIcc_of_le hta1] at hu
    have hu_mem : u ∈ Icc τ 1 := ⟨(htb_ge.trans hta_le).trans hu.1, hu.2⟩
    rw [abs_mul, abs_of_nonneg (hf_bounds u hu_mem).1]
  rw [show integralOpTG τ G f b - integralOpTG τ G f a =
      (G b - G a) - ((b⁻¹ * ∫ x in τ..b, f x * f (b⁻¹ * x)) -
        (a⁻¹ * ∫ x in τ..a, f x * f (a⁻¹ * x))) by simp only [integralOpTG_def]; ring, hH_diff]
  linarith [abs_sub (G b - G a) ((∫ u in (τ / b)..(τ / a), f (b * u) * f u) +
      ∫ u in (τ / a)..1, (f (b * u) - f (a * u)) * f u),
    abs_add_le (∫ u in (τ / b)..(τ / a), f (b * u) * f u)
      (∫ u in (τ / a)..1, (f (b * u) - f (a * u)) * f u)]

private theorem lipschitzOnWith_integralOpTG {τ : ℝ} (hτ0 : 0 < τ) {G f : ℝ → ℝ} {L_G B M : ℝ≥0}
    (hG_lip : LipschitzOnWith L_G G (Icc τ 1)) (hG_nonneg : ∀ x ∈ Icc τ 1, 0 ≤ G x)
    (hG_bdd : ∀ x ∈ Icc τ 1, G x ≤ B) (hf_lip : LipschitzOnWith M f (Icc τ 1))
    (hf_bounds : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ G x) :
    LipschitzOnWith (L_G + B ^ 2 / Real.toNNReal τ + Real.toNNReal (rGConst τ G) * M)
      (integralOpTG τ G f) (Icc τ 1) := by
  have hGc : ContinuousOn G (Icc τ 1) := hG_lip.continuousOn
  have hfc : ContinuousOn f (Icc τ 1) := hf_lip.continuousOn
  have hrG_nonneg : 0 ≤ rGConst τ G := by
    by_cases hτ1 : τ ≤ 1
    · simpa using rG_integrand_le_rGConst hτ0 hGc ⟨le_rfl, hτ1⟩
    · rw [rGConst_def, Icc_eq_empty hτ1, image_empty, Real.sSup_empty]
  have aux_le : ∀ a ∈ Icc τ 1, ∀ b ∈ Icc τ 1, a ≤ b →
      |integralOpTG τ G f b - integralOpTG τ G f a| ≤
        ((L_G : ℝ) + (B : ℝ) ^ 2 / τ + rGConst τ G * (M : ℝ)) * (b - a) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hta1 : τ / a ≤ 1 := (div_le_one ha0).mpr ha.1
    have hta_ge : τ ≤ τ / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hτ0.le ha.2)
    have hsplit := integralOpTG_diff_le_split hτ0 hG_bdd hfc hf_bounds ha hb hab
    have hG_diff : |G b - G a| ≤ (L_G : ℝ) * (b - a) := by
      simpa [Real.dist_eq, abs_of_nonneg hba] using hG_lip.dist_le_mul b hb a ha
    have hint_lip := intervalIntegrable_abs_sub_mul hτ0 hfc ha hb hab
    have hint_uG : IntervalIntegrable (fun u ↦ (M : ℝ) * (b - a) * (u * G u)) volume (τ / a) 1 :=
      (uIcc_of_le hta1 ▸ (continuousOn_const.mul (continuousOn_id.mul
        (hGc.mono fun u (hu : u ∈ Icc (τ / a) 1) ↦
          ⟨hta_ge.trans hu.1, hu.2⟩)))).intervalIntegrable
    have hle_int : ∫ u in (τ / a)..1, |f (b * u) - f (a * u)| * f u ≤
        (M : ℝ) * (b - a) * ∫ u in (τ / a)..1, u * G u := by
      refine (intervalIntegral.integral_mono_on hta1 hint_lip hint_uG fun u hu ↦ ?_).trans_eq
        (intervalIntegral.integral_const_mul _ _)
      have hu_mem : u ∈ Icc τ 1 := ⟨hta_ge.trans hu.1, hu.2⟩
      have hau_mem : a * u ∈ Icc τ 1 :=
        ⟨(mul_div_cancel₀ τ ha0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hu.1 ha0.le),
         by nlinarith [ha.2, hu.2, hτ0]⟩
      have hbu_mem : b * u ∈ Icc τ 1 :=
        ⟨hau_mem.1.trans (mul_le_mul_of_nonneg_right hab (hτ0.le.trans hu_mem.1)),
         by nlinarith [hb.2, hu.2, hτ0]⟩
      have hu0 : 0 ≤ u := hτ0.le.trans hu_mem.1
      have hlip_bu : |f (b * u) - f (a * u)| ≤ (M : ℝ) * |(b - a) * u| := by
        simpa [Real.dist_eq, sub_mul] using hf_lip.dist_le_mul (b * u) hbu_mem (a * u) hau_mem
      exact (mul_le_mul hlip_bu (hf_bounds u hu_mem).2 (hf_bounds u hu_mem).1
        (by positivity)).trans_eq (by rw [abs_mul, abs_of_nonneg hba, abs_of_nonneg hu0]; ring)
    have huG_le : ∫ u in (τ / a)..1, u * G u ≤ rGConst τ G := by
      have hconv := integral_scaled_conv τ ha0 (fun x ↦ x) G
      have hpull : a * ∫ u in (τ / a)..1, u * G u = a⁻¹ * ∫ x in τ..a, x * G (a⁻¹ * x) := by
        rw [← intervalIntegral.integral_const_mul]; simp_rw [← mul_assoc]; exact hconv.symm
      rw [show ∫ u in (τ / a)..1, u * G u = a⁻¹ ^ 2 * ∫ x in τ..a, x * G (a⁻¹ * x) by
        rw [sq, mul_assoc, ← hpull, inv_mul_cancel_left₀ ha0.ne']]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
        (rG_integrand_le_rGConst hτ0 hGc ha)
      refine intervalIntegral.integral_mono_on ha.1
        (intervalIntegrable_scaled_prod hτ0 ha continuousOn_id hGc)
        (by simpa using intervalIntegrable_scaled_prod hτ0 ha (continuousOn_const (c := 1)) hGc)
        fun x hx ↦ mul_le_of_le_one_left (hG_nonneg _ (mem_Icc_of_scaled hτ0 ha hx).2)
          (mem_Icc_of_scaled hτ0 ha hx).1.2
    have hterm2 := hle_int.trans (mul_le_mul_of_nonneg_left huG_le (by positivity))
    linarith [hsplit, hG_diff, hterm2]
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_mul,
    Real.coe_toNNReal _ hτ0.le, Real.coe_toNNReal _ hrG_nonneg, Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (integralOpTG τ G f a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux_le a ha b hb hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact aux_le b hb a ha hba

private theorem lipschitz_bdd_of_contDiffOn {τ : ℝ} (hτ1 : τ < 1) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc τ 1)) :
    ∃ L_G B : ℝ≥0, LipschitzOnWith L_G G (Icc τ 1) ∧ ∀ x ∈ Icc τ 1, G x ≤ B := by
  obtain ⟨hG_diff, hGd_cont⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ1)).mp hG
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.bddAbove_image hGd_cont.norm
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hG.continuousOn.norm
  refine ⟨Real.toNNReal (max 0 L₀), Real.toNNReal (max 0 B₀),
    (convex_Icc τ 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ (hG_diff x hx).hasDerivWithinAt) fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left 0 L₀)]
    exact (le_max_right 0 L₀).trans' (hL₀ ⟨x, hx, rfl⟩)
  · rw [Real.coe_toNNReal _ (le_max_left 0 B₀)]
    exact (le_abs_self (G x)).trans ((le_max_right 0 B₀).trans' (hB₀ ⟨x, hx, rfl⟩))

private noncomputable def modContOn (τ : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Icc τ 1, ∃ y ∈ Icc τ 1, |x - y| ≤ h ∧ d = |f x - f y|}

private lemma modContOn_bddAbove {τ B h : ℝ} {f : ℝ → ℝ}
    (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ B) :
    BddAbove {d : ℝ | ∃ x ∈ Icc τ 1, ∃ y ∈ Icc τ 1, |x - y| ≤ h ∧ d = |f x - f y|} := by
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, y, hy, -, rfl⟩
  exact abs_le.mpr ⟨by linarith [(hf_bd x hx).1, (hf_bd y hy).2],
    by linarith [(hf_bd x hx).2, (hf_bd y hy).1]⟩

private lemma modContOn_nonneg {τ B h : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ B) :
    0 ≤ modContOn τ f h :=
  le_csSup (modContOn_bddAbove hf_bd)
    ⟨τ, left_mem_Icc.mpr hτ1, τ, left_mem_Icc.mpr hτ1, by simpa using hh, by simp⟩

private lemma modContOn_le {τ B h : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ B) :
    modContOn τ f h ≤ B := by
  refine csSup_le ⟨0, τ, left_mem_Icc.mpr hτ1, τ, left_mem_Icc.mpr hτ1,
    by simpa using hh, by simp⟩ ?_
  rintro _ ⟨x, hx, y, hy, -, rfl⟩
  exact abs_le.mpr ⟨by linarith [(hf_bd x hx).1, (hf_bd y hy).2],
    by linarith [(hf_bd x hx).2, (hf_bd y hy).1]⟩

private lemma modContOn_le_of_forall {τ h C : ℝ} {f : ℝ → ℝ} (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    (hC : ∀ x ∈ Icc τ 1, ∀ y ∈ Icc τ 1, |x - y| ≤ h → |f x - f y| ≤ C) :
    modContOn τ f h ≤ C := by
  refine csSup_le ⟨0, τ, left_mem_Icc.mpr hτ1, τ, left_mem_Icc.mpr hτ1,
    by simpa using hh, by simp⟩ ?_
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact hC x hx y hy hxy

private lemma abs_sub_le_modContOn {τ B h : ℝ} {f : ℝ → ℝ}
    (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ B)
    {x y : ℝ} (hx : x ∈ Icc τ 1) (hy : y ∈ Icc τ 1) (hxy : |x - y| ≤ h) :
    |f x - f y| ≤ modContOn τ f h :=
  le_csSup (modContOn_bddAbove hf_bd) ⟨x, hx, y, hy, hxy, rfl⟩

private lemma modContOn_integralOpTG {τ h : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hh : 0 ≤ h)
    {G f : ℝ → ℝ} {L_G B : ℝ≥0} (hG_lip : LipschitzOnWith L_G G (Icc τ 1))
    (hG_nonneg : ∀ x ∈ Icc τ 1, 0 ≤ G x) (hG_bdd : ∀ x ∈ Icc τ 1, G x ≤ B)
    (hfc : ContinuousOn f (Icc τ 1)) (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ G x) :
    (∀ x ∈ Icc τ 1, ∀ y ∈ Icc τ 1, |x - y| ≤ h →
      |integralOpTG τ G f y - integralOpTG τ G f x| ≤
        ((L_G : ℝ) + (B : ℝ) ^ 2 / τ) * h + rGConst τ G * modContOn τ f h) ∧
      modContOn τ (integralOpTG τ G f) h ≤
        ((L_G : ℝ) + (B : ℝ) ^ 2 / τ) * h + rGConst τ G * modContOn τ f h := by
  have aux_ordered : ∀ a ∈ Icc τ 1, ∀ b ∈ Icc τ 1, a ≤ b → b - a ≤ h →
      |integralOpTG τ G f b - integralOpTG τ G f a| ≤
        ((L_G : ℝ) + (B : ℝ) ^ 2 / τ) * h + rGConst τ G * modContOn τ f h := by
    intro a ha b hb hab hba_h
    have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
    have hta1 : τ / a ≤ 1 := (div_le_one ha0).mpr ha.1
    have hta_ge : τ ≤ τ / a := (le_div_iff₀ ha0).mpr (mul_le_of_le_one_right hτ0.le ha.2)
    have hsplit := integralOpTG_diff_le_split hτ0 hG_bdd hfc hf_bd ha hb hab
    have hG_diff : |G b - G a| ≤ (L_G : ℝ) * h := by
      have h1 := hG_lip.dist_le_mul b hb a ha
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hba_h L_G.coe_nonneg)
    have hB_diff : (B : ℝ) ^ 2 / τ * (b - a) ≤ (B : ℝ) ^ 2 / τ * h :=
      mul_le_mul_of_nonneg_left hba_h (by positivity)
    have hf_bddB : ∀ z ∈ Icc τ 1, 0 ≤ f z ∧ f z ≤ (B : ℝ) := fun z hz ↦
      ⟨(hf_bd z hz).1, (hf_bd z hz).2.trans (hG_bdd z hz)⟩
    have hm_nonneg : 0 ≤ modContOn τ f h := modContOn_nonneg hτ1 hh hf_bddB
    have hint_lhs : IntervalIntegrable (fun u ↦ |f (b * u) - f (a * u)| * f u)
        volume (τ / a) 1 :=
      intervalIntegrable_abs_sub_mul hτ0 hfc ha hb hab
    have hint_rhs : IntervalIntegrable (fun u ↦ modContOn τ f h * G u) volume (τ / a) 1 := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hta1]
      exact continuousOn_const.mul (hG_lip.continuousOn.mono fun u hu ↦
        ⟨hta_ge.trans hu.1, hu.2⟩)
    have hint_bound : ∫ u in (τ / a)..1, |f (b * u) - f (a * u)| * f u ≤
        rGConst τ G * modContOn τ f h := by
      have hmono : ∫ u in (τ / a)..1, |f (b * u) - f (a * u)| * f u ≤
          ∫ u in (τ / a)..1, modContOn τ f h * G u := by
        refine intervalIntegral.integral_mono_on hta1 hint_lhs hint_rhs fun u hu ↦ ?_
        have hu_mem : u ∈ Icc τ 1 := ⟨hta_ge.trans hu.1, hu.2⟩
        have hau_mem : a * u ∈ Icc τ 1 :=
          ⟨(mul_div_cancel₀ τ ha0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hu.1 ha0.le),
           by nlinarith [ha.2, hu.2, hτ0]⟩
        have hbu_mem : b * u ∈ Icc τ 1 :=
          ⟨hau_mem.1.trans (mul_le_mul_of_nonneg_right hab (hτ0.le.trans hu_mem.1)),
           by nlinarith [hb.2, hu.2, hτ0]⟩
        have hu0 : 0 ≤ u := hτ0.le.trans hu_mem.1
        have hdist_u : |b * u - a * u| ≤ h := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg hu0]
          exact (mul_le_mul hba_h hu_mem.2 hu0 hh).trans_eq (mul_one h)
        exact mul_le_mul (abs_sub_le_modContOn hf_bddB hbu_mem hau_mem hdist_u)
          (hf_bd u hu_mem).2 (hf_bd u hu_mem).1 hm_nonneg
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left
        (integral_tail_le_rGConst hτ0 hG_lip.continuousOn hG_nonneg ha) hm_nonneg).trans_eq
        (mul_comm _ _))
    linarith [hsplit, hG_diff, hB_diff, hint_bound]
  have aux_pt : ∀ x ∈ Icc τ 1, ∀ y ∈ Icc τ 1, |x - y| ≤ h →
      |integralOpTG τ G f y - integralOpTG τ G f x| ≤
        ((L_G : ℝ) + (B : ℝ) ^ 2 / τ) * h + rGConst τ G * modContOn τ f h := by
    intro x hx y hy hxy
    rcases le_total x y with hle | hle
    · exact aux_ordered x hx y hy hle ((le_abs_self (y - x)).trans (abs_sub_comm x y ▸ hxy))
    · rw [abs_sub_comm (integralOpTG τ G f y)]
      exact aux_ordered y hy x hx hle ((le_abs_self (x - y)).trans hxy)
  exact ⟨aux_pt, modContOn_le_of_forall hτ1 hh fun x hx y hy hxy ↦
    aux_pt y hy x hx (abs_sub_comm x y ▸ hxy)⟩

private lemma continuousOn_integralOpTG {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {G f : ℝ → ℝ}
    {L_G B : ℝ≥0} (hG_lip : LipschitzOnWith L_G G (Icc τ 1))
    (hG_nonneg : ∀ x ∈ Icc τ 1, 0 ≤ G x) (hG_bdd : ∀ x ∈ Icc τ 1, G x ≤ B)
    (hfc : ContinuousOn f (Icc τ 1)) (hf_bd : ∀ x ∈ Icc τ 1, 0 ≤ f x ∧ f x ≤ G x) :
    ContinuousOn (integralOpTG τ G f) (Icc τ 1) := by
  have hrG_nonneg : 0 ≤ rGConst τ G := by
    simpa using rG_integrand_le_rGConst hτ0 hG_lip.continuousOn ⟨le_rfl, hτ1⟩
  let K : ℝ := (L_G : ℝ) + (B : ℝ) ^ 2 / τ
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  let R : ℝ := rGConst τ G
  have huc : UniformContinuousOn f (Icc τ 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hfc
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  obtain ⟨δ, hδ0, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (3 * (R + 1))) (by positivity)
  let h : ℝ := min (δ / 2) (ε / (3 * (K + 1)))
  have hh0 : 0 < h := lt_min (half_pos hδ0) (div_pos hε (by positivity))
  have hmod_le : modContOn τ f h ≤ ε / (3 * (R + 1)) := by
    refine modContOn_le_of_forall hτ1 hh0.le fun u hu v hv huv ↦ ?_
    have hdist : dist u v < δ :=
      (Real.dist_eq u v ▸ huv).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ0))
    exact (Real.dist_eq (f u) (f v) ▸ hδ u hu v hv hdist).le
  refine ⟨h, hh0, fun y hy hyx ↦ ?_⟩
  have hxy : |x - y| ≤ h := by
    rw [← Real.dist_eq, dist_comm]
    exact hyx.le
  have hbound := (modContOn_integralOpTG hτ0 hτ1 hh0.le hG_lip hG_nonneg hG_bdd hfc hf_bd).1
    x hx y hy hxy
  have h1 : K * h ≤ ε / 3 := by
    calc K * h ≤ K * (ε / (3 * (K + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nonneg
      _ ≤ (K + 1) * (ε / (3 * (K + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : K + 1 ≠ 0)]
  have h2 : R * modContOn τ f h ≤ ε / 3 := by
    calc R * modContOn τ f h ≤ R * (ε / (3 * (R + 1))) :=
          mul_le_mul_of_nonneg_left hmod_le hrG_nonneg
      _ ≤ (R + 1) * (ε / (3 * (R + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [(by positivity : R + 1 ≠ 0)]
  rw [Real.dist_eq]
  change |integralOpTG τ G f y - integralOpTG τ G f x| < ε
  linarith [hbound, h1, h2]

/-- Schauder fixed-point solver for the nonlinear integral equation on `[τ, 1]`: if `G` is `C¹`
with `rGConst τ G < 1` and `0 ≤ g₁ ≤ g₂ ≤ G` form a continuous ordered sub/supersolution pair for
`integralOpTG τ G`, then `integralEqLHS τ f a = G a` admits a `C¹` solution `f` satisfying
`g₁ ≤ f ≤ g₂` on `[τ, 1]`. -/
theorem schauder_integralEq_solution {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {G g₁ g₂ : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (Icc τ 1)) (hrG : rGConst τ G < 1)
    (hg₁_cont : ContinuousOn g₁ (Icc τ 1)) (hg₂_cont : ContinuousOn g₂ (Icc τ 1))
    (horder : ∀ x ∈ Icc τ 1, 0 ≤ g₁ x ∧ g₁ x ≤ g₂ x ∧ g₂ x ≤ G x)
    (hsub : ∀ a ∈ Icc τ 1, integralOpTG τ G g₁ a ≤ g₂ a)
    (hsuper : ∀ a ∈ Icc τ 1, g₁ a ≤ integralOpTG τ G g₂ a) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc τ 1) ∧
      (∀ x ∈ Icc τ 1, g₁ x ≤ f x ∧ f x ≤ g₂ x) ∧
      (∀ a ∈ Icc τ 1, integralEqLHS τ f a = G a) := by
  have hGc : ContinuousOn G (Icc τ 1) := hG.continuousOn
  obtain ⟨L_G, B, hG_lip, hG_bdd⟩ := lipschitz_bdd_of_contDiffOn hτ1 hG
  have hG_nonneg : ∀ x ∈ Icc τ 1, 0 ≤ G x := fun x hx ↦
    ((horder x hx).1.trans (horder x hx).2.1).trans (horder x hx).2.2
  have hrG_nonneg : 0 ≤ rGConst τ G := by
    simpa using rG_integrand_le_rGConst hτ0 hGc ⟨le_rfl, hτ1.le⟩
  let R : ℝ≥0 := Real.toNNReal (rGConst τ G)
  have hR_val : (R : ℝ) = rGConst τ G := Real.coe_toNNReal _ hrG_nonneg
  have hR_lt : (R : ℝ) < 1 := hR_val ▸ hrG
  have h1R_pos : 0 < 1 - (R : ℝ) := by linarith
  let K_const : ℝ≥0 := L_G + B ^ 2 / Real.toNNReal τ
  have hK_val : (K_const : ℝ) = (L_G : ℝ) + (B : ℝ) ^ 2 / τ := by
    simp [K_const, Real.coe_toNNReal _ hτ0.le]
  let M : ℝ≥0 := K_const / Real.toNNReal (1 - (R : ℝ))
  have hM_step : (K_const : ℝ) + (R : ℝ) * (M : ℝ) ≤ (M : ℝ) := by
    have hM_eq : (M : ℝ) = (K_const : ℝ) / (1 - (R : ℝ)) := by
      simp only [M, NNReal.coe_div, Real.coe_toNNReal _ h1R_pos.le]
    have hcalc : (K_const : ℝ) + (R : ℝ) * (M : ℝ) = (M : ℝ) := by
      rw [hM_eq]; field_simp [h1R_pos.ne']; ring
    exact hcalc.le
  have : CompactSpace (Icc τ 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Icc τ 1) := ⟨⟨τ, left_mem_Icc.mpr hτ1.le⟩⟩
  let S_M : Set C(Icc τ 1, ℝ) :=
    {F | (∀ x : Icc τ 1, g₁ x ≤ F x ∧ F x ≤ g₂ x) ∧ LipschitzWith M F}
  have hS_closed : IsClosed S_M := by
    have hcl1 : IsClosed {F : C(Icc τ 1, ℝ) | ∀ x : Icc τ 1, g₁ x ≤ F x ∧ F x ≤ g₂ x} := by
      rw [show {F : C(Icc τ 1, ℝ) | ∀ x : Icc τ 1, g₁ x ≤ F x ∧ F x ≤ g₂ x} =
          ⋂ x : Icc τ 1, {F | g₁ x ≤ F x} ∩ {F | F x ≤ g₂ x} by ext F; simp]
      exact isClosed_iInter fun x ↦ (isClosed_le continuous_const (continuous_eval_const x)).inter
        (isClosed_le (continuous_eval_const x) continuous_const)
    have hcl2 : IsClosed {F : C(Icc τ 1, ℝ) | LipschitzWith M F} := by
      rw [show {F : C(Icc τ 1, ℝ) | LipschitzWith M F} =
          ⋂ (x : Icc τ 1) (y : Icc τ 1), {F | dist (F x) (F y) ≤ (M : ℝ) * dist x y} by
        ext F; simp only [lipschitzWith_iff_dist_le_mul, mem_iInter, mem_ofPred_eq]]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
    exact hcl1.inter hcl2
  have hS_compact : IsCompact S_M := by
    have hequi : Equicontinuous fun F : S_M ↦ ⇑(F : C(Icc τ 1, ℝ)) := fun x ↦ by
      rw [Metric.equicontinuousAt_iff]; intro ε hε
      refine ⟨ε / ((M : ℝ) + 1), div_pos hε (by positivity), fun y hy F ↦ ?_⟩
      exact ((F.2.2.dist_le_mul x y).trans (by gcongr; linarith)).trans_lt
        ((mul_lt_mul_of_pos_left (dist_comm y x ▸ hy) (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity)))
    exact (Subtype.range_coe ▸ ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun x ↦ ⟨Icc (g₁ x) (g₂ x), isCompact_Icc, fun F ↦ F.2.1 x⟩).of_isClosed_subset
      hS_closed subset_closure
  have hS_conv : Convex ℝ S_M := by
    rintro F₁ ⟨hF₁_bd, hF₁_lip⟩ F₂ ⟨hF₂_bd, hF₂_lip⟩ a b ha hb hab
    refine ⟨fun x ↦ ?_, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact ⟨(by rw [← add_mul, hab, one_mul] : a * g₁ x + b * g₁ x = g₁ x).symm.trans_le
              (add_le_add (mul_le_mul_of_nonneg_left (hF₁_bd x).1 ha)
                (mul_le_mul_of_nonneg_left (hF₂_bd x).1 hb)),
             (add_le_add (mul_le_mul_of_nonneg_left (hF₁_bd x).2 ha)
                (mul_le_mul_of_nonneg_left (hF₂_bd x).2 hb)).trans_eq
              (by rw [← add_mul, hab, one_mul])⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Real.dist_eq]
      rw [show (a * F₁ x + b * F₂ x) - (a * F₁ y + b * F₂ y) =
          a * (F₁ x - F₁ y) + b * (F₂ x - F₂ y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, ← Real.dist_eq, ← Real.dist_eq]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hF₁_lip.dist_le_mul x y) ha)
        (mul_le_mul_of_nonneg_left (hF₂_lip.dist_le_mul x y) hb)).trans_eq
        (by rw [← add_mul, hab, one_mul])
  let uv : ℕ → (ℝ → ℝ) × (ℝ → ℝ) :=
    Nat.rec (g₁, g₂) fun _ p ↦ (integralOpTG τ G p.2, integralOpTG τ G p.1)
  let u : ℕ → ℝ → ℝ := fun n ↦ (uv n).1
  let v : ℕ → ℝ → ℝ := fun n ↦ (uv n).2
  have huv_inv : ∀ n : ℕ, ContinuousOn (u n) (Icc τ 1) ∧ ContinuousOn (v n) (Icc τ 1) ∧
      ∀ x ∈ Icc τ 1, g₁ x ≤ u n x ∧ u n x ≤ u (n + 1) x ∧ u (n + 1) x ≤ v (n + 1) x ∧
        v (n + 1) x ≤ v n x ∧ v n x ≤ g₂ x := by
    intro n; induction n with
    | zero =>
      refine ⟨hg₁_cont, hg₂_cont, fun x hx ↦ ⟨le_rfl, hsuper x hx, ?_, hsub x hx, le_rfl⟩⟩
      exact integralOpTG_anti_on hτ0 hg₁_cont hg₂_cont (fun z hz ↦ (horder z hz).1)
        (fun z hz ↦ (horder z hz).2.1) hx
    | succ n ih =>
      rcases ih with ⟨hun_c, hvn_c, hchain⟩
      have hun_bd : ∀ x ∈ Icc τ 1, 0 ≤ u n x ∧ u n x ≤ G x := fun x hx ↦
        ⟨(horder x hx).1.trans (hchain x hx).1,
         ((hchain x hx).2.1.trans ((hchain x hx).2.2.1.trans
           ((hchain x hx).2.2.2.1.trans (hchain x hx).2.2.2.2))).trans (horder x hx).2.2⟩
      have hvn_bd : ∀ x ∈ Icc τ 1, 0 ≤ v n x ∧ v n x ≤ G x := fun x hx ↦
        ⟨(horder x hx).1.trans ((hchain x hx).1.trans ((hchain x hx).2.1.trans
          ((hchain x hx).2.2.1.trans (hchain x hx).2.2.2.1))),
         (hchain x hx).2.2.2.2.trans (horder x hx).2.2⟩
      have hu_succ_c : ContinuousOn (u (n + 1)) (Icc τ 1) :=
        continuousOn_integralOpTG hτ0 hτ1.le hG_lip hG_nonneg hG_bdd hvn_c hvn_bd
      have hv_succ_c : ContinuousOn (v (n + 1)) (Icc τ 1) :=
        continuousOn_integralOpTG hτ0 hτ1.le hG_lip hG_nonneg hG_bdd hun_c hun_bd
      refine ⟨hu_succ_c, hv_succ_c, fun x hx ↦ ?_⟩
      have h1 : g₁ x ≤ u (n + 1) x := (hchain x hx).1.trans (hchain x hx).2.1
      have h2 : u (n + 1) x ≤ u (n + 2) x := integralOpTG_anti_on hτ0 hv_succ_c hvn_c
        (fun z hz ↦ (horder z hz).1.trans ((hchain z hz).1.trans
          ((hchain z hz).2.1.trans (hchain z hz).2.2.1)))
        (fun z hz ↦ (hchain z hz).2.2.2.1) hx
      have h3 : u (n + 2) x ≤ v (n + 2) x := integralOpTG_anti_on hτ0 hu_succ_c hv_succ_c
        (fun z hz ↦ (horder z hz).1.trans ((hchain z hz).1.trans (hchain z hz).2.1))
        (fun z hz ↦ (hchain z hz).2.2.1) hx
      have h4 : v (n + 2) x ≤ v (n + 1) x := integralOpTG_anti_on hτ0 hun_c hu_succ_c
        (fun z hz ↦ (hun_bd z hz).1) (fun z hz ↦ (hchain z hz).2.1) hx
      have h5 : v (n + 1) x ≤ g₂ x := (hchain x hx).2.2.2.1.trans (hchain x hx).2.2.2.2
      exact ⟨h1, h2, h3, h4, h5⟩
  have hu_bounds : ∀ n x, x ∈ Icc τ 1 → g₁ x ≤ u n x ∧ u n x ≤ g₂ x := fun n x hx ↦ by
    have hc := (huv_inv n).2.2 x hx
    exact ⟨hc.1, hc.2.1.trans (hc.2.2.1.trans (hc.2.2.2.1.trans hc.2.2.2.2))⟩
  have hu_bd : ∀ n x, x ∈ Icc τ 1 → 0 ≤ u n x ∧ u n x ≤ G x := fun n x hx ↦
    ⟨(horder x hx).1.trans (hu_bounds n x hx).1, (hu_bounds n x hx).2.trans (horder x hx).2.2⟩
  have hv_bd : ∀ n x, x ∈ Icc τ 1 → 0 ≤ v n x ∧ v n x ≤ G x := fun n x hx ↦ by
    have hc := (huv_inv n).2.2 x hx
    exact ⟨(horder x hx).1.trans (hc.1.trans (hc.2.1.trans (hc.2.2.1.trans hc.2.2.2.1))),
      hc.2.2.2.2.trans (horder x hx).2.2⟩
  have hmod_uv : ∀ n : ℕ, ∀ h ≥ 0,
      max (modContOn τ (u n) h) (modContOn τ (v n) h) ≤
        (M : ℝ) * h + (R : ℝ) ^ n * (B : ℝ) := by
    intro n; induction n with
    | zero =>
      intro h hh
      have hu0 : modContOn τ (u 0) h ≤ B := modContOn_le hτ1.le hh
        fun x hx ↦ ⟨(hu_bd 0 x hx).1, (hu_bd 0 x hx).2.trans (hG_bdd x hx)⟩
      have hv0 : modContOn τ (v 0) h ≤ B := modContOn_le hτ1.le hh
        fun x hx ↦ ⟨(hv_bd 0 x hx).1, (hv_bd 0 x hx).2.trans (hG_bdd x hx)⟩
      have hm_nonneg : 0 ≤ (M : ℝ) * h := mul_nonneg M.coe_nonneg hh
      simpa using max_le (hu0.trans (by linarith)) (hv0.trans (by linarith))
    | succ n ih =>
      intro h hh
      have ih_h := ih h hh
      have hmod_u : modContOn τ (u (n + 1)) h ≤ (M : ℝ) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by
        have hstep := (modContOn_integralOpTG hτ0 hτ1.le hh hG_lip hG_nonneg hG_bdd
          (huv_inv n).2.1 (hv_bd n)).2
        rw [← hK_val, ← hR_val] at hstep
        have hv_le : modContOn τ (v n) h ≤ (M : ℝ) * h + (R : ℝ) ^ n * (B : ℝ) :=
          (le_max_right _ _).trans ih_h
        calc modContOn τ (u (n + 1)) h
            ≤ (K_const : ℝ) * h + (R : ℝ) * modContOn τ (v n) h := hstep
          _ ≤ (K_const : ℝ) * h + (R : ℝ) * ((M : ℝ) * h + (R : ℝ) ^ n * (B : ℝ)) := by gcongr
          _ = ((K_const : ℝ) + (R : ℝ) * (M : ℝ)) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by ring
          _ ≤ (M : ℝ) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by gcongr
      have hmod_v : modContOn τ (v (n + 1)) h ≤ (M : ℝ) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by
        have hstep := (modContOn_integralOpTG hτ0 hτ1.le hh hG_lip hG_nonneg hG_bdd
          (huv_inv n).1 (hu_bd n)).2
        rw [← hK_val, ← hR_val] at hstep
        have hu_le : modContOn τ (u n) h ≤ (M : ℝ) * h + (R : ℝ) ^ n * (B : ℝ) :=
          (le_max_left _ _).trans ih_h
        calc modContOn τ (v (n + 1)) h
            ≤ (K_const : ℝ) * h + (R : ℝ) * modContOn τ (u n) h := hstep
          _ ≤ (K_const : ℝ) * h + (R : ℝ) * ((M : ℝ) * h + (R : ℝ) ^ n * (B : ℝ)) := by gcongr
          _ = ((K_const : ℝ) + (R : ℝ) * (M : ℝ)) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by ring
          _ ≤ (M : ℝ) * h + (R : ℝ) ^ (n + 1) * (B : ℝ) := by gcongr
      exact max_le hmod_u hmod_v
  let uInf : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, u n x
  have huInf_bdd : ∀ x ∈ Icc τ 1, BddAbove (range (fun n ↦ u n x)) := fun x hx ↦
    ⟨g₂ x, by rintro _ ⟨n, rfl⟩; exact (hu_bounds n x hx).2⟩
  have huInf_tendsto : ∀ x ∈ Icc τ 1, Tendsto (fun n ↦ u n x) atTop (𝓝 (uInf x)) := fun x hx ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ ((huv_inv n).2.2 x hx).2.1)
      (huInf_bdd x hx)
  have huInf_bd : ∀ x ∈ Icc τ 1, g₁ x ≤ uInf x ∧ uInf x ≤ g₂ x := fun x hx ↦
    ⟨(hu_bounds 0 x hx).1.trans (le_ciSup (huInf_bdd x hx) 0),
     ciSup_le fun n ↦ (hu_bounds n x hx).2⟩
  have huInf_lip : LipschitzOnWith M uInf (Icc τ 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq]
    have hpt : ∀ n : ℕ, |u n a - u n b| ≤ (M : ℝ) * |a - b| + (R : ℝ) ^ n * (B : ℝ) := fun n ↦ by
      have hle_mod : |u n a - u n b| ≤ modContOn τ (u n) |a - b| := abs_sub_le_modContOn
        (fun z hz ↦ ⟨(hu_bd n z hz).1, (hu_bd n z hz).2.trans (hG_bdd z hz)⟩) ha hb le_rfl
      exact hle_mod.trans ((le_max_left _ _).trans (hmod_uv n |a - b| (abs_nonneg _)))
    have h_lhs : Tendsto (fun n ↦ |u n a - u n b|) atTop (𝓝 |uInf a - uInf b|) :=
      ((huInf_tendsto a ha).sub (huInf_tendsto b hb)).abs
    have h_rhs : Tendsto (fun n ↦ (M : ℝ) * |a - b| + (R : ℝ) ^ n * (B : ℝ)) atTop
        (𝓝 ((M : ℝ) * |a - b|)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one R.coe_nonneg hR_lt).mul_const (B : ℝ))
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs hpt
  have hS_ne : S_M.Nonempty :=
    ⟨⟨(Icc τ 1).domRestrict uInf, huInf_lip.continuousOn.domRestrict⟩,
      ⟨fun x ↦ huInf_bd x.1 x.2, lipschitzOnWith_iff_restrict.mp huInf_lip⟩⟩
  let extF : C(Icc τ 1, ℝ) → ℝ → ℝ := fun F x ↦ F ⟨clampIcc τ x, clampIcc_mem hτ1.le x⟩
  have hextF_eq : ∀ (F : C(Icc τ 1, ℝ)) {x : ℝ} (hx : x ∈ Icc τ 1),
      extF F x = F ⟨x, hx⟩ := fun F _ hx ↦ by
    simp only [extF]; congr 1; exact Subtype.ext (clampIcc_eq_self hx)
  have hextF_lip : ∀ F : S_M, LipschitzOnWith M (extF F.1) (Icc τ 1) := fun F ↦
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [hextF_eq F.1 hx, hextF_eq F.1 hy]; exact F.2.2.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hT_mem : ∀ F : S_M,
      (∀ x : Icc τ 1, g₁ x ≤ integralOpTG τ G (extF F.1) x ∧
        integralOpTG τ G (extF F.1) x ≤ g₂ x) ∧
      LipschitzOnWith M (integralOpTG τ G (extF F.1)) (Icc τ 1) := fun F ↦ by
    have hF_c : ContinuousOn (extF F.1) (Icc τ 1) := (hextF_lip F).continuousOn
    have hF_bd : ∀ x ∈ Icc τ 1, 0 ≤ extF F.1 x ∧ extF F.1 x ≤ G x := fun x hx ↦ by
      rw [hextF_eq F.1 hx]
      exact ⟨(horder x hx).1.trans (F.2.1 ⟨x, hx⟩).1, (F.2.1 ⟨x, hx⟩).2.trans (horder x hx).2.2⟩
    refine ⟨fun x ↦ ⟨(hsuper x.1 x.2).trans (integralOpTG_anti_on hτ0 hF_c hg₂_cont
        (fun z hz ↦ (hF_bd z hz).1) (fun z hz ↦ hextF_eq F.1 hz ▸ (F.2.1 ⟨z, hz⟩).2) x.2),
      (integralOpTG_anti_on hτ0 hg₁_cont hF_c
        (fun z hz ↦ (horder z hz).1) (fun z hz ↦ hextF_eq F.1 hz ▸ (F.2.1 ⟨z, hz⟩).1) x.2).trans
        (hsub x.1 x.2)⟩, ?_⟩
    refine (lipschitzOnWith_integralOpTG hτ0 hG_lip hG_nonneg hG_bdd (hextF_lip F) hF_bd).weaken ?_
    rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ hrG_nonneg, ← hR_val]
    simpa [K_const] using hM_step
  let T_fun : S_M → S_M := fun F ↦
    ⟨⟨(Icc τ 1).domRestrict (integralOpTG τ G (extF F.1)), (hT_mem F).2.continuousOn.domRestrict⟩,
     ⟨(hT_mem F).1, lipschitzOnWith_iff_restrict.mp (hT_mem F).2⟩⟩
  have hT_cont : Continuous T_fun := by
    refine continuous_induced_rng.mpr (Metric.continuous_iff.mpr fun F₁ ε hε ↦ ?_)
    refine ⟨ε / (2 * (B : ℝ) + 1), div_pos hε (by positivity), fun F₂ hdist ↦ ?_⟩
    have hpt_d : ∀ {y : ℝ} (hy : y ∈ Icc τ 1), |extF F₂.1 y - extF F₁.1 y| ≤ dist F₂.1 F₁.1 :=
      fun {y} hy ↦ by
        rw [hextF_eq F₂.1 hy, hextF_eq F₁.1 hy, ← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (f := F₂.1) (g := F₁.1) ⟨y, hy⟩
    have hpt_b : ∀ (F : S_M) {y : ℝ} (hy : y ∈ Icc τ 1), |extF F.1 y| ≤ B := fun F {y} hy ↦ by
      rw [hextF_eq F.1 hy, abs_of_nonneg ((horder _ hy).1.trans (F.2.1 ⟨y, hy⟩).1)]
      exact (F.2.1 ⟨y, hy⟩).2.trans ((horder _ hy).2.2.trans (hG_bdd _ hy))
    have hle_pt : dist (T_fun F₂).1 (T_fun F₁).1 ≤ 2 * (B : ℝ) * dist F₂.1 F₁.1 := by
      rw [ContinuousMap.dist_le (by positivity)]; intro a
      have ha0 : 0 < (a : ℝ) := lt_of_lt_of_le hτ0 a.2.1
      have hsub_int := intervalIntegral.integral_sub
        (intervalIntegrable_scaled_prod hτ0 a.2 (hextF_lip F₂).continuousOn
          (hextF_lip F₂).continuousOn)
        (intervalIntegrable_scaled_prod hτ0 a.2 (hextF_lip F₁).continuousOn
          (hextF_lip F₁).continuousOn)
      have h1 : (T_fun F₂).1 a - (T_fun F₁).1 a = -((a : ℝ)⁻¹ * ∫ x in τ..(a : ℝ),
          (extF F₂.1 x * extF F₂.1 ((a : ℝ)⁻¹ * x) -
            extF F₁.1 x * extF F₁.1 ((a : ℝ)⁻¹ * x))) := by
        change integralOpTG τ G (extF F₂.1) a.1 - integralOpTG τ G (extF F₁.1) a.1 = _
        rw [integralOpTG_def, integralOpTG_def, hsub_int]; ring
      rw [Real.dist_eq, h1, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr ha0), ← Real.norm_eq_abs]
      have hnorm_le : ‖∫ x in τ..(a : ℝ), (extF F₂.1 x * extF F₂.1 ((a : ℝ)⁻¹ * x) -
            extF F₁.1 x * extF F₁.1 ((a : ℝ)⁻¹ * x))‖ ≤
          2 * (B : ℝ) * dist F₂.1 F₁.1 * ((a : ℝ) - τ) := by
        rw [← abs_of_nonneg (sub_nonneg.mpr a.2.1)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
        rw [uIoc_of_le a.2.1] at hx
        obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 a.2 ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, show extF F₂.1 x * extF F₂.1 ((a : ℝ)⁻¹ * x) -
            extF F₁.1 x * extF F₁.1 ((a : ℝ)⁻¹ * x) =
            (extF F₂.1 x - extF F₁.1 x) * extF F₂.1 ((a : ℝ)⁻¹ * x) +
              extF F₁.1 x * (extF F₂.1 ((a : ℝ)⁻¹ * x) - extF F₁.1 ((a : ℝ)⁻¹ * x)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul (hpt_d hx1) (hpt_b F₂ hax1) (abs_nonneg _) dist_nonneg)
          (mul_le_mul (hpt_b F₁ hx1) (hpt_d hax1) (abs_nonneg _) B.coe_nonneg)).trans_eq
          (by ring)
      exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr ha0.le)).trans
        ((by ring : (a : ℝ)⁻¹ * (2 * (B : ℝ) * dist F₂.1 F₁.1 * ((a : ℝ) - τ)) =
            2 * (B : ℝ) * dist F₂.1 F₁.1 * (((a : ℝ) - τ) / (a : ℝ))).trans_le
          ((mul_le_mul_of_nonneg_left ((div_le_one ha0).mpr (by linarith [hτ0]))
            (by positivity)).trans_eq (mul_one _)))
    change dist (T_fun F₂).1 (T_fun F₁).1 < ε
    have hdist' : dist F₂.1 F₁.1 < ε / (2 * (B : ℝ) + 1) := hdist
    exact (hle_pt.trans (by nlinarith [(dist_nonneg : 0 ≤ dist F₂.1 F₁.1)] :
      _ ≤ (2 * (B : ℝ) + 1) * dist F₂.1 F₁.1)).trans_lt
      ((mul_lt_mul_of_pos_left hdist' (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))
  obtain ⟨F₀, hF₀_fix⟩ :=
    TauCeti.schauderFixedPoint_compactConvex hS_compact hS_conv hS_ne ⟨T_fun, hT_cont⟩
  let f₀ : ℝ → ℝ := extF F₀.1
  have hf₀_lip : LipschitzOnWith M f₀ (Icc τ 1) := hextF_lip F₀
  let f : ℝ → ℝ := fun a ↦ G a - globalConvJ τ f₀ a
  have hf_eq_f₀ : ∀ a ∈ Icc τ 1, f a = f₀ a := fun a ha ↦ by
    have hfix_pt : (T_fun F₀).1 ⟨a, ha⟩ = F₀.1 ⟨a, ha⟩ :=
      congrArg (fun S : S_M ↦ S.1 ⟨a, ha⟩) hF₀_fix
    dsimp [f]; rw [globalConvJ_eq_on_Icc hτ0 hf₀_lip.continuousOn ha, ← integralOpTG_def]
    exact hfix_pt.trans (hextF_eq F₀.1 ha).symm
  refine ⟨f, hG.sub ((contDiffOn_globalConvJ hτ1.le hf₀_lip).mono fun x hx ↦
    lt_of_lt_of_le hτ0 hx.1), fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hf_eq_f₀ x hx]; dsimp only [f₀]; rw [hextF_eq F₀.1 hx]; exact F₀.2.1 ⟨x, hx⟩
  · rw [← integralOpTG_eq_self_iff]
    have hcongr_int : ∫ x in τ..a, f x * f (a⁻¹ * x) = ∫ x in τ..a, f₀ x * f₀ (a⁻¹ * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le ha.1] at hx; obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
        rw [hf_eq_f₀ x hx1, hf_eq_f₀ _ hax1]
    rw [integralOpTG_def, hcongr_int, ← globalConvJ_eq_on_Icc hτ0 hf₀_lip.continuousOn ha]

/-! ### 3. Monotone Modified Iterates for Sub/Supersolutions -/

/-- Each modified iterate `integralIter τ G k` is Lipschitz and satisfies `0 ≤ f_k ≤ G` on
`[τ, 1]` whenever `G` is `C¹` and nonnegative on `[τ, 1]`. -/
theorem integralIter_lipschitz_and_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (Icc τ 1)) (hG0 : ∀ x ∈ Icc τ 1, 0 ≤ G x) :
    ∀ k : ℕ, (∃ M : ℝ≥0, LipschitzOnWith M (integralIter τ G k) (Icc τ 1)) ∧
      (∀ x ∈ Icc τ 1, 0 ≤ integralIter τ G k x ∧ integralIter τ G k x ≤ G x) := by
  obtain ⟨L_G, B, hG_lip, hG_bdd⟩ := lipschitz_bdd_of_contDiffOn hτ1 hG
  intro k; induction k with
  | zero => exact ⟨⟨L_G, hG_lip⟩, fun x hx ↦ ⟨hG0 x hx, le_rfl⟩⟩
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hbd⟩ := ih
    rw [integralIter_succ]
    have hTG_lip := lipschitzOnWith_integralOpTG hτ0 hG_lip hG0 hG_bdd hM hbd
    refine ⟨⟨_, (LipschitzWith.id.const_max 0).comp_lipschitzOnWith hTG_lip⟩, fun x hx ↦ ?_⟩
    rw [integralOpTGMod_def]; refine ⟨le_max_left _ _, max_le (hG0 x hx) ?_⟩
    rw [integralOpTG_def]
    have hint0 : 0 ≤ ∫ y in τ..x, integralIter τ G k y * integralIter τ G k (x⁻¹ * y) :=
      intervalIntegral.integral_nonneg hx.1 fun y hy ↦
        mul_nonneg (hbd y (mem_Icc_of_scaled hτ0 hx hy).1).1
          (hbd _ (mem_Icc_of_scaled hτ0 hx hy).2).1
    linarith [mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hτ0 hx.1).le) hint0]

/-- If the third modified iterate `integralIter τ G 3` is strictly positive on `[τ, 1]`, then
`(integralIter τ G 3, integralIter τ G 2)` forms an ordered sub/supersolution pair for
`integralOpTG τ G`. -/
theorem sub_super_of_integralIter_three_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 1 G (Icc τ 1)) (hG0 : ∀ x ∈ Icc τ 1, 0 ≤ G x)
    (hf3_pos : ∀ x ∈ Icc τ 1, 0 < integralIter τ G 3 x) :
    ∃ L₁ : ℝ≥0, LipschitzOnWith L₁ (integralIter τ G 3) (Icc τ 1) ∧
      ContinuousOn (integralIter τ G 2) (Icc τ 1) ∧
      (∀ x ∈ Icc τ 1, 0 < integralIter τ G 3 x ∧
        integralIter τ G 3 x ≤ integralIter τ G 2 x ∧ integralIter τ G 2 x ≤ G x) ∧
      (∀ a ∈ Icc τ 1, integralOpTG τ G (integralIter τ G 3) a ≤ integralIter τ G 2 a) ∧
      (∀ a ∈ Icc τ 1, integralIter τ G 3 a ≤ integralOpTG τ G (integralIter τ G 2) a) := by
  have hiter := integralIter_lipschitz_and_bounds hτ0 hτ1 hG hG0
  obtain ⟨⟨L₃, hL₃⟩, hbd₃⟩ := hiter 3
  obtain ⟨⟨L₂, hL₂⟩, hbd₂⟩ := hiter 2
  obtain ⟨⟨L₁', hL₁'⟩, hbd₁⟩ := hiter 1
  have anti_mod : ∀ {u v : ℝ → ℝ}, ContinuousOn u (Icc τ 1) → ContinuousOn v (Icc τ 1) →
      (∀ x ∈ Icc τ 1, 0 ≤ u x) → (∀ x ∈ Icc τ 1, u x ≤ v x) →
      ∀ a ∈ Icc τ 1, integralOpTGMod τ G v a ≤ integralOpTGMod τ G u a :=
    fun huc hvc hu0 huv a ha ↦ max_le_max_left 0 (integralOpTG_anti_on hτ0 huc hvc hu0 huv ha)
  have hf1_le_f0 : ∀ x ∈ Icc τ 1, integralIter τ G 1 x ≤ integralIter τ G 0 x :=
    fun x hx ↦ (hbd₁ x hx).2
  have hf2_ge_f1 : ∀ x ∈ Icc τ 1, integralIter τ G 1 x ≤ integralIter τ G 2 x := fun x hx ↦ by
    rw [integralIter_succ τ G 1, integralIter_succ τ G 0]
    exact anti_mod hL₁'.continuousOn hG.continuousOn (fun y hy ↦ (hbd₁ y hy).1) hf1_le_f0 x hx
  have hf3_le_f2 : ∀ x ∈ Icc τ 1, integralIter τ G 3 x ≤ integralIter τ G 2 x := fun x hx ↦ by
    rw [integralIter_succ τ G 2, integralIter_succ τ G 1]
    exact anti_mod hL₁'.continuousOn hL₂.continuousOn (fun y hy ↦ (hbd₁ y hy).1) hf2_ge_f1 x hx
  refine ⟨L₃, hL₃, hL₂.continuousOn,
    fun x hx ↦ ⟨hf3_pos x hx, hf3_le_f2 x hx, (hbd₂ x hx).2⟩, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · calc integralOpTG τ G (integralIter τ G 3) a
        ≤ integralOpTGMod τ G (integralIter τ G 3) a := le_max_right 0 _
      _ ≤ integralOpTGMod τ G (integralIter τ G 1) a :=
          anti_mod hL₁'.continuousOn hL₃.continuousOn (fun y hy ↦ (hbd₁ y hy).1)
            (fun y hy ↦ by
              rw [integralIter_succ τ G 2, integralIter_succ τ G 0]
              exact anti_mod hL₂.continuousOn hG.continuousOn
                (fun z hz ↦ (hbd₂ z hz).1) (fun z hz ↦ (hbd₂ z hz).2) y hy) a ha
      _ = integralIter τ G 2 a := (integralIter_succ τ G 1).symm ▸ rfl
  · have hpos := hf3_pos a ha
    rw [integralIter_succ τ G 2, integralOpTGMod_def] at hpos ⊢
    exact max_le ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)).le le_rfl

end Papers.arxiv_2307_07679
