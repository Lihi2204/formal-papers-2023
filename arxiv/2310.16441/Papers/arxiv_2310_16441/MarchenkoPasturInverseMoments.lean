module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import TauCeti.Probability.Distributions.Semicircle.InverseMoment

/-!
# Negative Moments of the Underparameterized Marchenko-Pastur Law

This module evaluates the first two negative moments of the Marchenko-Pastur probability measure
`ProbabilityTheory.marchenkoPasturMeasure lam` in the underparameterized regime `0 < lam < 1`
by differentiating the shifted semicircle resolvent transform with respect to the spectral shift.

## Main declarations

- `integral_inv_marchenkoPasturMeasure`: `∫ ν, ν⁻¹ dMP(λ) = (1 - λ)⁻¹` for `0 < λ < 1`.
- `integral_inv_sq_marchenkoPasturMeasure`: `∫ ν, ν⁻² dMP(λ) = (1 - λ)⁻³` for `0 < λ < 1`.
- `ae_ge_lowerEdge_marchenkoPasturMeasure`: almost-everywhere spectral lower bound
  `marchenkoPasturLowerEdge λ ≤ ν` for `0 < λ < 1`.

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.3 (Eq. `\ref{eq:underparam_WD}` small-`γ` evaluation of
  `∫ ν / (ν + γ/2)² dMP(λ)` and `∫ 1 / (ν + γ/2)² dMP(λ)` as `γ → 0⁺`).

## Formalization notes

None for the negative-moment formulas in this module.
-/

public section

namespace Papers.arxiv_2310_16441

open MeasureTheory Set Topology
open scoped ENNReal NNReal

private lemma semicircle_underparam_lowerEdge {y : ℝ≥0} (hy1 : (y : ℝ) < 1) :
    0 < (1 - Real.sqrt (y : ℝ)) ^ 2 ∧
      1 + (y : ℝ) - 2 * Real.sqrt (y : ℝ) = (1 - Real.sqrt (y : ℝ)) ^ 2 ∧
      ∀ᵐ x ∂TauCeti.Probability.semicircleReal (1 + y) y, (1 - Real.sqrt (y : ℝ)) ^ 2 ≤ x := by
  have hsqrt_lt : Real.sqrt (y : ℝ) < 1 :=
    (Real.sqrt_lt' zero_lt_one).2 (by norm_num; exact hy1)
  have ha_pos : 0 < (1 - Real.sqrt (y : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsqrt_lt)
  have ha_eq : 1 + (y : ℝ) - 2 * Real.sqrt (y : ℝ) = (1 - Real.sqrt (y : ℝ)) ^ 2 := by
    linear_combination -Real.sq_sqrt y.coe_nonneg
  refine ⟨ha_pos, ha_eq, ?_⟩
  filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal (1 + y) y] with x hx
  linarith [hx.1]

private lemma hasDerivAt_semicircle_resolvent_first {y : ℝ≥0} (hy1 : (y : ℝ) < 1) :
    Integrable (fun x : ℝ ↦ -(x ^ 2)⁻¹) (TauCeti.Probability.semicircleReal (1 + y) y) ∧
      HasDerivAt (fun c : ℝ ↦ ∫ x, (x + c)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y)
        (∫ x, -(x ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y) 0 := by
  set σ := TauCeti.Probability.semicircleReal (1 + y) y
  have hprob : IsProbabilityMeasure σ :=
    TauCeti.Probability.isProbabilityMeasure_semicircleReal (1 + y) y
  obtain ⟨ha_pos, _, hae⟩ := semicircle_underparam_lowerEdge hy1
  have h2 : 2 * Real.sqrt (y : ℝ) ≤ 1 + (y : ℝ) := by linarith
  have hF0 : Integrable (fun x : ℝ ↦ (x + (0 : ℝ))⁻¹) σ := by
    simpa using TauCeti.Probability.integrable_inv_semicircleReal h2
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := σ) (F := fun c x : ℝ ↦ (x + c)⁻¹) (F' := fun c x : ℝ ↦ -((x + c) ^ 2)⁻¹)
    (s := Ioi (-((1 - Real.sqrt (y : ℝ)) ^ 2 / 2)))
    (Ioi_mem_nhds (neg_lt_zero.mpr (half_pos ha_pos)))
    (.of_forall fun c ↦ (by fun_prop : Measurable fun x : ℝ ↦ (x + c)⁻¹).aestronglyMeasurable)
    hF0
    (by fun_prop : Measurable fun x : ℝ ↦ -((x + 0) ^ 2)⁻¹).aestronglyMeasurable
    (bound := fun _ ↦ ((1 - Real.sqrt (y : ℝ)) ^ 2 / 2)⁻¹ ^ 2)
    ?_ (integrable_const _) ?_
  · simpa using hres
  · filter_upwards [hae] with x hx c hc
    rw [Set.mem_Ioi] at hc
    have hxc : (1 - Real.sqrt (y : ℝ)) ^ 2 / 2 ≤ x + c := by linarith
    have hxc_pos : 0 < x + c := (half_pos ha_pos).trans_le hxc
    rw [norm_neg, Real.norm_of_nonneg (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (half_pos ha_pos) hxc) 2
  · filter_upwards [hae] with x hx c hc
    rw [Set.mem_Ioi] at hc
    have hxc : 0 < x + c := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ x + u) 1 c := by
      simpa using (hasDerivAt_id c).const_add x
    have hd2 := hd1.inv hxc.ne'
    convert hd2 using 1
    field_simp [hxc.ne']

private lemma hasDerivAt_semicircle_resolvent_second {y : ℝ≥0} (hy1 : (y : ℝ) < 1) :
    Integrable (fun x : ℝ ↦ 2 * (x ^ 3)⁻¹) (TauCeti.Probability.semicircleReal (1 + y) y) ∧
      HasDerivAt (fun c : ℝ ↦ ∫ x, -((x + c) ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y)
        (∫ x, 2 * (x ^ 3)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y) 0 := by
  set σ := TauCeti.Probability.semicircleReal (1 + y) y
  have hprob : IsProbabilityMeasure σ :=
    TauCeti.Probability.isProbabilityMeasure_semicircleReal (1 + y) y
  obtain ⟨ha_pos, _, hae⟩ := semicircle_underparam_lowerEdge hy1
  have hF0 : Integrable (fun x : ℝ ↦ -((x + (0 : ℝ)) ^ 2)⁻¹) σ := by
    simpa using (hasDerivAt_semicircle_resolvent_first hy1).1
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := σ) (F := fun c x : ℝ ↦ -((x + c) ^ 2)⁻¹) (F' := fun c x : ℝ ↦ 2 * ((x + c) ^ 3)⁻¹)
    (s := Ioi (-((1 - Real.sqrt (y : ℝ)) ^ 2 / 2)))
    (Ioi_mem_nhds (neg_lt_zero.mpr (half_pos ha_pos)))
    (.of_forall fun c ↦
      (by fun_prop : Measurable fun x : ℝ ↦ -((x + c) ^ 2)⁻¹).aestronglyMeasurable)
    hF0
    (by fun_prop : Measurable fun x : ℝ ↦ 2 * ((x + 0) ^ 3)⁻¹).aestronglyMeasurable
    (bound := fun _ ↦ 2 * ((1 - Real.sqrt (y : ℝ)) ^ 2 / 2)⁻¹ ^ 3)
    ?_ (integrable_const _) ?_
  · simpa using hres
  · filter_upwards [hae] with x hx c hc
    rw [Set.mem_Ioi] at hc
    have hxc : (1 - Real.sqrt (y : ℝ)) ^ 2 / 2 ≤ x + c := by linarith
    have hxc_pos : 0 < x + c := (half_pos ha_pos).trans_le hxc
    rw [Real.norm_of_nonneg (by positivity), ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (half_pos ha_pos) hxc) 3) zero_le_two
  · filter_upwards [hae] with x hx c hc
    rw [Set.mem_Ioi] at hc
    have hxc : 0 < x + c := by linarith
    have hd0 : HasDerivAt (fun u : ℝ ↦ x + u) 1 c := by
      simpa using (hasDerivAt_id c).const_add x
    have hd1 : HasDerivAt (fun u : ℝ ↦ (x + u) ^ 2) (2 * (x + c)) c := by
      convert hd0.mul hd0 using 1
      · ext u; simp only [Pi.mul_apply]; ring
      · ring
    have hd2 := (hd1.inv (pow_ne_zero 2 hxc.ne')).neg
    convert hd2 using 1
    field_simp [hxc.ne']

private lemma semicircle_resolvent_closedForm {y : ℝ≥0} (hy0 : 0 < y)
    {c : ℝ} (hc : -((1 - Real.sqrt (y : ℝ)) ^ 2) < c) :
    (∫ x, (x + c)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y) =
      ((1 + (y : ℝ) + c) - Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) / (2 * (y : ℝ)) := by
  have h2 : 2 * Real.sqrt (y : ℝ) ≤ 1 + (y : ℝ) + c := by
    have ha_eq : 1 + (y : ℝ) - 2 * Real.sqrt (y : ℝ) = (1 - Real.sqrt (y : ℝ)) ^ 2 := by
      linear_combination -Real.sq_sqrt y.coe_nonneg
    linarith
  have hmap : (TauCeti.Probability.semicircleReal (1 + y) y).map (fun x : ℝ ↦ c + 1 * x) =
      TauCeti.Probability.semicircleReal (1 + (y : ℝ) + c) y := by
    rw [TauCeti.Probability.map_affine_semicircleReal]
    congr 1 <;> [ring; simp]
  rw [← TauCeti.Probability.integral_inv_semicircleReal hy0 h2, ← hmap,
    integral_map (by fun_prop) measurable_inv.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [add_comm]

private lemma hasDerivAt_semicircle_closedForm {y : ℝ≥0} (hy0 : 0 < y) (hy1 : (y : ℝ) < 1) :
    HasDerivAt (fun c : ℝ ↦
      ((1 + (y : ℝ) + c) - Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) / (2 * (y : ℝ)))
      (-(1 - (y : ℝ))⁻¹) 0 ∧
    HasDerivAt (fun c : ℝ ↦
      (1 - (1 + (y : ℝ) + c) / Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) / (2 * (y : ℝ)))
      (2 * ((1 - (y : ℝ)) ^ 3)⁻¹) 0 := by
  have hy0' : (0 : ℝ) < (y : ℝ) := hy0
  have h1y : 0 < 1 - (y : ℝ) := sub_pos.mpr hy1
  have hrad0 : (1 + (y : ℝ) + 0) ^ 2 - 4 * (y : ℝ) = (1 - (y : ℝ)) ^ 2 := by ring
  have hsqrt0 : Real.sqrt ((1 + (y : ℝ) + 0) ^ 2 - 4 * (y : ℝ)) = 1 - (y : ℝ) := by
    rw [hrad0, Real.sqrt_sq h1y.le]
  have hd_lin : ∀ c : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + (y : ℝ) + u) 1 c := fun c ↦ by
    simpa using (hasDerivAt_id c).const_add (1 + (y : ℝ))
  have hd_inner : ∀ c : ℝ,
      HasDerivAt (fun u : ℝ ↦ (1 + (y : ℝ) + u) ^ 2 - 4 * (y : ℝ)) (2 * (1 + (y : ℝ) + c)) c := by
    intro c
    simpa using (((hd_lin c).pow 2).sub_const (4 * (y : ℝ)))
  have hd_sqrt0 : HasDerivAt
      (fun u : ℝ ↦ Real.sqrt ((1 + (y : ℝ) + u) ^ 2 - 4 * (y : ℝ)))
      ((1 + (y : ℝ)) / (1 - (y : ℝ))) 0 := by
    have hpos0 : (1 + (y : ℝ) + 0) ^ 2 - 4 * (y : ℝ) ≠ 0 := by
      rw [hrad0]; exact pow_ne_zero 2 h1y.ne'
    have h1 := (hd_inner 0).sqrt hpos0
    rw [hsqrt0] at h1
    convert h1 using 1
    field_simp [h1y.ne']
    ring
  constructor
  · have hnum := ((hd_lin 0).sub hd_sqrt0).div_const (2 * (y : ℝ))
    convert hnum using 1
    field_simp [hy0'.ne', h1y.ne']
    ring
  · have hdiv := (hd_lin 0).div hd_sqrt0 (by rw [hsqrt0]; exact h1y.ne')
    have hquot := (hdiv.const_sub 1).div_const (2 * (y : ℝ))
    rw [hsqrt0] at hquot
    convert hquot using 1
    field_simp [hy0'.ne', h1y.ne']
    ring

private lemma ae_pos_marchenkoPastur_of_lt_one {y : ℝ≥0} (hy1 : (y : ℝ) < 1) :
    ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y, (1 - Real.sqrt (y : ℝ)) ^ 2 ≤ x := by
  have h0 : TauCeti.Probability.marchenkoPastur y {0} = 0 := by
    rw [← ProbabilityTheory.marchenkoPasturMeasure_coe_nnreal]
    exact ProbabilityTheory.marchenkoPasturMeasure_singleton_zero_eq_zero hy1.le
  have hne : ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y, x ≠ 0 := by
    rw [ae_iff]
    simpa using h0
  filter_upwards [TauCeti.Probability.ae_eq_zero_or_mem_Icc_marchenkoPastur y, hne] with x hx hx0
  exact (hx.resolve_left hx0).1

/-- Almost-everywhere lower spectral edge bound `marchenkoPasturLowerEdge λ ≤ ν` for
`0 < λ < 1`. -/
theorem ae_ge_lowerEdge_marchenkoPasturMeasure {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᵐ ν ∂ProbabilityTheory.marchenkoPasturMeasure lam,
      ProbabilityTheory.marchenkoPasturLowerEdge lam ≤ ν := by
  let y : ℝ≥0 := ⟨lam, hlam0.le⟩
  have hmp : ProbabilityTheory.marchenkoPasturMeasure lam = TauCeti.Probability.marchenkoPastur y :=
    ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hlam0.le
  rw [hmp, ProbabilityTheory.marchenkoPasturLowerEdge_def]
  exact ae_pos_marchenkoPastur_of_lt_one hlam1

/-- First negative moment of the underparameterized Marchenko-Pastur law (`0 < λ < 1`):
`∫ ν, ν⁻¹ dMP(λ) = (1 - λ)⁻¹`. -/
theorem integral_inv_marchenkoPasturMeasure {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫ ν, ν⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure lam = (1 - lam)⁻¹ := by
  let y : ℝ≥0 := ⟨lam, hlam0.le⟩
  have hy0 : 0 < y := hlam0
  have hy1 : (y : ℝ) < 1 := hlam1
  obtain ⟨ha_pos, _, _⟩ := semicircle_underparam_lowerEdge hy1
  have hderiv1 := (hasDerivAt_semicircle_resolvent_first hy1).2
  have hderiv2 := (hasDerivAt_semicircle_closedForm hy0 hy1).1
  have hev : (fun c : ℝ ↦
      ((1 + (y : ℝ) + c) - Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) / (2 * (y : ℝ))) =ᶠ[𝓝 0]
      fun c : ℝ ↦ ∫ x, (x + c)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr ha_pos)] with c hc
    exact (semicircle_resolvent_closedForm hy0 hc).symm
  have heq_deriv := (hderiv1.congr_of_eventuallyEq hev).unique hderiv2
  have hsemi_inv2 : ∫ x, (x ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y = (1 - lam)⁻¹ := by
    rw [integral_neg] at heq_deriv
    change -∫ x, (x ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y = -(1 - lam)⁻¹ at heq_deriv
    linarith
  have hmp : ProbabilityTheory.marchenkoPasturMeasure lam = TauCeti.Probability.marchenkoPastur y :=
    ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hlam0.le
  rw [hmp]
  have hae_pos : ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y, 0 < x :=
    (ae_pos_marchenkoPastur_of_lt_one hy1).mono fun _ hx ↦ ha_pos.trans_le hx
  have hsmul := TauCeti.Probability.integral_smul_marchenkoPastur y (fun x : ℝ ↦ (x ^ 2)⁻¹)
  simp only [smul_eq_mul] at hsmul
  have hae_eq : (fun x : ℝ ↦ x⁻¹) =ᵐ[TauCeti.Probability.marchenkoPastur y]
      fun x : ℝ ↦ x * (x ^ 2)⁻¹ := by
    filter_upwards [hae_pos] with x hx
    field_simp [hx.ne']
  rw [integral_congr_ae hae_eq, hsmul, hsemi_inv2]

/-- Second negative moment of the underparameterized Marchenko-Pastur law (`0 < λ < 1`):
`∫ ν, ν⁻² dMP(λ) = (1 - λ)⁻³`. -/
theorem integral_inv_sq_marchenkoPasturMeasure {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∫ ν, (ν ^ 2)⁻¹ ∂ProbabilityTheory.marchenkoPasturMeasure lam = ((1 - lam) ^ 3)⁻¹ := by
  let y : ℝ≥0 := ⟨lam, hlam0.le⟩
  have hy0 : 0 < y := hlam0
  have hy1 : (y : ℝ) < 1 := hlam1
  obtain ⟨ha_pos, _, hae⟩ := semicircle_underparam_lowerEdge hy1
  have hderiv1 := (hasDerivAt_semicircle_resolvent_second hy1).2
  have hderiv2 := (hasDerivAt_semicircle_closedForm hy0 hy1).2
  have hev : (fun c : ℝ ↦
      (1 - (1 + (y : ℝ) + c) / Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) /
        (2 * (y : ℝ))) =ᶠ[𝓝 0]
      fun c : ℝ ↦ ∫ x, -((x + c) ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y := by
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr ha_pos)] with c hc
    rw [Set.mem_Ioi] at hc
    have h2 : 2 * Real.sqrt (y : ℝ) < 1 + (y : ℝ) + c := by
      have ha_eq : 1 + (y : ℝ) - 2 * Real.sqrt (y : ℝ) = (1 - Real.sqrt (y : ℝ)) ^ 2 := by
        linear_combination -Real.sq_sqrt y.coe_nonneg
      linarith
    have hrad_pos : 0 < (1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ) := by
      have hsq : (2 * Real.sqrt (y : ℝ)) ^ 2 < (1 + (y : ℝ) + c) ^ 2 :=
        pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      nlinarith [Real.sq_sqrt y.coe_nonneg]
    have hd_lin : HasDerivAt (fun u : ℝ ↦ 1 + (y : ℝ) + u) 1 c := by
      simpa using (hasDerivAt_id c).const_add (1 + (y : ℝ))
    have hd_inner :
        HasDerivAt (fun u : ℝ ↦ (1 + (y : ℝ) + u) ^ 2 - 4 * (y : ℝ)) (2 * (1 + (y : ℝ) + c)) c := by
      simpa using (((hd_lin.pow 2).sub_const (4 * (y : ℝ))))
    have hd_sqrt := hd_inner.sqrt hrad_pos.ne'
    have hd_cf : HasDerivAt (fun u : ℝ ↦
        ((1 + (y : ℝ) + u) - Real.sqrt ((1 + (y : ℝ) + u) ^ 2 - 4 * (y : ℝ))) / (2 * (y : ℝ)))
        ((1 - (1 + (y : ℝ) + c) / Real.sqrt ((1 + (y : ℝ) + c) ^ 2 - 4 * (y : ℝ))) /
          (2 * (y : ℝ))) c := by
      have hnum := (hd_lin.sub hd_sqrt).div_const (2 * (y : ℝ))
      convert hnum using 1
      field_simp [hrad_pos.ne', hlam0.ne']
    have hev_c : (fun u : ℝ ↦
        ((1 + (y : ℝ) + u) - Real.sqrt ((1 + (y : ℝ) + u) ^ 2 - 4 * (y : ℝ))) /
          (2 * (y : ℝ))) =ᶠ[𝓝 c]
        fun u : ℝ ↦ ∫ x, (x + u)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y := by
      filter_upwards [Ioi_mem_nhds hc] with u hu
      exact (semicircle_resolvent_closedForm hy0 hu).symm
    have hF0_c :
        Integrable (fun x : ℝ ↦ (x + c)⁻¹) (TauCeti.Probability.semicircleReal (1 + y) y) := by
      have hmap : (TauCeti.Probability.semicircleReal (1 + y) y).map (fun x : ℝ ↦ c + 1 * x) =
          TauCeti.Probability.semicircleReal (1 + (y : ℝ) + c) y := by
        rw [TauCeti.Probability.map_affine_semicircleReal]
        congr 1 <;> [ring; simp]
      have hint_map : Integrable (fun z : ℝ ↦ z⁻¹)
          ((TauCeti.Probability.semicircleReal (1 + y) y).map (fun x : ℝ ↦ c + 1 * x)) := by
        rw [hmap]
        exact TauCeti.Probability.integrable_inv_semicircleReal h2.le
      rw [integrable_map_measure measurable_inv.aestronglyMeasurable (by fun_prop)] at hint_map
      exact hint_map.congr (.of_forall fun x ↦ congrArg Inv.inv (by ring))
    set c₀ := (c - (1 - Real.sqrt (y : ℝ)) ^ 2) / 2
    have hc₀_lt : c₀ < c := by dsimp [c₀]; linarith
    have hc₀_pos : 0 < c₀ + (1 - Real.sqrt (y : ℝ)) ^ 2 := by dsimp [c₀]; linarith
    have hd_int :
        HasDerivAt (fun u : ℝ ↦ ∫ x, (x + u)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y)
        (∫ x, -((x + c) ^ 2)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y) c := by
      have hd1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := TauCeti.Probability.semicircleReal (1 + y) y)
        (F := fun u x : ℝ ↦ (x + u)⁻¹) (F' := fun u x : ℝ ↦ -((x + u) ^ 2)⁻¹)
        (s := Ioi c₀)
        (Ioi_mem_nhds hc₀_lt)
        (.of_forall fun u ↦ (by fun_prop : Measurable fun x : ℝ ↦ (x + u)⁻¹).aestronglyMeasurable)
        hF0_c
        (by fun_prop : Measurable fun x : ℝ ↦ -((x + c) ^ 2)⁻¹).aestronglyMeasurable
        (bound := fun _ ↦ (c₀ + (1 - Real.sqrt (y : ℝ)) ^ 2)⁻¹ ^ 2)
        ?_ (integrable_const _) ?_
      · exact hd1.2
      · filter_upwards [hae] with x hx u hu
        rw [Set.mem_Ioi] at hu
        have hxu : c₀ + (1 - Real.sqrt (y : ℝ)) ^ 2 ≤ x + u := by linarith
        have hxu_pos : 0 < x + u := hc₀_pos.trans_le hxu
        rw [norm_neg, Real.norm_of_nonneg (by positivity), ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀_pos hxu) 2
      · filter_upwards [hae] with x hx u hu
        rw [Set.mem_Ioi] at hu
        have hxu : 0 < x + u := by linarith
        have hd1u : HasDerivAt (fun v : ℝ ↦ x + v) 1 u := by
          simpa using (hasDerivAt_id u).const_add x
        convert hd1u.inv hxu.ne' using 1
        field_simp [hxu.ne']
    exact ((hd_int.congr_of_eventuallyEq hev_c).unique hd_cf).symm
  have heq_deriv := (hderiv1.congr_of_eventuallyEq hev).unique hderiv2
  have hsemi_inv3 :
      ∫ x, (x ^ 3)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y = ((1 - lam) ^ 3)⁻¹ := by
    rw [integral_const_mul] at heq_deriv
    change 2 * ∫ x, (x ^ 3)⁻¹ ∂TauCeti.Probability.semicircleReal (1 + y) y =
      2 * ((1 - lam) ^ 3)⁻¹ at heq_deriv
    linarith
  have hmp : ProbabilityTheory.marchenkoPasturMeasure lam = TauCeti.Probability.marchenkoPastur y :=
    ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hlam0.le
  rw [hmp]
  have hae_pos : ∀ᵐ x ∂TauCeti.Probability.marchenkoPastur y, 0 < x :=
    (ae_pos_marchenkoPastur_of_lt_one hy1).mono fun _ hx ↦ ha_pos.trans_le hx
  have hsmul := TauCeti.Probability.integral_smul_marchenkoPastur y (fun x : ℝ ↦ (x ^ 3)⁻¹)
  simp only [smul_eq_mul] at hsmul
  have hae_eq : (fun x : ℝ ↦ (x ^ 2)⁻¹) =ᵐ[TauCeti.Probability.marchenkoPastur y]
      fun x : ℝ ↦ x * (x ^ 3)⁻¹ := by
    filter_upwards [hae_pos] with x hx
    field_simp [hx.ne']
  rw [integral_congr_ae hae_eq, hsmul, hsemi_inv3]

end Papers.arxiv_2310_16441
