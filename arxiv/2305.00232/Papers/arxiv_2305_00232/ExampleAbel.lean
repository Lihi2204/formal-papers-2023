module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Scale
public import PaperLib.Analysis.PositiveTypeOperator.Volterra
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2305_00232.DiscrepancyPrinciple
public import Papers.arxiv_2305_00232.Example

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Abel Fractional Power, Hölder Solution, and Joint Section 5/6 Instantiation

This file formalizes the Section 6 analytical calculations of `arXiv:2305.00232v1` and connects the
Section 5 Volterra exponential problem with the main regularization theorems from Sections 2--4:

* Exact resolvent of `volterraLinf (Lp.const ∞ μ01 1)` (`posResolvent_volterraLinf_const_one_ae`):
  `(volterraLinf.posResolvent s (volterraLinf 1) : ℝ → ℝ) =ᵐ[μ01] fun x ↦ 1 - exp (-x / s)`.
* Balakrishnan / Abel fractional power formula (`volterraLinf_posTypePow_const_one_coeFn_ae`):
  for `0 < p < 1`,
  `(volterraLinf.posTypePow p (Lp.const ∞ μ01 1) : ℝ → ℝ) =ᵐ[μ01] fun x ↦ x ^ p / Γ(1 + p)`.
* Exact Hölder-smooth solution `holderSol p` (`u†(x) = x ^ p`) satisfying
  `holderSol p ∈ volterraLinf.posTypeScaleSubmodule p` (`u† ∈ X_p`),
  `holderSol p ∈ closure (range volterraLinf)` (`u† ∈ C_0[0, 1]`),
  `holderSol p ∉ range volterraLinf` (`u† ∉ X_1`), and
  `(volterraExpF (holderSol p) : ℝ → ℝ) =ᵐ[μ01] fun x ↦ exp (x ^ (p + 1) / (p + 1))`.
* Joint end-to-end Section 5/6 instantiation (`volterraExp_holderSol_joint_theorems` and
  `volterraExp_discrepancy_holder_rate`), showing that all hypotheses of `MainAssumptions`,
  Remark 2 (`\ref{rem:rem1}`) non-existence in `range volterraLinf`, Tikhonov well-posedness, the
  sequential discrepancy principle, `upardel_esti`, `apriori_holder`, and
  `discrepancy_main_result` hold simultaneously on `Linf01` for `holderSol p` (`0 < p < 1`),
  yielding the concrete convergence rate `O(δ ^ (p / (p + 1)))`.

## Main declarations

* `Papers.arxiv_2305_00232.posResolvent_volterraLinf_const_one_ae`,
  `Papers.arxiv_2305_00232.volterraLinf_posTypePow_const_one_coeFn_ae`
* `Papers.arxiv_2305_00232.holderSol`, `Papers.arxiv_2305_00232.holderSol_def`,
  `Papers.arxiv_2305_00232.holderSol_coeFn_ae`,
  `Papers.arxiv_2305_00232.holderSol_mem_posTypeScaleSubmodule`,
  `Papers.arxiv_2305_00232.holderSol_mem_closure_range`,
  `Papers.arxiv_2305_00232.holderSol_not_mem_range_volterraLinf`,
  `Papers.arxiv_2305_00232.volterraExpF_holderSol_coeFn_ae`
* `Papers.arxiv_2305_00232.volterraExp_discrepancy_holder_rate`,
  `Papers.arxiv_2305_00232.volterraExp_holderSol_joint_theorems`

## Source correspondence

Formalizes `HKP_arxiv.tex` (`arXiv:2305.00232v1`), Sections 5
and 6 (`\label{sec:example}`, lines 572--732; `\label{sec:study}`, lines 734--755).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2305_00232

local notation "μ01" => volume.restrict (Icc (0 : ℝ) 1)

section AbelSection6

private lemma volterraFun_const_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraFun (Lp.const ∞ μ01 (1 : ℝ)) x = x := by
  rw [volterraFun_def]
  have hcongr : ∫ ξ in (0 : ℝ)..x, ((Lp.const ∞ μ01 (1 : ℝ) : ℝ → ℝ) ξ) =
      ∫ _ξ in (0 : ℝ)..x, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (Lp.coeFn_const ∞ μ01 (1 : ℝ))] with ξ hξ hm
    have hmem : ξ ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le hx.1] at hm
      exact ⟨hm.1.le, hm.2.trans hx.2⟩
    simpa [Function.const_apply] using hξ hmem
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma integral_exp_neg_mul_linear (s x : ℝ) (hs : s ≠ 0) :
    ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * ξ =
      s * x - s ^ 2 * (1 - Real.exp (-x / s)) := by
  have hd : ∀ ξ ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun ξ ↦ s * (ξ - s) * Real.exp (-(x - ξ) / s))
        (Real.exp (-(x - ξ) / s) * ξ) ξ := by
    intro ξ _
    have hlin : HasDerivAt (fun ξ ↦ s * (ξ - s)) (s * 1) ξ :=
      ((hasDerivAt_id ξ).sub_const s).const_mul s
    have hexp_arg : HasDerivAt (fun ξ ↦ -(x - ξ) / s) (1 / s) ξ := by
      have hsub : HasDerivAt (fun ξ ↦ -(x - ξ)) (-(0 - 1)) ξ :=
        ((hasDerivAt_const ξ x).sub (hasDerivAt_id ξ)).neg
      simpa using hsub.div_const s
    convert hlin.mul hexp_arg.exp using 1
    field_simp [hs]
    ring
  have hint : IntervalIntegrable (fun ξ ↦ Real.exp (-(x - ξ) / s) * ξ) volume 0 x :=
    (by fun_prop : Continuous fun ξ ↦ Real.exp (-(x - ξ) / s) * ξ).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_self, neg_zero, zero_div,
    Real.exp_zero, show -(x - 0) / s = -x / s by ring]
  ring

/-- Exact resolvent of `volterraLinf (Lp.const ∞ μ01 1)` for `s > 0`:
`(volterraLinf.posResolvent s (volterraLinf (Lp.const ∞ μ01 1)) : ℝ → ℝ) =ᵐ[μ01]
  fun x ↦ 1 - Real.exp (-x / s)`. -/
theorem posResolvent_volterraLinf_const_one_ae {s : ℝ} (hs : 0 < s) :
    (volterraLinf.posResolvent s (volterraLinf (Lp.const ∞ μ01 (1 : ℝ))) : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ 1 - Real.exp (-x / s) := by
  rw [posResolvent_volterraLinf hs]
  filter_upwards [volterraResolvent_coeFn_ae s (volterraLinf (Lp.const ∞ μ01 (1 : ℝ))),
    volterraLinf_coeFn_ae (Lp.const ∞ μ01 (1 : ℝ)),
    ae_restrict_mem measurableSet_Icc] with x hx hxG hm
  rw [hx, volterraResolventFun_def, hxG, volterraFun_const_one hm]
  have hcgr : ∫ ξ in (0 : ℝ)..x,
        Real.exp (-(x - ξ) / s) * (volterraLinf (Lp.const ∞ μ01 (1 : ℝ)) : ℝ → ℝ) ξ =
      ∫ ξ in (0 : ℝ)..x, Real.exp (-(x - ξ) / s) * ξ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (volterraLinf_coeFn_ae (Lp.const ∞ μ01 (1 : ℝ)))] with ξ hξ hξm
    have hξ01 : ξ ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le hm.1] at hξm
      exact ⟨hξm.1.le, hξm.2.trans hm.2⟩
    rw [hξ hξ01, volterraFun_const_one hξ01]
  rw [hcgr, integral_exp_neg_mul_linear s x hs.ne']
  field_simp [hs.ne']
  ring

private def resolventConstOneCMap (s : ℝ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ 1 - Real.exp (-x.1 / s),
    Continuous.sub continuous_const
      (Real.continuous_exp.comp (continuous_subtype_val.neg.div_const s))⟩

private lemma resolventConstOneCMap_apply (s : ℝ) (x : Icc (0 : ℝ) 1) :
    resolventConstOneCMap s x = 1 - Real.exp (-x.1 / s) :=
  rfl

private lemma norm_resolventConstOneCMap_le {s : ℝ} (hs : 0 < s) :
    ‖resolventConstOneCMap s‖ ≤ min 1 (1 / s) := by
  rw [ContinuousMap.norm_le _ (le_min zero_le_one (div_nonneg zero_le_one hs.le))]
  intro x
  rw [Real.norm_eq_abs, resolventConstOneCMap_apply]
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hexp_pos : 0 < Real.exp (-x.1 / s) := Real.exp_pos _
  have hexp_le : Real.exp (-x.1 / s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) hs.le)
  have hnonneg : 0 ≤ 1 - Real.exp (-x.1 / s) := by linarith
  rw [abs_of_nonneg hnonneg, le_min_iff]
  refine ⟨by linarith, ?_⟩
  have hlow : 1 - x.1 / s ≤ Real.exp (-x.1 / s) := by
    have hadd := Real.add_one_le_exp (-x.1 / s)
    rw [neg_div] at hadd ⊢
    linarith
  have hx_le : x.1 / s ≤ 1 / s := div_le_div_of_nonneg_right hx1 hs.le
  linarith

private lemma dist_resolventConstOneCMap_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    dist (resolventConstOneCMap s) (resolventConstOneCMap t) ≤ |s⁻¹ - t⁻¹| := by
  rw [dist_eq_norm, ContinuousMap.norm_le _ (abs_nonneg _)]
  intro x
  change |(1 - Real.exp (-x.1 / s)) - (1 - Real.exp (-x.1 / t))| ≤ |s⁻¹ - t⁻¹|
  rw [show (1 - Real.exp (-x.1 / s)) - (1 - Real.exp (-x.1 / t)) =
    Real.exp (-x.1 * t⁻¹) - Real.exp (-x.1 * s⁻¹) by ring_nf]
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have h1 : -x.1 * t⁻¹ ∈ Iic (0 : ℝ) :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) (inv_nonneg.mpr ht.le)
  have h2 : -x.1 * s⁻¹ ∈ Iic (0 : ℝ) :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) (inv_nonneg.mpr hs.le)
  have hmv : ‖Real.exp (-x.1 * t⁻¹) - Real.exp (-x.1 * s⁻¹)‖ ≤
      1 * ‖-x.1 * t⁻¹ - -x.1 * s⁻¹‖ :=
    (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (Real.hasDerivAt_exp z).differentiableAt)
      (fun z hz ↦ by
        rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr hz)
      h2 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmv
  refine hmv.trans ?_
  rw [show -x.1 * t⁻¹ - -x.1 * s⁻¹ = x.1 * (s⁻¹ - t⁻¹) by ring, abs_mul, abs_of_nonneg hx0]
  exact mul_le_of_le_one_left (abs_nonneg _) hx1

private lemma integral_Ioi_rpow_one_sub_exp_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u)) = Real.Gamma (1 - p) / p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hint_deriv : IntegrableOn (fun u : ℝ ↦ u ^ (-p) * Real.exp (-u)) (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1p zero_lt_one).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [one_mul, show (1 - p) - 1 = -p by ring]
  have hint_main : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * (1 - Real.exp (-u))) (Ioi 0) := by
    have hdom1 : IntegrableOn (fun u : ℝ ↦ u ^ (-p)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hdom2 : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-p - 1) * (1 - Real.exp (-u))) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl
        (ne_of_gt hu)) (by fun_prop)
    have hm1 : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * (1 - Real.exp (-u))) (Ioc 0 1) := by
      refine hdom1.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)]))]
      have hex : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      calc u ^ (-p - 1) * (1 - Real.exp (-u))
          ≤ u ^ (-p - 1) * u := mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg hu0.le _)
        _ = u ^ (-p) := by
            rw [← Real.rpow_add_one hu0.ne']
            congr 1; ring
    have hm2 : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * (1 - Real.exp (-u))) (Ioi 1) := by
      refine hdom2.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)]))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _)
        (by linarith [Real.exp_pos (-u)])
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hm1.union hm2
  let f : ℝ → ℝ := fun u ↦ -p⁻¹ * u ^ (-p) * (1 - Real.exp (-u))
  let f' : ℝ → ℝ := fun u ↦ u ^ (-p - 1) * (1 - Real.exp (-u)) - p⁻¹ * (u ^ (-p) * Real.exp (-u))
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (f' u) u := by
    intro u (hu : 0 < u)
    have hd1 : HasDerivAt (fun x ↦ -p⁻¹ * x ^ (-p)) (-p⁻¹ * (-p * u ^ (-p - 1))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (-p⁻¹)
    have hd2 : HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (Real.exp (-u)) u := by
      simpa using ((hasDerivAt_id u).neg.exp).const_sub 1
    convert hd1.mul hd2 using 1
    dsimp [f']
    field_simp [hp0.ne']
    ring
  have hf_tendsto_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hbd : Tendsto (fun u : ℝ ↦ -p⁻¹ * (u ^ (1 - p) * ((1 - Real.exp (-u)) / u))) (𝓝[>] 0)
        (𝓝 (-p⁻¹ * (0 * 1))) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (1 - p)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - p))) :=
        (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr h1p.le)).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow h1p.ne'] at h1
      have h2 : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
        have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (fun _ hx ↦ ne_of_gt hx))
        refine hs.congr fun u ↦ ?_
        rw [slope_def_field, sub_zero, neg_zero, Real.exp_zero, sub_self, sub_zero]
      exact tendsto_const_nhds.mul (h1.mul h2)
    have h0 : (-p⁻¹ * ((0 : ℝ) * 1)) = 0 := by ring
    rw [h0] at hbd
    refine hbd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp [f]
    rw [show u ^ (1 - p) * ((1 - Real.exp (-u)) / u) =
        (u ^ (1 - p) * u⁻¹) * (1 - Real.exp (-u)) by ring,
      ← Real.rpow_neg_one u, ← Real.rpow_add hu, show 1 - p + -1 = -p by ring]
    ring
  have hf_tendsto_atTop : Tendsto f atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-p)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hp0
    have hexp : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-u)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hmul : Tendsto (fun u ↦ -p⁻¹ * (u ^ (-p) * (1 - Real.exp (-u)))) atTop
        (𝓝 (-p⁻¹ * (0 * (1 - 0)))) := tendsto_const_nhds.mul (hpow.mul hexp)
    simpa [f, mul_assoc] using hmul
  have hint_f' : IntegrableOn f' (Ioi 0) := hint_main.sub (hint_deriv.const_mul p⁻¹)
  have hlim_eps : Tendsto (fun ε : ℝ ↦ ∫ u in Ioi ε, f' u) (𝓝[>] 0)
      (𝓝 ((∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u))) -
        p⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-u))) := by
    have h1 := (hint_main.continuousWithinAt_Ici_primitive_Ioi.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    have h2 := (hint_deriv.continuousWithinAt_Ici_primitive_Ioi.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    refine (h1.sub (h2.const_mul p⁻¹)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsub := Ioi_subset_Ioi hε.le
    rw [← integral_const_mul, ← integral_sub (hint_main.mono_set hsub)
      ((hint_deriv.mono_set hsub).const_mul p⁻¹)]
  have hftc : Tendsto (fun ε : ℝ ↦ ∫ u in Ioi ε, f' u) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun ε ↦ -f ε) (𝓝[>] 0) (𝓝 0) := by simpa using hf_tendsto_zero.neg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h_eq := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun u (hu : ε ≤ u) ↦ hf_deriv u (hε.trans_le hu))
      (hint_f'.mono_set (Ioi_subset_Ioi hε.le)) hf_tendsto_atTop
    simpa [zero_sub] using h_eq.symm
  have hzero := tendsto_nhds_unique hlim_eps hftc
  have hgam : ∫ u in Ioi (0 : ℝ), u ^ (-p) * Real.exp (-u) = Real.Gamma (1 - p) := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi h1p zero_lt_one
    simp only [one_div, inv_one, Real.one_rpow, one_mul, show (1 - p) - 1 = -p by ring] at hg
    exact hg
  rw [hgam, sub_eq_zero] at hzero
  rw [hzero]
  ring

private noncomputable def continuousMapToLinfFun (φ : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc (0 : ℝ) 1 then φ ⟨x, hx⟩ else 0

private lemma memLp_continuousMapToLinfFun (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    MemLp (continuousMapToLinfFun φ) ∞ μ01 := by
  have hcont : ContinuousOn (continuousMapToLinfFun φ) (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : (Icc (0 : ℝ) 1).domRestrict (continuousMapToLinfFun φ) = φ := by
      ext ⟨x, hx⟩
      simp [continuousMapToLinfFun, hx]
    exact hdom ▸ φ.continuous
  refine memLp_top_of_bound (hcont.aestronglyMeasurable measurableSet_Icc) ‖φ‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simp only [continuousMapToLinfFun, hx, ↓reduceDIte]
  exact ContinuousMap.norm_coe_le_norm φ ⟨x, hx⟩

private noncomputable def continuousMapToLinf : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] Linf01 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_continuousMapToLinfFun φ).toLp (continuousMapToLinfFun φ)
      map_add' := fun φ ψ ↦ Lp.ext <| by
        filter_upwards [(memLp_continuousMapToLinfFun (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_continuousMapToLinfFun φ).toLp _)
            ((memLp_continuousMapToLinfFun ψ).toLp _),
          (memLp_continuousMapToLinfFun φ).coeFn_toLp,
          (memLp_continuousMapToLinfFun ψ).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp [continuousMapToLinfFun, hx]
      map_smul' := fun c φ ↦ Lp.ext <| by
        filter_upwards [(memLp_continuousMapToLinfFun (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_continuousMapToLinfFun φ).toLp _),
          (memLp_continuousMapToLinfFun φ).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp [continuousMapToLinfFun, hx] }
    1 fun φ ↦ by
      change ‖(memLp_continuousMapToLinfFun φ).toLp (continuousMapToLinfFun φ)‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
      filter_upwards [(memLp_continuousMapToLinfFun φ).coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with x hx hm
      rw [hx]
      simp only [continuousMapToLinfFun, hm, ↓reduceDIte]
      exact ContinuousMap.norm_coe_le_norm φ ⟨x, hm⟩

private lemma continuousMapToLinf_coeFn_ae (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    ∀ᵐ x ∂μ01, ∀ hx : x ∈ Icc (0 : ℝ) 1, (continuousMapToLinf φ : ℝ → ℝ) x = φ ⟨x, hx⟩ := by
  have hae : (continuousMapToLinf φ : ℝ → ℝ) =ᵐ[μ01] continuousMapToLinfFun φ :=
    (memLp_continuousMapToLinfFun φ).coeFn_toLp
  filter_upwards [hae] with x hx hm
  rw [hx]
  simp [continuousMapToLinfFun, hm]

/-- **Section 6 Abel fractional power formula**: for `0 < p < 1`,
`(volterraLinf.posTypePow p (Lp.const ∞ μ01 1) : ℝ → ℝ) =ᵐ[μ01]
  fun x ↦ x ^ p / Real.Gamma (1 + p)`. -/
theorem volterraLinf_posTypePow_const_one_coeFn_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (volterraLinf.posTypePow p (Lp.const ∞ μ01 (1 : ℝ)) : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ x ^ p / Real.Gamma (1 + p) := by
  let g : ℝ → C(Icc (0 : ℝ) 1, ℝ) := fun s ↦ s ^ (p - 1) • resolventConstOneCMap s
  have hg_cont : ContinuousOn g (Ioi 0) := by
    intro s (hs : 0 < s)
    rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hs)]
    have hpow : ContinuousAt (fun t : ℝ ↦ t ^ (p - 1)) s :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.ne')
    have hres : ContinuousAt resolventConstOneCMap s := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (s / 2) (s ^ 2 * ε / 2), lt_min (half_pos hs) (by positivity),
        fun {t} hst ↦ ?_⟩
      rw [Real.dist_eq] at hst
      have ht_gt : s / 2 < t := by linarith [(abs_lt.mp (hst.trans_le (min_le_left _ _))).1]
      have ht : 0 < t := (half_pos hs).trans ht_gt
      have hst' : |t - s| < s ^ 2 * ε / 2 := hst.trans_le (min_le_right _ _)
      have hdiff : |t⁻¹ - s⁻¹| = |t - s| / (t * s) := by
        rw [inv_sub_inv ht.ne' hs.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos ht hs)]
      refine (dist_resolventConstOneCMap_le ht hs).trans_lt ?_
      rw [hdiff, div_lt_iff₀ (mul_pos ht hs)]
      calc |t - s| < s ^ 2 * ε / 2 := hst'
        _ = ε * ((s / 2) * s) := by ring
        _ < ε * (t * s) := mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_right ht_gt hs) hε
    exact hpow.smul hres
  have hg_int : IntegrableOn g (Ioi 0) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntegrableOn (fun s : ℝ ↦ s ^ (p - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hm1 : IntegrableOn g (Ioc 0 1) := by
      refine h1.mono' ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _)
        ((norm_resolventConstOneCMap_le hs.1).trans (min_le_left _ _))
    have hm2 : IntegrableOn g (Ioi 1) := by
      refine h2.mono' ((hg_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc s ^ (p - 1) * ‖resolventConstOneCMap s‖
          ≤ s ^ (p - 1) * (1 / s) := mul_le_mul_of_nonneg_left
            ((norm_resolventConstOneCMap_le hs0).trans (min_le_right _ _))
            (Real.rpow_nonneg hs0.le _)
        _ = s ^ (p - 2) := by
            rw [one_div, ← Real.rpow_neg_one s, ← Real.rpow_add hs0]
            ring_nf
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hm1.union hm2
  have hpow_eq : volterraLinf.posTypePow p (Lp.const ∞ μ01 (1 : ℝ)) =
      (Real.sin (Real.pi * p) / Real.pi) • continuousMapToLinf (∫ s in Ioi (0 : ℝ), g s) := by
    rw [volterraLinf.posTypePow_eq_balakrishnanPosPow hp0 hp1,
      volterraLinf.balakrishnanPosPow_apply isPositiveType_volterraLinf hp0 hp1
        (Lp.const ∞ μ01 (1 : ℝ))]
    congr 1
    rw [← continuousMapToLinf.integral_comp_comm hg_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [map_smul]
    congr 1
    refine Lp.ext ?_
    filter_upwards [posResolvent_volterraLinf_const_one_ae hs,
      continuousMapToLinf_coeFn_ae (resolventConstOneCMap s),
      ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hm
    rw [hx1, hx2 hm, resolventConstOneCMap_apply]
  rw [hpow_eq]
  filter_upwards [Lp.coeFn_smul (Real.sin (Real.pi * p) / Real.pi)
      (continuousMapToLinf (∫ s in Ioi (0 : ℝ), g s)),
    continuousMapToLinf_coeFn_ae (∫ s in Ioi (0 : ℝ), g s),
    ae_restrict_mem measurableSet_Icc] with x hsm hto hx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hto hx, ContinuousMap.integral_apply hg_int ⟨x, hx⟩]
  have hval : ∫ s in Ioi (0 : ℝ), g s ⟨x, hx⟩ =
      ∫ s in Ioi (0 : ℝ), s ^ (p - 1) * (1 - Real.exp (-x / s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp [g, resolventConstOneCMap_apply]
  rw [hval]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  · have hscale : ∫ s in Ioi (0 : ℝ), s ^ (p - 1) * (1 - Real.exp (-x / s)) =
        x ^ p * ∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u)) := by
      have h1 := integral_comp_mul_left_Ioi'
        (fun s ↦ s ^ (p - 1) * (1 - Real.exp (-x / s))) 0 hx_pos
      rw [mul_zero] at h1
      have h2 : ∫ t in Ioi (0 : ℝ), (x * t) ^ (p - 1) * (1 - Real.exp (-x / (x * t))) =
          x ^ (p - 1) * ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (1 - Real.exp (-t⁻¹)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [Real.mul_rpow hx_pos.le ht.le, neg_div, div_mul_eq_div_div,
          div_self hx_pos.ne', one_div]
        ring
      have h3 : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * (1 - Real.exp (-t⁻¹)) =
          ∫ u in Ioi (0 : ℝ), u ^ (-p - 1) * (1 - Real.exp (-u)) := by
        rw [← integral_comp_rpow_Ioi (fun t ↦ t ^ (p - 1) * (1 - Real.exp (-t⁻¹)))
          (p := -1) (by norm_num)]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        rw [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one, inv_inv,
          Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← mul_assoc, ← Real.rpow_add hu]
        ring_nf
      rw [← h1, smul_eq_mul, h2, h3, ← mul_assoc]
      have hxx : x * x ^ (p - 1) = x ^ p := by
        rw [← Real.rpow_one_add' hx_pos.le (by linarith)]
        congr 1; ring
      rw [hxx]
    rw [hscale, integral_Ioi_rpow_one_sub_exp_neg hp0 hp1]
    have hpi : Real.sin (Real.pi * p) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp0)
        (by nlinarith [Real.pi_pos])).ne'
    have hrefl : Real.sin (Real.pi * p) / Real.pi * Real.Gamma (1 - p) =
        (Real.Gamma p)⁻¹ := by
      have h := Real.Gamma_mul_Gamma_one_sub p
      have hgp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp0).ne'
      field_simp [Real.pi_ne_zero, hpi, hgp]
      rw [eq_div_iff hpi] at h
      linear_combination h
    calc (Real.sin (Real.pi * p) / Real.pi) * (x ^ p * (Real.Gamma (1 - p) / p))
        = x ^ p * ((Real.sin (Real.pi * p) / Real.pi * Real.Gamma (1 - p)) / p) := by ring
      _ = x ^ p * ((Real.Gamma p)⁻¹ / p) := by rw [hrefl]
      _ = x ^ p / (p * Real.Gamma p) := by ring
      _ = x ^ p / Real.Gamma (1 + p) := by
          rw [add_comm 1 p, Real.Gamma_add_one hp0.ne']

/-- Exact Hölder-smooth solution `u†(x) = x ^ p` in `L^∞(0, 1)` from Section 6. -/
def holderSol (p : ℝ) : Linf01 :=
  Real.Gamma (1 + p) • volterraLinf.posTypePow p (Lp.const ∞ μ01 (1 : ℝ))

/-- Definitional characterization of `holderSol`. -/
theorem holderSol_def (p : ℝ) :
    holderSol p = Real.Gamma (1 + p) • volterraLinf.posTypePow p (Lp.const ∞ μ01 (1 : ℝ)) := by
  rw [holderSol]

/-- Almost-everywhere representative `(holderSol p : ℝ → ℝ) x = x ^ p` on `[0, 1]` for
`0 < p < 1`. -/
theorem holderSol_coeFn_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (holderSol p : ℝ → ℝ) =ᵐ[μ01] fun x ↦ x ^ p := by
  rw [holderSol_def]
  have hG : Real.Gamma (1 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  filter_upwards [Lp.coeFn_smul (Real.Gamma (1 + p))
      (volterraLinf.posTypePow p (Lp.const ∞ μ01 (1 : ℝ))),
    volterraLinf_posTypePow_const_one_coeFn_ae hp0 hp1] with x hsm hpow
  rw [hsm, Pi.smul_apply, smul_eq_mul, hpow]
  field_simp [hG]

/-- For `0 < p < 1`, `holderSol p` belongs to the fractional scale space
`volterraLinf.posTypeScaleSubmodule p` (`u† ∈ X_p`). -/
theorem holderSol_mem_posTypeScaleSubmodule {p : ℝ} (hp0 : 0 < p) :
    holderSol p ∈ volterraLinf.posTypeScaleSubmodule p := by
  rw [holderSol_def, volterraLinf.mem_posTypeScaleSubmodule_of_pos hp0]
  refine ⟨Lp.const ∞ μ01 (Real.Gamma (1 + p)), ?_⟩
  have hconst : Lp.const ∞ μ01 (Real.Gamma (1 + p)) =
      Real.Gamma (1 + p) • Lp.const ∞ μ01 (1 : ℝ) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_const ∞ μ01 (Real.Gamma (1 + p)),
      Lp.coeFn_smul (Real.Gamma (1 + p)) (Lp.const ∞ μ01 (1 : ℝ)),
      Lp.coeFn_const ∞ μ01 (1 : ℝ)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Function.const_apply, Function.const_apply,
      mul_one]
  rw [hconst, map_smul]

/-- For `0 < p < 1`, `holderSol p` does not lie in `range volterraLinf` (`u† ∉ X₁`), so the
Tikhonov penalty is genuinely oversmoothing. -/
theorem holderSol_not_mem_range_volterraLinf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    holderSol p ∉ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01) := by
  rintro ⟨w, hw⟩
  have hae : ∀ᵐ x ∂μ01, x ^ p = volterraFun w x := by
    filter_upwards [holderSol_coeFn_ae hp0 hp1, hw ▸ volterraLinf_coeFn_ae w] with x h1 h2
    exact h1.symm.trans h2
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc 0 1) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  have hcont_v : ContinuousOn (volterraFun w) (Icc 0 1) := continuousOn_volterraFun w
  have heq : ∀ x ∈ Icc (0 : ℝ) 1, x ^ p = volterraFun w x := by
    intro x hx
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hcont_pow.sub hcont_v).abs x hx
      (|x ^ p - volterraFun w x| / 2) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos)
    let a : ℝ := max 0 (x - δ / 2)
    let b : ℝ := min 1 (x + δ / 2)
    have hab : a < b := by
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun y hy ↦
      ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have hbad : Icc a b ⊆ {y | y ^ p ≠ volterraFun w y} := fun y hy ↦ by
      have hlt := hball y (hsub hy) (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 (x - δ / 2)).trans hy.1],
          by linarith [hy.2.trans (min_le_right 1 (x + δ / 2))]⟩)
      change dist |y ^ p - volterraFun w y| |x ^ p - volterraFun w x| <
        |x ^ p - volterraFun w x| / 2 at hlt
      rw [Real.dist_eq, abs_lt] at hlt
      exact sub_ne_zero.mp (abs_pos.mp (by linarith [hlt.1]))
    have hnull : μ01 (Icc a b) = 0 := measure_mono_null hbad (ae_iff.mp hae)
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      Real.volume_Icc] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ (p - 1) ≤ ‖w‖ := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hle : x ^ p ≤ ‖w‖ * x := by
      rw [heq x hxIcc]
      exact (le_abs_self _).trans (abs_volterraFun_le_mul w hxIcc)
    have hxp : x ^ (p - 1) = x ^ p / x := by
      rw [Real.rpow_sub hx.1, Real.rpow_one]
    rw [hxp, div_le_iff₀ hx.1]
    exact hle
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (p - 1)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hpow := (tendsto_rpow_atTop (sub_pos.mpr hp1)).comp hinv
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Function.comp_apply, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_sub]
  obtain ⟨x, hgt, hx01⟩ := ((hlim.eventually_gt_atTop ‖w‖).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact not_le_of_gt hgt (hbound x hx01)

/-- Section 6 exact forward image `F(u†)(x) = exp (x ^ (p + 1) / (p + 1))` for `0 < p < 1`. -/
theorem volterraExpF_holderSol_coeFn_ae {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (volterraExpF (holderSol p) : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ Real.exp (x ^ (p + 1) / (p + 1)) := by
  filter_upwards [volterraExpF_coeFn_ae (holderSol p),
    ae_restrict_mem measurableSet_Icc] with x hx hm
  rw [hx, volterraExpFun_def, volterraFun_def]
  have hcgr : ∫ ξ in (0 : ℝ)..x, ((holderSol p : ℝ → ℝ) ξ) = ∫ ξ in (0 : ℝ)..x, ξ ^ p := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (holderSol_coeFn_ae hp0 hp1)] with ξ hξ hξm
    rw [uIoc_of_le hm.1] at hξm
    exact hξ ⟨hξm.1.le, hξm.2.trans hm.2⟩
  rw [hcgr, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

/-- For `0 < p < 1`, `holderSol p` belongs to `closure (range volterraLinf) = C_0[0, 1]`. -/
theorem holderSol_mem_closure_range {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    holderSol p ∈ closure (volterraLinf.range : Set Linf01) :=
  continuous_zero_mem_closure_range_volterraLinf (Real.continuous_rpow_const hp0.le).continuousOn
    (Real.zero_rpow hp0.ne') (holderSol_coeFn_ae hp0 hp1)

end AbelSection6

/-! ### Joint Section 5/6 End-to-End Instantiation -/

section JointSection56

open Asymptotics

local instance instSeparableSpaceL101' : TopologicalSpace.SeparableSpace L101 :=
  separableSpace_L1_Icc01

/-- End-to-end discrepancy-principle convergence rate `O(δ ^ (p / (p + 1)))` for the Volterra
exponential forward problem `volterraExpF` with exact Hölder solution `holderSol p` (`0 < p < 1`)
and exponent `r > 0`, using a sequential discrepancy parameter choice with `b > e_r` and `θ > 1`.
In Section 6, this applies in particular for `r = 1`, `ubar = 0`, `b = 2`, `θ = 2`, and `p = 0.3`
or `p = 0.7`. -/
theorem volterraExp_discrepancy_holder_rate {p r b θ α₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hb : erConst r < b) (hθ : 1 < θ) (hα₀ : 0 < α₀)
    {ubar : Linf01} (hubar : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01))
    {fδ : ℝ → Linf01} (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - volterraExpF (holderSol p)‖ ≤ δ) :
    ∃ u : ℝ → ℝ → Linf01,
      (∀ δ > 0, ∀ α > 0,
        IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r α ubar (fδ δ) (u δ α)) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        let αstar := sequentialDiscrepancy volterraExpF ubar (fδ δ) δ b θ α₀ (u δ)
        IsDiscrepancyParam volterraLinf volterraExpF Set.univ r ubar (fδ δ) δ b θ αstar
          (discrepancyApprox ubar (u δ) αstar)) ∧
      (fun δ : ℝ ↦
        ‖discrepancyApprox ubar (u δ)
          (sequentialDiscrepancy volterraExpF ubar (fδ δ) δ b θ α₀ (u δ)) - holderSol p‖)
        =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + 1)) := by
  classical
  let A := volterraExpMainAssumptions (holderSol p) ubar hr hubar
  have hAG : A.G = volterraLinf := volterraExpMainAssumptions_G _ _ _ _
  have hAF : A.F = volterraExpF := volterraExpMainAssumptions_F _ _ _ _
  have hADF : A.DF = Set.univ := volterraExpMainAssumptions_DF _ _ _ _
  have hAr : A.r = r := volterraExpMainAssumptions_r _ _ _ _
  have hAu : A.u_dag = holderSol p := volterraExpMainAssumptions_u_dag _ _ _ _
  have hAf : A.f_dag = volterraExpF (holderSol p) := volterraExpMainAssumptions_f_dag _ _ _ _
  have hAub : A.ubar = ubar := volterraExpMainAssumptions_ubar _ _ _ _
  have hAa : A.a = 1 := volterraExpMainAssumptions_a _ _ _ _
  let u : ℝ → ℝ → Linf01 := fun δ α ↦
    if hα : 0 < α then (A.exists_tikhonovMinimizer hα (fδ δ)).choose else ubar
  have huA : ∀ δ > 0, ∀ α > 0,
      IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar (fδ δ) (u δ α) := by
    intro δ _ α hα
    dsimp only [u]
    rw [dite_eq_left hα]
    exact (A.exists_tikhonovMinimizer hα (fδ δ)).choose_spec.2.2
  have hu : ∀ δ > 0, ∀ α > 0,
      IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r α ubar (fδ δ) (u δ α) := by
    intro δ hδ α hα
    have hmin := huA δ hδ α hα
    rw [← hAG, ← hAF, ← hADF, ← hAr, ← hAub]
    exact hmin
  let αstar : ℝ → WithTop ℝ := fun δ ↦
    sequentialDiscrepancy volterraExpF ubar (fδ δ) δ b θ α₀ (u δ)
  let ustar : ℝ → Linf01 := fun δ ↦ discrepancyApprox ubar (u δ) (αstar δ)
  have hdiscA : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam A.G A.F A.DF A.r A.ubar (fδ δ) δ b θ (αstar δ) (ustar δ) := by
    filter_upwards [self_mem_nhdsWithin, hfδ] with δ (hδ : 0 < δ) hδf
    have hspec := sequentialDiscrepancy_spec A
      (hAu ▸ hAG ▸ holderSol_mem_closure_range hp0 hp1)
      hδ (hAr ▸ hb) hθ hα₀ (hAf ▸ hδf)
      (fun α hα ↦ huA δ hδ α hα)
    dsimp only [αstar, ustar]
    rwa [← hAF, ← hAub]
  have hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsDiscrepancyParam volterraLinf volterraExpF Set.univ r ubar (fδ δ) δ b θ
        (αstar δ) (ustar δ) := by
    filter_upwards [hdiscA] with δ hδ
    rw [← hAG, ← hAF, ← hADF, ← hAr, ← hAub]
    exact hδ
  have hrate := discrepancy_main_result_holder A hp0 hp1.le
    (hAu ▸ hAG ▸ holderSol_mem_posTypeScaleSubmodule hp0)
    (hAr ▸ hb) hθ (hAf ▸ hfδ) hdiscA
  rw [hAu, hAa] at hrate
  exact ⟨u, hu, hdisc, hrate⟩

/-- Joint end-to-end Section 5/6 theorem package on the non-reflexive, non-separable space
`L^∞(0, 1)` (`u† = holderSol p`, `0 < p < 1`, `ubar = 0`, `r > 0`): simultaneously verifies
Remark 2 (`\ref{rem:rem1}`) non-existence in `range volterraLinf`, Tikhonov well-posedness, the
a priori error estimate `upardel_esti`, a priori Hölder convergence rate `O(δ ^ (p / (p + 1)))`,
and discrepancy-principle convergence rate `O(δ ^ (p / (p + 1)))` from `discrepancy_main_result`. -/
theorem volterraExp_holderSol_joint_theorems {p r b θ α₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hb : erConst r < b) (hθ : 1 < θ) (hα₀ : 0 < α₀)
    {fδ : ℝ → Linf01} (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - volterraExpF (holderSol p)‖ ≤ δ) :
    (¬ ∃ u ∈ Set.univ,
      u ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01) ∧
      volterraExpF u = volterraExpF (holderSol p)) ∧
    (∃ K₁ α₁ δ₀ : ℝ, ∃ f₁ : ℝ → ℝ, 0 < K₁ ∧ 0 < α₁ ∧ 0 < δ₀ ∧
      (∀ ⦃α δ : ℝ⦄ ⦃y : Linf01⦄ ⦃u : Linf01⦄, 0 < α → α ≤ α₁ → 0 < δ → δ ≤ δ₀ →
        ‖y - volterraExpF (holderSol p)‖ ≤ δ →
        IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r α 0 y u →
        ‖u - holderSol p‖ ≤ f₁ α + K₁ * (δ / α ^ (kappaParam r 1 * 1))) ∧
      Tendsto f₁ (𝓝[>] 0) (𝓝 0) ∧
      f₁ =O[𝓝[>] 0] fun α ↦ α ^ (kappaParam r 1 * p)) ∧
    (∃ u_ap : ℝ → Linf01,
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r
          (δ ^ (1 / (kappaParam r 1 * (p + 1)))) 0 (fδ δ) (u_ap δ)) ∧
      (fun δ : ℝ ↦ ‖u_ap δ - holderSol p‖) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + 1))) ∧
    (∃ u : ℝ → ℝ → Linf01,
      (∀ δ > 0, ∀ α > 0,
        IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r α 0 (fδ δ) (u δ α)) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        let αstar := sequentialDiscrepancy volterraExpF 0 (fδ δ) δ b θ α₀ (u δ)
        IsDiscrepancyParam volterraLinf volterraExpF Set.univ r 0 (fδ δ) δ b θ αstar
          (discrepancyApprox 0 (u δ) αstar)) ∧
      (fun δ : ℝ ↦
        ‖discrepancyApprox 0 (u δ)
          (sequentialDiscrepancy volterraExpF 0 (fδ δ) δ b θ α₀ (u δ)) - holderSol p‖)
        =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + 1))) := by
  classical
  let A := volterraExpMainAssumptions (holderSol p) 0 hr (Submodule.zero_mem _)
  have hAG : A.G = volterraLinf := volterraExpMainAssumptions_G _ _ _ _
  have hAF : A.F = volterraExpF := volterraExpMainAssumptions_F _ _ _ _
  have hADF : A.DF = Set.univ := volterraExpMainAssumptions_DF _ _ _ _
  have hAr : A.r = r := volterraExpMainAssumptions_r _ _ _ _
  have hAu : A.u_dag = holderSol p := volterraExpMainAssumptions_u_dag _ _ _ _
  have hAf : A.f_dag = volterraExpF (holderSol p) := volterraExpMainAssumptions_f_dag _ _ _ _
  have hAub : A.ubar = 0 := volterraExpMainAssumptions_ubar _ _ _ _
  have hAa : A.a = 1 := volterraExpMainAssumptions_a _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hno := A.not_exists_sol_of_not_mem_range
      (hAu ▸ hAG ▸ holderSol_not_mem_range_volterraLinf hp0 hp1)
    rwa [hADF, hAG, hAF, hAf] at hno
  · obtain ⟨K₁, α₁, δ₀, f₁, hK₁, hα₁, hδ₀, _, hesti, hf₁_lim, hf₁_holder, _⟩ :=
      upardel_esti A (hAu ▸ hAG ▸ holderSol_mem_closure_range hp0 hp1)
    refine ⟨K₁, α₁, δ₀, f₁, hK₁, hα₁, hδ₀, ?_, hf₁_lim, ?_⟩
    · intro α δ y u hα hα₁ hδ hδ₀ hy hu
      rw [← hAf] at hy
      rw [← hAG, ← hAF, ← hADF, ← hAr, ← hAub] at hu
      have hbd := hesti hα hα₁ hδ hδ₀ hy hu
      rwa [hAu, hAr, hAa] at hbd
    · have hh := hf₁_holder hp0 hp1.le (hAu ▸ hAG ▸ holderSol_mem_posTypeScaleSubmodule hp0)
      rwa [hAr, hAa] at hh
  · let q : ℝ := 1 / (kappaParam r 1 * (p + 1))
    let α_ap : ℝ → ℝ := fun δ ↦ δ ^ q
    let u_ap : ℝ → Linf01 := fun δ ↦
      if hδ : 0 < δ then
        (A.exists_tikhonovMinimizer (Real.rpow_pos_of_pos hδ q) (fδ δ)).choose
      else 0
    have hu_apA : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        IsTikhonovMinimizer A.G A.F A.DF A.r (α_ap δ) A.ubar (fδ δ) (u_ap δ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      dsimp only [u_ap, α_ap]
      rw [dite_eq_left hδ]
      exact (A.exists_tikhonovMinimizer (Real.rpow_pos_of_pos hδ q) (fδ δ)).choose_spec.2.2
    have hu_ap : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        IsTikhonovMinimizer volterraLinf volterraExpF Set.univ r (α_ap δ) 0 (fδ δ) (u_ap δ) := by
      filter_upwards [hu_apA] with δ hδ
      rw [← hAG, ← hAF, ← hADF, ← hAr, ← hAub]
      exact hδ
    have hα_div :
        Tendsto (fun δ : ℝ ↦ α_ap δ / δ ^ (1 / (kappaParam A.r A.a * (p + A.a))))
          (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [hAr, hAa]
      exact (div_self (Real.rpow_pos_of_pos hδ q).ne').symm
    have hrate := apriori_holder_of_tendsto_div A hp0 hp1.le
      (hAu ▸ hAG ▸ holderSol_mem_posTypeScaleSubmodule hp0)
      hα_div (hAf ▸ hfδ) hu_apA
    rw [hAu, hAa] at hrate
    exact ⟨u_ap, hu_ap, hrate⟩
  · exact volterraExp_discrepancy_holder_rate hp0 hp1 hr hb hθ hα₀ (Submodule.zero_mem _) hfδ

end JointSection56

end Papers.arxiv_2305_00232
