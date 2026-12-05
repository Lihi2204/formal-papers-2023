module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Problem 1 Modal Formulas, Fractional ODE Identities, and Sign Discrepancies (`arXiv:2309.13617v1`)

Formalizes Section 1.1 (`eqn:uj`, `eqn:aj`, `eqn:leftDC`, `eqn:rightDC`, `eqn:uplus`,
`eqn:uminus`, `eqn:wplus`, `eqn:facLap`) of Kaltenbacher and Rundell (`arXiv:2309.13617v1`),
including the exact left- and right-sided Djrbashian-Caputo modal solutions, Laplace-transform
and Cramer derivations, the `α = 1` and `α = 1 / 2` reductions, the sign discrepancies
refutations (`fracCauchy.tex:223, 230`), and the factorised-Laplacian fractionalisation.

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

/-! ### 1. Classical Modal Solution (`eqn:uj`, `eqn:aj`) -/

/-- Exact initial value `exactModeCoeff lam_j f_j g_j 0 = f_j` (`eqn:uj`). -/
@[simp]
theorem exactModeCoeff_zero (lam_j f_j g_j : ℝ) : exactModeCoeff lam_j f_j g_j 0 = f_j := by
  rw [exactModeCoeff_def, mul_zero, Real.cosh_zero, mul_one, Real.sinh_zero, zero_div]
  split_ifs <;> ring

/-- Exponential splitting `a_j = u_{+0,j} exp(√λ_j y) + u_{-0,j} exp(-√λ_j y)` (`eqn:aj`). -/
theorem exactModeCoeff_eq_uPlus_add_uMinus {lam_j : ℝ} (hlam : 0 < lam_j) (f_j g_j y : ℝ) :
    exactModeCoeff lam_j f_j g_j y =
      uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * y) +
        uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * y) := by
  rw [exactModeCoeff_of_pos hlam, uPlusZeroCoeff_def, uMinusZeroCoeff_def,
    Real.cosh_eq, Real.sinh_eq]
  ring_nf

/-- First derivative of `exactModeCoeff lam_j f_j g_j` (`0 ≤ lam_j`, `eqn:uj`). -/
theorem hasDerivAt_exactModeCoeff {lam_j : ℝ} (hlam : 0 ≤ lam_j) (f_j g_j y : ℝ) :
    HasDerivAt (exactModeCoeff lam_j f_j g_j)
      (f_j * √lam_j * Real.sinh (√lam_j * y) + g_j * Real.cosh (√lam_j * y)) y := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hfn : exactModeCoeff 0 f_j g_j = fun t ↦ f_j + g_j * t := by
      ext t; simp [exactModeCoeff_def]
    rw [hfn, Real.sqrt_zero, zero_mul, Real.sinh_zero, Real.cosh_zero, mul_zero, zero_add,
      mul_one]
    exact (((hasDerivAt_id y).const_mul g_j).const_add f_j).congr_deriv (by ring)
  · have hfn : exactModeCoeff lam_j f_j g_j = fun t ↦
        uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * t) +
          uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * t) :=
      funext (exactModeCoeff_eq_uPlus_add_uMinus hpos f_j g_j)
    rw [hfn]
    have hs1 : HasDerivAt (fun t ↦ √lam_j * t) √lam_j y := by
      simpa using (hasDerivAt_id y).const_mul √lam_j
    have hs2 : HasDerivAt (fun t ↦ -√lam_j * t) (-√lam_j) y := by
      simpa using (hasDerivAt_id y).const_mul (-√lam_j)
    refine ((hs1.exp.const_mul _).add (hs2.exp.const_mul _)).congr_deriv ?_
    have hsq : √lam_j * √lam_j = lam_j := Real.mul_self_sqrt hlam
    have hne : √lam_j ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [uPlusZeroCoeff_def, uMinusZeroCoeff_def, Real.sinh_eq, Real.cosh_eq]
    field_simp [hne]; ring

/-- Initial velocity `deriv (exactModeCoeff lam_j f_j g_j) 0 = g_j` (`0 ≤ lam_j`, `eqn:uj`). -/
@[simp]
theorem deriv_exactModeCoeff_zero {lam_j : ℝ} (hlam : 0 ≤ lam_j) (f_j g_j : ℝ) :
    deriv (exactModeCoeff lam_j f_j g_j) 0 = g_j := by
  simpa using (hasDerivAt_exactModeCoeff hlam f_j g_j 0).deriv

/-- Second-order Cauchy ODE `u_j''(y) - λ_j u_j(y) = 0` for `exactModeCoeff` (`eqn:uj`). -/
theorem iteratedDeriv_two_exactModeCoeff_sub {lam_j : ℝ} (hlam : 0 ≤ lam_j) (f_j g_j y : ℝ) :
    iteratedDeriv 2 (exactModeCoeff lam_j f_j g_j) y -
      lam_j * exactModeCoeff lam_j f_j g_j y = 0 := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hd1 : deriv (exactModeCoeff 0 f_j g_j) = fun _ ↦ g_j :=
      funext fun t ↦ by simpa using (hasDerivAt_exactModeCoeff le_rfl f_j g_j t).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, deriv_const', zero_mul, sub_self]
  · have hfn : exactModeCoeff lam_j f_j g_j = fun t ↦
        uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * t) +
          uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * t) :=
      funext (exactModeCoeff_eq_uPlus_add_uMinus hpos f_j g_j)
    have hs1 : HasDerivAt (fun t ↦ √lam_j * t) √lam_j y := by
      simpa using (hasDerivAt_id y).const_mul √lam_j
    have hs2 : HasDerivAt (fun t ↦ -√lam_j * t) (-√lam_j) y := by
      simpa using (hasDerivAt_id y).const_mul (-√lam_j)
    have hd1 : deriv (exactModeCoeff lam_j f_j g_j) = fun t ↦
        uPlusZeroCoeff lam_j f_j g_j * (√lam_j * Real.exp (√lam_j * t)) +
          uMinusZeroCoeff lam_j f_j g_j * (-√lam_j * Real.exp (-√lam_j * t)) := by
      ext t
      have hts1 : HasDerivAt (fun τ ↦ √lam_j * τ) √lam_j t := by
        simpa using (hasDerivAt_id t).const_mul √lam_j
      have hts2 : HasDerivAt (fun τ ↦ -√lam_j * τ) (-√lam_j) t := by
        simpa using (hasDerivAt_id t).const_mul (-√lam_j)
      rw [hfn]
      exact (((hts1.exp.const_mul _).add (hts2.exp.const_mul _)).congr_deriv (by ring)).deriv
    have hd2 : HasDerivAt (deriv (exactModeCoeff lam_j f_j g_j))
        (lam_j * exactModeCoeff lam_j f_j g_j y) y := by
      rw [hd1]
      refine (((hs1.exp.const_mul √lam_j).const_mul _).add
        ((hs2.exp.const_mul (-√lam_j)).const_mul _)).congr_deriv ?_
      rw [exactModeCoeff_eq_uPlus_add_uMinus hpos]
      have hsq : √lam_j * √lam_j = lam_j := Real.mul_self_sqrt hlam
      linear_combination (uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * y) +
        uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * y)) * hsq
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd2.deriv, sub_self]

/-! ### 2. Left-Sided Djrbashian-Caputo Regularisation (`eqn:leftDC`) -/

/-- Initial value `leftCaputoModeCoeff α lam_j f_j g_j 0 = f_j` for `α > 0`. -/
@[simp]
theorem leftCaputoModeCoeff_zero {α : ℝ} (hα : 0 < α) (lam_j f_j g_j : ℝ) :
    leftCaputoModeCoeff α lam_j f_j g_j 0 = f_j := by
  rw [leftCaputoModeCoeff_def, Real.zero_rpow (by linarith), mul_zero,
    Real.mittagLeffler_zero, Real.Gamma_one, inv_one, mul_one, mul_zero, zero_mul, add_zero]

/-- Derivative of `leftCaputoModeCoeff α lam_j f_j g_j` on `(0, ∞)` (`α > 0`). -/
theorem hasDerivAt_leftCaputoModeCoeff_of_pos {α : ℝ} (hα : 0 < α) (lam_j f_j g_j : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (leftCaputoModeCoeff α lam_j f_j g_j)
      (f_j * lam_j * y ^ (2 * α - 1) * Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) +
        g_j * Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α))) y := by
  have h2α : 0 < 2 * α := by linarith
  have h1 := (Real.hasDerivAt_mittagLefflerOne_mul_rpow h2α lam_j hy).const_mul f_j
  have h2_raw := (Real.hasDerivAt_rpow_mul_prabhakar h2α 2 1 lam_j hy).const_mul g_j
  have hfn : (fun t : ℝ ↦ f_j * Real.mittagLefflerOne (2 * α) (lam_j * t ^ (2 * α)) +
      g_j * (t ^ ((2 : ℝ) - 1) * Real.prabhakar (2 * α) 2 1 (lam_j * t ^ (2 * α)))) =
      leftCaputoModeCoeff α lam_j f_j g_j := by
    ext t
    rw [leftCaputoModeCoeff_def, Real.mittagLefflerOne_def, show (2 : ℝ) - 1 = 1 by ring,
      Real.rpow_one, Real.prabhakar_one_gamma]
    ring
  rw [← hfn]
  refine (h1.add h2_raw).congr_deriv ?_
  rw [show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by ring,
    Real.prabhakar_one_gamma]
  ring

private lemma abs_rpow_le_abs_rpow (y r : ℝ) : |y ^ r| ≤ |y| ^ r := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.rpow_def_of_neg hy, abs_mul, abs_of_pos (Real.exp_pos _),
      ← Real.log_abs y, ← Real.rpow_def_of_pos (abs_pos.mpr hy.ne)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg y) r) (Real.abs_cos_le_one _)
  · by_cases hr : r = 0
    · subst hr; simp
    · simp [Real.zero_rpow hr]
  · rw [abs_of_pos hy, abs_of_pos (Real.rpow_pos_of_pos hy r)]

/-- Initial velocity `HasDerivAt (leftCaputoModeCoeff α lam_j f_j g_j) g_j 0` (`1 / 2 < α`). -/
theorem hasDerivAt_leftCaputoModeCoeff_zero {α : ℝ} (hα : 1 / 2 < α) (lam_j f_j g_j : ℝ) :
    HasDerivAt (leftCaputoModeCoeff α lam_j f_j g_j) g_j 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hα_pos : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have hr_cont : Continuous fun t : ℝ ↦ t ^ (2 * α) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr h2α.le
  have hml1 : Tendsto (fun t : ℝ ↦ Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α)))
      (𝓝[≠] 0) (𝓝 (Real.mittagLeffler (2 * α) (2 * α + 1) 0)) := by
    have hc : Continuous fun t : ℝ ↦
        Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α)) :=
      (Real.contDiff_mittagLeffler h2α (2 * α + 1)).continuous.comp (continuous_const.mul hr_cont)
    have ht : Tendsto (fun t : ℝ ↦ Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α)))
        (𝓝[≠] 0) (𝓝 (Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * (0 : ℝ) ^ (2 * α)))) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.zero_rpow h2α.ne', mul_zero] at ht
  have hpow : Tendsto (fun t : ℝ ↦ |t| ^ (2 * α - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ |t| ^ (2 * α - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    simpa [Real.zero_rpow (by linarith : 2 * α - 1 ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun t : ℝ ↦ f_j * lam_j * (t ^ (2 * α) / t) *
      Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α))) (𝓝[≠] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t ^ (2 * α) / t) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hpow
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs, abs_div]
      refine (div_le_div_of_nonneg_right
        (abs_rpow_le_abs_rpow t (2 * α)) (abs_nonneg t)).trans_eq ?_
      conv_lhs => rhs; rw [← Real.rpow_one |t|]
      rw [← Real.rpow_sub (abs_pos.mpr ht)]
    simpa using ((tendsto_const_nhds.mul hdiv).mul hml1)
  have ht2 : Tendsto (fun t : ℝ ↦ g_j * Real.mittagLeffler (2 * α) 2 (lam_j * t ^ (2 * α)))
      (𝓝[≠] 0) (𝓝 g_j) := by
    have hc : ContinuousAt
        (fun t : ℝ ↦ g_j * Real.mittagLeffler (2 * α) 2 (lam_j * t ^ (2 * α))) 0 :=
      (continuous_const.mul ((Real.contDiff_mittagLeffler h2α 2).continuous.comp
        (continuous_const.mul hr_cont))).continuousAt
    simpa [Real.zero_rpow h2α.ne', Real.Gamma_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun t : ℝ ↦ f_j * lam_j * (t ^ (2 * α) / t) *
      Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α)) +
      g_j * Real.mittagLeffler (2 * α) 2 (lam_j * t ^ (2 * α))) (𝓝[≠] 0) (𝓝 g_j) := by
    simpa using ht1.add ht2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hshift := Real.mul_mittagLeffler_add_left h2α 1 (lam_j * t ^ (2 * α))
  rw [Real.Gamma_one, inv_one] at hshift
  simp only [slope_def_field, sub_zero, leftCaputoModeCoeff_zero hα_pos, leftCaputoModeCoeff_def]
  have hml_sub : Real.mittagLeffler (2 * α) 1 (lam_j * t ^ (2 * α)) - 1 =
      lam_j * t ^ (2 * α) * Real.mittagLeffler (2 * α) (2 * α + 1) (lam_j * t ^ (2 * α)) := by
    linarith [hshift]
  field_simp [ht]
  linear_combination f_j * hshift

/-- Second derivative of `leftCaputoModeCoeff α lam_j f_j g_j` on `(0, ∞)` (`α > 0`). -/
theorem iteratedDeriv_two_leftCaputoModeCoeff_of_pos {α : ℝ} (hα : 0 < α) (lam_j f_j g_j : ℝ)
    {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (leftCaputoModeCoeff α lam_j f_j g_j) y =
      f_j * lam_j * y ^ (2 * α - 2) *
          Real.mittagLeffler (2 * α) (2 * α - 1) (lam_j * y ^ (2 * α)) +
        g_j * lam_j * y ^ (2 * α - 1) *
          Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) := by
  have h2α : 0 < 2 * α := by linarith
  have hev : deriv (leftCaputoModeCoeff α lam_j f_j g_j) =ᶠ[𝓝 y] fun t : ℝ ↦
      f_j * lam_j * (t ^ (2 * α - 1) * Real.prabhakar (2 * α) (2 * α) 1 (lam_j * t ^ (2 * α))) +
        g_j * Real.mittagLefflerOne (2 * α) (lam_j * t ^ (2 * α)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    rw [(hasDerivAt_leftCaputoModeCoeff_of_pos hα lam_j f_j g_j ht).deriv,
      Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
    ring
  have hd1 := (Real.hasDerivAt_rpow_mul_prabhakar h2α (2 * α) 1 lam_j hy).const_mul (f_j * lam_j)
  have hd2 := (Real.hasDerivAt_mittagLefflerOne_mul_rpow h2α lam_j hy).const_mul g_j
  have hd := (hd1.add hd2).congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd.deriv, Real.prabhakar_one_gamma]
  ring

private lemma integrableOn_abelKernel_sub_mul_ml {a α β lam y : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hy : 0 < y) :
    IntegrableOn (fun t ↦ Real.abelKernel a (y - t) * Real.mittagLefflerKernel α β lam t)
      (Ioo 0 y) := by
  have hc : ContinuousOn (fun t ↦ (Real.Gamma a)⁻¹ *
      Real.mittagLeffler α β (-lam * t ^ α)) (Icc 0 y) :=
    continuousOn_const.mul ((Real.contDiff_mittagLeffler hα β).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hbase : IntegrableOn (fun t : ℝ ↦ (y - t) ^ (a - 1) * t ^ (β - 1)) (Ioo 0 y) :=
    IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := y)
        (by linarith : -1 < β - 1) (by linarith : -1 < a - 1)))
      (fun t ht ↦ by rw [sub_zero, abs_of_pos ht.1, abs_sub_comm,
        abs_of_pos (sub_pos.mpr ht.2), mul_comm]) measurableSet_Ioo
  refine (hbase.norm.const_mul (max M 0)).mono' ?_ ?_
  · refine ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul
      hbase.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.abelKernel_of_pos (sub_pos.mpr ht.2), Real.mittagLefflerKernel_of_pos ht.1]
    dsimp only [Pi.mul_apply]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.abelKernel_of_pos (sub_pos.mpr ht.2), Real.mittagLefflerKernel_of_pos ht.1,
      Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hbd : |(Real.Gamma a)⁻¹ * Real.mittagLeffler α β (-lam * t ^ α)| ≤ max M 0 :=
      (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)
    calc |(Real.Gamma a)⁻¹ * (y - t) ^ (a - 1)| *
            |t ^ (β - 1) * Real.mittagLeffler α β (-lam * t ^ α)|
        = |(Real.Gamma a)⁻¹ * Real.mittagLeffler α β (-lam * t ^ α)| *
            |(y - t) ^ (a - 1) * t ^ (β - 1)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
      _ ≤ max M 0 * |(y - t) ^ (a - 1) * t ^ (β - 1)| :=
          mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- Fractional Cauchy ODE `{}_0D_y^{2α} u_j(y) - λ_j u_j(y) = 0` for `leftCaputoModeCoeff`
when `α ∈ (1 / 2, 1)` and `y > 0` (`eqn:leftDC`). -/
theorem caputoDerivOrder_leftCaputoModeCoeff {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (lam_j f_j g_j : ℝ) {y : ℝ} (hy : 0 < y) :
    caputoDerivOrder 2 (2 * α) 0 (leftCaputoModeCoeff α lam_j f_j g_j) y -
      lam_j * leftCaputoModeCoeff α lam_j f_j g_j y = 0 := by
  have hα : 0 < α := lt_trans (by norm_num) hα_lo
  have h2α : 0 < 2 * α := by linarith
  have hm1 : 0 < 2 * α - 1 := by linarith
  have hm2 : 0 < 2 - 2 * α := by linarith
  have hint1 := (integrableOn_abelKernel_sub_mul_ml hm2 h2α hm1 hy (lam := -lam_j)).const_mul
    (f_j * lam_j)
  have hint2 := (integrableOn_abelKernel_sub_mul_ml hm2 h2α h2α hy (lam := -lam_j)).const_mul
    (g_j * lam_j)
  have hcongr : caputoDerivOrder 2 (2 * α) 0 (leftCaputoModeCoeff α lam_j f_j g_j) y =
      (f_j * lam_j) * Real.causalConv (Real.abelKernel (2 - 2 * α))
          (Real.mittagLefflerKernel (2 * α) (2 * α - 1) (-lam_j)) y +
        (g_j * lam_j) * Real.causalConv (Real.abelKernel (2 - 2 * α))
          (Real.mittagLefflerKernel (2 * α) (2 * α) (-lam_j)) y := by
    rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    calc (∫ t in Ioo 0 y, (y - t) ^ (2 - 2 * α - 1) / Real.Gamma (2 - 2 * α) *
            iteratedDeriv 2 (leftCaputoModeCoeff α lam_j f_j g_j) t)
        = ∫ t in Ioo 0 y, (f_j * lam_j) * (Real.abelKernel (2 - 2 * α) (y - t) *
              Real.mittagLefflerKernel (2 * α) (2 * α - 1) (-lam_j) t) +
            (g_j * lam_j) * (Real.abelKernel (2 - 2 * α) (y - t) *
              Real.mittagLefflerKernel (2 * α) (2 * α) (-lam_j) t) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [iteratedDeriv_two_leftCaputoModeCoeff_of_pos hα lam_j f_j g_j ht.1,
            Real.abelKernel_of_pos (sub_pos.mpr ht.2), Real.mittagLefflerKernel_of_pos ht.1,
            Real.mittagLefflerKernel_of_pos ht.1]
          simp only [neg_neg, div_eq_mul_inv]; ring_nf
      _ = _ := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
            ← Real.causalConv_def, ← Real.causalConv_def]
  rw [hcongr, Real.causalConv_comm, Real.causalConv_comm (Real.abelKernel (2 - 2 * α)),
    Real.causalConv_mittagLefflerKernel_abelKernel h2α hm1 hm2 (-lam_j) y,
    Real.causalConv_mittagLefflerKernel_abelKernel h2α h2α hm2 (-lam_j) y,
    show 2 * α - 1 + (2 - 2 * α) = (1 : ℝ) by ring,
    show 2 * α + (2 - 2 * α) = (2 : ℝ) by ring,
    Real.mittagLefflerKernel_of_pos hy, Real.mittagLefflerKernel_of_pos hy,
    sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one,
    leftCaputoModeCoeff_def]
  simp only [neg_neg]; ring

/-- Reduction of `leftCaputoModeCoeff` at `α = 1` to `exactModeCoeff` (`eqn:leftDC`). -/
theorem leftCaputoModeCoeff_one {lam_j : ℝ} (hlam : 0 ≤ lam_j) (f_j g_j y : ℝ) :
    leftCaputoModeCoeff 1 lam_j f_j g_j y = exactModeCoeff lam_j f_j g_j y := by
  rw [leftCaputoModeCoeff_def, mul_one, Real.rpow_two]
  rcases hlam.eq_or_lt with rfl | hpos
  · simp [exactModeCoeff_def]
  · rw [exactModeCoeff_of_pos hpos]
    have hsq : lam_j * y ^ 2 = (√lam_j * y) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
    have hne : √lam_j ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hsq, Real.mittagLeffler_two_one_sq,
      show g_j * y * Real.mittagLeffler 2 2 ((√lam_j * y) ^ 2) =
        (g_j / √lam_j) * ((√lam_j * y) * Real.mittagLeffler 2 2 ((√lam_j * y) ^ 2)) by
          field_simp [hne],
      Real.mul_mittagLeffler_two_two_sq]
    ring

/-! ### 3. Right-Sided Djrbashian-Caputo Regularisation & Sign Discrepancies (`eqn:rightDC`) -/

/-- Laplace transform of `E_{2α,1}(λ η^{2α})` (`fracCauchy.tex:221`, `k = 1`). -/
theorem realLaplaceTransform_modeCos {α lam s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hlam : |lam| < s ^ (2 * α)) :
    realLaplaceTransform (fun η ↦ Real.mittagLeffler (2 * α) 1 (lam * η ^ (2 * α))) s =
      s ^ (2 * α - 1) / (s ^ (2 * α) - lam) := by
  simpa [Real.mittagLefflerOne_def] using
    realLaplaceTransform_mittagLefflerOne (α := 2 * α) (by linarith) hs hlam

/-- Laplace transform of `η E_{2α,2}(λ η^{2α})` (`fracCauchy.tex:221`, `k = 2`). -/
theorem realLaplaceTransform_modeSin {α lam s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hlam : |lam| < s ^ (2 * α)) :
    realLaplaceTransform (fun η ↦ η * Real.mittagLeffler (2 * α) 2 (lam * η ^ (2 * α))) s =
      s ^ (2 * α - 2) / (s ^ (2 * α) - lam) := by
  simpa [show (2 : ℝ) - 1 = 1 by ring] using
    realLaplaceTransform_rpow_mul_mittagLeffler (α := 2 * α) (β := 2) (by linarith)
      zero_lt_two hs hlam

/-- Positive Laplace transform of `η^{2α - 1} E_{2α,2α}(λ η^{2α})` (`fracCauchy.tex:223` fix). -/
theorem realLaplaceTransform_modeDerivKernel {α lam s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hlam : |lam| < s ^ (2 * α)) :
    realLaplaceTransform
        (fun η ↦ η ^ (2 * α - 1) * Real.mittagLeffler (2 * α) (2 * α) (lam * η ^ (2 * α))) s =
      1 / (s ^ (2 * α) - lam) := by
  simpa [sub_self, Real.rpow_zero] using
    realLaplaceTransform_rpow_mul_mittagLeffler (α := 2 * α) (β := 2 * α) (by linarith)
      (by linarith) hs hlam

/-- **Sign discrepancy (`fracCauchy.tex:223`):** the negated kernel Laplace transform equals
`-1 / (s^{2α} - λ) ≠ 1 / (s^{2α} - λ)` whenever `|λ| < s^{2α}`. -/
theorem erratum_fracCauchy_223_sign {α lam s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hlam : |lam| < s ^ (2 * α)) :
    realLaplaceTransform
        (fun η ↦ -(η ^ (2 * α - 1) * Real.mittagLeffler (2 * α) (2 * α) (lam * η ^ (2 * α)))) s ≠
      1 / (s ^ (2 * α) - lam) := by
  have heq : realLaplaceTransform
      (fun η ↦ -(η ^ (2 * α - 1) * Real.mittagLeffler (2 * α) (2 * α) (lam * η ^ (2 * α)))) s =
      -(1 / (s ^ (2 * α) - lam)) := by
    rw [realLaplaceTransform_def, ← realLaplaceTransform_modeDerivKernel hα hs hlam,
      realLaplaceTransform_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
    ring
  rw [heq]
  have hden : 0 < s ^ (2 * α) - lam := sub_pos.mpr ((le_abs_self lam).trans_lt hlam)
  linarith [div_pos zero_lt_one hden]

/-- Concrete zero-`sorry` witness refuting the negative sign in `fracCauchy.tex:223` at
`α = 3 / 4`, `λ = 1`, `s = 2`. -/
theorem erratum_fracCauchy_223_witness :
    realLaplaceTransform (fun η ↦ -(η ^ (2 * (3 / 4 : ℝ) - 1) *
        Real.mittagLeffler (2 * (3 / 4 : ℝ)) (2 * (3 / 4 : ℝ)) (1 * η ^ (2 * (3 / 4 : ℝ))))) 2 ≠
      1 / ((2 : ℝ) ^ (2 * (3 / 4 : ℝ)) - 1) := by
  refine erratum_fracCauchy_223_sign (by norm_num) (by norm_num) ?_
  rw [abs_one, show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num]
  exact Real.one_lt_rpow one_lt_two (by norm_num)

/-- Right-sided Caputo reflection identity `{}_yD_{\bar l}^{2α} u(\bar l - η) =
{}_0D_η^{2α} w(η)` (`w(s) = u(\bar l - s)`, `fracCauchy.tex:195`). -/
theorem caputoDerivRightOrder_eq_left_reflected (α lbar : ℝ) (u : ℝ → ℝ) (η : ℝ) :
    caputoDerivRightOrder 2 (2 * α) lbar u (lbar - η) =
      caputoDerivOrder 2 (2 * α) 0 (fun s ↦ u (lbar - s)) η := by
  simpa using caputoDerivRightOrder_eq_left_comp_sub 2 (2 * α) 0 lbar u (lbar - η)

/-- Laplace transform of the reflected mode `w_j(η) = E_{2α,1}(λ_j η^{2α}) \bar a_j -
η E_{2α,2}(λ_j η^{2α}) \bar b_j` (`eqn:what`). -/
theorem realLaplaceTransform_reflectedMode {α lam_j abar bbar s : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hlam : |lam_j| < s ^ (2 * α)) :
    realLaplaceTransform (leftCaputoModeCoeff α lam_j abar (-bbar)) s =
      (s ^ (2 * α - 1) / (s ^ (2 * α) - lam_j)) * abar -
        (s ^ (2 * α - 2) / (s ^ (2 * α) - lam_j)) * bbar := by
  have h2α : 0 < 2 * α := by linarith
  have hi1 := (Real.integrableOn_exp_neg_mul_mittagLefflerOne h2α hs hlam).const_mul abar
  have hi2 := (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler
    h2α zero_lt_two hs hlam).const_mul bbar
  rw [realLaplaceTransform_def]
  have hcongr : (∫ η in Ioi (0 : ℝ), Real.exp (-s * η) *
        leftCaputoModeCoeff α lam_j abar (-bbar) η) =
      (∫ η in Ioi (0 : ℝ), abar * (Real.exp (-s * η) *
          Real.mittagLefflerOne (2 * α) (lam_j * η ^ (2 * α)))) -
        (∫ η in Ioi (0 : ℝ), bbar * (Real.exp (-s * η) *
          (η ^ ((2 : ℝ) - 1) * Real.mittagLeffler (2 * α) 2 (lam_j * η ^ (2 * α))))) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ ?_
    rw [leftCaputoModeCoeff_def, Real.mittagLefflerOne_def, show (2 : ℝ) - 1 = 1 by ring,
      Real.rpow_one]
    ring
  rw [hcongr, integral_const_mul, integral_const_mul,
    Real.integral_exp_neg_mul_mittagLefflerOne h2α hs hlam,
    Real.integral_exp_neg_mul_rpow_mul_mittagLeffler h2α zero_lt_two hs hlam]
  ring

/-- Laplace transform of `w_j'` satisfying both parts of `eqn:wprimehat` (`fracCauchy.tex:213-214`).
-/
theorem realLaplaceTransform_deriv_reflectedMode {α lam_j abar bbar s : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hlam : |lam_j| < s ^ (2 * α)) :
    realLaplaceTransform (deriv (leftCaputoModeCoeff α lam_j abar (-bbar))) s =
        s * realLaplaceTransform (leftCaputoModeCoeff α lam_j abar (-bbar)) s - abar ∧
      realLaplaceTransform (deriv (leftCaputoModeCoeff α lam_j abar (-bbar))) s =
        (lam_j / (s ^ (2 * α) - lam_j)) * abar -
          (s ^ (2 * α - 1) / (s ^ (2 * α) - lam_j)) * bbar := by
  have h2α : 0 < 2 * α := by linarith
  have hi1 := (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler h2α h2α hs hlam).const_mul
    (abar * lam_j)
  have hi2 := (Real.integrableOn_exp_neg_mul_mittagLefflerOne h2α hs hlam).const_mul bbar
  have hlhs : realLaplaceTransform (deriv (leftCaputoModeCoeff α lam_j abar (-bbar))) s =
      (lam_j / (s ^ (2 * α) - lam_j)) * abar -
        (s ^ (2 * α - 1) / (s ^ (2 * α) - lam_j)) * bbar := by
    rw [realLaplaceTransform_def]
    have hcongr : (∫ η in Ioi (0 : ℝ), Real.exp (-s * η) *
          deriv (leftCaputoModeCoeff α lam_j abar (-bbar)) η) =
        (∫ η in Ioi (0 : ℝ), (abar * lam_j) * (Real.exp (-s * η) * (η ^ (2 * α - 1) *
            Real.mittagLeffler (2 * α) (2 * α) (lam_j * η ^ (2 * α))))) -
          (∫ η in Ioi (0 : ℝ), bbar * (Real.exp (-s * η) *
            Real.mittagLefflerOne (2 * α) (lam_j * η ^ (2 * α)))) := by
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
      rw [(hasDerivAt_leftCaputoModeCoeff_of_pos hα lam_j abar (-bbar) hη).deriv,
        Real.mittagLefflerOne_def]
      ring
    rw [hcongr, integral_const_mul, integral_const_mul,
      Real.integral_exp_neg_mul_rpow_mul_mittagLeffler h2α h2α hs hlam,
      Real.integral_exp_neg_mul_mittagLefflerOne h2α hs hlam, sub_self, Real.rpow_zero]
    ring
  refine ⟨?_, hlhs⟩
  rw [hlhs, realLaplaceTransform_reflectedMode hα hs hlam]
  have hp1 : s * s ^ (2 * α - 1) = s ^ (2 * α) := by
    conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; congr 1; ring
  have hp2 : s * s ^ (2 * α - 2) = s ^ (2 * α - 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; congr 1; ring
  have hden : s ^ (2 * α) - lam_j ≠ 0 := (sub_pos.mpr ((le_abs_self lam_j).trans_lt hlam)).ne'
  have hm1 : s * (s ^ (2 * α - 1) / (s ^ (2 * α) - lam_j) * abar) =
      (s ^ (2 * α) / (s ^ (2 * α) - lam_j)) * abar := by
    rw [← mul_assoc, mul_div_assoc', hp1]
  have hm2 : s * (s ^ (2 * α - 2) / (s ^ (2 * α) - lam_j) * bbar) =
      (s ^ (2 * α - 1) / (s ^ (2 * α) - lam_j)) * bbar := by
    rw [← mul_assoc, mul_div_assoc', hp2]
  rw [mul_sub, sub_sub, hm1, hm2]
  field_simp [hden]; ring

/-- **Sign discrepancy (`fracCauchy.tex:230`):** the true derivative `w_j'(\bar l)` has a `+` sign
on `λ_j \bar l^{2α - 1} E_{2α,2α} \bar a_j`, contradicting the printed `-` sign at line 230. -/
theorem erratum_fracCauchy_230_sign {α lam_j abar bbar lbar : ℝ} (hα : 0 < α) (hlam : 0 < lam_j)
    (hl : 0 < lbar) (habar : abar ≠ 0) :
    deriv (leftCaputoModeCoeff α lam_j abar (-bbar)) lbar ≠
      -lam_j * lbar ^ (2 * α - 1) *
          Real.mittagLeffler (2 * α) (2 * α) (lam_j * lbar ^ (2 * α)) * abar -
        Real.mittagLeffler (2 * α) 1 (lam_j * lbar ^ (2 * α)) * bbar := by
  rw [(hasDerivAt_leftCaputoModeCoeff_of_pos hα lam_j abar (-bbar) hl).deriv]
  have hml : 0 < Real.mittagLeffler (2 * α) (2 * α) (lam_j * lbar ^ (2 * α)) :=
    Real.mittagLeffler_pos (by linarith) (by linarith)
      (mul_nonneg hlam.le (Real.rpow_nonneg hl.le _))
  intro heq
  have hzero : 2 * (lam_j * lbar ^ (2 * α - 1) *
      Real.mittagLeffler (2 * α) (2 * α) (lam_j * lbar ^ (2 * α)) * abar) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h0 | ha
  · norm_num at h0
  · rcases mul_eq_zero.mp ha with h1 | rfl
    · rcases mul_eq_zero.mp h1 with h2 | hml0
      · rcases mul_eq_zero.mp h2 with rfl | hr0
        · exact hlam.ne' rfl
        · exact (Real.rpow_pos_of_pos hl _).ne' hr0
      · exact hml.ne' hml0
    · exact habar rfl

/-- Concrete witness refuting the misprinted `w'` sign at `fracCauchy.tex:230` (`α = 3 / 4`,
`λ_j = 1`, `\bar l = 1`, `\bar a_j = 1`, `\bar b_j = 0`). -/
theorem erratum_fracCauchy_230_witness :
    deriv (leftCaputoModeCoeff (3 / 4 : ℝ) 1 1 (-0)) 1 ≠
      -(1 : ℝ) * (1 : ℝ) ^ (2 * (3 / 4 : ℝ) - 1) * Real.mittagLeffler (2 * (3 / 4 : ℝ))
          (2 * (3 / 4 : ℝ)) (1 * (1 : ℝ) ^ (2 * (3 / 4 : ℝ))) * 1 -
        Real.mittagLeffler (2 * (3 / 4 : ℝ)) 1 (1 * (1 : ℝ) ^ (2 * (3 / 4 : ℝ))) * 0 :=
  erratum_fracCauchy_230_sign (by norm_num) zero_lt_one zero_lt_one one_ne_zero

/-- Cramer elimination of the reflected boundary system yields exact `rightCaputoModeCoeff`
(`eqn:rightDC`). -/
theorem cramer_rightCaputoModeCoeff {α lam_j f_j g_j abar bbar y : ℝ}
    (hdet : rightCaputoDet α lam_j y ≠ 0) (hy : 0 < y)
    (hf : Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) * abar -
        y * Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α)) * bbar = f_j)
    (hg : lam_j * y ^ (2 * α - 1) *
          Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) * abar -
        Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) * bbar = -g_j) :
    abar = rightCaputoModeCoeff α lam_j f_j g_j y := by
  have hp : y * y ^ (2 * α - 1) = y ^ (2 * α) := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hy]; congr 1; ring
  have hlin : rightCaputoDet α lam_j y * abar = leftCaputoModeCoeff α lam_j f_j g_j y := by
    calc rightCaputoDet α lam_j y * abar
        = ((Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α))) ^ 2 -
            lam_j * (y * y ^ (2 * α - 1)) *
              Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) *
              Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α))) * abar := by
          rw [rightCaputoDet_def, hp]
      _ = Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) *
            (Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) * abar -
              y * Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α)) * bbar) -
          (y * Real.mittagLeffler (2 * α) 2 (lam_j * y ^ (2 * α))) *
            (lam_j * y ^ (2 * α - 1) *
                Real.mittagLeffler (2 * α) (2 * α) (lam_j * y ^ (2 * α)) * abar -
              Real.mittagLeffler (2 * α) 1 (lam_j * y ^ (2 * α)) * bbar) := by ring
      _ = leftCaputoModeCoeff α lam_j f_j g_j y := by
          rw [hf, hg, leftCaputoModeCoeff_def]; ring
  rw [rightCaputoModeCoeff_def, ← hlin, mul_div_cancel_left₀ _ hdet]

/-- At `α = 1`, the right-Caputo determinant collapses to `cosh² - sinh² = 1` (`eqn:rightDC`). -/
@[simp]
theorem rightCaputoDet_one {lam y : ℝ} (hlam : 0 ≤ lam) : rightCaputoDet 1 lam y = 1 := by
  rw [rightCaputoDet_def, mul_one, Real.rpow_two]
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · have hsq : lam * y ^ 2 = (√lam * y) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
    have hmul : lam * y ^ 2 * Real.mittagLeffler 2 2 (lam * y ^ 2) *
        Real.mittagLeffler 2 2 (lam * y ^ 2) = (Real.sinh (√lam * y)) ^ 2 := by
      rw [hsq, ← Real.mul_mittagLeffler_two_two_sq (√lam * y)]; ring
    rw [hmul, hsq, Real.mittagLeffler_two_one_sq, Real.cosh_sq_sub_sinh_sq]

/-- Reduction of `rightCaputoModeCoeff` at `α = 1` to `exactModeCoeff` (`eqn:rightDC`). -/
theorem rightCaputoModeCoeff_one {lam_j : ℝ} (hlam : 0 ≤ lam_j) (f_j g_j y : ℝ) :
    rightCaputoModeCoeff 1 lam_j f_j g_j y = exactModeCoeff lam_j f_j g_j y := by
  rw [rightCaputoModeCoeff_def, rightCaputoDet_one hlam, div_one, leftCaputoModeCoeff_one hlam]

/-- Exact closed form `rightCaputoDet (1 / 2) lam y = exp (lam * y)` (`eqn:rightDC`). -/
theorem rightCaputoDet_one_half (lam y : ℝ) :
    rightCaputoDet (1 / 2) lam y = Real.exp (lam * y) := by
  rw [rightCaputoDet_def, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.mittagLeffler_one_one]
  have h2 := Real.mul_mittagLeffler_one_two (lam * y)
  linear_combination -Real.exp (lam * y) * h2

/-- Lower bound `1 ≤ rightCaputoDet (1 / 2) lam y` for `0 ≤ lam`, `0 ≤ y`. -/
theorem one_le_rightCaputoDet_one_half {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) :
    1 ≤ rightCaputoDet (1 / 2) lam y := by
  rw [rightCaputoDet_one_half]
  exact Real.one_le_exp (mul_nonneg hlam hy)

/-! ### 4. Factorisation of the Laplacian & Fractionalisation (`eqn:uplus`–`eqn:facLap`) -/

/-- Unstable modal branch `u_+(y) = u_{+0,j} exp(√λ_j y)` (`eqn:uplus`). -/
def uPlusMode (lam_j f_j g_j y : ℝ) : ℝ := uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * y)

theorem uPlusMode_def (lam_j f_j g_j y : ℝ) :
    uPlusMode lam_j f_j g_j y = uPlusZeroCoeff lam_j f_j g_j * Real.exp (√lam_j * y) := by rfl

/-- Stable modal branch `u_-(y) = u_{-0,j} exp(-√λ_j y)` (`eqn:uminus`). -/
def uMinusMode (lam_j f_j g_j y : ℝ) : ℝ := uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * y)

theorem uMinusMode_def (lam_j f_j g_j y : ℝ) :
    uMinusMode lam_j f_j g_j y = uMinusZeroCoeff lam_j f_j g_j * Real.exp (-√lam_j * y) := by rfl

@[simp]
theorem uPlusMode_zero (lam_j f_j g_j : ℝ) :
    uPlusMode lam_j f_j g_j 0 = uPlusZeroCoeff lam_j f_j g_j := by
  simp [uPlusMode_def]

@[simp]
theorem uMinusMode_zero (lam_j f_j g_j : ℝ) :
    uMinusMode lam_j f_j g_j 0 = uMinusZeroCoeff lam_j f_j g_j := by
  simp [uMinusMode_def]

/-- `u_+` solves `u_+' - √λ_j u_+ = 0` (`eqn:uplus`). -/
theorem hasDerivAt_uPlusMode (lam_j f_j g_j y : ℝ) :
    HasDerivAt (uPlusMode lam_j f_j g_j) (√lam_j * uPlusMode lam_j f_j g_j y) y := by
  have hs : HasDerivAt (fun t ↦ √lam_j * t) √lam_j y := by
    simpa using (hasDerivAt_id y).const_mul √lam_j
  refine (hs.exp.const_mul (uPlusZeroCoeff lam_j f_j g_j)).congr_deriv ?_
  rw [uPlusMode_def]; ring

/-- `u_-` solves `u_-' + √λ_j u_- = 0` (`eqn:uminus`). -/
theorem hasDerivAt_uMinusMode (lam_j f_j g_j y : ℝ) :
    HasDerivAt (uMinusMode lam_j f_j g_j) (-√lam_j * uMinusMode lam_j f_j g_j y) y := by
  have hs : HasDerivAt (fun t ↦ -√lam_j * t) (-√lam_j) y := by
    simpa using (hasDerivAt_id y).const_mul (-√lam_j)
  refine (hs.exp.const_mul (uMinusZeroCoeff lam_j f_j g_j)).congr_deriv ?_
  rw [uMinusMode_def]; ring

/-- Factorised splitting `u_+ + u_- = u_j` for `0 < λ_j` (`eqn:uplus`, `eqn:uminus`). -/
theorem uPlusMode_add_uMinusMode {lam_j : ℝ} (hlam : 0 < lam_j) (f_j g_j y : ℝ) :
    uPlusMode lam_j f_j g_j y + uMinusMode lam_j f_j g_j y = exactModeCoeff lam_j f_j g_j y :=
  (exactModeCoeff_eq_uPlus_add_uMinus hlam f_j g_j y).symm

/-- Time-reversal `w_+(t) = u_+(\bar l - t)` solves `w_+' + √λ_j w_+ = 0` with final value
`w_+(\bar l) = u_{+0,j}` (`eqn:wplus`). -/
theorem hasDerivAt_uPlusMode_reflected (lam_j f_j g_j lbar t : ℝ) :
    HasDerivAt (fun τ ↦ uPlusMode lam_j f_j g_j (lbar - τ))
      (-√lam_j * uPlusMode lam_j f_j g_j (lbar - t)) t := by
  have hsub : HasDerivAt (fun τ ↦ lbar - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub lbar
  refine ((hasDerivAt_uPlusMode lam_j f_j g_j (lbar - t)).comp t hsub).congr_deriv ?_
  ring

/-- Fractionalised backwards mode `w_α(t) = w_0 E_{α,1}(-√λ_j t^α)` solves the Caputo FODE
`{}_0D_t^α w_α + √λ_j w_α = 0` (`fracCauchy.tex:294-296`, `0 < α < 1`, `t > 0`). -/
theorem caputoDeriv_facLap_mode {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam_j w0 : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun τ ↦ w0 * Real.mittagLefflerOne α (-√lam_j * τ ^ α)) t +
      √lam_j * (w0 * Real.mittagLefflerOne α (-√lam_j * t ^ α)) = 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcongr : caputoDeriv α 0 (fun τ ↦ w0 * Real.mittagLefflerOne α (-√lam_j * τ ^ α)) t =
      -(w0 * √lam_j) * Real.causalConv (Real.abelKernel (1 - α))
        (Real.mittagLefflerKernel α α √lam_j) t := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    simp only [smul_eq_mul]
    calc (∫ s in Ioo 0 t, (t - s) ^ (1 - α - 1) / Real.Gamma (1 - α) *
            deriv (fun τ ↦ w0 * Real.mittagLefflerOne α (-√lam_j * τ ^ α)) s)
        = ∫ s in Ioo 0 t, -(w0 * √lam_j) * (Real.abelKernel (1 - α) (t - s) *
            Real.mittagLefflerKernel α α √lam_j s) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-√lam_j) hs.1).const_mul w0).deriv,
            Real.abelKernel_of_pos (sub_pos.mpr hs.2), Real.mittagLefflerKernel_of_pos hs.1]
          simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [integral_const_mul, Real.causalConv_def]
  rw [hcongr, Real.causalConv_comm,
    Real.causalConv_mittagLefflerKernel_abelKernel hα0 hα0 h1α √lam_j t,
    show α + (1 - α) = (1 : ℝ) by ring, Real.mittagLefflerKernel_of_pos ht, sub_self,
    Real.rpow_zero, one_mul, ← Real.mittagLefflerOne_def]
  ring

/-- Solving the terminal condition `w_α(y) = u_{+0,j}` yields `facLapModeCoeff` (`eqn:facLap`). -/
theorem facLapModeCoeff_of_terminal {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (lam_j uPlus0 uMinus0 w0 : ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hterm : w0 * Real.mittagLefflerOne α (-√lam_j * y ^ α) = uPlus0) :
    w0 + uMinus0 * Real.exp (-√lam_j * y) = facLapModeCoeff α lam_j uPlus0 uMinus0 y := by
  have hpos : 0 < Real.mittagLefflerOne α (-√lam_j * y ^ α) := by
    rw [Real.mittagLefflerOne_def, show -√lam_j * y ^ α = -(√lam_j * y ^ α) by ring]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hy α))
  rw [facLapModeCoeff_def, ← hterm, mul_div_cancel_right₀ _ hpos.ne']

/-- Reduction of `facLapModeCoeff` at `α = 1` to `exactModeCoeff` for `0 < λ_j`. -/
theorem facLapModeCoeff_one {lam_j : ℝ} (hlam : 0 < lam_j) (f_j g_j y : ℝ) :
    facLapModeCoeff 1 lam_j (uPlusZeroCoeff lam_j f_j g_j) (uMinusZeroCoeff lam_j f_j g_j) y =
      exactModeCoeff lam_j f_j g_j y := by
  rw [facLapModeCoeff_def, Real.rpow_one, Real.mittagLefflerOne_one, div_eq_mul_inv,
    ← Real.exp_neg, show -(-√lam_j * y) = √lam_j * y by ring,
    exactModeCoeff_eq_uPlus_add_uMinus hlam]

end Papers.arxiv_2309_13617
