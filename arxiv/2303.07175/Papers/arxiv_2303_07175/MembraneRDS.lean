/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.MembraneMaps
public import Papers.arxiv_2303_07175.CoshStructure
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Optimization.Minimax.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Reaction-Diffusion Membrane Reduction and Saddle-Point Formula

Formalization of the linear reaction-diffusion membrane problem:

1. Existence, `[0, 1]` bounds, monotonicity, quasi-Wronskian `M_eff`, and integral identities
   for the auxiliary Sturm–Liouville basis `(H_-, H_+)`.
2. Transformation of the fast reaction-diffusion B-function `rdsFastB` into `rdsTransformedI`
   and exact saddle-point / minimax proof of the reduced BER dissipation potential.
3. Explicit hyperbolic constant-coefficient formulas and source discrepancy counterexamples.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_07175

/-! ### Auxiliary Sturm–Liouville Basis, Positivity, Bounds, and Wronskian -/

section SturmBasis

private lemma sturm_energy_identity {κ β f f₁ h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hκ : ContinuousOn κ (Icc a b)) (hβ : ContinuousOn β (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hκ_pos : ∀ x ∈ Icc a b, 0 < κ x)
    (hf_cont : ContinuousOn f (Icc a b)) (hf₁_cont : ContinuousOn f₁ (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f₁ x / κ x) (Icc a b) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivWithinAt f₁ (β x * f x - h x) (Icc a b) x) :
    ∫ x in a..b, (f₁ x ^ 2 / κ x + β x * f x ^ 2 - h x * f x) = f b * f₁ b - f a * f₁ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mul hf₁_cont)
    (fun x hx ↦ (((hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).mul
      ((hf₁ x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))).congr_deriv
      (by ring))
    (((((hf₁_cont.pow 2).div hκ fun x hx ↦ (hκ_pos x hx).ne').add
      (hβ.mul (hf_cont.pow 2))).sub (hh.mul hf_cont)).intervalIntegrable_of_Icc hab)

private lemma eq_zero_of_integral_eq_zero_of_nonneg_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) : ∀ x ∈ Icc a b, g x = 0 := by
  intro x hx; by_contra hne
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((hg_cont x hx).eventually
    (isOpen_Ioi.mem_nhds (lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne))))
  let c : ℝ := max a (x - δ / 2); let d : ℝ := min b (x + δ / 2)
  have hcd : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hint_cd : 0 < ∫ y in c..d, g y := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hg_cont.mono hsub).intervalIntegrable_of_Icc hcd.le) (fun y hy ↦ hδ ⟨Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1, le_max_right a (x - δ / 2)],
        by linarith [hy.2, min_le_right b (x + δ / 2)]⟩), hsub (Ioo_subset_Icc_self hy)⟩) hcd
  have hle : ∫ y in c..d, g y ≤ ∫ y in a..b, g y := intervalIntegral.integral_mono_interval
    (le_max_left _ _) hcd.le (min_le_left _ _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hg_nn y ⟨hy.1.le, hy.2⟩)
    (hg_cont.intervalIntegrable_of_Icc hab.le)
  linarith

private lemma sturm_subsol_nonneg {κ β f f₁ h : ℝ → ℝ} {c d : ℝ}
    (hκ : ContinuousOn κ (Icc c d)) (hβ : ContinuousOn β (Icc c d))
    (hh : ContinuousOn h (Icc c d)) (hκ_pos : ∀ x ∈ Icc c d, 0 < κ x)
    (hβ_nn : ∀ x ∈ Icc c d, 0 ≤ β x) (hh_nn : ∀ x ∈ Icc c d, 0 ≤ h x)
    (hf_cont : ContinuousOn f (Icc c d)) (hf₁_cont : ContinuousOn f₁ (Icc c d))
    (hf : ∀ x ∈ Icc c d, HasDerivWithinAt f (f₁ x / κ x) (Icc c d) x)
    (hf₁ : ∀ x ∈ Icc c d, HasDerivWithinAt f₁ (β x * f x - h x) (Icc c d) x)
    (hfc : 0 ≤ f c) (hfd : 0 ≤ f d) : ∀ x ∈ Icc c d, 0 ≤ f x := by
  intro x₀ hx₀; by_contra hneg; push Not at hneg
  let S₁ : Set ℝ := Icc c x₀ ∩ f ⁻¹' Ici 0; let S₂ : Set ℝ := Icc x₀ d ∩ f ⁻¹' Ici 0
  let a : ℝ := sSup S₁; let b : ℝ := sInf S₂
  have ha_mem : a ∈ S₁ :=
    ((hf_cont.mono (Icc_subset_Icc_right hx₀.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csSup_mem ⟨c, ⟨le_rfl, hx₀.1⟩, hfc⟩ ⟨x₀, fun _ ht ↦ ht.1.2⟩
  have hb_mem : b ∈ S₂ :=
    ((hf_cont.mono (Icc_subset_Icc_left hx₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨d, ⟨hx₀.2, le_rfl⟩, hfd⟩ ⟨x₀, fun _ ht ↦ ht.1.1⟩
  have hax₀ : a < x₀ := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ not_le_of_gt hneg (heq ▸ ha_mem.2)
  have hx₀b : x₀ < b :=
    lt_of_le_of_ne hb_mem.1.1 fun heq ↦ not_le_of_gt hneg (heq.symm ▸ hb_mem.2)
  have hab : a < b := hax₀.trans hx₀b
  have hab_sub : Icc a b ⊆ Icc c d := Icc_subset_Icc ha_mem.1.1 hb_mem.1.2
  have hf_neg_ioo : ∀ t ∈ Ioo a b, f t < 0 := fun t ht ↦ by
    by_contra hnn; push Not at hnn
    rcases le_or_gt t x₀ with htx | hxt
    · linarith [ht.1, le_csSup (⟨x₀, fun _ hu ↦ hu.1.2⟩ : BddAbove S₁)
        ⟨⟨ha_mem.1.1.trans ht.1.le, htx⟩, hnn⟩]
    · linarith [ht.2, csInf_le (⟨x₀, fun _ hu ↦ hu.1.1⟩ : BddBelow S₂)
        ⟨⟨hxt.le, ht.2.le.trans hb_mem.1.2⟩, hnn⟩]
  have hf_nonpos : ∀ t ∈ Icc a b, f t ≤ 0 := fun t ht ↦ by
    have : (𝓝[Ioo a b] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hab.ne).ge ht)
    exact le_of_tendsto
      ((hf_cont t (hab_sub ht)).mono (Ioo_subset_Icc_self.trans hab_sub)).tendsto
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hf_neg_ioo u hu).le)
  have hfa : f a = 0 := le_antisymm (hf_nonpos a (left_mem_Icc.2 hab.le)) ha_mem.2
  have hfb : f b = 0 := le_antisymm (hf_nonpos b (right_mem_Icc.2 hab.le)) hb_mem.2
  have hint := sturm_energy_identity hab.le (hκ.mono hab_sub) (hβ.mono hab_sub)
    (hh.mono hab_sub) (fun t ht ↦ hκ_pos t (hab_sub ht)) (hf_cont.mono hab_sub)
    (hf₁_cont.mono hab_sub) (fun t ht ↦ (hf t (hab_sub ht)).mono hab_sub)
    (fun t ht ↦ (hf₁ t (hab_sub ht)).mono hab_sub)
  rw [hfa, hfb, zero_mul, zero_mul, sub_zero] at hint
  have hg_terms : ∀ t ∈ Icc a b, 0 ≤ f₁ t ^ 2 / κ t ∧ 0 ≤ β t * f t ^ 2 ∧ 0 ≤ -(h t * f t) :=
    fun t ht ↦ ⟨div_nonneg (sq_nonneg _) (hκ_pos t (hab_sub ht)).le,
      mul_nonneg (hβ_nn t (hab_sub ht)) (sq_nonneg _),
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hh_nn t (hab_sub ht)) (hf_nonpos t ht))⟩
  have hg_zero := eq_zero_of_integral_eq_zero_of_nonneg_of_continuousOn hab
    (((((hf₁_cont.mono hab_sub).pow 2).div (hκ.mono hab_sub)
      fun t ht ↦ (hκ_pos t (hab_sub ht)).ne').add
      ((hβ.mono hab_sub).mul ((hf_cont.mono hab_sub).pow 2))).sub
      ((hh.mono hab_sub).mul (hf_cont.mono hab_sub)))
    (fun t ht ↦ by
      change 0 ≤ f₁ t ^ 2 / κ t + β t * f t ^ 2 - h t * f t
      have hgt := hg_terms t ht; linarith [hgt.1, hgt.2.1, hgt.2.2]) hint
  have hconst := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ by
      have hgt := hg_terms t ht
      have hzg : f₁ t ^ 2 / κ t + β t * f t ^ 2 - h t * f t = 0 := hg_zero t ht
      have hf₁0 : f₁ t = 0 := sq_eq_zero_iff.1
        ((div_eq_zero_iff.1 (by linarith [hzg, hgt.1, hgt.2.1, hgt.2.2])).resolve_right
          (hκ_pos t (hab_sub ht)).ne')
      simpa [hf₁0] using (hf t (hab_sub ht)).mono hab_sub)
    (C := 0) (fun _ _ ↦ norm_zero.le) (left_mem_Icc.2 hab.le) ⟨hax₀.le, hx₀b.le⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hfa] at hconst; linarith

/-- Positivity / maximum principle for Sturm–Liouville solutions of `(κ f')' = β f` with `κ > 0`
and `β ≥ 0` on `Icc c d`: nonnegative endpoint values force `f ≥ 0` on `Icc c d`. -/
theorem sturm_nonneg_of_endpoint_nonneg {κ β f f₁ : ℝ → ℝ} {c d : ℝ}
    (hκ : ContinuousOn κ (Icc c d)) (hβ : ContinuousOn β (Icc c d))
    (hβ_nn : ∀ x ∈ Icc c d, 0 ≤ β x)
    (hf : ODE.IsSturmLiouvilleSolOn κ (-β) f f₁ (Icc c d))
    (hfc : 0 ≤ f c) (hfd : 0 ≤ f d) : ∀ x ∈ Icc c d, 0 ≤ f x :=
  sturm_subsol_nonneg hκ hβ continuousOn_const (fun _ hx ↦ hf.pos_weight hx) hβ_nn
    (fun _ _ ↦ le_rfl) hf.continuousOn_left hf.continuousOn_right
    (fun _ hx ↦ hf.hasDerivWithinAt_left hx)
    (fun _ hx ↦ (hf.hasDerivWithinAt_right hx).congr_deriv (by simp)) hfc hfd

private lemma clm_pair_to_sturm {κ β κExt βExt : ℝ → ℝ}
    (M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {w : ℝ → ℝ × ℝ}
    (hκ_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < κ t) (hκ_eq : ∀ t ∈ Icc (-1 : ℝ) 1, κExt t = κ t)
    (hβ_eq : ∀ t ∈ Icc (-1 : ℝ) 1, βExt t = β t)
    (hM_fst : ∀ t (z : ℝ × ℝ), (M t z).1 = (κExt t)⁻¹ * z.2)
    (hM_snd : ∀ t (z : ℝ × ℝ), (M t z).2 = βExt t * z.1)
    (hw_deriv : ∀ t : ℝ, HasDerivAt w (M t (w t)) t) :
    ODE.IsSturmLiouvilleSolOn κ (-β) (fun t ↦ (w t).1) (fun t ↦ (w t).2) (Icc (-1) 1) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; refine fun t ht ↦ ⟨hκ_pos t ht, ?_, ?_⟩
  · refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hw_deriv t)).hasDerivWithinAt.congr_deriv ?_
    change (M t (w t)).1 = (w t).2 / κ t; rw [hM_fst, hκ_eq t ht, div_eq_inv_mul]
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hw_deriv t)).hasDerivWithinAt.congr_deriv ?_
    change (M t (w t)).2 = -((-β) t * (w t).1); rw [hM_snd, hβ_eq t ht]; simp

private lemma sturm_slope_right_tendsto {κ β f f₁ : ℝ → ℝ}
    (hf : ODE.IsSturmLiouvilleSolOn κ (-β) f f₁ (Icc (-1) 1)) :
    Tendsto (slope f (-1)) (𝓝[>] (-1)) (𝓝 (f₁ (-1) / κ (-1))) := by
  simpa only [sdiff_singleton_eq_self (by simp : (-1 : ℝ) ∉ Ioi (-1))] using
    hasDerivWithinAt_iff_tendsto_slope.mp ((hf.hasDerivWithinAt_left
      (left_mem_Icc.2 (by norm_num))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem (left_mem_Ico.2 (by norm_num : (-1 : ℝ) < 1))))

private lemma sturm_right_endpt_pos_of_left_init {κ β u u₁ : ℝ → ℝ}
    (hκ : ContinuousOn κ (Icc (-1) 1)) (hβ : ContinuousOn β (Icc (-1) 1))
    (hβ_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ β x)
    (hu_sol : ODE.IsSturmLiouvilleSolOn κ (-β) u u₁ (Icc (-1) 1))
    (hu_init : u (-1) = 0) (hu₁_pos : 0 < u₁ (-1)) : 0 < u 1 := by
  by_contra hle; push Not at hle
  have hκ_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < κ x := fun _ hx ↦ hu_sol.pos_weight hx
  obtain ⟨x₀, hx₀_pos, hx₀_ioo⟩ := (((sturm_slope_right_tendsto hu_sol).eventually
    (isOpen_Ioi.mem_nhds (div_pos hu₁_pos (hκ_pos (-1) (by norm_num))))).and
    (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))).exists
  have hu_x₀ : 0 < u x₀ := by
    rw [slope_def_field, hu_init, sub_zero] at hx₀_pos
    exact (div_pos_iff_of_pos_right (sub_pos.2 hx₀_ioo.1)).mp hx₀_pos
  obtain ⟨c, hc_mem, huc⟩ := intermediate_value_Icc' hx₀_ioo.2.le
    (hu_sol.continuousOn_left.mono (Icc_subset_Icc (by linarith [hx₀_ioo.1]) le_rfl))
    ⟨hle, hu_x₀.le⟩
  have hc_gt : -1 < c := lt_of_lt_of_le hx₀_ioo.1 hc_mem.1
  have hsub : Icc (-1) c ⊆ Icc (-1) 1 := Icc_subset_Icc_right hc_mem.2
  have he := sturm_energy_identity (h := fun _ ↦ 0) hc_gt.le (hκ.mono hsub) (hβ.mono hsub)
    continuousOn_const (fun t ht ↦ hκ_pos t (hsub ht)) (hu_sol.continuousOn_left.mono hsub)
    (hu_sol.continuousOn_right.mono hsub)
    (fun t ht ↦ (hu_sol.hasDerivWithinAt_left (hsub ht)).mono hsub)
    (fun t ht ↦ ((hu_sol.hasDerivWithinAt_right (hsub ht)).congr_deriv (by simp)).mono hsub)
  simp only [zero_mul, sub_zero, hu_init, huc] at he
  have hg_cont : ContinuousOn (fun t ↦ u₁ t ^ 2 / κ t + β t * u t ^ 2) (Icc (-1) c) :=
    (((hu_sol.continuousOn_right.mono hsub).pow 2).div (hκ.mono hsub)
      fun t ht ↦ (hκ_pos t (hsub ht)).ne').add
      ((hβ.mono hsub).mul ((hu_sol.continuousOn_left.mono hsub).pow 2))
  have hzero := eq_zero_of_integral_eq_zero_of_nonneg_of_continuousOn hc_gt hg_cont
    (fun t ht ↦ add_nonneg (div_nonneg (sq_nonneg _) (hκ_pos t (hsub ht)).le)
      (mul_nonneg (hβ_nn t (hsub ht)) (sq_nonneg _))) he (-1) (left_mem_Icc.2 hc_gt.le)
  have h0 : 0 < u₁ (-1) ^ 2 / κ (-1) + β (-1) * u (-1) ^ 2 := by
    rw [hu_init, zero_pow two_ne_zero, mul_zero, add_zero]
    exact div_pos (sq_pos_of_pos hu₁_pos) (hκ_pos (-1) (by norm_num))
  linarith

/-- Existence of the normalized Sturm–Liouville basis `(H_-, H₁_-)` and `(H_+, H₁_+)` for
`(κ H')' = β H` on `Icc (-1) 1` with `H_+(-1) = 0, H_+(1) = 1` and `H_-(-1) = 1, H_-(1) = 0`. -/
theorem exists_sturmLiouville_basis_Icc {κ β : ℝ → ℝ}
    (hκ : ContinuousOn κ (Icc (-1) 1)) (hβ : ContinuousOn β (Icc (-1) 1))
    (hκ_pos : ∀ x ∈ Icc (-1) 1, 0 < κ x) (hβ_nn : ∀ x ∈ Icc (-1) 1, 0 ≤ β x) :
    ∃ HMinus H1Minus HPlus H1Plus : ℝ → ℝ,
      ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1) ∧
      ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1) ∧
      HMinus (-1) = 1 ∧ HMinus 1 = 0 ∧ HPlus (-1) = 0 ∧ HPlus 1 = 1 := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  let κExt : ℝ → ℝ := fun t ↦ κ (Set.projIcc (-1) 1 h11 t)
  let βExt : ℝ → ℝ := fun t ↦ β (Set.projIcc (-1) 1 h11 t)
  have hκExt_pos : ∀ t : ℝ, 0 < κExt t := fun t ↦ hκ_pos _ (Set.projIcc (-1 : ℝ) 1 h11 t).2
  let E₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let E₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦ (κExt t)⁻¹ • E₁ + (βExt t) • E₂
  have hM_cont : Continuous M :=
    ((((continuousOn_iff_continuous_domRestrict.mp hκ).comp continuous_projIcc).inv₀
      fun t ↦ (hκExt_pos t).ne').smul continuous_const).add
      (((continuousOn_iff_continuous_domRestrict.mp hβ).comp continuous_projIcc).smul
        continuous_const)
  obtain ⟨wPlus, ⟨hwPlus_init, hwPlus_deriv⟩, -⟩ :=
    TauCeti.existsUnique_hasDerivAt_clm_add hM_cont (f := 0) continuous_const (-1) (0, 1)
  obtain ⟨wMinus, ⟨hwMinus_init, hwMinus_deriv⟩, -⟩ :=
    TauCeti.existsUnique_hasDerivAt_clm_add hM_cont (f := 0) continuous_const 1 (0, -1)
  have hκ_eq : ∀ t ∈ Icc (-1 : ℝ) 1, κExt t = κ t :=
    fun _ ht ↦ by dsimp [κExt]; rw [Set.projIcc_of_mem h11 ht]
  have hβ_eq : ∀ t ∈ Icc (-1 : ℝ) 1, βExt t = β t :=
    fun _ ht ↦ by dsimp [βExt]; rw [Set.projIcc_of_mem h11 ht]
  have hM_fst : ∀ t (z : ℝ × ℝ), (M t z).1 = (κExt t)⁻¹ * z.2 := fun _ _ ↦ by simp [M, E₁, E₂]
  have hM_snd : ∀ t (z : ℝ × ℝ), (M t z).2 = βExt t * z.1 := fun _ _ ↦ by simp [M, E₁, E₂]
  have hu_sol := clm_pair_to_sturm M hκ_pos hκ_eq hβ_eq hM_fst hM_snd
    fun t ↦ by simpa using hwPlus_deriv t
  have hv_sol := clm_pair_to_sturm M hκ_pos hκ_eq hβ_eq hM_fst hM_snd
    fun t ↦ by simpa using hwMinus_deriv t
  have hu_l : (wPlus (-1)).1 = 0 := congrArg Prod.fst hwPlus_init
  have hu₁_l : (wPlus (-1)).2 = 1 := congrArg Prod.snd hwPlus_init
  have hv_r : (wMinus 1).1 = 0 := congrArg Prod.fst hwMinus_init
  have hv₁_r : (wMinus 1).2 = -1 := congrArg Prod.snd hwMinus_init
  have hu_one_pos : 0 < (wPlus 1).1 :=
    sturm_right_endpt_pos_of_left_init hκ hβ hβ_nn hu_sol hu_l (by linarith)
  have hv_neg_one_pos : 0 < (wMinus (-1)).1 := by
    have hmap : MapsTo Neg.neg (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hvR_sol : ODE.IsSturmLiouvilleSolOn (fun t ↦ κ (-t)) (fun t ↦ -β (-t))
        (fun t ↦ (wMinus (-t)).1) (fun t ↦ -(wMinus (-t)).2) (Icc (-1) 1) := by
      rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht; have hnt := hmap ht
      exact ⟨hκ_pos (-t) hnt, ((hv_sol.hasDerivWithinAt_left hnt).comp t
        (hasDerivWithinAt_id t _).neg hmap).congr_deriv (by ring),
        (((hv_sol.hasDerivWithinAt_right hnt).comp t
          (hasDerivWithinAt_id t _).neg hmap).neg).congr_deriv (by simp)⟩
    simpa using sturm_right_endpt_pos_of_left_init (hκ.comp continuous_neg.continuousOn hmap)
      (hβ.comp continuous_neg.continuousOn hmap) (fun t ht ↦ hβ_nn (-t) (hmap ht)) hvR_sol
      (by simpa using hv_r) (by simp [hv₁_r])
  exact ⟨fun x ↦ ((wMinus (-1)).1)⁻¹ * (wMinus x).1, fun x ↦ ((wMinus (-1)).1)⁻¹ * (wMinus x).2,
    fun x ↦ ((wPlus 1).1)⁻¹ * (wPlus x).1, fun x ↦ ((wPlus 1).1)⁻¹ * (wPlus x).2,
    hv_sol.const_mul _, hu_sol.const_mul _, by simp [inv_mul_cancel₀ hv_neg_one_pos.ne'],
    by simp [hv_r], by simp [hu_l], by simp [inv_mul_cancel₀ hu_one_pos.ne']⟩

/-- Bounds, strict quasi-derivative signs, constant quasi-Wronskian `M_eff > 0`, and integral
identities for the normalized Sturm–Liouville basis `(H_-, H_+)` on `Icc (-1) 1`. -/
theorem sturmLiouville_basis_bounds_and_wronskian {κ β HMinus H1Minus HPlus H1Plus : ℝ → ℝ}
    (hκ : ContinuousOn κ (Icc (-1) 1)) (hβ : ContinuousOn β (Icc (-1) 1))
    (hβ_nn : ∀ x ∈ Icc (-1) 1, 0 ≤ β x)
    (hHm : ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ HMinus x ∧ 0 ≤ HPlus x ∧ HMinus x + HPlus x ≤ 1) ∧
      H1Plus (-1) = -H1Minus 1 ∧ 0 < H1Plus (-1) ∧
      (∀ x ∈ Icc (-1) 1, 0 < H1Plus x ∧ H1Minus x < 0) ∧
      H1Plus 1 = H1Plus (-1) + ∫ x in (-1 : ℝ)..1, β x * HPlus x ∧
      -H1Minus (-1) = H1Plus (-1) + ∫ x in (-1 : ℝ)..1, β x * HMinus x := by
  have hHm_nn := sturm_nonneg_of_endpoint_nonneg hκ hβ hβ_nn hHm (by linarith) (by linarith)
  have hHp_nn := sturm_nonneg_of_endpoint_nonneg hκ hβ hβ_nn hHp (by linarith) (by linarith)
  have hsum_le : ∀ x ∈ Icc (-1) 1, HMinus x + HPlus x ≤ 1 := fun x hx ↦ by
    have hdiff := sturm_subsol_nonneg (f := fun x ↦ 1 - HMinus x - HPlus x)
      (f₁ := fun x ↦ -H1Minus x - H1Plus x) (h := β) hκ hβ hβ (fun _ ht ↦ hHm.pos_weight ht)
      hβ_nn hβ_nn ((continuousOn_const.sub hHm.continuousOn_left).sub hHp.continuousOn_left)
      (hHm.continuousOn_right.neg.sub hHp.continuousOn_right)
      (fun t ht ↦ (((hasDerivWithinAt_const t _ (1 : ℝ)).sub (hHm.hasDerivWithinAt_left ht)).sub
        (hHp.hasDerivWithinAt_left ht)).congr_deriv (by ring))
      (fun t ht ↦ (((hHm.hasDerivWithinAt_right ht).neg).sub
        (hHp.hasDerivWithinAt_right ht)).congr_deriv (by simp; ring)) (by linarith) (by linarith)
    linarith [hdiff x hx]
  have hW : H1Plus (-1) = -H1Minus 1 := by
    have h := hHm.scalarWronskian_eq hHp ordConnected_Icc (right_mem_Icc.2 (by norm_num))
      (left_mem_Icc.2 (by norm_num))
    simp only [TauCeti.scalarWronskian_apply, hHm_l, hHm_r, hHp_l, hHp_r, one_mul, zero_mul,
      zero_sub] at h; linarith
  have hmono : ∀ {f f₁ : ℝ → ℝ}, ODE.IsSturmLiouvilleSolOn κ (-β) f f₁ (Icc (-1) 1) →
      (∀ x ∈ Icc (-1) 1, 0 ≤ f x) → MonotoneOn f₁ (Icc (-1) 1) := fun {f f₁} hf hfnn ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1) hf.continuousOn_right
      (fun x hx ↦ ((hf.hasDerivWithinAt_right (interior_subset hx)).mono
        interior_subset).congr_deriv (by simp))
      (fun x hx ↦ mul_nonneg (hβ_nn x (interior_subset hx)) (hfnn x (interior_subset hx)))
  have hMeff_nonneg : 0 ≤ H1Plus (-1) := by
    by_contra hlt; push Not at hlt
    obtain ⟨t, ht_neg, ht_ioo⟩ := (((sturm_slope_right_tendsto hHp).eventually
      (isOpen_Iio.mem_nhds (div_neg_of_neg_of_pos hlt (hHp.pos_weight (by norm_num))))).and
      (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1))).exists
    rw [slope_def_field, hHp_l, sub_zero] at ht_neg
    have hmul := ((div_neg_iff.mp ht_neg).resolve_left (fun h ↦ by linarith [h.2])).1
    linarith [hHp_nn t (Ioo_subset_Icc_self ht_ioo)]
  have hMeff_pos : 0 < H1Plus (-1) := lt_of_le_of_ne hMeff_nonneg
    (Ne.symm (ODE.quasiDeriv_ne_zero_of_eq_zero hκ hβ.neg hHp ⟨1, by norm_num, by linarith⟩
      (by norm_num) hHp_l))
  have hint_eq : ∀ {f f₁ : ℝ → ℝ}, ODE.IsSturmLiouvilleSolOn κ (-β) f f₁ (Icc (-1) 1) →
      ∫ x in (-1 : ℝ)..1, β x * f x = f₁ 1 - f₁ (-1) := fun {f f₁} hf ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hf.continuousOn_right
      (fun x hx ↦ ((hf.hasDerivWithinAt_right (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).congr_deriv (by simp))
      ((hβ.mul hf.continuousOn_left).intervalIntegrable_of_Icc (by norm_num))
  exact ⟨fun x hx ↦ ⟨hHm_nn x hx, hHp_nn x hx, hsum_le x hx⟩, hW, hMeff_pos, fun x hx ↦
    ⟨hMeff_pos.trans_le ((hmono hHp hHp_nn) (left_mem_Icc.2 (by norm_num)) hx hx.1),
      ((hmono hHm hHm_nn) hx (right_mem_Icc.2 (by norm_num)) hx.2).trans_lt (by linarith)⟩,
    by linarith [hint_eq hHp], by linarith [hint_eq hHm]⟩

end SturmBasis

/-! ### Reaction-Diffusion `B`-Function, Transformation, and Saddle-Point Reduction -/

section RDSBFunction

/-- Fast dual dissipation potential `\ol\calR^*_\fast(w, \zeta)` on `[-1, 1]`. -/
def rdsFastRStar (K B : ℝ → ℝ) (w ζ ζ' : ℝ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1,
  ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x))

theorem rdsFastRStar_def (K B : ℝ → ℝ) : rdsFastRStar K B = fun w ζ ζ' ↦ ∫ x in (-1 : ℝ)..1,
    ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x)) := by rfl

@[simp, grind =]
theorem rdsFastRStar_apply (K B w ζ ζ' : ℝ → ℝ) : rdsFastRStar K B w ζ ζ' = ∫ x in (-1 : ℝ)..1,
    ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x)) := by rfl

/-- Fast reaction-diffusion `B`-function `\frakB_{e, \calR_\fast}(w, \zeta)`. -/
def rdsFastB (K A B : ℝ → ℝ) (w v' ζ ζ' : ℝ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1,
  ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x) -
    (1 / 2) * (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2 -
    B x * Real.sqrt (w x) * coshDissip (-Real.log (A x * w x)))

theorem rdsFastB_def (K A B : ℝ → ℝ) : rdsFastB K A B = fun w v' ζ ζ' ↦ ∫ x in (-1 : ℝ)..1,
    ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x) -
      (1 / 2) * (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2 -
      B x * Real.sqrt (w x) * coshDissip (-Real.log (A x * w x))) := by rfl

@[simp, grind =]
theorem rdsFastB_apply (K A B w v' ζ ζ' : ℝ → ℝ) : rdsFastB K A B w v' ζ ζ' = ∫ x in (-1 : ℝ)..1,
    ((1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x) -
      (1 / 2) * (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2 -
      B x * Real.sqrt (w x) * coshDissip (-Real.log (A x * w x))) := by rfl

/-- Transformed affine-in-`v` functional `\calI(v, \eta)` in `(v, \eta)` coordinates. -/
def rdsTransformedI (κ β v v' η η' : ℝ → ℝ) : ℝ := ∫ x in (-1 : ℝ)..1,
  (-2 * κ x * η' x * ((v' x * η x - v x * η' x) / (η x) ^ 2) +
    2 * β x * ((1 - η x) / η x) * (v x - η x))

theorem rdsTransformedI_def (κ β : ℝ → ℝ) : rdsTransformedI κ β = fun v v' η η' ↦
    ∫ x in (-1 : ℝ)..1, (-2 * κ x * η' x * ((v' x * η x - v x * η' x) / (η x) ^ 2) +
      2 * β x * ((1 - η x) / η x) * (v x - η x)) := by rfl

@[simp, grind =]
theorem rdsTransformedI_apply (κ β v v' η η' : ℝ → ℝ) : rdsTransformedI κ β v v' η η' =
    ∫ x in (-1 : ℝ)..1, (-2 * κ x * η' x * ((v' x * η x - v x * η' x) / (η x) ^ 2) +
      2 * β x * ((1 - η x) / η x) * (v x - η x)) := by rfl

/-- Reduced effective dual dissipation potential `\sfR^*_Y(w_-, w_+; \zeta_-, \zeta_+)`. -/
def rdsReducedRStar (mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ) : ℝ :=
  mEff * Real.sqrt (aMinus * wMinus * (aPlus * wPlus)) * coshDissip (zetaPlus - zetaMinus) +
    mMinus * Real.sqrt (aMinus * wMinus) * coshDissip zetaMinus +
    mPlus * Real.sqrt (aPlus * wPlus) * coshDissip zetaPlus

theorem rdsReducedRStar_def (mEff mMinus mPlus : ℝ) :
    rdsReducedRStar mEff mMinus mPlus = fun aMinus aPlus wMinus wPlus zetaMinus zetaPlus ↦
      mEff * Real.sqrt (aMinus * wMinus * (aPlus * wPlus)) * coshDissip (zetaPlus - zetaMinus) +
        mMinus * Real.sqrt (aMinus * wMinus) * coshDissip zetaMinus +
        mPlus * Real.sqrt (aPlus * wPlus) * coshDissip zetaPlus := by rfl

@[simp, grind =]
theorem rdsReducedRStar_apply
    (mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ) :
    rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus =
      mEff * Real.sqrt (aMinus * wMinus * (aPlus * wPlus)) * coshDissip (zetaPlus - zetaMinus) +
        mMinus * Real.sqrt (aMinus * wMinus) * coshDissip zetaMinus +
        mPlus * Real.sqrt (aPlus * wPlus) * coshDissip zetaPlus := by rfl

/-- Reduced BER `B`-function value `\sfR^*_Y(\zeta_-, \zeta_+) - \sfR^*_Y(-De(w))`. -/
def rdsReducedVal (mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ) : ℝ :=
  rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus -
    rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus
      (Real.log (aMinus * wMinus)) (Real.log (aPlus * wPlus))

theorem rdsReducedVal_def (mEff mMinus mPlus : ℝ) :
    rdsReducedVal mEff mMinus mPlus = fun aMinus aPlus wMinus wPlus zetaMinus zetaPlus ↦
      rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus -
        rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus
          (Real.log (aMinus * wMinus)) (Real.log (aPlus * wPlus)) := by rfl

theorem rdsReducedVal_apply (mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ) :
    rdsReducedVal mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus =
      rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus -
        rdsReducedRStar mEff mMinus mPlus aMinus aPlus wMinus wPlus
          (Real.log (aMinus * wMinus)) (Real.log (aPlus * wPlus)) := by rfl

/-- Admissible `C^1([-1, 1])` positive density-derivative pairs `(w, (A * w)')`. -/
def IsAdmRDSDensity (A : ℝ → ℝ) (wMinus wPlus : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 < p.1 x) ∧
    ContinuousOn (fun x ↦ A x * p.1 x) (Icc (-1 : ℝ) 1) ∧ ContinuousOn p.2 (Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Icc (-1 : ℝ) 1) x

theorem isAdmRDSDensity_def (A : ℝ → ℝ) (wMinus wPlus : ℝ) : IsAdmRDSDensity A wMinus wPlus =
    fun p ↦ p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 < p.1 x) ∧
      ContinuousOn (fun x ↦ A x * p.1 x) (Icc (-1 : ℝ) 1) ∧ ContinuousOn p.2 (Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Icc (-1 : ℝ) 1) x := by rfl

@[simp, grind =]
theorem isAdmRDSDensity_iff (A : ℝ → ℝ) (wMinus wPlus : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmRDSDensity A wMinus wPlus p ↔ p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 < p.1 x) ∧ ContinuousOn (fun x ↦ A x * p.1 x) (Icc (-1 : ℝ) 1) ∧
      ContinuousOn p.2 (Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Icc (-1 : ℝ) 1) x := by rfl

/-- Admissible `C^1([-1, 1])` driving-force pairs `(ζ, ζ')` matching `ζ(±1) = ζ_±`. -/
def IsAdmRDSForce (zetaMinus zetaPlus : ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Icc (-1 : ℝ) 1) x

theorem isAdmRDSForce_def (zetaMinus zetaPlus : ℝ) : IsAdmRDSForce zetaMinus zetaPlus = fun q ↦
    q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Icc (-1 : ℝ) 1) x := by rfl

@[simp, grind =]
theorem isAdmRDSForce_iff (zetaMinus zetaPlus : ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmRDSForce zetaMinus zetaPlus q ↔
      q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Icc (-1 : ℝ) 1) x := by rfl

/-- Saddle coordinate `η_*(x)` interpolating `√(A(±1) w_±) exp(-ζ_± / 2)` via `(H_-, H_+)`. -/
def rdsEta (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  1 + (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) * HMinus x +
    (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) * HPlus x

theorem rdsEta_def (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x =
      1 + (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) * HMinus x +
        (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) * HPlus x := by rfl

/-- Quasi-derivative `η₁_*(x)` of `rdsEta`. -/
def rdsEta1 (A H1Minus H1Plus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) * H1Minus x +
    (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) * H1Plus x

theorem rdsEta1_def (A H1Minus H1Plus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x =
      (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) * H1Minus x +
        (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) * H1Plus x := by rfl

/-- Conjugate saddle coordinate `q_*(x)` interpolating `√(A(±1) w_±) exp(ζ_± / 2)`. -/
def rdsQ (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  1 + (Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) - 1) * HMinus x +
    (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - 1) * HPlus x

theorem rdsQ_def (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x =
      1 + (Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) - 1) * HMinus x +
        (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - 1) * HPlus x := by rfl

/-- Quasi-derivative `q₁_*(x)` of `rdsQ`. -/
def rdsQ1 (A H1Minus H1Plus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) - 1) * H1Minus x +
    (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - 1) * H1Plus x

theorem rdsQ1_def (A H1Minus H1Plus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x =
      (Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) - 1) * H1Minus x +
        (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - 1) * H1Plus x := by rfl

/-- Optimal saddle density `w_*(x) = η_*(x) q_*(x) / A(x)`. -/
def rdsSaddleW (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
    rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x / A x

theorem rdsSaddleW_def (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x =
      rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
        rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x / A x := by rfl

/-- Derivative `v'_*(x) = (A w_*)'(x)` of the saddle density product. -/
def rdsSaddleVDeriv (K A HMinus H1Minus HPlus H1Plus : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x *
      rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x +
    rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
      rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x) / (K x / A x)

theorem rdsSaddleVDeriv_def (K A HMinus H1Minus HPlus H1Plus : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus x =
      (rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x *
          rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x +
        rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
          rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x) / (K x / A x) := by rfl

/-- Optimal saddle force `ζ_*(x) = log(q_*(x) / η_*(x))`. -/
def rdsSaddleZeta (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  Real.log (rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x /
    rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x)

theorem rdsSaddleZeta_def (A HMinus HPlus : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x =
      Real.log (rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x /
        rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x) := by rfl

/-- Derivative `ζ'_*(x)` of `rdsSaddleZeta`. -/
def rdsSaddleZetaDeriv (K A HMinus H1Minus HPlus H1Plus : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
      rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x -
    rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
      rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x) /
    ((K x / A x) * (rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
      rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x))

theorem rdsSaddleZetaDeriv_def (K A HMinus H1Minus HPlus H1Plus : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus x =
      (rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
          rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x -
        rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
          rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus x) /
        ((K x / A x) * (rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
          rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x)) := by rfl

private lemma rdsFastB_integrand_eq_rdsTransformedI_integrand
    {K A B w v' ζ ζ' η η' : ℝ} (hA : 0 < A) (hw : 0 < w)
    (hη : η = Real.sqrt (A * w) * Real.exp (-ζ / 2))
    (hη' : η' = (v' / (2 * (A * w)) - ζ' / 2) * η) :
    (1 / 2) * K * w * ζ' ^ 2 + B * Real.sqrt w * coshDissip ζ -
        (1 / 2) * (K * w / (A * w) ^ 2) * v' ^ 2 -
        B * Real.sqrt w * coshDissip (-Real.log (A * w)) =
      -2 * (K / A) * η' * ((v' * η - (A * w) * η') / η ^ 2) +
        2 * (B / Real.sqrt A) * ((1 - η) / η) * (A * w - η) := by
  have hv_pos : 0 < A * w := mul_pos hA hw
  have hsqv := Real.sqrt_pos.2 hv_pos; have hsqA := Real.sqrt_pos.2 hA
  have hη_pos : 0 < η := by rw [hη]; positivity
  have he_neg : Real.exp (-ζ / 2) = η / Real.sqrt (A * w) := by
    rw [hη, mul_div_cancel_left₀ _ hsqv.ne']
  have he_pos : Real.exp (ζ / 2) = Real.sqrt (A * w) / η := by
    rw [show Real.exp (ζ / 2) = (Real.exp (-ζ / 2))⁻¹ by rw [neg_div, Real.exp_neg, inv_inv],
      he_neg, inv_div]
  have hc_z : Real.sqrt (A * w) * coshDissip ζ = 2 * (A * w / η + η - 2 * Real.sqrt (A * w)) := by
    rw [coshDissip_def, Real.cosh_eq, show -(ζ / 2) = -ζ / 2 by ring, he_pos, he_neg]
    field_simp [hη_pos.ne', hsqv.ne']; rw [Real.sq_sqrt hv_pos.le]; ring
  have hc_l : Real.sqrt (A * w) * coshDissip (-Real.log (A * w)) =
      2 * (A * w + 1 - 2 * Real.sqrt (A * w)) := by
    rw [coshDissip_neg, coshDissip_log_eq_sqrt hv_pos]
    field_simp [hsqv.ne']; rw [Real.sq_sqrt hv_pos.le]
  have hB_eq : B * Real.sqrt w = (B / Real.sqrt A) * Real.sqrt (A * w) := by
    rw [Real.sqrt_mul hA.le]; field_simp [hsqA.ne']
  have hζ' : ζ' = v' / (A * w) - 2 * η' / η := by
    rw [hη']; field_simp [hv_pos.ne', hη_pos.ne']; ring
  have hK_part : (1 / 2) * K * w * ζ' ^ 2 - (1 / 2) * (K * w / (A * w) ^ 2) * v' ^ 2 =
      -2 * (K / A) * η' * ((v' * η - (A * w) * η') / η ^ 2) := by
    rw [hζ']; field_simp [hA.ne', hw.ne', hv_pos.ne', hη_pos.ne']; ring
  have hB_part : B * Real.sqrt w * coshDissip ζ -
      B * Real.sqrt w * coshDissip (-Real.log (A * w)) =
      2 * (B / Real.sqrt A) * ((1 - η) / η) * (A * w - η) := by
    rw [hB_eq, mul_assoc, mul_assoc, hc_z, hc_l]; field_simp [hη_pos.ne', hsqA.ne']; ring
  linarith

/-- Pointwise and integral transformation identity from `rdsFastB` to `rdsTransformedI`: under
`v = A * w`, `η = √(A * w) * exp (-ζ / 2)`, `κ = K / A`, and `β = B / √A`,
`rdsFastB K A B w v' ζ ζ' = rdsTransformedI κ β v v' η η'`. -/
theorem rdsFastB_eq_rdsTransformedI {K A B w v' ζ ζ' η' : ℝ → ℝ}
    (hA : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x) (hw : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < w x)
    (hη' : ∀ x ∈ Icc (-1 : ℝ) 1,
      η' x = (v' x / (2 * (A x * w x)) - ζ' x / 2) *
        (Real.sqrt (A x * w x) * Real.exp (-ζ x / 2))) :
    rdsFastB K A B w v' ζ ζ' =
      rdsTransformedI (fun x ↦ K x / A x) (fun x ↦ B x / Real.sqrt (A x))
        (fun x ↦ A x * w x) v'
        (fun x ↦ Real.sqrt (A x * w x) * Real.exp (-ζ x / 2)) η' := by
  rw [rdsFastB_apply, rdsTransformedI_apply]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  exact rdsFastB_integrand_eq_rdsTransformedI_integrand (hA x hx) (hw x hx) rfl (hη' x hx)

private lemma hasDerivWithinAt_eta_of_density_force {A w v' ζ ζ' : ℝ → ℝ}
    (hA : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x) (hw : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < w x)
    (hv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun t ↦ A t * w t) (v' x) (Icc (-1 : ℝ) 1) x)
    (hζ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ζ (ζ' x) (Icc (-1 : ℝ) 1) x)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ Real.sqrt (A t * w t) * Real.exp (-ζ t / 2))
      ((v' x / (2 * (A x * w x)) - ζ' x / 2) *
        (Real.sqrt (A x * w x) * Real.exp (-ζ x / 2))) (Icc (-1 : ℝ) 1) x := by
  have hv_pos : 0 < A x * w x := mul_pos (hA x hx) (hw x hx)
  have hexp : HasDerivWithinAt (fun t ↦ Real.exp (-ζ t / 2))
      (-(ζ' x / 2) * Real.exp (-ζ x / 2)) (Icc (-1 : ℝ) 1) x := by
    simpa [Function.comp_def, mul_comm, neg_div] using
      (Real.hasDerivAt_exp (-ζ x / 2)).comp_hasDerivWithinAt x ((hζ x hx).neg.div_const 2)
  refine (((hv x hx).sqrt hv_pos.ne').fun_mul hexp).congr_deriv ?_
  field_simp [(hA x hx).ne', (hw x hx).ne', hv_pos.ne', (Real.sqrt_pos.2 hv_pos).ne']
  rw [Real.sq_sqrt hv_pos.le]; ring

private lemma exp_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp (Real.log (x / y) / 2) = Real.sqrt x / Real.sqrt y := by
  rw [← Real.sqrt_div hx.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hx hy)]; ring_nf

private lemma two_sinh_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * Real.sinh (Real.log (x / y) / 2) = (x - y) / Real.sqrt (x * y) := by
  have h1 := exp_half_log_div hx hy
  rw [Real.sinh_eq, Real.exp_neg, h1, inv_div, Real.sqrt_mul hx.le]
  field_simp [(Real.sqrt_pos.2 hx).ne', (Real.sqrt_pos.2 hy).ne']
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private lemma coshDissip_sub_tangent_nonneg (a b : ℝ) :
    0 ≤ coshDissip b - coshDissip a - (2 * Real.sinh (a / 2)) * (b - a) := by
  let g : ℝ → ℝ := fun x ↦ coshDissip x - coshDissip a - (2 * Real.sinh (a / 2)) * (x - a)
  have hg_cont : Continuous g := (continuous_coshDissip.sub continuous_const).sub
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (2 * Real.sinh (x / 2) - 2 * Real.sinh (a / 2)) x :=
    fun x ↦ by
      simpa only [id_eq, mul_one, g] using
        (((hasDerivAt_coshDissip x).sub_const _).fun_sub
          (((hasDerivAt_id x).sub_const a).const_mul (2 * Real.sinh (a / 2))))
  change 0 ≤ g b; have hga : g a = 0 := by simp [g]
  rcases le_total a b with hab | hba
  · rw [← hga]; exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hg_cont.continuousOn
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) (fun x hx ↦ by
        rw [interior_Ici] at hx
        linarith [Real.sinh_strictMono.monotone (by linarith [hx.le] : a / 2 ≤ x / 2)])
      self_mem_Ici hab hab
  · rw [← hga]; exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a) hg_cont.continuousOn
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) (fun x hx ↦ by
        rw [interior_Iic] at hx
        linarith [Real.sinh_strictMono.monotone (by linarith [hx.le] : x / 2 ≤ a / 2)])
      hba self_mem_Iic hba

private lemma convex_combo_pos {a b hm hp : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm0 : 0 ≤ hm) (hp0 : 0 ≤ hp) (hsum : hm + hp ≤ 1) :
    0 < 1 + (a - 1) * hm + (b - 1) * hp := by
  have hm_pos : 0 < min 1 (min a b) := lt_min zero_lt_one (lt_min ha hb)
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left 1 (min a b)) (by linarith : 0 ≤ 1 - hm - hp),
    mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans (min_le_left a b)) hm0,
    mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans (min_le_right a b)) hp0]

private lemma coshDissip_sub_log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ζx ζy : ℝ) :
    Real.sqrt (x * y) * coshDissip (ζx - ζy) -
        Real.sqrt (x * y) * coshDissip (Real.log x - Real.log y) =
      2 * (Real.sqrt x * Real.sqrt y * (Real.exp (ζx / 2) * (Real.exp (ζy / 2))⁻¹ +
        (Real.exp (ζx / 2))⁻¹ * Real.exp (ζy / 2) - 2) - (Real.sqrt x - Real.sqrt y) ^ 2) := by
  have h1 : Real.sqrt (x * y) * coshDissip (ζx - ζy) = 2 * Real.sqrt x * Real.sqrt y *
      (Real.exp (ζx / 2) * (Real.exp (ζy / 2))⁻¹ +
        (Real.exp (ζx / 2))⁻¹ * Real.exp (ζy / 2) - 2) := by
    rw [coshDissip_def, Real.cosh_eq, Real.sqrt_mul hx.le,
      show Real.exp ((ζx - ζy) / 2) = Real.exp (ζx / 2) * (Real.exp (ζy / 2))⁻¹ by
        rw [← Real.exp_neg, ← Real.exp_add]; ring_nf,
      show Real.exp (-((ζx - ζy) / 2)) = (Real.exp (ζx / 2))⁻¹ * Real.exp (ζy / 2) by
        rw [← Real.exp_neg, ← Real.exp_add]; ring_nf]; ring
  rw [h1, ← Real.log_div hx.ne' hy.ne', sqrt_mul_coshDissip_log_div hx hy]; ring

private lemma rds_bdry_eval_id
    {mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus : ℝ}
    (haMinus : 0 < aMinus) (haPlus : 0 < aPlus) (hwm : 0 < wMinus) (hwp : 0 < wPlus) :
    let etaMinus : ℝ := Real.sqrt (aMinus * wMinus) * Real.exp (-zetaMinus / 2)
    let etaPlus : ℝ := Real.sqrt (aPlus * wPlus) * Real.exp (-zetaPlus / 2)
    let qMinus : ℝ := Real.sqrt (aMinus * wMinus) * Real.exp (zetaMinus / 2)
    let qPlus : ℝ := Real.sqrt (aPlus * wPlus) * Real.exp (zetaPlus / 2)
    (-2) * (-(etaMinus - 1) * mEff + (etaPlus - 1) * (mEff + mPlus)) * (qPlus - 1) -
        (-2) * (-(etaMinus - 1) * (mEff + mMinus) + (etaPlus - 1) * mEff) * (qMinus - 1) =
      rdsReducedVal mEff mMinus mPlus aMinus aPlus wMinus wPlus zetaMinus zetaPlus := by
  intro etaMinus etaPlus qMinus qPlus
  have heff := coshDissip_sub_log_eq (mul_pos haPlus hwp) (mul_pos haMinus hwm) zetaPlus zetaMinus
  have hm := coshDissip_sub_log_eq (mul_pos haMinus hwm) one_pos zetaMinus 0
  have hp := coshDissip_sub_log_eq (mul_pos haPlus hwp) one_pos zetaPlus 0
  simp only [mul_one, sub_zero, Real.log_one, zero_div, Real.exp_zero, inv_one, Real.sqrt_one]
    at hm hp
  have hcomm : Real.sqrt (aMinus * wMinus * (aPlus * wPlus)) =
      Real.sqrt (aPlus * wPlus * (aMinus * wMinus)) := by rw [mul_comm]
  have hsm : Real.sqrt (aMinus * wMinus) ^ 2 = aMinus * wMinus :=
    Real.sq_sqrt (mul_pos haMinus hwm).le
  have hsp : Real.sqrt (aPlus * wPlus) ^ 2 = aPlus * wPlus :=
    Real.sq_sqrt (mul_pos haPlus hwp).le
  have halg : (-2) * (-(etaMinus - 1) * mEff + (etaPlus - 1) * (mEff + mPlus)) * (qPlus - 1) -
      (-2) * (-(etaMinus - 1) * (mEff + mMinus) + (etaPlus - 1) * mEff) * (qMinus - 1) =
      mEff * (2 * (Real.sqrt (aPlus * wPlus) * Real.sqrt (aMinus * wMinus) *
        (Real.exp (zetaPlus / 2) * (Real.exp (zetaMinus / 2))⁻¹ +
          (Real.exp (zetaPlus / 2))⁻¹ * Real.exp (zetaMinus / 2) - 2) -
        (Real.sqrt (aPlus * wPlus) - Real.sqrt (aMinus * wMinus)) ^ 2)) +
      mMinus * (2 * (Real.sqrt (aMinus * wMinus) *
        (Real.exp (zetaMinus / 2) + (Real.exp (zetaMinus / 2))⁻¹ - 2) -
        (Real.sqrt (aMinus * wMinus) - 1) ^ 2)) +
      mPlus * (2 * (Real.sqrt (aPlus * wPlus) *
        (Real.exp (zetaPlus / 2) + (Real.exp (zetaPlus / 2))⁻¹ - 2) -
        (Real.sqrt (aPlus * wPlus) - 1) ^ 2)) := by
    dsimp only [etaMinus, etaPlus, qMinus, qPlus]; rw [neg_div, Real.exp_neg, neg_div, Real.exp_neg]
    field_simp [(Real.exp_pos (zetaMinus / 2)).ne', (Real.exp_pos (zetaPlus / 2)).ne']
    ring_nf at hsm hsp ⊢
  rw [halg, ← heff, ← hm, ← hp, rdsReducedVal_apply, rdsReducedRStar_apply,
    rdsReducedRStar_apply, hcomm]; ring

private lemma rds_upper_pt_id {K A B v' u u' eta eta1 q q1 : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hu : 0 < u) (heta : 0 < eta) (hq : 0 < q)
    (hv' : v' = u' * (eta * q) + u * ((eta1 * q + eta * q1) / (K / A))) :
    (1 / 2) * K * (u * (eta * q) / A) *
          ((eta * q1 - q * eta1) / ((K / A) * (eta * q))) ^ 2 +
        B * Real.sqrt (u * (eta * q) / A) * coshDissip (Real.log (q / eta)) -
        (1 / 2) * (K * (u * (eta * q) / A) / (A * (u * (eta * q) / A)) ^ 2) * v' ^ 2 -
        B * Real.sqrt (u * (eta * q) / A) *
          coshDissip (-Real.log (A * (u * (eta * q) / A))) =
      (-u' * (eta1 * q + q1 * eta) -
          u * (2 * eta1 * q1 / (K / A) + (B / Real.sqrt A) * (2 * eta * q - q - eta)) +
          (B / Real.sqrt A) * (eta + q - 2)) -
        ((1 / 2) * (K / A) * (eta * q) * (u' ^ 2 / u) +
          (B / Real.sqrt A) * (q + eta) * (Real.sqrt u - 1) ^ 2) := by
  have hv_pos : 0 < u * (eta * q) := mul_pos hu (mul_pos heta hq)
  have hAw : A * (u * (eta * q) / A) = u * (eta * q) := mul_div_cancel₀ _ hA.ne'
  have hsqrt_w : Real.sqrt (u * (eta * q) / A) =
      Real.sqrt u * Real.sqrt (eta * q) / Real.sqrt A := by
    rw [Real.sqrt_div hv_pos.le, Real.sqrt_mul hu.le]
  have hcosh_z : Real.sqrt (eta * q) * coshDissip (Real.log (q / eta)) =
      2 * (q + eta - 2 * Real.sqrt (eta * q)) := by
    have h := sqrt_mul_coshDissip_log_div hq heta; rw [mul_comm q eta] at h
    rw [h, sub_sq, Real.sq_sqrt hq.le, Real.sq_sqrt heta.le, mul_assoc 2,
      ← Real.sqrt_mul hq.le, mul_comm q eta]; ring
  have hcosh_lv : Real.sqrt (u * (eta * q)) * coshDissip (-Real.log (u * (eta * q))) =
      2 * (u * (eta * q) + 1 - 2 * (Real.sqrt u * Real.sqrt (eta * q))) := by
    rw [coshDissip_neg, coshDissip_log_eq_sqrt hv_pos]; field_simp [(Real.sqrt_pos.2 hv_pos).ne']
    rw [show Real.sqrt (u * eta * q) ^ 2 = u * eta * q from Real.sq_sqrt (by positivity),
      mul_assoc u eta q, Real.sqrt_mul hu.le]; ring
  have hB_z : B * Real.sqrt (u * (eta * q) / A) * coshDissip (Real.log (q / eta)) =
      (B / Real.sqrt A) * Real.sqrt u * (2 * (q + eta - 2 * Real.sqrt (eta * q))) := by
    rw [hsqrt_w, ← hcosh_z]; ring
  have hB_lv : B * Real.sqrt (u * (eta * q) / A) *
        coshDissip (-Real.log (A * (u * (eta * q) / A))) = (B / Real.sqrt A) *
        (2 * (u * (eta * q) + 1 - 2 * (Real.sqrt u * Real.sqrt (eta * q)))) := by
    rw [hAw, hsqrt_w, ← hcosh_lv, Real.sqrt_mul hu.le]; ring
  rw [hB_z, hB_lv, hAw, hv', sub_sq (Real.sqrt u) 1, Real.sq_sqrt hu.le]
  field_simp [hA.ne', hK.ne', heta.ne', hq.ne', hu.ne']; ring

private lemma continuousOn_rdsFastB_integrand {K A B w v' ζ ζ' : ℝ → ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1)) (hw : ContinuousOn w (Icc (-1 : ℝ) 1))
    (hv' : ContinuousOn v' (Icc (-1 : ℝ) 1)) (hζ : ContinuousOn ζ (Icc (-1 : ℝ) 1))
    (hζ' : ContinuousOn ζ' (Icc (-1 : ℝ) 1))
    (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x) (hw_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < w x) :
    ContinuousOn (fun x ↦
      (1 / 2) * K x * w x * (ζ' x) ^ 2 + B x * Real.sqrt (w x) * coshDissip (ζ x) -
        (1 / 2) * (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2 -
        B x * Real.sqrt (w x) * coshDissip (-Real.log (A x * w x))) (Icc (-1 : ℝ) 1) :=
  ((((continuousOn_const.mul hK).mul hw).mul (hζ'.pow 2)).add
    ((hB.mul hw.sqrt).mul (continuous_coshDissip.comp_continuousOn hζ))).sub
    ((continuousOn_const.mul ((hK.mul hw).div ((hA.mul hw).pow 2)
      fun x hx ↦ pow_ne_zero 2 (mul_pos (hA_pos x hx) (hw_pos x hx)).ne')).mul (hv'.pow 2)) |>.sub
    ((hB.mul hw.sqrt).mul (continuous_coshDissip.comp_continuousOn
      ((hA.mul hw).log fun x hx ↦ (mul_pos (hA_pos x hx) (hw_pos x hx)).ne').neg))

private lemma rdsBasisInterp_props {κ β HMinus H1Minus HPlus H1Plus f f₁ : ℝ → ℝ}
    {cMinus cPlus : ℝ} (hκ_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < κ x)
    (hH_bnds : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ HMinus x ∧ 0 ≤ HPlus x ∧ HMinus x + HPlus x ≤ 1)
    (hHm : ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) (hcMinus : 0 < cMinus) (hcPlus : 0 < cPlus)
    (hf : ∀ x, f x = 1 + (cMinus - 1) * HMinus x + (cPlus - 1) * HPlus x)
    (hf₁ : ∀ x, f₁ x = (cMinus - 1) * H1Minus x + (cPlus - 1) * H1Plus x) :
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 < f x) ∧ f (-1) = cMinus ∧ f 1 = cPlus ∧
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧ ContinuousOn f₁ (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt f (f₁ x / κ x) (Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt f₁ (β x * (f x - 1)) (Icc (-1 : ℝ) 1) x) ∧
      ODE.IsSturmLiouvilleSolOn κ (-β) (fun x ↦ f x - 1) f₁ (Icc (-1) 1) := by
  have hfd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt f (f₁ x / κ x) (Icc (-1 : ℝ) 1) x :=
    fun x hx ↦ ((((hHm.hasDerivWithinAt_left hx).const_mul (cMinus - 1)).const_add 1).fun_add
      ((hHp.hasDerivWithinAt_left hx).const_mul (cPlus - 1))).congr_deriv
      (by rw [hf₁]; ring) |>.congr (fun y _ ↦ hf y) (hf x)
  have hf₁d : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt f₁ (β x * (f x - 1)) (Icc (-1 : ℝ) 1) x :=
    fun x hx ↦ (((hHm.hasDerivWithinAt_right hx).const_mul (cMinus - 1)).fun_add
      ((hHp.hasDerivWithinAt_right hx).const_mul (cPlus - 1))).congr_deriv
      (by rw [hf]; simp; ring) |>.congr (fun y _ ↦ hf₁ y) (hf₁ x)
  have hf_c : ContinuousOn f (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.add (continuousOn_const.mul hHm.continuousOn_left)).add
      (continuousOn_const.mul hHp.continuousOn_left)).congr fun y _ ↦ hf y
  have hf₁_c : ContinuousOn f₁ (Icc (-1 : ℝ) 1) :=
    ((continuousOn_const.mul hHm.continuousOn_right).add
      (continuousOn_const.mul hHp.continuousOn_right)).congr fun y _ ↦ hf₁ y
  exact ⟨fun x hx ↦ by
      rw [hf]; exact convex_combo_pos hcMinus hcPlus (hH_bnds x hx).1
        (hH_bnds x hx).2.1 (hH_bnds x hx).2.2,
    by simp [hf, hHm_l, hHp_l], by simp [hf, hHm_r, hHp_r], hf_c, hf₁_c, hfd, hf₁d,
    ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦
      ⟨hκ_pos x hx, (hfd x hx).sub_const 1, (hf₁d x hx).congr_deriv (by simp)⟩⟩

private lemma rds_kappa_beta_props {K A B : ℝ → ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1)) (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x)
    (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x) (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) :
    ContinuousOn (fun x ↦ K x / A x) (Icc (-1 : ℝ) 1) ∧
      ContinuousOn (fun x ↦ B x / Real.sqrt (A x)) (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x / A x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x / Real.sqrt (A x)) :=
  ⟨hK.div hA fun x hx ↦ (hA_pos x hx).ne',
    hB.div hA.sqrt fun x hx ↦ (Real.sqrt_pos.2 (hA_pos x hx)).ne',
    fun x hx ↦ div_pos (hK_pos x hx) (hA_pos x hx),
    fun x hx ↦ div_nonneg (hB_nn x hx) (Real.sqrt_nonneg _)⟩

private lemma rdsSaddle_props
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) :
    let eStar := rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
    let e1Star := rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
    let qStar := rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
    let q1Star := rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
    let wStar := rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
    let vStar' := rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
    let zetaStar := rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
    let zetaStar' :=
      rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 < eStar x ∧ 0 < qStar x ∧ 0 < wStar x) ∧
      ContinuousOn eStar (Icc (-1 : ℝ) 1) ∧ ContinuousOn e1Star (Icc (-1 : ℝ) 1) ∧
      ContinuousOn qStar (Icc (-1 : ℝ) 1) ∧ ContinuousOn q1Star (Icc (-1 : ℝ) 1) ∧
      ContinuousOn wStar (Icc (-1 : ℝ) 1) ∧ ContinuousOn vStar' (Icc (-1 : ℝ) 1) ∧
      ContinuousOn zetaStar (Icc (-1 : ℝ) 1) ∧ ContinuousOn zetaStar' (Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt eStar (e1Star x / (K x / A x)) (Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt e1Star ((B x / Real.sqrt (A x)) * (eStar x - 1)) (Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt qStar (q1Star x / (K x / A x)) (Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivWithinAt q1Star ((B x / Real.sqrt (A x)) * (qStar x - 1)) (Icc (-1 : ℝ) 1) x) ∧
      ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
        (fun x ↦ eStar x - 1) e1Star (Icc (-1) 1) ∧
      ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
        (fun x ↦ qStar x - 1) q1Star (Icc (-1) 1) ∧
      IsAdmRDSDensity A wMinus wPlus (wStar, vStar') ∧
      IsAdmRDSForce zetaMinus zetaPlus (zetaStar, zetaStar') ∧
      (-2 * e1Star 1 * (qStar 1 - 1) - -2 * e1Star (-1) * (qStar (-1) - 1) =
        rdsReducedVal (H1Plus (-1)) (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x)
          (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) (A (-1)) (A 1)
          wMinus wPlus zetaMinus zetaPlus) := by
  intro eStar e1Star qStar q1Star wStar vStar' zetaStar zetaStar'
  obtain ⟨hκ_cont, hβ_cont, hκ_pos, hβ_nn⟩ := rds_kappa_beta_props hK hA hB hK_pos hA_pos hB_nn
  obtain ⟨hH_bnds, hW_eq, _, _, hMp_eq, hMm_eq⟩ :=
    sturmLiouville_basis_bounds_and_wronskian hκ_cont hβ_cont hβ_nn hHm hHp hHm_l hHm_r hHp_l hHp_r
  have haMinus := hA_pos (-1) (by norm_num); have haPlus := hA_pos 1 (by norm_num)
  obtain ⟨he_pos, he_l, he_r, he_c, he1_c, he_d, he1_d, he_sl⟩ :=
    rdsBasisInterp_props (f := eStar) (f₁ := e1Star) hκ_pos hH_bnds hHm hHp hHm_l hHm_r
      hHp_l hHp_r (mul_pos (Real.sqrt_pos.2 (mul_pos haMinus hwm)) (Real.exp_pos _))
      (mul_pos (Real.sqrt_pos.2 (mul_pos haPlus hwp)) (Real.exp_pos _))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨hq_pos, hq_l, hq_r, hq_c, hq1_c, hq_d, hq1_d, hq_sl⟩ :=
    rdsBasisInterp_props (f := qStar) (f₁ := q1Star) hκ_pos hH_bnds hHm hHp hHm_l hHm_r
      hHp_l hHp_r (mul_pos (Real.sqrt_pos.2 (mul_pos haMinus hwm)) (Real.exp_pos _))
      (mul_pos (Real.sqrt_pos.2 (mul_pos haPlus hwp)) (Real.exp_pos _))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hw_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < wStar x :=
    fun x hx ↦ div_pos (mul_pos (he_pos x hx) (hq_pos x hx)) (hA_pos x hx)
  have hv'_c : ContinuousOn vStar' (Icc (-1 : ℝ) 1) :=
    ((he1_c.mul hq_c).add (he_c.mul hq1_c)).div hκ_cont fun x hx ↦ (hκ_pos x hx).ne'
  have hz'_c : ContinuousOn zetaStar' (Icc (-1 : ℝ) 1) :=
    ((he_c.mul hq1_c).sub (hq_c.mul he1_c)).div (hκ_cont.mul (he_c.mul hq_c))
      fun x hx ↦ (mul_pos (hκ_pos x hx) (mul_pos (he_pos x hx) (hq_pos x hx))).ne'
  have hw_adm : IsAdmRDSDensity A wMinus wPlus (wStar, vStar') := by
    rw [isAdmRDSDensity_iff]
    have hv_eq : ∀ x ∈ Icc (-1 : ℝ) 1, A x * wStar x = eStar x * qStar x :=
      fun x hx ↦ by dsimp [wStar]; rw [rdsSaddleW_def, mul_div_cancel₀ _ (hA_pos x hx).ne']
    have hw_end {x w0 ζ0 : ℝ} (ha0 : 0 < A x) (hw0 : 0 < w0)
        (hel : eStar x = Real.sqrt (A x * w0) * Real.exp (-ζ0 / 2))
        (hql : qStar x = Real.sqrt (A x * w0) * Real.exp (ζ0 / 2)) : wStar x = w0 := by
      dsimp [wStar]; rw [rdsSaddleW_def]; change eStar x * qStar x / A x = w0
      rw [hel, hql, mul_mul_mul_comm, ← sq, Real.sq_sqrt (mul_pos ha0 hw0).le, ← Real.exp_add,
        show -ζ0 / 2 + ζ0 / 2 = 0 by ring, Real.exp_zero, mul_one, mul_div_cancel_left₀ _ ha0.ne']
    exact ⟨hw_end haMinus hwm he_l hq_l, hw_end haPlus hwp he_r hq_r, hw_pos,
      (he_c.mul hq_c).congr hv_eq, hv'_c, fun x hx ↦
        (((he_d x hx).fun_mul (hq_d x hx)).congr_deriv
          (by dsimp [vStar']; rw [rdsSaddleVDeriv_def]; ring)).congr hv_eq (hv_eq x hx)⟩
  have hz_adm : IsAdmRDSForce zetaMinus zetaPlus (zetaStar, zetaStar') := by
    rw [isAdmRDSForce_iff]
    have hz_end {x w0 ζ0 : ℝ} (ha0 : 0 < A x) (hw0 : 0 < w0)
        (hel : eStar x = Real.sqrt (A x * w0) * Real.exp (-ζ0 / 2))
        (hql : qStar x = Real.sqrt (A x * w0) * Real.exp (ζ0 / 2)) : zetaStar x = ζ0 := by
      dsimp [zetaStar]; rw [rdsSaddleZeta_def]; change Real.log (qStar x / eStar x) = ζ0
      rw [hel, hql, mul_div_mul_left _ _ (Real.sqrt_pos.2 (mul_pos ha0 hw0)).ne',
        ← Real.exp_sub, show ζ0 / 2 - -ζ0 / 2 = ζ0 by ring, Real.log_exp]
    exact ⟨hz_end haMinus hwm he_l hq_l, hz_end haPlus hwp he_r hq_r, hz'_c, fun x hx ↦
      (((hq_d x hx).fun_div (he_d x hx) (he_pos x hx).ne').log
        (div_pos (hq_pos x hx) (he_pos x hx)).ne').congr_deriv (by
          dsimp [zetaStar', eStar, e1Star, qStar, q1Star]; rw [rdsSaddleZetaDeriv_def]
          field_simp [(hκ_pos x hx).ne', (he_pos x hx).ne', (hq_pos x hx).ne'])⟩
  have hbdry : -2 * e1Star 1 * (qStar 1 - 1) - -2 * e1Star (-1) * (qStar (-1) - 1) =
      rdsReducedVal (H1Plus (-1)) (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x)
        (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) (A (-1)) (A 1)
        wMinus wPlus zetaMinus zetaPlus := by
    have he1_r : e1Star 1 = -(Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) *
        H1Plus (-1) + (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) *
        (H1Plus (-1) + ∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) := by
      dsimp [e1Star]; rw [rdsEta1_def, hMp_eq,
        show H1Minus 1 = -H1Plus (-1) by linarith [hW_eq]]; ring
    have he1_l : e1Star (-1) = -(Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) - 1) *
        (H1Plus (-1) + ∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x) +
        (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - 1) * H1Plus (-1) := by
      dsimp [e1Star]; rw [rdsEta1_def,
        show H1Minus (-1) = -(H1Plus (-1) + ∫ x in (-1 : ℝ)..1,
          (B x / Real.sqrt (A x)) * HMinus x) by linarith [hMm_eq]]; ring
    rw [hq_r, hq_l, he1_r, he1_l]; exact rds_bdry_eval_id haMinus haPlus hwm hwp
  exact ⟨fun x hx ↦ ⟨he_pos x hx, hq_pos x hx, hw_pos x hx⟩, he_c, he1_c, hq_c, hq1_c,
    (he_c.mul hq_c).div hA fun x hx ↦ (hA_pos x hx).ne', hv'_c,
    (hq_c.div he_c fun x hx ↦ (he_pos x hx).ne').log
      fun x hx ↦ (div_pos (hq_pos x hx) (he_pos x hx)).ne',
    hz'_c, he_d, he1_d, hq_d, hq1_d, he_sl, hq_sl, hw_adm, hz_adm, hbdry⟩

/-- Exact saddle-point evaluation of `rdsFastB` on any normalized Sturm–Liouville basis
`(H_-, H_+)` for `(K / A, -B / √A)`. -/
theorem rdsFastB_saddle_eval
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) :
    IsAdmRDSDensity A wMinus wPlus
        (rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus,
          rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) ∧
      IsAdmRDSForce zetaMinus zetaPlus
        (rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus,
          rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) ∧
      rdsFastB K A B
          (rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus)
          (rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus)
          (rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus)
          (rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) =
        rdsReducedVal (H1Plus (-1)) (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x)
          (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) (A (-1)) (A 1)
          wMinus wPlus zetaMinus zetaPlus := by
  let κ : ℝ → ℝ := fun x ↦ K x / A x; let β : ℝ → ℝ := fun x ↦ B x / Real.sqrt (A x)
  let eS := rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let e1S := rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
  let qS := rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let wS := rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let vS' := rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  let zS := rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let zS' := rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  obtain ⟨hκ_c, hβ_c, hκ_pos, _⟩ := rds_kappa_beta_props hK hA hB hK_pos hA_pos hB_nn
  obtain ⟨hpos, he_c, he1_c, hq_c, _, _, hv'_c, _, _, he_d, he1_d, hq_d, _, _, _,
    hw_adm, hz_adm, hbdry⟩ :=
    rdsSaddle_props hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r
  have hv_eq : ∀ x ∈ Icc (-1 : ℝ) 1, A x * wS x = eS x * qS x := fun x hx ↦ by
    dsimp [wS]; rw [rdsSaddleW_def, mul_div_cancel₀ _ (hA_pos x hx).ne']
  have heta_z : ∀ x ∈ Icc (-1 : ℝ) 1,
      Real.sqrt (A x * wS x) * Real.exp (-zS x / 2) = eS x := fun x hx ↦ by
    have hr := exp_half_log_div (hpos x hx).2.1 (hpos x hx).1
    rw [hv_eq x hx]; dsimp [zS, eS, qS]
    rw [rdsSaddleZeta_def, neg_div, Real.exp_neg, hr, inv_div, Real.sqrt_mul (hpos x hx).1.le]
    field_simp [(Real.sqrt_pos.2 (hpos x hx).2.1).ne']; exact Real.sq_sqrt (hpos x hx).1.le
  have hI := rdsFastB_eq_rdsTransformedI (K := K) (B := B) hA_pos (fun x hx ↦ (hpos x hx).2.2)
    (w := wS) (v' := vS') (ζ := zS) (ζ' := zS') (η' := fun x ↦ e1S x / κ x)
    (fun x hx ↦ by
      have hwa := (isAdmRDSDensity_iff A wMinus wPlus (wS, vS')).mp hw_adm
      have hza := (isAdmRDSForce_iff zetaMinus zetaPlus (zS, zS')).mp hz_adm
      exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx).eq_deriv (Icc (-1 : ℝ) 1)
        (he_d x hx) ((hasDerivWithinAt_eta_of_density_force hA_pos (fun y hy ↦ (hpos y hy).2.2)
          hwa.2.2.2.2.2 hza.2.2.2 hx).congr (fun y hy ↦ (heta_z y hy).symm) (heta_z x hx).symm))
  have hcongr : rdsTransformedI κ β (fun x ↦ A x * wS x) vS'
      (fun x ↦ Real.sqrt (A x * wS x) * Real.exp (-zS x / 2)) (fun x ↦ e1S x / κ x) =
      rdsTransformedI κ β (fun x ↦ eS x * qS x) vS' eS (fun x ↦ e1S x / κ x) := by
    rw [rdsTransformedI_apply, rdsTransformedI_apply]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx; rw [heta_z x hx, hv_eq x hx]
  have hint_c : ContinuousOn (fun x ↦ -2 * κ x * (e1S x / κ x) *
      ((vS' x * eS x - eS x * qS x * (e1S x / κ x)) / eS x ^ 2) +
      2 * β x * ((1 - eS x) / eS x) * (eS x * qS x - eS x)) (Icc (-1 : ℝ) 1) :=
    ((((continuousOn_const.mul hκ_c).mul (he1_c.div hκ_c fun x hx ↦ (hκ_pos x hx).ne')).mul
      (((hv'_c.mul he_c).sub ((he_c.mul hq_c).mul
        (he1_c.div hκ_c fun x hx ↦ (hκ_pos x hx).ne'))).div
        (he_c.pow 2) fun x hx ↦ pow_ne_zero 2 (hpos x hx).1.ne')).add
      (((continuousOn_const.mul hβ_c).mul ((continuousOn_const.sub he_c).div he_c
        fun x hx ↦ (hpos x hx).1.ne')).mul ((he_c.mul hq_c).sub he_c)))
  refine ⟨hw_adm, hz_adm, ?_⟩
  rw [hI, hcongr, rdsTransformedI_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num) ((continuousOn_const.mul he1_c).mul (hq_c.sub continuousOn_const))
    (fun x hx ↦ by
      have hmem := Icc_mem_nhds hx.1 hx.2; have hxi := Ioo_subset_Icc_self hx
      refine (((he1_d x hxi).hasDerivAt hmem).const_mul (-2) |>.fun_mul
        (((hq_d x hxi).hasDerivAt hmem).sub_const 1)).congr_deriv ?_
      dsimp [vS', κ, eS, e1S, qS, β]; rw [rdsSaddleVDeriv_def]
      field_simp [(hκ_pos x hxi).ne', (hpos x hxi).1.ne']; ring)
    (hint_c.intervalIntegrable_of_Icc (by norm_num))]
  exact hbdry

/-- Saddle-point upper bound: fixing `(ζ_*, ζ'_*)` maximizes `p ↦ rdsFastB K A B p.1 p.2 ζ_* ζ'_*`
over all admissible density pairs `IsAdmRDSDensity A wMinus wPlus`. -/
theorem rdsFastB_le_saddle
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1)
    {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : IsAdmRDSDensity A wMinus wPlus p) :
    rdsFastB K A B p.1 p.2
        (rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus)
        (rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) ≤
      rdsReducedVal (H1Plus (-1)) (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x)
        (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) (A (-1)) (A 1)
        wMinus wPlus zetaMinus zetaPlus := by
  let κ : ℝ → ℝ := fun x ↦ K x / A x; let β : ℝ → ℝ := fun x ↦ B x / Real.sqrt (A x)
  let eS := rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let e1S := rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
  let qS := rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let q1S := rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
  let vS' := rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  obtain ⟨hκ_c, hβ_c, hκ_pos, hβ_nn⟩ := rds_kappa_beta_props hK hA hB hK_pos hA_pos hB_nn
  obtain ⟨hpos, he_c, he1_c, hq_c, hq1_c, _, hv'_c, hz_c, hz'_c,
    he_d, he1_d, hq_d, hq1_d, hSL_e, hSL_q, hw_adm, _, hbdry⟩ :=
    rdsSaddle_props hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r
  rw [isAdmRDSDensity_iff] at hp; rcases hp with ⟨hp_l, hp_r, hp_pos, hpv_c, hpv'_c, hpv_d⟩
  have hwa := (isAdmRDSDensity_iff A wMinus wPlus _).mp hw_adm
  let vS : ℝ → ℝ := fun x ↦ eS x * qS x; let u : ℝ → ℝ := fun x ↦ A x * p.1 x / vS x
  let u' : ℝ → ℝ := fun x ↦ (p.2 x * vS x - A x * p.1 x * vS' x) / vS x ^ 2
  have hvS_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < vS x :=
    fun x hx ↦ mul_pos (hpos x hx).1 (hpos x hx).2.1
  have hu_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < u x :=
    fun x hx ↦ div_pos (mul_pos (hA_pos x hx) (hp_pos x hx)) (hvS_pos x hx)
  have hv_end (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hpeq : p.1 x = rdsSaddleW A HMinus HPlus
      wMinus wPlus zetaMinus zetaPlus x) : u x = 1 := by
    dsimp [u, vS, eS, qS]; rw [hpeq, rdsSaddleW_def, mul_div_cancel₀ _ (hA_pos x hx).ne',
      div_self (hvS_pos x hx).ne']
  have hu_c : ContinuousOn u (Icc (-1 : ℝ) 1) :=
    hpv_c.div (he_c.mul hq_c) fun x hx ↦ (hvS_pos x hx).ne'
  have hu'_c : ContinuousOn u' (Icc (-1 : ℝ) 1) := ((hpv'_c.mul (he_c.mul hq_c)).sub
    (hpv_c.mul hv'_c)).div ((he_c.mul hq_c).pow 2) fun x hx ↦ pow_ne_zero 2 (hvS_pos x hx).ne'
  have hu_d : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc (-1 : ℝ) 1) x :=
    fun x hx ↦ (hpv_d x hx).fun_div (((he_d x hx).fun_mul (hq_d x hx)).congr_deriv
      (by dsimp [vS', eS, e1S, qS, q1S]; rw [rdsSaddleVDeriv_def]; ring)) (hvS_pos x hx).ne'
  let Ψ : ℝ → ℝ := fun x ↦ -u x * (e1S x * qS x + q1S x * eS x) + (e1S x + q1S x)
  let Ψ' : ℝ → ℝ := fun x ↦ -u' x * (e1S x * qS x + q1S x * eS x) -
    u x * (2 * e1S x * q1S x / κ x + β x * (2 * eS x * qS x - qS x - eS x)) +
    β x * (eS x + qS x - 2)
  have hΨ'_c : ContinuousOn Ψ' (Icc (-1 : ℝ) 1) :=
    ((hu'_c.neg.mul ((he1_c.mul hq_c).add (hq1_c.mul he_c))).sub (hu_c.mul
      ((((continuousOn_const.mul he1_c).mul hq1_c).div hκ_c fun x hx ↦ (hκ_pos x hx).ne').add
        (hβ_c.mul ((((continuousOn_const.mul he_c).mul hq_c).sub hq_c).sub he_c))))).add
      (hβ_c.mul ((he_c.add hq_c).sub continuousOn_const))
  have hW_star := hSL_e.scalarWronskian_eq hSL_q ordConnected_Icc
    (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
  simp only [TauCeti.scalarWronskian_apply] at hW_star
  have hΨ_bdry : Ψ 1 - Ψ (-1) = rdsReducedVal (H1Plus (-1))
      (∫ x in (-1 : ℝ)..1, β x * HMinus x) (∫ x in (-1 : ℝ)..1, β x * HPlus x)
      (A (-1)) (A 1) wMinus wPlus zetaMinus zetaPlus := by
    rw [← hbdry]; dsimp [Ψ]; rw [hv_end 1 (by norm_num) (hp_r.trans hwa.2.1.symm),
      hv_end (-1) (by norm_num) (hp_l.trans hwa.1.symm)]; linarith [hW_star]
  have hp1_c : ContinuousOn p.1 (Icc (-1 : ℝ) 1) :=
    (hpv_c.div hA fun x hx ↦ (hA_pos x hx).ne').congr fun x hx ↦ by
      change p.1 x = (A x * p.1 x) / A x; rw [mul_div_cancel_left₀ _ (hA_pos x hx).ne']
  have hB_c := continuousOn_rdsFastB_integrand hK hA hB hp1_c hpv'_c hz_c hz'_c hA_pos hp_pos
  have hftc : (∫ x in (-1 : ℝ)..1, Ψ' x) = Ψ 1 - Ψ (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      ((hu_c.neg.mul ((he1_c.mul hq_c).add (hq1_c.mul he_c))).add (he1_c.add hq1_c))
      (fun x hx ↦ by
        have hmem := Icc_mem_nhds hx.1 hx.2; have hxi := Ioo_subset_Icc_self hx
        have hd_e1 := (he1_d x hxi).hasDerivAt hmem; have hd_q1 := (hq1_d x hxi).hasDerivAt hmem
        refine (((hu_d x hxi).hasDerivAt hmem).neg.fun_mul
          ((hd_e1.fun_mul ((hq_d x hxi).hasDerivAt hmem)).fun_add
            (hd_q1.fun_mul ((he_d x hxi).hasDerivAt hmem))) |>.fun_add
          (hd_e1.fun_add hd_q1)).congr_deriv ?_
        dsimp [Ψ', κ, β, eS, e1S, qS, q1S]; field_simp [(hκ_pos x hxi).ne']; ring)
      (hΨ'_c.intervalIntegrable_of_Icc (by norm_num))
  rw [rdsFastB_apply, ← hΨ_bdry, ← hftc]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hB_c.intervalIntegrable_of_Icc (by norm_num))
    (hΨ'_c.intervalIntegrable_of_Icc (by norm_num)) fun x hx ↦ ?_
  have hp1_eq : p.1 x = u x * (eS x * qS x) / A x := by
    dsimp [u, vS, eS, qS]; field_simp [(hA_pos x hx).ne', (hpos x hx).1.ne', (hpos x hx).2.1.ne']
  have hp2_eq : p.2 x = u' x * (eS x * qS x) +
      u x * ((e1S x * qS x + eS x * q1S x) / (K x / A x)) := by
    dsimp [u', u, vS, vS', eS, e1S, qS, q1S]; rw [rdsSaddleVDeriv_def]
    field_simp [(hpos x hx).1.ne', (hpos x hx).2.1.ne', (hκ_pos x hx).ne']; ring
  have hpt := rds_upper_pt_id (B := B x) (hK_pos x hx) (hA_pos x hx) (hu_pos x hx)
    (hpos x hx).1 (hpos x hx).2.1 hp2_eq
  rw [← hp1_eq] at hpt; change _ ≤ Ψ' x; dsimp [Ψ', κ, β, eS, e1S, qS, q1S] at hpt ⊢
  rw [rdsSaddleZeta_def, rdsSaddleZetaDeriv_def]
  have hrem : 0 ≤ (1 / 2 : ℝ) * (K x / A x) * (eS x * qS x) * (u' x ^ 2 / u x) +
      (B x / Real.sqrt (A x)) * (qS x + eS x) * (Real.sqrt (u x) - 1) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hκ_pos x hx).le)
      (hvS_pos x hx).le) (div_nonneg (sq_nonneg (u' x)) (hu_pos x hx).le))
      (mul_nonneg (mul_nonneg (hβ_nn x hx) (add_pos (hpos x hx).2.1 (hpos x hx).1).le)
        (sq_nonneg (Real.sqrt (u x) - 1)))
  dsimp only [eS, e1S, qS, q1S] at hrem; linarith [hpt, hrem]

/-- Saddle-point lower bound: fixing `(w_*, v'_*)` minimizes `q ↦ rdsFastB K A B w_* v'_* q.1 q.2`
over all admissible driving-force pairs `IsAdmRDSForce zetaMinus zetaPlus`. -/
theorem saddle_le_rdsFastB
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1)
    {q : (ℝ → ℝ) × (ℝ → ℝ)} (hq : IsAdmRDSForce zetaMinus zetaPlus q) :
    rdsReducedVal (H1Plus (-1)) (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HMinus x)
        (∫ x in (-1 : ℝ)..1, (B x / Real.sqrt (A x)) * HPlus x) (A (-1)) (A 1)
        wMinus wPlus zetaMinus zetaPlus ≤
      rdsFastB K A B
        (rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus)
        (rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus)
        q.1 q.2 := by
  let β : ℝ → ℝ := fun x ↦ B x / Real.sqrt (A x)
  let eS := rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let e1S := rdsEta1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
  let qS := rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let q1S := rdsQ1 A H1Minus H1Plus wMinus wPlus zetaMinus zetaPlus
  let wS := rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let vS' := rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  let zS := rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let zS' := rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  obtain ⟨_, hβ_c, hκ_pos, _⟩ := rds_kappa_beta_props hK hA hB hK_pos hA_pos hB_nn
  obtain ⟨hpos, he_c, he1_c, hq_c, hq1_c, hw_c, hv'_c, hz_c, hz'_c,
    he_d, he1_d, hq_d, hq1_d, _, _, _, hz_adm, _⟩ :=
    rdsSaddle_props hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r
  have hval_eq := (rdsFastB_saddle_eval (zetaMinus := zetaMinus) (zetaPlus := zetaPlus)
    hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r).2.2
  rw [isAdmRDSForce_iff] at hq; rcases hq with ⟨hq_l, hq_r, hq'_cont, hq_deriv⟩
  have hza := (isAdmRDSForce_iff zetaMinus zetaPlus _).mp hz_adm; dsimp only at hza
  let JS : ℝ → ℝ := fun x ↦ eS x * q1S x - qS x * e1S x
  have hJS_c : ContinuousOn JS (Icc (-1 : ℝ) 1) := (he_c.mul hq1_c).sub (hq_c.mul he1_c)
  have hJS_d : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt JS (β x * (qS x - eS x)) x := fun x hx ↦ by
    have hmem := Icc_mem_nhds hx.1 hx.2; have hxi := Ioo_subset_Icc_self hx
    refine (((he_d x hxi).hasDerivAt hmem).fun_mul ((hq1_d x hxi).hasDerivAt hmem) |>.fun_sub
      (((hq_d x hxi).hasDerivAt hmem).fun_mul ((he1_d x hxi).hasDerivAt hmem))).congr_deriv ?_
    dsimp [JS, β, eS, qS, e1S, q1S]; field_simp [(hκ_pos x hxi).ne']; ring
  have hq1_cont : ContinuousOn q.1 (Icc (-1 : ℝ) 1) :=
    fun x hx ↦ (hq_deriv x hx).continuousWithinAt
  have hlin_c : ContinuousOn (fun x ↦
      JS x * (q.2 x - zS' x) + β x * (qS x - eS x) * (q.1 x - zS x)) (Icc (-1 : ℝ) 1) :=
    (hJS_c.mul (hq'_cont.sub hz'_c)).add ((hβ_c.mul (hq_c.sub he_c)).mul (hq1_cont.sub hz_c))
  have hlin_int : ∫ x in (-1 : ℝ)..1,
      (JS x * (q.2 x - zS' x) + β x * (qS x - eS x) * (q.1 x - zS x)) = 0 := by
    have hF_d : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t ↦ JS t * (q.1 t - zS t))
        (JS x * (q.2 x - zS' x) + β x * (qS x - eS x) * (q.1 x - zS x)) x :=
      fun x hx ↦ ((hJS_d x hx).fun_mul (((hq_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).fun_sub ((hza.2.2.2 x (Ioo_subset_Icc_self hx)).hasDerivAt
          (Icc_mem_nhds hx.1 hx.2)))).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (hJS_c.mul (hq1_cont.sub hz_c)) hF_d (hlin_c.intervalIntegrable_of_Icc (by norm_num))
    rw [hftc]; simp only [Pi.mul_apply, Pi.sub_apply, hq_r, hq_l, hza.2.1, hza.1]; ring
  have hBz_c := continuousOn_rdsFastB_integrand hK hA hB hw_c hv'_c hz_c hz'_c hA_pos
    fun x hx ↦ (hpos x hx).2.2
  have hBq_c := continuousOn_rdsFastB_integrand hK hA hB hw_c hv'_c hq1_cont hq'_cont hA_pos
    fun x hx ↦ (hpos x hx).2.2
  let bInt : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun ζ ζ' x ↦
    (1 / 2) * K x * wS x * (ζ' x) ^ 2 + B x * Real.sqrt (wS x) * coshDissip (ζ x) -
      (1 / 2) * (K x * wS x / (A x * wS x) ^ 2) * (vS' x) ^ 2 -
      B x * Real.sqrt (wS x) * coshDissip (-Real.log (A x * wS x))
  have hle_pt : ∀ x ∈ Icc (-1 : ℝ) 1, bInt zS zS' x +
      (JS x * (q.2 x - zS' x) + β x * (qS x - eS x) * (q.1 x - zS x)) ≤ bInt q.1 q.2 x := by
    intro x hx
    have hK_eq : K x * wS x * zS' x = JS x := by
      dsimp [wS, zS', JS, eS, qS, e1S, q1S]; rw [rdsSaddleW_def, rdsSaddleZetaDeriv_def]
      field_simp [(hA_pos x hx).ne', (hK_pos x hx).ne', (hpos x hx).1.ne', (hpos x hx).2.1.ne']
    have hB_eq : B x * Real.sqrt (wS x) * (2 * Real.sinh (zS x / 2)) = β x * (qS x - eS x) := by
      have hsinh := two_sinh_half_log_div (hpos x hx).2.1 (hpos x hx).1
      have hsqw : Real.sqrt (wS x) = Real.sqrt (eS x * qS x) / Real.sqrt (A x) := by
        dsimp [wS, eS, qS]; rw [rdsSaddleW_def]
        exact Real.sqrt_div (mul_pos (hpos x hx).1 (hpos x hx).2.1).le _
      dsimp [wS, eS, qS] at hsqw; dsimp [zS, β, eS, qS]; rw [rdsSaddleZeta_def, hsinh, hsqw]
      have hmc : rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
          rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x =
          rdsEta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x *
            rdsQ A HMinus HPlus wMinus wPlus zetaMinus zetaPlus x := mul_comm _ _
      rw [hmc]; field_simp [(Real.sqrt_pos.2 (hA_pos x hx)).ne',
        (Real.sqrt_pos.2 (mul_pos (hpos x hx).1 (hpos x hx).2.1)).ne']
    have hconv_q : 0 ≤ (1 / 2) * K x * wS x * (q.2 x - zS' x) ^ 2 +
        B x * Real.sqrt (wS x) * (coshDissip (q.1 x) - coshDissip (zS x) -
          (2 * Real.sinh (zS x / 2)) * (q.1 x - zS x)) :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hK_pos x hx).le)
        (hpos x hx).2.2.le) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (hB_nn x hx) (Real.sqrt_nonneg _))
          (coshDissip_sub_tangent_nonneg _ _))
    dsimp [bInt]; rw [← hK_eq, ← hB_eq]
    linarith [hconv_q, show (1 / 2) * K x * wS x * (zS' x) ^ 2 +
      K x * wS x * zS' x * (q.2 x - zS' x) + (1 / 2) * K x * wS x * (q.2 x - zS' x) ^ 2 =
      (1 / 2) * K x * wS x * (q.2 x) ^ 2 by ring]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
    ((hBz_c.add hlin_c).intervalIntegrable_of_Icc (by norm_num))
    (hBq_c.intervalIntegrable_of_Icc (by norm_num)) hle_pt
  simp only [Pi.add_apply] at hmono
  rw [intervalIntegral.integral_add (μ := volume) (hBz_c.intervalIntegrable_of_Icc (by norm_num))
    (hlin_c.intervalIntegrable_of_Icc (by norm_num)), hlin_int, add_zero] at hmono
  rw [← hval_eq, rdsFastB_apply, rdsFastB_apply]; exact hmono

/-- **Membrane with reaction and diffusion**: for continuous coefficients `K > 0`, `A > 0`,
`B ≥ 0` on `[-1, 1]` and boundary data `w_± > 0`, `ζ_± ∈ ℝ`, there exists a Sturm–Liouville basis
`(H_-, H_+)` and saddle point `((ζ_*, ζ'_*), (w_*, v'_*))` of `rdsFastB` satisfying
`IsSaddlePointOn`, exact evaluation at `rdsReducedVal`, slice `sSup`/`sInf`, real maximin, and
`EReal` minimax equality. -/
theorem membrane_rds_saddle_and_minimax
    {K A B : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus) :
    ∃ HMinus H1Minus HPlus H1Plus wStar vStar' zetaStar zetaStar' : ℝ → ℝ,
      let κ : ℝ → ℝ := fun x ↦ K x / A x
      let β : ℝ → ℝ := fun x ↦ B x / Real.sqrt (A x)
      let mEff : ℝ := H1Plus (-1)
      let mMinus : ℝ := ∫ x in (-1 : ℝ)..1, β x * HMinus x
      let mPlus : ℝ := ∫ x in (-1 : ℝ)..1, β x * HPlus x
      let val : ℝ :=
        rdsReducedVal mEff mMinus mPlus (A (-1)) (A 1) wMinus wPlus zetaMinus zetaPlus
      let U : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {q | IsAdmRDSForce zetaMinus zetaPlus q}
      let V : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {p | IsAdmRDSDensity A wMinus wPlus p}
      let L : ((ℝ → ℝ) × (ℝ → ℝ)) → ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ :=
        fun q p ↦ rdsFastB K A B p.1 p.2 q.1 q.2
      ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1) ∧
        ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1) ∧
        HMinus (-1) = 1 ∧ HMinus 1 = 0 ∧ HPlus (-1) = 0 ∧ HPlus 1 = 1 ∧
        (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ HMinus x ∧ 0 ≤ HPlus x ∧ HMinus x + HPlus x ≤ 1) ∧
        0 < mEff ∧ H1Plus (-1) = -H1Minus 1 ∧
        H1Plus 1 = mEff + mPlus ∧ -H1Minus (-1) = mEff + mMinus ∧
        IsAdmRDSDensity A wMinus wPlus (wStar, vStar') ∧
        IsAdmRDSForce zetaMinus zetaPlus (zetaStar, zetaStar') ∧
        IsSaddlePointOn U V L (zetaStar, zetaStar') (wStar, vStar') ∧
        L (zetaStar, zetaStar') (wStar, vStar') = val ∧
        sSup ((fun p ↦ L (zetaStar, zetaStar') p) '' V) = val ∧
        val = sInf ((fun q ↦ L q (wStar, vStar')) '' U) ∧
        sSup ((fun p ↦ sInf ((fun q ↦ L q p) '' U)) '' V) = val ∧
        (⨆ p ∈ V, ⨅ q ∈ U, (L q p : EReal)) = (val : EReal) ∧
        (val : EReal) = ⨅ q ∈ U, ⨆ p ∈ V, (L q p : EReal) := by
  obtain ⟨hκ_c, hβ_c, hκ_pos, hβ_nn⟩ := rds_kappa_beta_props hK hA hB hK_pos hA_pos hB_nn
  obtain ⟨HMinus, H1Minus, HPlus, H1Plus, hHm, hHp, hHm_l, hHm_r, hHp_l, hHp_r⟩ :=
    exists_sturmLiouville_basis_Icc hκ_c hβ_c hκ_pos hβ_nn
  obtain ⟨hH_bnds, hW_eq, hMeff_pos, _, hMp_eq, hMm_eq⟩ :=
    sturmLiouville_basis_bounds_and_wronskian hκ_c hβ_c hβ_nn hHm hHp hHm_l hHm_r hHp_l hHp_r
  obtain ⟨hw_adm, hζ_adm, hval_eq⟩ := rdsFastB_saddle_eval (zetaMinus := zetaMinus)
    (zetaPlus := zetaPlus) hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r
  let U : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {q | IsAdmRDSForce zetaMinus zetaPlus q}
  let V : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {p | IsAdmRDSDensity A wMinus wPlus p}
  let L : ((ℝ → ℝ) × (ℝ → ℝ)) → ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ :=
    fun q p ↦ rdsFastB K A B p.1 p.2 q.1 q.2
  let wS := rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let vS' := rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  let zS := rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus
  let zS' := rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus
  have hsaddle : IsSaddlePointOn U V L (zS, zS') (wS, vS') := fun q hq p hp ↦
    (rdsFastB_le_saddle hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r hHp_l hHp_r
      hp).trans (saddle_le_rdsFastB hK hA hB hK_pos hA_pos hB_nn hwm hwp hHm hHp hHm_l hHm_r
      hHp_l hHp_r hq)
  obtain ⟨hsup_s, hinf_s⟩ := Optimization.isSaddlePointOn_csSup_csInf_eq hζ_adm hw_adm hsaddle
  obtain ⟨hsup_er, hinf_er⟩ :=
    Optimization.iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn hζ_adm hw_adm hsaddle
  have hbdd : ∀ p ∈ V, BddBelow ((fun q ↦ L q p) '' U) := by
    intro p hp; change IsAdmRDSDensity A wMinus wPlus p at hp; rw [isAdmRDSDensity_iff] at hp
    rcases hp with ⟨_, _, hp_pos, hpv_c, hpv'_c, _⟩
    have hp1_c : ContinuousOn p.1 (Icc (-1 : ℝ) 1) :=
      (hpv_c.div hA fun x hx ↦ (hA_pos x hx).ne').congr fun x hx ↦ by
        change p.1 x = (A x * p.1 x) / A x; rw [mul_div_cancel_left₀ _ (hA_pos x hx).ne']
    let lbFun : ℝ → ℝ := fun x ↦ -(1 / 2 * (K x * p.1 x / (A x * p.1 x) ^ 2) * (p.2 x) ^ 2) -
      B x * Real.sqrt (p.1 x) * coshDissip (-Real.log (A x * p.1 x))
    have hlb_c : ContinuousOn lbFun (Icc (-1 : ℝ) 1) :=
      (((continuousOn_const.mul ((hK.mul hp1_c).div (hpv_c.pow 2)
        fun x hx ↦ pow_ne_zero 2 (mul_pos (hA_pos x hx) (hp_pos x hx)).ne')).mul
        (hpv'_c.pow 2)).neg).sub ((hB.mul hp1_c.sqrt).mul (continuous_coshDissip.comp_continuousOn
          ((hpv_c.log fun x hx ↦ (mul_pos (hA_pos x hx) (hp_pos x hx)).ne').neg)))
    refine ⟨∫ x in (-1 : ℝ)..1, lbFun x, ?_⟩; rintro _ ⟨q, hq, rfl⟩
    change IsAdmRDSForce zetaMinus zetaPlus q at hq; rw [isAdmRDSForce_iff] at hq
    rcases hq with ⟨_, _, hq'_c, hq_d⟩
    have hL_c := continuousOn_rdsFastB_integrand hK hA hB hp1_c hpv'_c
      (fun x hx ↦ (hq_d x hx).continuousWithinAt) hq'_c hA_pos hp_pos
    change ∫ x in (-1 : ℝ)..1, lbFun x ≤ rdsFastB K A B p.1 p.2 q.1 q.2; rw [rdsFastB_apply]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hlb_c.intervalIntegrable_of_Icc (by norm_num))
      (hL_c.intervalIntegrable_of_Icc (by norm_num)) fun x hx ↦ ?_
    dsimp [lbFun]
    have ht1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * K x * p.1 x * q.2 x ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hK_pos x hx).le)
        (hp_pos x hx).le) (sq_nonneg (q.2 x))
    have ht2 : (0 : ℝ) ≤ B x * Real.sqrt (p.1 x) * coshDissip (q.1 x) :=
      mul_nonneg (mul_nonneg (hB_nn x hx) (Real.sqrt_nonneg (p.1 x)))
        (coshDissip_nonneg (q.1 x))
    linarith [ht1, ht2]
  have hmaximin_le : ∀ y ∈ (fun p ↦ sInf ((fun q ↦ L q p) '' U)) '' V,
      y ≤ L (zS, zS') (wS, vS') := by
    rintro _ ⟨p, hp, rfl⟩
    exact (csInf_le (hbdd p hp) ⟨(zS, zS'), hζ_adm, rfl⟩).trans (hsaddle _ hζ_adm p hp)
  have hmaximin : sSup ((fun p ↦ sInf ((fun q ↦ L q p) '' U)) '' V) = L (zS, zS') (wS, vS') :=
    le_antisymm (csSup_le ⟨_, (wS, vS'), hw_adm, rfl⟩ hmaximin_le)
      (le_csSup ⟨_, hmaximin_le⟩ ⟨(wS, vS'), hw_adm, hinf_s.symm⟩)
  change L (zS, zS') (wS, vS') = _ at hval_eq
  rw [hval_eq] at hsup_s hinf_s hmaximin hsup_er hinf_er
  exact ⟨HMinus, H1Minus, HPlus, H1Plus, wS, vS', zS, zS', hHm, hHp, hHm_l, hHm_r, hHp_l, hHp_r,
    hH_bnds, hMeff_pos, hW_eq, hMp_eq, hMm_eq, hw_adm, hζ_adm, hsaddle, hval_eq,
    by simpa only [U, V, L] using hsup_s, by simpa only [U, V, L] using hinf_s,
    by simpa only [U, V, L] using hmaximin, by simpa only [U, V, L] using hsup_er,
    by simpa only [U, V, L] using hinf_er⟩

end RDSBFunction

/-! ### Constant-Coefficient Hyperbolic Formulas and Source Discrepancy Counterexamples -/

section ConstantCoeffAndErrata

/-- Explicit constant-coefficient Sturm–Liouville basis `(H_-, H_+)` on `[-1, 1]` for
`K, A, B > 0` with `σ^2 = √A * B / K`: `H_±(x) = sinh(σ ± σ x) / sinh(2 σ)`, giving
`M_eff = (K / A) * (σ / sinh(2 σ))`,
`M_- = M_+ = (B / √A) * ((cosh(2 σ) - 1) / (σ * sinh(2 σ)))`, and
`H₁_+(1) = M_eff + M_+ = (K / A) * (σ * cosh(2 σ) / sinh(2 σ))`. -/
theorem membRDS_const_coeffs {K A B σ : ℝ} (hK : 0 < K) (hA : 0 < A) (hB : 0 < B)
    (hσ : 0 < σ) (hσ_sq : σ ^ 2 = Real.sqrt A * B / K) :
    let κ : ℝ → ℝ := fun _ ↦ K / A
    let β : ℝ → ℝ := fun _ ↦ B / Real.sqrt A
    let HMinus : ℝ → ℝ := fun x ↦ Real.sinh (σ - σ * x) / Real.sinh (2 * σ)
    let H1Minus : ℝ → ℝ := fun x ↦ (K / A) * (-σ * Real.cosh (σ - σ * x) / Real.sinh (2 * σ))
    let HPlus : ℝ → ℝ := fun x ↦ Real.sinh (σ + σ * x) / Real.sinh (2 * σ)
    let H1Plus : ℝ → ℝ := fun x ↦ (K / A) * (σ * Real.cosh (σ + σ * x) / Real.sinh (2 * σ))
    ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1) ∧
      ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1) ∧
      HMinus (-1) = 1 ∧ HMinus 1 = 0 ∧ HPlus (-1) = 0 ∧ HPlus 1 = 1 ∧
      H1Plus (-1) = (K / A) * (σ / Real.sinh (2 * σ)) ∧
      -H1Minus 1 = (K / A) * (σ / Real.sinh (2 * σ)) ∧
      (∫ x in (-1 : ℝ)..1, β x * HPlus x) =
        (B / Real.sqrt A) * ((Real.cosh (2 * σ) - 1) / (σ * Real.sinh (2 * σ))) ∧
      (∫ x in (-1 : ℝ)..1, β x * HMinus x) =
        (B / Real.sqrt A) * ((Real.cosh (2 * σ) - 1) / (σ * Real.sinh (2 * σ))) ∧
      H1Plus 1 = H1Plus (-1) + ∫ x in (-1 : ℝ)..1, β x * HPlus x ∧
      H1Plus 1 = (K / A) * (σ * Real.cosh (2 * σ) / Real.sinh (2 * σ)) := by
  intro κ β HMinus H1Minus HPlus H1Plus
  have hsh_pos : 0 < Real.sinh (2 * σ) := Real.sinh_pos_iff.mpr (by positivity)
  have hκ_pos : 0 < K / A := div_pos hK hA
  have hβ_eq : B / Real.sqrt A = (K / A) * σ ^ 2 := by
    rw [hσ_sq]; field_simp [hK.ne', hA.ne', (Real.sqrt_pos.2 hA).ne']; rw [Real.sq_sqrt hA.le]
  have ham : ∀ x, HasDerivAt (fun t ↦ σ - σ * t) (-σ) x :=
    fun x ↦ by simpa using ((hasDerivAt_id x).const_mul σ).const_sub σ
  have hap : ∀ x, HasDerivAt (fun t ↦ σ + σ * t) σ x :=
    fun x ↦ by simpa using ((hasDerivAt_id x).const_mul σ).const_add σ
  have hHm_sol : ODE.IsSturmLiouvilleSolOn κ (-β) HMinus H1Minus (Icc (-1) 1) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun x _ ↦ ⟨hκ_pos,
      ((((Real.hasDerivAt_sinh _).comp x (ham x)).div_const _).hasDerivWithinAt).congr_deriv
        (by dsimp [H1Minus, κ]; field_simp [hK.ne', hA.ne']),
      ((((((Real.hasDerivAt_cosh _).comp x (ham x)).const_mul (-σ)).div_const
        (Real.sinh (2 * σ))).const_mul (K / A)).hasDerivWithinAt).congr_deriv
        (by dsimp [HMinus, β]; rw [hβ_eq]; ring)⟩
  have hHp_sol : ODE.IsSturmLiouvilleSolOn κ (-β) HPlus H1Plus (Icc (-1) 1) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun x _ ↦ ⟨hκ_pos,
      ((((Real.hasDerivAt_sinh _).comp x (hap x)).div_const _).hasDerivWithinAt).congr_deriv
        (by dsimp [H1Plus, κ]; field_simp [hK.ne', hA.ne']),
      ((((((Real.hasDerivAt_cosh _).comp x (hap x)).const_mul σ).div_const
        (Real.sinh (2 * σ))).const_mul (K / A)).hasDerivWithinAt).congr_deriv
        (by dsimp [HPlus, β]; rw [hβ_eq]; ring)⟩
  have hHm_l : HMinus (-1) = 1 := by
    dsimp [HMinus]; rw [show σ - σ * (-1) = 2 * σ by ring, div_self hsh_pos.ne']
  have hHm_r : HMinus 1 = 0 := by
    dsimp [HMinus]; rw [show σ - σ * 1 = 0 by ring, Real.sinh_zero, zero_div]
  have hHp_l : HPlus (-1) = 0 := by
    dsimp [HPlus]; rw [show σ + σ * (-1) = 0 by ring, Real.sinh_zero, zero_div]
  have hHp_r : HPlus 1 = 1 := by
    dsimp [HPlus]; rw [show σ + σ * 1 = 2 * σ by ring, div_self hsh_pos.ne']
  have hH1p_l : H1Plus (-1) = (K / A) * (σ / Real.sinh (2 * σ)) := by
    dsimp [H1Plus]; rw [show σ + σ * (-1) = 0 by ring, Real.cosh_zero, mul_one]
  have hH1m_r : -H1Minus 1 = (K / A) * (σ / Real.sinh (2 * σ)) := by
    dsimp [H1Minus]; rw [show σ - σ * 1 = 0 by ring, Real.cosh_zero]; ring
  have hH1p_r : H1Plus 1 = (K / A) * (σ * Real.cosh (2 * σ) / Real.sinh (2 * σ)) := by
    dsimp [H1Plus]; rw [show σ + σ * 1 = 2 * σ by ring]
  have hH1m_l : -H1Minus (-1) = (K / A) * (σ * Real.cosh (2 * σ) / Real.sinh (2 * σ)) := by
    dsimp [H1Minus]; rw [show σ - σ * (-1) = 2 * σ by ring]; ring
  obtain ⟨_, _, _, _, hMp_eq, hMm_eq⟩ := sturmLiouville_basis_bounds_and_wronskian
    continuousOn_const continuousOn_const (fun _ _ ↦ by positivity)
    hHm_sol hHp_sol hHm_l hHm_r hHp_l hHp_r
  refine ⟨hHm_sol, hHp_sol, hHm_l, hHm_r, hHp_l, hHp_r, hH1p_l, hH1m_r, ?_, ?_, hMp_eq, hH1p_r⟩
  · have h1 : ∫ x in (-1 : ℝ)..1, β x * HPlus x = H1Plus 1 - H1Plus (-1) := by linarith [hMp_eq]
    rw [h1, hH1p_r, hH1p_l, hβ_eq]; field_simp [hσ.ne', hsh_pos.ne']
  · have h2 : ∫ x in (-1 : ℝ)..1, β x * HMinus x = -H1Minus (-1) - -H1Minus 1 := by
      linarith [hMm_eq]
    rw [h2, hH1m_l, hH1m_r, hβ_eq]; field_simp [hσ.ne', hsh_pos.ne']

/-- Erratum counterexample for the constant-coefficient `M_eff` formula: for `K = A = B = σ = 1`,
`M_eff = H₁_+(-1) = 1 / sinh 2 < cosh 2 / sinh 2 = H₁_+(1) = M_eff + M_+`. -/
theorem membRDS_const_Meff_counterexample :
    let HMinus : ℝ → ℝ := fun x ↦ Real.sinh (1 - x) / Real.sinh 2
    let H1Minus : ℝ → ℝ := fun x ↦ -Real.cosh (1 - x) / Real.sinh 2
    let HPlus : ℝ → ℝ := fun x ↦ Real.sinh (1 + x) / Real.sinh 2
    let H1Plus : ℝ → ℝ := fun x ↦ Real.cosh (1 + x) / Real.sinh 2
    (1 : ℝ) ^ 2 = Real.sqrt 1 * 1 / 1 ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ -1) HMinus H1Minus (Icc (-1) 1) ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ -1) HPlus H1Plus (Icc (-1) 1) ∧
      HMinus (-1) = 1 ∧ HMinus 1 = 0 ∧ HPlus (-1) = 0 ∧ HPlus 1 = 1 ∧
      H1Plus (-1) = 1 / Real.sinh 2 ∧ -H1Minus 1 = 1 / Real.sinh 2 ∧
      H1Plus (-1) < (1 / 1) * (1 * Real.cosh (2 * 1) / Real.sinh (2 * 1)) := by
  intro HMinus H1Minus HPlus H1Plus
  obtain ⟨hHm, hHp, hHm_l, hHm_r, hHp_l, hHp_r, h1, h2, _, _, _, _⟩ :=
    membRDS_const_coeffs (K := 1) (A := 1) (B := 1) (σ := 1)
      one_pos one_pos one_pos one_pos (by norm_num)
  have hsh : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hch : 1 < Real.cosh 2 := Real.one_lt_cosh.mpr (by norm_num)
  simp only [one_mul, mul_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one,
    neg_mul] at hHm hHp hHm_l hHm_r hHp_l hHp_r h1 h2
  refine ⟨by norm_num, hHm, hHp, hHm_l, hHm_r, hHp_l, hHp_r, ?_, ?_, ?_⟩
  · simp [H1Plus]
  · dsimp only [H1Minus]; rw [sub_self, Real.cosh_zero]; ring
  · rw [show H1Plus (-1) = 1 / Real.sinh 2 by simp [H1Plus]]
    simp only [div_one, one_mul, mul_one]; exact div_lt_div_of_pos_right hch hsh

end ConstantCoeffAndErrata

end Papers.arxiv_2303_07175

end

end
