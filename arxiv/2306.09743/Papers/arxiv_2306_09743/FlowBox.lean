/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_09743.ArcUniqueness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Local `C^m` Flow Box, Entry Arcs, and Level Function `Y₀`

Constructs the local `C^m` (`1 ≤ m ≤ ∞`) upper half-plane slope extension and flow box around
`(0, 0)` for any `C^m_*` forward sewed focus (`IsCkStarNearOrigin m F`, `IsForwardSewedFocus F`),
reparametrizes solution graphs back to original ODE time with explicit traversal-time bounds,
characterizes `σ⁺` via the height function `Y₀(x)` on `x`-axis hits (with quadratic limit when
`Q⁺_x(0, 0) < 0`), and provides local off-axis entry arcs from `y > 0` onto `Σ \ {(0, 0)}`.

## Main declarations

* `exists_upperReturnY0_box`: local box `(a₀, b₀)` with `C^m` height function `Y₀`
  connecting `(x, 0)` and `(σ⁺(x), 0)` by `C¹`-regular upper crossing arcs inside `ball 0 R`
  and proving the quadratic limit `Y₀(x) / x² → -Q⁺_x(0, 0) / (2 P⁺(0, 0))` when strong.
* `exists_upperHalfPlane_entry`: any point `(x₀, y₀)` with `y₀ > 0` sufficiently close to
  `(0, 0)` flows forward along a `C¹`-regular upper trajectory inside `ball 0 ε` to a point
  `(x₁, 0)` with `0 < x₁ < ε`.

## Source correspondence

* Section 2 (flow-box geometry, `σ⁺`, and Eq. (7) setup) in
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff intervalIntegral NNReal

namespace Papers.arxiv_2306_09743

/-! ### 1. Smooth Ball Cutoff, Time-Change, and Scalar Comparison Helpers -/

private lemma normSq_ge_of_not_mem_ball {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ}
    (hz : z ∉ ball (0 : ℝ × ℝ) r) : r ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  rw [mem_ball_zero_iff, not_lt, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    le_max_iff] at hz
  rcases hz with h1 | h2
  · have : r ^ 2 ≤ z.1 ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg z.1]) h1
    linarith [sq_nonneg z.2]
  · have : r ^ 2 ≤ z.2 ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg z.2]) h2
    linarith [sq_nonneg z.1]

private lemma isOpen_ball_union_normSq_gt (r : ℝ) (hr : 0 < r) :
    IsOpen (ball (0 : ℝ × ℝ) r) ∧
      IsOpen {z : ℝ × ℝ | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2} ∧
      ball (0 : ℝ × ℝ) r ∪ {z : ℝ × ℝ | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2} = univ := by
  refine ⟨isOpen_ball, isOpen_lt continuous_const (by fun_prop), ?_⟩
  ext z
  simp only [mem_union, mem_ball_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
  by_cases hz : ‖z‖ < r
  · exact Or.inl hz
  · right
    have hsq := normSq_ge_of_not_mem_ball hr.le (z := z) (by simpa [mem_ball_zero_iff] using hz)
    linarith [sq_pos_of_pos hr]

private noncomputable def smoothBallExtension (r : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  Real.smoothTransition (2 - 4 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2) • v z

private lemma smoothBallExtension_eq_of_ball {r : ℝ} (hr : 0 < r) {v : ℝ × ℝ → ℝ × ℝ}
    {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) (r / 4)) :
    smoothBallExtension r v z = v z := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  have h1 : z.1 ^ 2 < r ^ 2 / 16 := by
    have : |z.1| ^ 2 < (r / 4) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg z.1]) hz.1
    rw [sq_abs] at this; linarith
  have h2 : z.2 ^ 2 < r ^ 2 / 16 := by
    have : |z.2| ^ 2 < (r / 4) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg z.2]) hz.2
    rw [sq_abs] at this; linarith
  have hcut : 1 ≤ 2 - 4 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    rw [le_sub_iff_add_le]
    have hmul : 4 * (z.1 ^ 2 + z.2 ^ 2) ≤ r ^ 2 := by linarith
    calc 1 + 4 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2 ≤ 1 + r ^ 2 / r ^ 2 := by gcongr
      _ = 2 := by rw [div_self hr2.ne']; norm_num
  simp [smoothBallExtension, Real.smoothTransition.one_of_one_le hcut]

private lemma smoothBallExtension_supp {r : ℝ} (hr : 0 < r) {v : ℝ × ℝ → ℝ × ℝ}
    {z : ℝ × ℝ} (hz : z ∉ ball (0 : ℝ × ℝ) r) : smoothBallExtension r v z = 0 := by
  have hsq := normSq_ge_of_not_mem_ball hr.le hz
  have hcut : 2 - 4 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2 ≤ 0 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hdiv : 2 ≤ 4 * (z.1 ^ 2 + z.2 ^ 2) / r ^ 2 := (le_div_iff₀ hr2).mpr (by linarith)
    linarith
  simp [smoothBallExtension, Real.smoothTransition.zero_of_nonpos hcut]

private lemma contDiff_smoothBallExtension {m : ℕ∞} {r : ℝ} (hr : 0 < r)
    {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiffOn ℝ m v (ball (0 : ℝ × ℝ) r)) :
    ContDiff ℝ m (smoothBallExtension r v) := by
  let U₁ : Set (ℝ × ℝ) := ball (0 : ℝ × ℝ) r
  let U₂ : Set (ℝ × ℝ) := {z : ℝ × ℝ | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2}
  obtain ⟨hU₁, hU₂, huniv⟩ := isOpen_ball_union_normSq_gt r hr
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases (huniv ▸ mem_univ z : z ∈ U₁ ∪ U₂) with hz₁ | hz₂
  · have hcut : ContDiff ℝ (m : ℕ∞ω)
        (fun w : ℝ × ℝ ↦ Real.smoothTransition (2 - 4 * (w.1 ^ 2 + w.2 ^ 2) / r ^ 2)) :=
      ((Real.smoothTransition.contDiff (n := m)).of_le (le_refl _)).comp
        (contDiff_const.sub (((contDiff_const.mul ((contDiff_fst.pow 2).add
          (contDiff_snd.pow 2)))).div_const (r ^ 2)))
    exact (hcut.contDiffOn.smul hv).contDiffAt (hU₁.mem_nhds hz₁)
  · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hU₂.mem_nhds hz₂] with w hw
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hle : 2 - 4 * (w.1 ^ 2 + w.2 ^ 2) / r ^ 2 ≤ 0 := by
      have : 2 ≤ 4 * (w.1 ^ 2 + w.2 ^ 2) / r ^ 2 :=
        (le_div_iff₀ hr2).mpr (by linarith [mem_ofPred_eq.mp hw])
      linarith
    simp [smoothBallExtension, Real.smoothTransition.zero_of_nonpos hle]

private lemma lipschitzWith_of_compact_support_contDiff {r : ℝ} (hr : 0 < r)
    {w : ℝ × ℝ → ℝ × ℝ} (hw : ContDiff ℝ 1 w)
    (hsupp : ∀ z, z ∉ ball (0 : ℝ × ℝ) r → w z = 0) :
    ∃ K : ℝ≥0, LipschitzWith K w := by
  have hc : Continuous (fun z ↦ ‖fderiv ℝ w z‖) := (hw.continuous_fderiv one_ne_zero).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (2 * r)).bddAbove_image hc.continuousOn
  let K₀ : ℝ≥0 := ⟨max K 0, le_max_right K 0⟩
  refine ⟨K₀, lipschitzWith_of_nnNorm_fderiv_le (hw.differentiable one_ne_zero) fun z ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  by_cases hz : z ∈ closedBall (0 : ℝ × ℝ) (2 * r)
  · exact le_trans (hK ⟨z, hz, rfl⟩) (le_max_left K 0)
  · have hz_gt : r < ‖z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hz; linarith
    have hzero : w =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ × ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt] with u hu
      exact hsupp u (by simpa [mem_ball_zero_iff] using hu.le)
    rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right K 0

private lemma intervalIntegral_inv_bounds {g : ℝ → ℝ} {b_min b_max a b : ℝ}
    (hbmin : 0 < b_min) (hbd : ∀ u ∈ Icc a b, b_min ≤ g u ∧ g u ≤ b_max)
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    (b - a) / b_max ≤ (∫ u in a..b, (g u)⁻¹) ∧
      (∫ u in a..b, (g u)⁻¹) ≤ (b - a) / b_min := by
  have hint : IntervalIntegrable (fun u ↦ (g u)⁻¹) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hg.inv₀ fun u hu ↦ (lt_of_lt_of_le hbmin (hbd u hu).1).ne'
  have hlo : ∫ u in a..b, b_max⁻¹ ≤ ∫ u in a..b, (g u)⁻¹ :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu ↦
      inv_anti₀ (lt_of_lt_of_le hbmin (hbd u hu).1) (hbd u hu).2
  have hhi : ∫ u in a..b, (g u)⁻¹ ≤ ∫ u in a..b, b_min⁻¹ :=
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u hu ↦
      inv_anti₀ hbmin (hbd u hu).1
  simp only [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma continuousOn_invFunOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    ContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
  let g := Function.invFunOn f (Icc a b)
  have hfab : f a < f b := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have him : f '' Icc a b = Icc (f a) (f b) :=
    ContinuousOn.image_Icc_of_monotoneOn hab.le hf hmono.monotoneOn
  have hsurj : SurjOn f (Icc a b) (Icc (f a) (f b)) := him.symm.subset
  have hmaps : MapsTo g (Icc (f a) (f b)) (Icc a b) := hsurj.mapsTo_invFunOn
  have hright : RightInvOn g f (Icc (f a) (f b)) := hsurj.rightInvOn_invFunOn
  have hg_mono : StrictMonoOn g (Icc (f a) (f b)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hle; push Not at hle
    have := hmono.monotoneOn (hmaps hy₂) (hmaps hy₁) hle
    rw [hright hy₂, hright hy₁] at this; linarith
  have hg_im : g '' Icc (f a) (f b) = Icc a b := by
    refine subset_antisymm hmaps.image_subset fun x hx ↦ ?_
    have hfx : f x ∈ Icc (f a) (f b) := him ▸ mem_image_of_mem f hx
    exact ⟨f x, hfx, hmono.injOn (hmaps hfx) hx (hright hfx)⟩
  have hga : g (f a) = a :=
    hmono.injOn (hmaps (left_mem_Icc.mpr hfab.le)) (left_mem_Icc.mpr hab.le)
      (hright (left_mem_Icc.mpr hfab.le))
  have hgb : g (f b) = b :=
    hmono.injOn (hmaps (right_mem_Icc.mpr hfab.le)) (right_mem_Icc.mpr hab.le)
      (hright (right_mem_Icc.mpr hfab.le))
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy1
  · exact (hg_mono.continuousWithinAt_right_of_image_mem_nhdsWithin (Icc_mem_nhdsGE hfab)
      (by rw [hg_im, hga]; exact Icc_mem_nhdsGE hab)).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hy.2 with rfl | hy2
    · exact (hg_mono.continuousWithinAt_left_of_image_mem_nhdsWithin (Icc_mem_nhdsLE hfab)
        (by rw [hg_im, hgb]; exact Icc_mem_nhdsLE hab)).mono Icc_subset_Iic_self
    · have hgy_gt : a < g y := by
        simpa [hga] using hg_mono (left_mem_Icc.mpr hfab.le) hy hy1
      have hgy_lt : g y < b := by
        simpa [hgb] using hg_mono hy (right_mem_Icc.mpr hfab.le) hy2
      exact (hg_mono.continuousAt_of_image_mem_nhds (Icc_mem_nhds hy1 hy2)
        (by rw [hg_im]; exact Icc_mem_nhds hgy_gt hgy_lt)).continuousWithinAt

private lemma scalar_ode_exp_lower {f f' : ℝ → ℝ} {L d : ℝ}
    (hf : Continuous f) (hf0 : 0 < f 0) (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Icc 0 d, |f' t| ≤ L * |f t|) :
    ∀ t ∈ Icc 0 d, f 0 * Real.exp (-L * t) ≤ f t := by
  have hpos : ∀ t ∈ Icc 0 d, 0 < f t := by
    by_contra hneg; push Not at hneg
    let S : Set ℝ := {t ∈ Icc 0 d | f t ≤ 0}
    obtain ⟨t₀, ht₀m, ht₀le⟩ := hneg
    have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₁ := sInf S
    have hSclosed : IsClosed S := isClosed_Icc.inter (isClosed_le hf continuous_const)
    have ht₁_S : t₁ ∈ S := hSclosed.csInf_mem ⟨t₀, ht₀m, ht₀le⟩ hSbdd
    have ht₁_mem : t₁ ∈ Icc 0 d := ht₁_S.1
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun hEq ↦ by
      have : f 0 ≤ 0 := by simpa [← hEq] using ht₁_S.2
      linarith
    have hlt_pos : ∀ t ∈ Ico 0 t₁, 0 < f t := fun t ht ↦ by
      by_contra hle
      exact notMem_of_lt_csInf ht.2 hSbdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.2⟩, not_lt.mp hle⟩
    have ht₁_zero : f t₁ = 0 := by
      have hflim : Tendsto f (𝓝[<] t₁) (𝓝 (f t₁)) :=
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_antisymm ht₁_S.2 (ge_of_tendsto hflim ?_)
      filter_upwards [Ico_mem_nhdsLT ht₁_pos] with t ht using (hlt_pos t ht).le
    let E : ℝ → ℝ := fun u ↦ f (t₁ - u)
    have hE_zero : EqOn E (fun _ ↦ 0) (Icc 0 t₁) := by
      refine TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := L)
        (hf.comp (continuous_const.sub continuous_id)).continuousOn
        (fun u _ ↦ ((hderiv (t₁ - u)).scomp u ((hasDerivAt_id u).const_sub t₁)).differentiableAt)
        (by simp [E, ht₁_zero]) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rcases eq_or_lt_of_le hu.1 with rfl | hupos
        · simp [E, ht₁_zero]
        · exact (hlt_pos (t₁ - u) ⟨by linarith [hu.2], by linarith [hupos]⟩).le
      · have hdE : HasDerivAt E (-f' (t₁ - u)) u := by
          simpa [E, Function.comp_def] using
            (hderiv (t₁ - u)).scomp u ((hasDerivAt_id u).const_sub t₁)
        rw [hdE.deriv]
        have hmem : t₁ - u ∈ Icc 0 d := ⟨by linarith [hu.2], by linarith [hu.1, ht₁_mem.2]⟩
        have hnn : 0 ≤ f (t₁ - u) :=
          (hlt_pos (t₁ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).le
        have := abs_le.mp (hbd (t₁ - u) hmem)
        rw [abs_of_nonneg hnn] at this
        simpa [E] using (show -f' (t₁ - u) ≤ L * f (t₁ - u) by linarith [this.1])
    have hE0 := hE_zero ⟨ht₁_pos.le, le_rfl⟩
    simp [E] at hE0; linarith
  intro t ht
  have h1 := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    hf.continuousOn (continuousOn_const (c := L)) intervalIntegrable_const
    (fun s _ ↦ hderiv s) (fun s hs ↦ ?_)
  · simpa [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm] using h1
  · have hs_mem : s ∈ Icc 0 d := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have := abs_le.mp (hbd s hs_mem)
    rw [abs_of_pos (hpos s hs_mem)] at this
    linarith [this.1]

private lemma tendsto_div_sq_of_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hlim : Tendsto (fun x : ℝ ↦ f' x / (2 * x)) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ f x / x ^ 2) (𝓝[≠] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hlim ε hε
  refine ⟨δ, hδ, fun x hxne hxd ↦ ?_⟩
  rw [mem_compl_singleton_iff] at hxne
  rw [Real.dist_eq, sub_zero] at hxd
  have hratio_of_pos_or_neg : ∃ c : ℝ, c ≠ 0 ∧ dist c 0 < δ ∧ f x / x ^ 2 = f' c / (2 * c) := by
    rcases lt_or_gt_of_ne hxne with hx_neg | hx_pos
    · obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hx_neg
        hf.continuousOn (fun u _ ↦ hd u) (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
        (continuous_pow 2).continuousOn (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
      refine ⟨c, hc.2.ne, ?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
        exact (neg_lt_neg hc.1).trans (by rwa [abs_of_neg hx_neg] at hxd)
      · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hf0, h0] at hratio
        field_simp [hxne, hc.2.ne]; linarith
    · obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hx_pos
        hf.continuousOn (fun u _ ↦ hd u) (fun t ↦ t ^ 2) (fun t ↦ 2 * t)
        (continuous_pow 2).continuousOn (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
      refine ⟨c, hc.1.ne', ?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact hc.2.trans (by rwa [abs_of_pos hx_pos] at hxd)
      · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hf0, h0] at hratio
        field_simp [hxne, hc.1.ne']; linarith
  obtain ⟨c, hc_ne, hcd, heq⟩ := hratio_of_pos_or_neg
  rw [heq]; exact hball hc_ne hcd

/-! ### 2. Local Flow Box and Trajectory Reparametrization -/

private noncomputable def upperSlopeField (F : PlanarSwitchedField) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1, F.qPlus z / F.pPlus z)

private noncomputable def upperSlopeExt (F : PlanarSwitchedField) (R : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  smoothBallExtension R (upperSlopeField F)

private lemma exists_upperFlow_setup {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    (hFm : IsCkStarNearOrigin m F) (hFf : IsForwardSewedFocus F) (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ (R b_min b_max : ℝ) (K : ℝ≥0),
      0 < R ∧ R ≤ R₀ ∧ 0 < b_min ∧ b_min = F.pPlus (0, 0) / 2 ∧ b_max = 2 * F.pPlus (0, 0) ∧
      ContDiff ℝ m (upperSlopeExt F R) ∧ LipschitzWith K (upperSlopeExt F R) ∧
      ContDiffOn ℝ m F.upperVec (ball (0 : ℝ × ℝ) R) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) R, b_min ≤ F.pPlus z ∧ F.pPlus z ≤ b_max) ∧
      (∀ x : ℝ, |x| < R → x ≠ 0 → x * F.qPlus (x, 0) < 0) := by
  obtain ⟨U, hU, _, hUu, _⟩ := hFm
  obtain ⟨hp0, _, _, _, V, hV, hxy⟩ := hFf
  let b_min := F.pPlus (0, 0) / 2
  let b_max := 2 * F.pPlus (0, 0)
  have hbmin_pos : 0 < b_min := by dsimp [b_min]; linarith
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hp_cont : ContinuousAt F.pPlus (0, 0) := ((hUu.of_le hm1).continuousOn.continuousAt hU).fst
  obtain ⟨Ru1, hRu1, hRu1_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hbp : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), F.pPlus z ∈ Icc b_min b_max :=
    hp_cont.eventually (Icc_mem_nhds (by dsimp [b_min]; linarith) (by dsimp [b_max]; linarith))
  obtain ⟨Ru2, hRu2, hRu2_sub⟩ := Metric.mem_nhds_iff.mp hbp
  obtain ⟨Ru3, hRu3, hRu3_sub⟩ := Metric.mem_nhds_iff.mp hV
  let R := min R₀ (min Ru1 (min Ru2 Ru3))
  have hR_pos : 0 < R := lt_min hR₀ (lt_min hRu1 (lt_min hRu2 hRu3))
  have hR_U : ball (0 : ℝ × ℝ) R ⊆ U :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hRu1_sub
  have hR_p : ∀ z ∈ ball (0 : ℝ × ℝ) R, b_min ≤ F.pPlus z ∧ F.pPlus z ≤ b_max := fun z hz ↦
    hRu2_sub (ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) hz)
  have hUuR : ContDiffOn ℝ m F.upperVec (ball (0 : ℝ × ℝ) R) := hUu.mono hR_U
  have hv_cd : ContDiffOn ℝ m (upperSlopeField F) (ball (0 : ℝ × ℝ) R) :=
    contDiffOn_const.prodMk (hUuR.snd.div hUuR.fst fun z hz ↦
      (lt_of_lt_of_le hbmin_pos (hR_p z hz).1).ne')
  have hw_cd : ContDiff ℝ m (upperSlopeExt F R) := contDiff_smoothBallExtension hR_pos hv_cd
  obtain ⟨K, hw_lip⟩ := lipschitzWith_of_compact_support_contDiff hR_pos (hw_cd.of_le hm1)
    (fun _ hz ↦ smoothBallExtension_supp hR_pos hz)
  refine ⟨R, b_min, b_max, K, hR_pos, min_le_left _ _, hbmin_pos, rfl, rfl, hw_cd, hw_lip,
    hUuR, hR_p, fun x hx hne ↦ ?_⟩
  have hxb : x ∈ ball (0 : ℝ) Ru3 := by
    rw [mem_ball_zero_iff]
    exact hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact (hxy x (hRu3_sub hxb) hne).1

private lemma upperFlow_box_coords {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    {R : ℝ} (hR : 0 < R) {K : ℝ≥0} (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hw_cd : ContDiff ℝ m (upperSlopeExt F R)) :
    let Φ := ODE.globalSolution (upperSlopeExt F R) hw_lip
    ContDiff ℝ m (fun p : (ℝ × ℝ) × ℝ ↦ Φ p.1 p.2) ∧
    ∃ δ > 0, δ ≤ R / 8 ∧
      (∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ → Φ z t ∈ ball (0 : ℝ × ℝ) (R / 4)) ∧
      (∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ → (Φ z t).1 = z.1 + t) := by
  let Φ := ODE.globalSolution (upperSlopeExt F R) hw_lip
  have hmn : ((m - 1 : ℕ∞) : ℕ∞ω) + 1 = (m : ℕ∞ω) := by
    induction m using ENat.recTopCoe with
    | top =>
      change ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ((⊤ : ℕ∞) : ℕ∞ω)
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    | coe k =>
      have hk : 1 ≤ k := by exact_mod_cast hm
      rw [← WithTop.coe_one, ← WithTop.coe_add]
      congr 1; exact_mod_cast Nat.sub_add_cancel hk
  have hΦ_cd : ContDiff ℝ m (fun p : (ℝ × ℝ) × ℝ ↦ Φ p.1 p.2) := by
    rw [← hmn]
    exact ODE.contDiff_globalSolution (n := m - 1) (upperSlopeExt F R) hw_lip
      (by rw [hmn]; exact hw_cd)
  have hΦ00 : Φ (0 : ℝ × ℝ) 0 = 0 := ODE.globalSolution_zero _ hw_lip 0
  have hmem : ball (0 : ℝ × ℝ) (R / 4) ∈ 𝓝 (Φ (0 : ℝ × ℝ) 0) := by
    rw [hΦ00]; exact ball_mem_nhds 0 (by positivity)
  have hnear : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((0 : ℝ × ℝ), (0 : ℝ)),
      Φ p.1 p.2 ∈ ball (0 : ℝ × ℝ) (R / 4) :=
    hΦ_cd.continuous.continuousAt.eventually hmem
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min (ρ / 2) (R / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hΦ_in : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ → Φ z t ∈ ball (0 : ℝ × ℝ) (R / 4) := by
    intro z hz t ht
    have hzt : (z, t) ∈ ball ((0 : ℝ × ℝ), (0 : ℝ)) ρ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · simpa [dist_zero_right] using hz.trans_lt (by linarith [min_le_left (ρ / 2) (R / 8)])
      · simpa [Real.dist_eq] using ht.trans_lt (by linarith [min_le_left (ρ / 2) (R / 8)])
    exact hρ_sub hzt
  refine ⟨hΦ_cd, δ, hδ_pos, min_le_right _ _, hΦ_in, fun z hz t ht ↦ ?_⟩
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u ↦ (Φ z u).1 - u) 0 s := fun s hs ↦ by
    have hsabs : |s| ≤ δ := by
      rw [abs_le]
      have ht' := abs_le.mp ht
      rcases mem_uIcc.mp hs with hs1 | hs2
      · exact ⟨by linarith [hs1.1, ht'.1], hs1.2.trans ht'.2⟩
      · exact ⟨ht'.1.trans hs2.1, by linarith [hs2.2, ht'.2]⟩
    have hsol : HasDerivAt (fun u ↦ (Φ z u).1)
        (upperSlopeExt F R (ODE.globalSolution (upperSlopeExt F R) hw_lip z s)).1 s :=
      (ODE.hasDerivAt_globalSolution (upperSlopeExt F R) hw_lip z s).fst
    have hwv := congrArg Prod.fst (smoothBallExtension_eq_of_ball (v := upperSlopeField F) hR
      (hΦ_in z hz s hsabs))
    change (upperSlopeExt F R (ODE.globalSolution (upperSlopeExt F R) hw_lip z s)).1 = 1 at hwv
    rw [hwv] at hsol
    convert hsol.sub (hasDerivAt_id s) using 1 <;> [rfl; ring]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, sub_zero] at hint
  dsimp only [Φ] at hint
  rw [ODE.globalSolution_zero] at hint
  linarith

private lemma upperFlow_psi_sep {F : PlanarSwitchedField} {R δ : ℝ}
    {K : ℝ≥0} (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hΦ_fst : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ →
      (ODE.globalSolution (upperSlopeExt F R) hw_lip z t).1 = z.1 + t) :
    let ψ : ℝ → ℝ → ℝ := fun h x ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) x).2
    ∀ h₁ h₂ x, |h₁| ≤ δ / 2 → |h₂| ≤ δ / 2 → h₁ < h₂ → |x| ≤ δ →
      (h₂ - h₁) * Real.exp (-K * |x|) ≤ ψ h₂ x - ψ h₁ x := by
  intro ψ h₁ h₂ x hh₁ hh₂ hlt hx
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  have hz₁ : ‖((0 : ℝ), h₁)‖ ≤ δ := by
    simpa [Prod.norm_def] using (by linarith [abs_nonneg h₁] : |h₁| ≤ δ)
  have hz₂ : ‖((0 : ℝ), h₂)‖ ≤ δ := by
    simpa [Prod.norm_def] using (by linarith [abs_nonneg h₂] : |h₂| ≤ δ)
  have hψ_zero : ∀ h, ψ h 0 = h := fun h ↦ by simp [ψ]
  have hderiv_psi : ∀ h s, HasDerivAt (fun u ↦ ψ h u) (w (Φ (0, h) s)).2 s := fun h s ↦
    (ODE.hasDerivAt_globalSolution w hw_lip (0, h) s).snd
  have hd_neg : ∀ h s, HasDerivAt (fun u ↦ ψ h (-u)) (-(w (Φ (0, h) (-s))).2) s := fun h s ↦ by
    simpa [Function.comp_def] using (hderiv_psi h (-s)).scomp s (hasDerivAt_neg s)
  have hdiff_bd : ∀ s, |s| ≤ δ →
      |(w (Φ (0, h₂) s)).2 - (w (Φ (0, h₁) s)).2| ≤ K * |ψ h₂ s - ψ h₁ s| := fun s hs ↦ by
    have hd2 : ‖w (Φ (0, h₂) s) - w (Φ (0, h₁) s)‖ ≤ K * ‖Φ (0, h₂) s - Φ (0, h₁) s‖ := by
      simpa [dist_eq_norm] using hw_lip.dist_le_mul (Φ (0, h₂) s) (Φ (0, h₁) s)
    have hcomp2 : |(w (Φ (0, h₂) s)).2 - (w (Φ (0, h₁) s)).2| ≤
        ‖w (Φ (0, h₂) s) - w (Φ (0, h₁) s)‖ := by
      simp only [Prod.norm_def]; exact le_max_right _ _
    have hnorm_eq : ‖Φ (0, h₂) s - Φ (0, h₁) s‖ = |ψ h₂ s - ψ h₁ s| := by
      have hx1 := hΦ_fst (0, h₁) hz₁ s hs
      have hx2 := hΦ_fst (0, h₂) hz₂ s hs
      dsimp only [Φ, w] at hx1 hx2 ⊢
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hx1, hx2]; simp [ψ]
    exact hcomp2.trans (hd2.trans_eq (by rw [hnorm_eq]))
  rcases le_total 0 x with hx0 | hx0
  · have hsc := scalar_ode_exp_lower
      ((ODE.continuous_globalSolution_apply w hw_lip (0, h₂)).snd.sub
        (ODE.continuous_globalSolution_apply w hw_lip (0, h₁)).snd)
      (by simpa [hψ_zero] using sub_pos.mpr hlt)
      (fun s ↦ (hderiv_psi h₂ s).sub (hderiv_psi h₁ s))
      (fun s hs ↦ hdiff_bd s
        (by rw [abs_of_nonneg hs.1]; exact (hs.2.trans (le_abs_self x)).trans hx))
      x ⟨hx0, le_rfl⟩
    simpa [hψ_zero, abs_of_nonneg hx0] using hsc
  · have hsc := scalar_ode_exp_lower
      (((ODE.continuous_globalSolution_apply w hw_lip (0, h₂)).comp continuous_neg).snd.sub
        ((ODE.continuous_globalSolution_apply w hw_lip (0, h₁)).comp continuous_neg).snd)
      (by simpa [hψ_zero] using sub_pos.mpr hlt)
      (fun s ↦ (hd_neg h₂ s).sub (hd_neg h₁ s))
      (fun s hs ↦ by
        have hns : |-s| ≤ δ := by
          rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2, abs_of_nonpos hx0]
        have heq : -(w (Φ (0, h₂) (-s))).2 - -(w (Φ (0, h₁) (-s))).2 =
            -((w (Φ (0, h₂) (-s))).2 - (w (Φ (0, h₁) (-s))).2) := by ring
        change |-(w (Φ (0, h₂) (-s))).2 - -(w (Φ (0, h₁) (-s))).2| ≤
          K * |ψ h₂ (-s) - ψ h₁ (-s)|
        rw [heq, abs_neg]; exact hdiff_bd (-s) hns)
      (-x) ⟨neg_nonneg.mpr hx0, le_rfl⟩
    simpa [hψ_zero, abs_of_nonpos hx0] using hsc

private lemma reparametrize_upperFlow_arc {F : PlanarSwitchedField} {R b_min b_max x₁ x₂ h : ℝ}
    (hR : 0 < R) (hbmin : 0 < b_min) (hx₁₂ : x₁ < x₂)
    {K : ℝ≥0} (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hUuR : ContDiffOn ℝ 1 F.upperVec (ball (0 : ℝ × ℝ) R))
    (hR_p : ∀ z ∈ ball (0 : ℝ × ℝ) R, b_min ≤ F.pPlus z ∧ F.pPlus z ≤ b_max)
    (hbox : ∀ u ∈ Icc x₁ x₂,
      ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) u =
        (u, (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) u).2) ∧
      ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) u ∈ ball (0 : ℝ × ℝ) (R / 4))
    (hψ_pos : ∀ u ∈ Ioo x₁ x₂,
      0 < (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) u).2)
    (hψ_end : (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) x₂).2 = 0) :
    ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ,
      ContinuousOn γ (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, 0 < (γ t).2) ∧
      (∀ t ∈ Ico 0 T, HasDerivAt γ (F.upperVec (γ t)) t) ∧
      γ 0 = (x₁, (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) x₁).2) ∧
      γ T = (x₂, 0) ∧ (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
      (x₂ - x₁) / b_max ≤ T ∧ T ≤ (x₂ - x₁) / b_min := by
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let W : Set ℝ := (fun u ↦ Φ (0, h) u) ⁻¹' ball (0 : ℝ × ℝ) (R / 4)
  have hW_open : IsOpen W :=
    isOpen_ball.preimage (ODE.continuous_globalSolution_apply w hw_lip (0, h))
  have hW_sub : Icc x₁ x₂ ⊆ W := fun u hu ↦ (hbox u hu).2
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hW_open.mem_nhds (hW_sub (left_mem_Icc.mpr hx₁₂.le)))
  let x₀ := x₁ - ρ₁ / 2
  have hx₀_lt : x₀ < x₁ := by dsimp [x₀]; linarith
  have hJ_sub : Icc x₀ x₂ ⊆ W := fun u hu ↦ by
    rcases le_total x₁ u with h1u | hu1
    · exact hW_sub ⟨h1u, hu.2⟩
    · refine hρ₁_sub ?_
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt]
      exact ⟨by dsimp [x₀] at hu; linarith [hu.1], by linarith⟩
  let gτ : ℝ → ℝ := fun u ↦ F.pPlus (Φ (0, h) u)
  have hgτ_contW : ContinuousOn gτ W := fun u hu ↦
    ((hUuR.continuousOn.continuousAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) hu))).fst.comp
      (ODE.continuous_globalSolution_apply w hw_lip (0, h)).continuousAt).continuousWithinAt
  have hgτ_bdW : ∀ u ∈ W, b_min ≤ gτ u ∧ gτ u ≤ b_max := fun u hu ↦
    hR_p (Φ (0, h) u) (ball_subset_ball (by linarith) hu)
  have hgτ_invW : ContinuousOn (fun s ↦ (gτ s)⁻¹) W :=
    hgτ_contW.inv₀ fun s hs ↦ (lt_of_lt_of_le hbmin (hgτ_bdW s hs).1).ne'
  let τ : ℝ → ℝ := fun u ↦ ∫ s in x₁..u, (gτ s)⁻¹
  have hτ_deriv : ∀ u ∈ Icc x₀ x₂, HasDerivAt τ (gτ u)⁻¹ u := fun u hu ↦ by
    have hsub_uIcc : uIcc x₁ u ⊆ W := by
      refine Subset.trans ?_ hJ_sub
      rcases le_total x₁ u with h1u | hu1
      · rw [uIcc_of_le h1u]; exact Icc_subset_Icc hx₀_lt.le hu.2
      · rw [uIcc_of_ge hu1]; exact Icc_subset_Icc hu.1 hx₁₂.le
    exact intervalIntegral.integral_hasDerivAt_right
      ((hgτ_invW.mono hsub_uIcc).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter hW_open hgτ_invW u (hJ_sub hu))
      (hgτ_invW.continuousAt (hW_open.mem_nhds (hJ_sub hu)))
  have hτ_cont : ContinuousOn τ (Icc x₀ x₂) := fun u hu ↦
    (hτ_deriv u hu).continuousAt.continuousWithinAt
  have hτ_mono : StrictMonoOn τ (Icc x₀ x₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₀ x₂) hτ_cont fun u hu ↦ by
      have hu' := interior_Icc.subset hu
      rw [(hτ_deriv u (Ioo_subset_Icc_self hu')).deriv]
      exact inv_pos.mpr (lt_of_lt_of_le hbmin (hgτ_bdW u (hJ_sub (Ioo_subset_Icc_self hu'))).1)
  have hτ_0 : τ x₁ = 0 := intervalIntegral.integral_same
  let T_lo := τ x₀
  let T := τ x₂
  have hx₁_J : x₁ ∈ Icc x₀ x₂ := ⟨hx₀_lt.le, hx₁₂.le⟩
  have hT_lo_lt : T_lo < 0 := by
    rw [← hτ_0]; exact hτ_mono (left_mem_Icc.mpr (hx₀_lt.le.trans hx₁₂.le)) hx₁_J hx₀_lt
  have hT_pos : 0 < T := by
    rw [← hτ_0]; exact hτ_mono hx₁_J (right_mem_Icc.mpr (hx₀_lt.le.trans hx₁₂.le)) hx₁₂
  have hT_bd := intervalIntegral_inv_bounds hbmin
    (fun u hu ↦ hgτ_bdW u (hJ_sub ⟨hx₀_lt.le.trans hu.1, hu.2⟩))
    ((hgτ_contW.mono hJ_sub).mono (Icc_subset_Icc_left hx₀_lt.le)) hx₁₂.le
  let ξ := Function.invFunOn τ (Icc x₀ x₂)
  let γ : ℝ → ℝ × ℝ := fun t ↦ Φ (0, h) (ξ t)
  have him : τ '' Icc x₀ x₂ = Icc T_lo T := by
    simpa [T_lo, T] using ContinuousOn.image_Icc_of_monotoneOn (hx₀_lt.le.trans hx₁₂.le)
      hτ_cont hτ_mono.monotoneOn
  have hsurj : SurjOn τ (Icc x₀ x₂) (Icc T_lo T) := him.symm.subset
  have hmaps := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  have hξ_cont := continuousOn_invFunOn_Icc (hx₀_lt.trans hx₁₂) hτ_cont hτ_mono
  have hξ_0 : ξ 0 = x₁ := hτ_mono.injOn (hmaps ⟨hT_lo_lt.le, hT_pos.le⟩) hx₁_J
    ((hright ⟨hT_lo_lt.le, hT_pos.le⟩).trans hτ_0.symm)
  have hξ_T : ξ T = x₂ := hτ_mono.injOn (hmaps (right_mem_Icc.mpr (hT_lo_lt.le.trans hT_pos.le)))
    (right_mem_Icc.mpr (hx₀_lt.le.trans hx₁₂.le))
    (hright (right_mem_Icc.mpr (hT_lo_lt.le.trans hT_pos.le)))
  have hξ_Icc : MapsTo ξ (Icc 0 T) (Icc x₁ x₂) := fun t ht ↦ by
    have htJ : t ∈ Icc T_lo T := ⟨hT_lo_lt.le.trans ht.1, ht.2⟩
    have hle1 : x₁ ≤ ξ t := by
      by_contra hlt; push Not at hlt
      have := hτ_mono (hmaps htJ) hx₁_J hlt
      rw [hright htJ, hτ_0] at this; linarith [ht.1]
    exact ⟨hle1, (hmaps htJ).2⟩
  have hγ_inner : ∀ t ∈ Ico 0 T, HasDerivAt γ (F.upperVec (γ t)) t := fun t ht ↦ by
    have htJ : t ∈ Ioo T_lo T := ⟨hT_lo_lt.trans_le ht.1, ht.2⟩
    have hξt_mem := hmaps (Ioo_subset_Icc_self htJ)
    have hξ_deriv : HasDerivAt ξ (gτ (ξ t)) t := by
      have hgne : (gτ (ξ t))⁻¹ ≠ 0 :=
        (inv_pos.mpr (lt_of_lt_of_le hbmin (hgτ_bdW (ξ t) (hJ_sub hξt_mem)).1)).ne'
      simpa using HasDerivAt.of_local_left_inverse
        (hξ_cont.continuousAt (Icc_mem_nhds htJ.1 htJ.2)) (hτ_deriv (ξ t) hξt_mem) hgne
        (Filter.eventually_of_mem (Icc_mem_nhds htJ.1 htJ.2) fun s hs ↦ hright hs)
    have hΦ_deriv : HasDerivAt (fun u ↦ Φ (0, h) u)
        (upperSlopeField F (Φ (0, h) (ξ t))) (ξ t) :=
      (ODE.hasDerivAt_globalSolution w hw_lip (0, h) (ξ t)).congr_deriv
        (smoothBallExtension_eq_of_ball (v := upperSlopeField F) hR (hJ_sub hξt_mem))
    have hp_pos : 0 < F.pPlus (Φ (0, h) (ξ t)) :=
      lt_of_lt_of_le hbmin (hgτ_bdW (ξ t) (hJ_sub hξt_mem)).1
    refine (hΦ_deriv.scomp t hξ_deriv).congr_deriv ?_
    ext <;> simp [gτ, upperSlopeField, γ]
    field_simp [hp_pos.ne']
  refine ⟨T, hT_pos, γ, (ODE.continuous_globalSolution_apply w hw_lip (0, h)).continuousOn.comp
    (hξ_cont.mono (Icc_subset_Icc_left hT_lo_lt.le)) (fun _ _ ↦ mem_univ _),
    fun t ht ↦ hψ_pos (ξ t) ?_, hγ_inner, ?_, ?_,
    fun t ht ↦ ball_subset_ball (by linarith) (hbox (ξ t) (hξ_Icc ht)).2,
    fun t ht ↦ hUuR.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith)
      (hbox (ξ t) (hξ_Icc ht)).2)), hT_bd.1, hT_bd.2⟩
  · have hξ_mem := hξ_Icc (Ioo_subset_Icc_self ht)
    have hr := hright ⟨hT_lo_lt.le.trans ht.1.le, ht.2.le⟩
    change τ (ξ t) = t at hr
    refine ⟨lt_of_le_of_ne hξ_mem.1 fun hEq ↦ ?_, lt_of_le_of_ne hξ_mem.2 fun hEq ↦ ?_⟩
    · rw [← hEq, hτ_0] at hr; linarith [ht.1]
    · rw [hEq] at hr; change T = t at hr; linarith [ht.2]
  · change Φ (0, h) (ξ 0) = (x₁, (ODE.globalSolution w hw_lip (0, h) x₁).2)
    rw [hξ_0]; dsimp only [Φ, w]
    exact Prod.ext (congrArg Prod.fst (hbox x₁ (left_mem_Icc.mpr hx₁₂.le)).1) rfl
  · change Φ (0, h) (ξ T) = (x₂, 0)
    rw [hξ_T]
    exact (hbox x₂ (right_mem_Icc.mpr hx₁₂.le)).1.trans (Prod.ext rfl hψ_end)

private lemma upperFlow_lt_Y0_arc {F : PlanarSwitchedField}
    {R b_min b_max δ r₂ x₁ x₂ h : ℝ}
    (hR : 0 < R) (hbmin : 0 < b_min) (hr₂_delta : r₂ ≤ δ / 2)
    (hx₁_abs : |x₁| ≤ r₂) (hx₂_abs : |x₂| ≤ r₂) (hx₁₂ : x₁ < x₂)
    {K : ℝ≥0} (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hUuR : ContDiffOn ℝ 1 F.upperVec (ball (0 : ℝ × ℝ) R))
    (hR_p : ∀ z ∈ ball (0 : ℝ × ℝ) R, b_min ≤ F.pPlus z ∧ F.pPlus z ≤ b_max)
    (hΦ_in : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ →
      ODE.globalSolution (upperSlopeExt F R) hw_lip z t ∈ ball (0 : ℝ × ℝ) (R / 4))
    (hΦ_fst : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ →
      (ODE.globalSolution (upperSlopeExt F R) hw_lip z t).1 = z.1 + t)
    (hY₀_bd : ∀ x, |x| ≤ r₂ →
      |(ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2| ≤ δ / 4)
    (hψ_Y₀ : ∀ x, |x| ≤ δ →
      (ODE.globalSolution (upperSlopeExt F R) hw_lip
        (0, (ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2) x).2 = 0)
    (hψ_sep : ∀ h₁ h₂ x, |h₁| ≤ δ / 2 → |h₂| ≤ δ / 2 → h₁ < h₂ → |x| ≤ δ →
      (h₂ - h₁) * Real.exp (-K * |x|) ≤
        (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h₂) x).2 -
        (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h₁) x).2)
    (hh_bd : |h| ≤ δ / 4)
    (hψ_end2 : (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) x₂).2 = 0)
    (hY_lt : ∀ u ∈ Ioo x₁ x₂,
      (ODE.globalSolution (upperSlopeExt F R) hw_lip (u, 0) (-u)).2 < h) :
    ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ,
      ContinuousOn γ (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, 0 < (γ t).2) ∧
      (∀ t ∈ Ico 0 T, HasDerivAt γ (F.upperVec (γ t)) t) ∧
      γ 0 = (x₁, (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h) x₁).2) ∧
      γ T = (x₂, 0) ∧ (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
      (x₂ - x₁) / b_max ≤ T ∧ T ≤ (x₂ - x₁) / b_min := by
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let ψ : ℝ → ℝ → ℝ := fun c x ↦ (Φ (0, c) x).2
  let Y₀ : ℝ → ℝ := fun x ↦ (Φ (x, 0) (-x)).2
  have hδ_nn : 0 ≤ δ := by linarith [abs_nonneg h, hh_bd]
  have hzh : ‖((0 : ℝ), h)‖ ≤ δ := by
    simpa [Prod.norm_def] using hh_bd.trans (by linarith [hδ_nn])
  have hbox : ∀ u ∈ Icc x₁ x₂, Φ (0, h) u = (u, ψ h u) ∧
      Φ (0, h) u ∈ ball (0 : ℝ × ℝ) (R / 4) := fun u hu ↦ by
    have hu_abs : |u| ≤ r₂ := abs_le.mpr ⟨(abs_le.mp hx₁_abs).1.trans hu.1,
      hu.2.trans (abs_le.mp hx₂_abs).2⟩
    refine ⟨Prod.ext (by simpa using hΦ_fst (0, h) hzh u (hu_abs.trans (by linarith [hδ_nn]))) rfl,
      hΦ_in (0, h) hzh u (hu_abs.trans (by linarith [hδ_nn]))⟩
  have hψ_pos_in : ∀ u ∈ Ioo x₁ x₂, 0 < ψ h u := fun u hu ↦ by
    have hu_abs : |u| ≤ r₂ := abs_le.mpr ⟨(abs_le.mp hx₁_abs).1.trans hu.1.le,
      hu.2.le.trans (abs_le.mp hx₂_abs).2⟩
    have hYu_lt : Y₀ u < h := hY_lt u hu
    have hsep := hψ_sep (Y₀ u) h u ((hY₀_bd u hu_abs).trans (by linarith [hδ_nn]))
      (hh_bd.trans (by linarith [hδ_nn])) hYu_lt (hu_abs.trans (by linarith [hδ_nn]))
    have hψu : ψ (Y₀ u) u = 0 := hψ_Y₀ u (hu_abs.trans (by linarith [hδ_nn]))
    dsimp only [ψ, Y₀, Φ, w] at hψu hsep ⊢
    rw [hψu, sub_zero] at hsep
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hYu_lt) (Real.exp_pos _)) hsep
  exact reparametrize_upperFlow_arc hR hbmin hx₁₂ hw_lip hUuR hR_p hbox hψ_pos_in hψ_end2

private lemma upperFlow_strong_Y0_limit {F : PlanarSwitchedField} {R r₂ : ℝ}
    (hR : 0 < R) (hr₂_pos : 0 < r₂)
    {K : ℝ≥0} (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hUuR : ContDiffOn ℝ 1 F.upperVec (ball (0 : ℝ × ℝ) R))
    (hΦ_cd1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
      ODE.globalSolution (upperSlopeExt F R) hw_lip p.1 p.2))
    (hdψ_rel : ∀ x ∈ Ioo (-r₂) r₂,
      fderiv ℝ (fun p : ℝ × ℝ ↦
        (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, p.1) p.2).2)
        ((ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2, x) (1, 0) *
      deriv (fun t ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (t, 0) (-t)).2) x +
      (F.qPlus (x, 0) / F.pPlus (x, 0)) = 0)
    (hFf : IsForwardSewedFocus F) :
    Tendsto (fun x ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2 / x ^ 2)
      (𝓝[≠] 0) (𝓝 (-deriv (fun x ↦ F.qPlus (x, 0)) 0 / (2 * F.pPlus (0, 0)))) := by
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ (Φ (0, p.1) p.2).2
  let Y₀ : ℝ → ℝ := fun x ↦ (Φ (x, 0) (-x)).2
  let dψh : ℝ → ℝ := fun x ↦ fderiv ℝ Ψ (Y₀ x, x) (1, 0)
  have hΨ_cd1 : ContDiff ℝ 1 Ψ :=
    (hΦ_cd1.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).snd
  have hY₀_cd1 : ContDiff ℝ 1 Y₀ :=
    (hΦ_cd1.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_neg)).snd
  have hY₀_zero : Y₀ 0 = 0 := by simp [Y₀, Φ]
  have hdψh_cont : Continuous dψh :=
    ((hΨ_cd1.continuous_fderiv one_ne_zero).comp
      (hY₀_cd1.continuous.prodMk continuous_id)).clm_apply continuous_const
  have hdψh_zero : dψh 0 = 1 := by
    have harg : HasDerivAt (fun h : ℝ ↦ (h, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have hd1 : HasDerivAt (fun h : ℝ ↦ Ψ (h, 0)) (dψh 0) 0 := by
      have hc := (hΨ_cd1.differentiable one_ne_zero (0, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
        (f := fun h : ℝ ↦ (h, (0 : ℝ))) 0 harg
      rwa [show fderiv ℝ Ψ (0, (0 : ℝ)) (1, 0) = dψh 0 by dsimp only [dψh]; rw [hY₀_zero]] at hc
    have hd2 : HasDerivAt (fun h : ℝ ↦ Ψ (h, 0)) 1 0 := by
      have heq : (fun h : ℝ ↦ Ψ (h, 0)) = id := funext fun h ↦ by simp [Ψ, Φ]
      rw [heq]; exact hasDerivAt_id 0
    exact hd1.unique hd2
  have hU0 : ContDiffAt ℝ 1 F.upperVec (0, 0) :=
    hUuR.contDiffAt (ball_mem_nhds (0 : ℝ × ℝ) hR)
  have harg0 : ContDiffAt ℝ 1 (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hq_diff0 : DifferentiableAt ℝ (fun x ↦ F.qPlus (x, 0)) 0 :=
    DifferentiableAt.comp (0 : ℝ)
      ((hU0.differentiableAt one_ne_zero).snd :
        DifferentiableAt ℝ (fun z ↦ F.qPlus z) ((fun x : ℝ ↦ (x, (0 : ℝ))) 0))
      (harg0.differentiableAt one_ne_zero)
  have hq_slope : Tendsto (fun x : ℝ ↦ F.qPlus (x, 0) / x) (𝓝[≠] 0)
      (𝓝 (deriv (fun x ↦ F.qPlus (x, 0)) 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hq_diff0.hasDerivAt).congr fun x ↦ ?_
    simp [slope_def_field, hFf.2.2.1]
  have hdψh_lim : Tendsto dψh (𝓝[≠] 0) (𝓝 1) :=
    (hdψh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp [hdψh_zero])
  have hp_diff0 : DifferentiableAt ℝ (fun x ↦ F.pPlus (x, 0)) 0 :=
    DifferentiableAt.comp (0 : ℝ)
      ((hU0.differentiableAt one_ne_zero).fst :
        DifferentiableAt ℝ (fun z ↦ F.pPlus z) ((fun x : ℝ ↦ (x, (0 : ℝ))) 0))
      (harg0.differentiableAt one_ne_zero)
  have hp_lim : Tendsto (fun x : ℝ ↦ F.pPlus (x, 0)) (𝓝[≠] 0) (𝓝 (F.pPlus (0, 0))) :=
    hp_diff0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg_q_lim : Tendsto
      (fun x : ℝ ↦ -(F.qPlus (x, 0) / x) / (F.pPlus (x, 0) * dψh x))
      (𝓝[≠] 0) (𝓝 (-deriv (fun x ↦ F.qPlus (x, 0)) 0 / (F.pPlus (0, 0) * 1))) :=
    (hq_slope.neg.div (hp_lim.mul hdψh_lim) (by positivity [hFf.1])).congr fun _ ↦ rfl
  have hlim_deriv : Tendsto (fun x : ℝ ↦ deriv Y₀ x / (2 * x)) (𝓝[≠] 0)
      (𝓝 (-deriv (fun x ↦ F.qPlus (x, 0)) 0 / (2 * F.pPlus (0, 0)))) := by
    have hhalf := hneg_q_lim.div_const 2
    rw [show (-deriv (fun x ↦ F.qPlus (x, 0)) 0 / (F.pPlus (0, 0) * 1)) / 2 =
      -deriv (fun x ↦ F.qPlus (x, 0)) 0 / (2 * F.pPlus (0, 0)) by ring] at hhalf
    refine hhalf.congr' ?_
    filter_upwards [hdψh_lim.eventually (isOpen_ne.mem_nhds one_ne_zero),
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr₂_pos) hr₂_pos),
      self_mem_nhdsWithin] with x hdx hx_oo hxne
    have hxne' : x ≠ 0 := mem_compl_singleton_iff.mp hxne
    have hrel := hdψ_rel x hx_oo
    have hdY : deriv Y₀ x = -(F.qPlus (x, 0) / F.pPlus (x, 0)) / dψh x :=
      eq_div_of_mul_eq hdx (by linarith)
    rw [hdY]; field_simp [hxne', hdx]
  exact tendsto_div_sq_of_deriv hY₀_cd1.continuous hY₀_zero
    (fun x ↦ (hY₀_cd1.differentiable one_ne_zero x).hasDerivAt) hlim_deriv

private lemma exists_upperY0_monotone_box {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    {R b_min : ℝ} (hR_pos : 0 < R) (hbmin_pos : 0 < b_min) {K : ℝ≥0}
    (hw_lip : LipschitzWith K (upperSlopeExt F R))
    (hR_p : ∀ z ∈ ball (0 : ℝ × ℝ) R, b_min ≤ F.pPlus z ∧ F.pPlus z ≤ 2 * F.pPlus (0, 0))
    (hR_q : ∀ x : ℝ, |x| < R → x ≠ 0 → x * F.qPlus (x, 0) < 0)
    (hΦ_cd : ContDiff ℝ m (fun p : (ℝ × ℝ) × ℝ ↦
      ODE.globalSolution (upperSlopeExt F R) hw_lip p.1 p.2))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ R / 8)
    (hΦ_in : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ →
      ODE.globalSolution (upperSlopeExt F R) hw_lip z t ∈ ball (0 : ℝ × ℝ) (R / 4))
    (hΦ_fst : ∀ z : ℝ × ℝ, ‖z‖ ≤ δ → ∀ t, |t| ≤ δ →
      (ODE.globalSolution (upperSlopeExt F R) hw_lip z t).1 = z.1 + t) :
    ∃ (r₂ : ℝ), 0 < r₂ ∧ r₂ ≤ δ / 2 ∧ r₂ < R ∧
      (∀ x, |x| ≤ r₂ → |(ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2| ≤ δ / 4) ∧
      (∀ x, |x| ≤ δ → (ODE.globalSolution (upperSlopeExt F R) hw_lip
        (0, (ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2) x).2 = 0) ∧
      StrictAntiOn (fun x ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2)
        (Icc (-r₂) 0) ∧
      StrictMonoOn (fun x ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2)
        (Icc 0 r₂) ∧
      0 < (ODE.globalSolution (upperSlopeExt F R) hw_lip (r₂, 0) (-r₂)).2 ∧
      0 < (ODE.globalSolution (upperSlopeExt F R) hw_lip (-r₂, 0) (-(-r₂))).2 ∧
      (∀ x ∈ Ioo (-r₂) r₂, x ≠ 0 →
        deriv (fun t ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (t, 0) (-t)).2) x ≠ 0) ∧
      (∀ x ∈ Ioo (-r₂) r₂,
        fderiv ℝ (fun p : ℝ × ℝ ↦
          (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, p.1) p.2).2)
          ((ODE.globalSolution (upperSlopeExt F R) hw_lip (x, 0) (-x)).2, x) (1, 0) *
        deriv (fun t ↦ (ODE.globalSolution (upperSlopeExt F R) hw_lip (t, 0) (-t)).2) x +
        (F.qPlus (x, 0) / F.pPlus (x, 0)) = 0) := by
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let ψ : ℝ → ℝ → ℝ := fun h x ↦ (Φ (0, h) x).2
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 p.2
  let Y₀ : ℝ → ℝ := fun x ↦ (Φ (x, 0) (-x)).2
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hΦ_cd1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ Φ p.1 p.2) := hΦ_cd.of_le hm1
  have hY₀_cd1 : ContDiff ℝ 1 Y₀ :=
    (hΦ_cd1.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_neg)).snd
  have hY₀_zero : Y₀ 0 = 0 := by simp [Y₀, Φ]
  have hψ_cd1 : ContDiff ℝ 1 Ψ :=
    (hΦ_cd1.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).snd
  have hψ_Y₀ : ∀ x, |x| ≤ δ → ψ (Y₀ x) x = 0 := fun x hx ↦ by
    have hzx : ‖(x, (0 : ℝ))‖ ≤ δ := by simpa [Prod.norm_def] using hx
    have hf1 : Φ (x, 0) (-x) = (0, Y₀ x) :=
      Prod.ext (by simpa [Φ, w] using hΦ_fst (x, 0) hzx (-x) (by simpa [abs_neg] using hx)) rfl
    have hflow : (x, 0) = Φ (Φ (x, 0) (-x)) x := by
      simpa [Φ, w, neg_add_cancel, ODE.globalSolution_zero] using
        ODE.globalSolution_add w hw_lip (x, 0) (-x) x
    rw [hf1] at hflow
    exact (congrArg Prod.snd hflow).symm
  have hY₀_mem : ∀ᶠ x in 𝓝 (0 : ℝ), |Y₀ x| ≤ δ / 4 :=
    hY₀_cd1.continuous.continuousAt.abs.eventually
      (Iic_mem_nhds (by simpa [hY₀_zero] using (by positivity : (0 : ℝ) < δ / 4)))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hY₀_mem.and (ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)))
  let r₀ := min (r₁ / 2) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_delta : r₀ ≤ δ / 2 := min_le_right _ _
  have hr₀_R : r₀ < R := hr₀_delta.trans_lt (by linarith)
  have hY₀_bd : ∀ x, |x| ≤ r₀ → |Y₀ x| ≤ δ / 4 := fun x hx ↦ (hr₁_sub (by
    rw [mem_ball_zero_iff]; exact hx.trans_lt (by linarith [min_le_left (r₁ / 2) (δ / 2)]))).1
  have hψ_sep := upperFlow_psi_sep hw_lip hΦ_fst
  have hΨ_diff : Differentiable ℝ Ψ := hψ_cd1.differentiable one_ne_zero
  have hY₀_diff : Differentiable ℝ Y₀ := hY₀_cd1.differentiable one_ne_zero
  let dψh : ℝ → ℝ := fun x ↦ fderiv ℝ Ψ (Y₀ x, x) (1, 0)
  let dψx : ℝ → ℝ := fun x ↦ fderiv ℝ Ψ (Y₀ x, x) (0, 1)
  have hdψ_rel : ∀ x ∈ Ioo (-r₀) r₀, dψh x * deriv Y₀ x + dψx x = 0 := fun x hx ↦ by
    have harg : HasDerivAt (fun t ↦ (Y₀ t, t)) (deriv Y₀ x, 1) x :=
      (hY₀_diff x).hasDerivAt.prodMk (hasDerivAt_id x)
    have hcomp := (hΨ_diff (Y₀ x, x)).hasFDerivAt.comp_hasDerivAt
      (f := fun t ↦ (Y₀ t, t)) x harg
    have hev : (fun t ↦ Ψ (Y₀ t, t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact hψ_Y₀ t (abs_lt.mpr ⟨by linarith [ht.1, hr₀_delta],
        by linarith [ht.2, hr₀_delta]⟩).le
    have hd0 : fderiv ℝ Ψ (Y₀ x, x) (deriv Y₀ x, 1) = 0 := by
      rw [← hcomp.deriv]; change deriv (fun t ↦ Ψ (Y₀ t, t)) x = 0; rw [hev.deriv_eq]; simp
    have hlin : (deriv Y₀ x, (1 : ℝ)) =
        deriv Y₀ x • ((1 : ℝ), 0) + (1 : ℝ) • (0, (1 : ℝ)) := by ext <;> simp
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul] at hd0
    rw [mul_comm (deriv Y₀ x)] at hd0
    dsimp only [dψh, dψx]; linarith [hd0]
  have hdψx_eq : ∀ x, |x| ≤ r₀ → dψx x = F.qPlus (x, 0) / F.pPlus (x, 0) := fun x hx ↦ by
    have hz : ‖((0 : ℝ), Y₀ x)‖ ≤ δ := by
      simpa [Prod.norm_def] using (hY₀_bd x hx).trans (by linarith)
    have hmem := hΦ_in (0, Y₀ x) hz x (hx.trans (by linarith))
    have hpt : Φ (0, Y₀ x) x = (x, 0) := Prod.ext
      (by simpa [Φ, w] using hΦ_fst (0, Y₀ x) hz x (hx.trans (by linarith)))
      (hψ_Y₀ x (hx.trans (by linarith)))
    have harg : HasDerivAt (fun s ↦ (Y₀ x, s)) (0, 1) x :=
      (hasDerivAt_const x (Y₀ x)).prodMk (hasDerivAt_id x)
    have hd1 : HasDerivAt (fun s ↦ Ψ (Y₀ x, s)) (dψx x) x :=
      (hΨ_diff (Y₀ x, x)).hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (Y₀ x, s)) x harg
    have hd2 : HasDerivAt (fun s ↦ Ψ (Y₀ x, s)) (w (Φ (0, Y₀ x) x)).2 x :=
      (ODE.hasDerivAt_globalSolution w hw_lip (0, Y₀ x) x).snd
    have hwv := congrArg Prod.snd (smoothBallExtension_eq_of_ball (v := upperSlopeField F)
      hR_pos hmem)
    have hweq : (w (Φ (0, Y₀ x) x)).2 = F.qPlus (x, 0) / F.pPlus (x, 0) := by
      change (upperSlopeExt F R (Φ (0, Y₀ x) x)).2 = _
      dsimp only [upperSlopeExt]; rw [hwv]
      change (upperSlopeField F (Φ (0, Y₀ x) x)).2 = _; rw [hpt]; rfl
    exact (hd1.unique hd2).trans hweq
  have hdψh_pos : ∀ x, |x| ≤ r₀ → Real.exp (-K * |x|) ≤ dψh x := fun x hx ↦ by
    have harg : HasDerivAt (fun h ↦ (h, x)) (1, 0) (Y₀ x) :=
      (hasDerivAt_id (Y₀ x)).prodMk (hasDerivAt_const (Y₀ x) x)
    have hd1 : HasDerivAt (fun h ↦ Ψ (h, x)) (dψh x) (Y₀ x) :=
      (hΨ_diff (Y₀ x, x)).hasFDerivAt.comp_hasDerivAt (f := fun h ↦ (h, x)) (Y₀ x) harg
    have hslope : Tendsto (fun h ↦ (h - Y₀ x)⁻¹ • (ψ h x - ψ (Y₀ x) x))
        (𝓝[>] (Y₀ x)) (𝓝 (dψh x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left (nhdsWithin_mono _ fun _ h ↦ h.ne')
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [abs_le.mp (hY₀_bd x hx)] : Y₀ x < δ / 2)]
      with h hh
    have hh_abs : |h| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hh.1, abs_le.mp (hY₀_bd x hx)], hh.2.le⟩
    have hsep := hψ_sep (Y₀ x) h x ((hY₀_bd x hx).trans (by linarith)) hh_abs hh.1
      (hx.trans (by linarith))
    rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hh.1)]
    dsimp only [ψ, Φ, w] at hsep ⊢; linarith
  have hdY₀_sign : ∀ x ∈ Ioo (-r₀) r₀, x ≠ 0 → 0 < x * deriv Y₀ x := fun x hx hne ↦ by
    have hax : |x| ≤ r₀ := (abs_lt.mpr hx).le
    have haxR : |x| < R := (abs_lt.mpr hx).trans hr₀_R
    have hp_pos : 0 < F.pPlus (x, 0) := lt_of_lt_of_le hbmin_pos (hR_p (x, 0)
      (by simpa [mem_ball_zero_iff, Prod.norm_def, hR_pos] using haxR)).1
    have hdx : x * dψx x < 0 := by
      rw [hdψx_eq x hax, mul_div_assoc']; exact div_neg_of_neg_of_pos (hR_q x haxR hne) hp_pos
    have hrel := congrArg (x * ·) (hdψ_rel x hx)
    have hmul : dψh x * (x * deriv Y₀ x) = -(x * dψx x) := by linarith [hrel]
    exact pos_of_mul_pos_right (by linarith [hmul, hdx]) (lt_of_lt_of_le (Real.exp_pos _)
      (hdψh_pos x hax)).le
  let r₂ := r₀ / 2
  have hr₂_eq : r₂ = r₀ / 2 := rfl
  have hr₂_pos : 0 < r₂ := half_pos hr₀_pos
  have hr₂_lt : r₂ < r₀ := by linarith [hr₂_eq, hr₀_pos]
  have hY₀_mono : StrictMonoOn Y₀ (Icc 0 r₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r₂) hY₀_diff.continuous.continuousOn fun x hx ↦ by
      have hx' := interior_Icc.subset hx
      exact pos_of_mul_pos_right (hdY₀_sign x ⟨by linarith [hx'.1, hr₀_pos],
        hx'.2.trans hr₂_lt⟩ hx'.1.ne') hx'.1.le
  have hY₀_anti : StrictAntiOn Y₀ (Icc (-r₂) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-r₂) 0) hY₀_diff.continuous.continuousOn fun x hx ↦ by
      have hx' := interior_Icc.subset hx
      exact neg_of_mul_pos_right (hdY₀_sign x ⟨by linarith [hx'.1, hr₂_lt],
        hx'.2.trans hr₀_pos⟩ hx'.2.ne) hx'.2.le
  have hYr_pos : 0 < Y₀ r₂ := by
    simpa [hY₀_zero] using hY₀_mono (left_mem_Icc.mpr hr₂_pos.le)
      (right_mem_Icc.mpr hr₂_pos.le) hr₂_pos
  have hYl_pos : 0 < Y₀ (-r₂) := by
    simpa [hY₀_zero] using hY₀_anti (left_mem_Icc.mpr (neg_nonpos.mpr hr₂_pos.le))
      (right_mem_Icc.mpr (neg_nonpos.mpr hr₂_pos.le)) (neg_lt_zero.mpr hr₂_pos)
  refine ⟨r₂, hr₂_pos, by linarith [hr₂_eq, hr₀_delta], hr₂_lt.trans hr₀_R,
    fun x hx ↦ hY₀_bd x (hx.trans hr₂_lt.le), hψ_Y₀, hY₀_anti, hY₀_mono,
    hYr_pos, hYl_pos, fun x hx hne ↦ ?_, fun x hx ↦ ?_⟩
  · have hsign := hdY₀_sign x ⟨by linarith [hx.1, hr₂_lt], hx.2.trans hr₂_lt⟩ hne
    intro h0; rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  · have hx' : x ∈ Ioo (-r₀) r₀ := ⟨by linarith [hx.1, hr₂_lt], hx.2.trans hr₂_lt⟩
    rw [← hdψx_eq x (abs_lt.mpr hx').le]; exact hdψ_rel x hx'

/-- For any `1 ≤ m ≤ ∞`, `C^m_*` forward sewed focus `F`, and target radius `R₀ > 0`, constructs
a local box `(a₀, b₀)` around `0` (`-R < a₀ < 0 < b₀ < R ≤ R₀`) together with a `C^m` level-set
function `Y₀` (`Y₀ 0 = 0`, strictly decreasing on `[a₀, 0]`, strictly increasing on `[0, b₀]`) such
that `σ⁺` swaps `(a₀, 0)` and `(0, b₀)`, preserves `Y₀`, is realized by `C¹`-regular upper crossing
arcs inside `ball 0 R` with explicit traversal-time bounds, and satisfies `Y₀(x) / x² → -Q⁺_x(0, 0)
/ (2 P⁺(0, 0))` when `Q⁺_x(0, 0) < 0`. -/
theorem exists_upperReturnY0_box {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    (hFm : IsCkStarNearOrigin m F) (hFf : IsForwardSewedFocus F) (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ (Y₀ : ℝ → ℝ) (a₀ b₀ R : ℝ),
      0 < R ∧ R ≤ R₀ ∧ a₀ < 0 ∧ 0 < b₀ ∧ -R < a₀ ∧ b₀ < R ∧
      ContDiff ℝ m Y₀ ∧ Y₀ 0 = 0 ∧
      StrictAntiOn Y₀ (Icc a₀ 0) ∧ StrictMonoOn Y₀ (Icc 0 b₀) ∧
      (∀ x ∈ Icc a₀ b₀, Y₀ (upperReturnMap F x) = Y₀ x) ∧
      (∀ x ∈ Icc a₀ b₀, upperReturnMap F (upperReturnMap F x) = x) ∧
      MapsTo (upperReturnMap F) (Ioo a₀ 0) (Ioo 0 b₀) ∧
      MapsTo (upperReturnMap F) (Ioo 0 b₀) (Ioo a₀ 0) ∧
      (∀ x ∈ Ioo a₀ 0, ∃ T > 0, ∃ γ, IsUpperOrbitArc F 0 T γ ∧
        γ 0 = (x, 0) ∧ γ T = (upperReturnMap F x, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
        (upperReturnMap F x - x) / (2 * F.pPlus (0, 0)) ≤ T ∧
        T ≤ (upperReturnMap F x - x) / (F.pPlus (0, 0) / 2)) ∧
      (∀ x ∈ Ioo a₀ b₀, x ≠ 0 → deriv Y₀ x ≠ 0) ∧
      (IsForwardSewedFocusStrong F →
        Tendsto (fun x ↦ Y₀ x / x ^ 2) (𝓝[≠] 0)
          (𝓝 (-deriv (fun x ↦ F.qPlus (x, 0)) 0 / (2 * F.pPlus (0, 0))))) := by
  obtain ⟨R, b_min, b_max, K, hR_pos, hR_le, hbmin_pos, hbmin_eq, hbmax_eq, hw_cd, hw_lip,
    hUuR, hR_p, hR_q⟩ := exists_upperFlow_setup hm hFm hFf R₀ hR₀
  obtain ⟨hΦ_cd, δ, hδ_pos, hδ_le, hΦ_in, hΦ_fst⟩ := upperFlow_box_coords hm hR_pos hw_lip hw_cd
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hΦ_cd1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
      ODE.globalSolution (upperSlopeExt F R) hw_lip p.1 p.2) := hΦ_cd.of_le hm1
  obtain ⟨r₂, hr₂_pos, hr₂_delta, hr₂_R, hY₀_bd, hψ_Y₀, hY₀_anti, hY₀_mono,
    hYr_pos, hYl_pos, hdne_r2, hdψ_rel⟩ := exists_upperY0_monotone_box hm hR_pos hbmin_pos
      hw_lip (fun z hz ↦ by simpa [hbmax_eq] using hR_p z hz) hR_q hΦ_cd hδ_pos hδ_le
      hΦ_in hΦ_fst
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let Y₀ : ℝ → ℝ := fun x ↦ (Φ (x, 0) (-x)).2
  have hY₀_cd : ContDiff ℝ m Y₀ :=
    (hΦ_cd.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_neg)).snd
  have hY₀_zero : Y₀ 0 = 0 := by simp [Y₀, Φ]
  have hψ_sep := upperFlow_psi_sep hw_lip hΦ_fst
  let h₁ := min (Y₀ (-r₂)) (Y₀ r₂)
  have hh₁_pos : 0 < h₁ := lt_min hYl_pos hYr_pos
  obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := intermediate_value_Icc hr₂_pos.le
    (hY₀_cd.of_le hm1).continuous.continuousOn
    (by rw [hY₀_zero]; exact ⟨hh₁_pos.le, min_le_right _ _⟩)
  have hb₀_pos : 0 < b₀ := lt_of_le_of_ne hb₀_mem.1 fun h0 ↦ by
    rw [← h0, hY₀_zero] at hb₀_eq; linarith
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr hr₂_pos.le)
    (hY₀_cd.of_le hm1).continuous.continuousOn
    (by rw [hY₀_zero]; exact ⟨hh₁_pos.le, min_le_left _ _⟩)
  have ha₀_neg : a₀ < 0 := lt_of_le_of_ne ha₀_mem.2 fun h0 ↦ by
    rw [h0, hY₀_zero] at ha₀_eq; linarith
  have hY₀_anti_a : StrictAntiOn Y₀ (Icc a₀ 0) := hY₀_anti.mono (Icc_subset_Icc ha₀_mem.1 le_rfl)
  have hY₀_mono_b : StrictMonoOn Y₀ (Icc 0 b₀) := hY₀_mono.mono (Icc_subset_Icc le_rfl hb₀_mem.2)
  have him_a : Y₀ '' Icc a₀ 0 = Icc 0 h₁ := by
    simpa [hY₀_zero, ha₀_eq] using ContinuousOn.image_Icc_of_antitoneOn ha₀_neg.le
      (hY₀_cd.of_le hm1).continuous.continuousOn hY₀_anti_a.antitoneOn
  have him_b : Y₀ '' Icc 0 b₀ = Icc 0 h₁ := by
    simpa [hY₀_zero, hb₀_eq] using ContinuousOn.image_Icc_of_monotoneOn hb₀_pos.le
      (hY₀_cd.of_le hm1).continuous.continuousOn hY₀_mono_b.monotoneOn
  have harc_pair : ∀ x₁ x₂, x₁ ∈ Ico a₀ 0 → x₂ ∈ Ioc 0 b₀ → Y₀ x₁ = Y₀ x₂ →
      ∃ T > 0, ∃ γ, IsUpperOrbitArc F 0 T γ ∧ γ 0 = (x₁, 0) ∧ γ T = (x₂, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
        (x₂ - x₁) / b_max ≤ T ∧ T ≤ (x₂ - x₁) / b_min := fun x₁ x₂ hx₁ hx₂ heqY ↦ by
    have hx₁_abs : |x₁| ≤ r₂ :=
      abs_le.mpr ⟨ha₀_mem.1.trans hx₁.1, by linarith [hx₁.2, hr₂_pos]⟩
    have hx₂_abs : |x₂| ≤ r₂ :=
      abs_le.mpr ⟨by linarith [hx₂.1, hr₂_pos], hx₂.2.trans hb₀_mem.2⟩
    have hψ_end2 : (Φ (0, Y₀ x₁) x₂).2 = 0 := by
      dsimp only [Y₀] at heqY ⊢; rw [heqY]
      exact hψ_Y₀ x₂ (hx₂_abs.trans (hr₂_delta.trans (by linarith)))
    obtain ⟨T, hT, γ, hc, hp, hd, hg0, hgT, hball, hsm, hbd1, hbd2⟩ :=
      upperFlow_lt_Y0_arc hR_pos hbmin_pos hr₂_delta hx₁_abs hx₂_abs (hx₁.2.trans hx₂.1) hw_lip
        (hUuR.of_le hm1) hR_p hΦ_in hΦ_fst hY₀_bd hψ_Y₀ hψ_sep
        (hY₀_bd x₁ hx₁_abs) hψ_end2 fun u hu ↦ by
      rcases le_or_gt u 0 with hu0 | hu0
      · exact hY₀_anti_a ⟨hx₁.1, hx₁.2.le⟩ ⟨(hx₁.1.trans_lt hu.1).le, hu0⟩ hu.1
      · exact (hY₀_mono_b ⟨hu0.le, (hu.2.trans_le hx₂.2).le⟩ ⟨hx₂.1.le, hx₂.2⟩ hu.2).trans_eq
          heqY.symm
    have hg0' : γ 0 = (x₁, 0) :=
      hg0.trans (Prod.ext rfl (hψ_Y₀ x₁ (hx₁_abs.trans (hr₂_delta.trans (by linarith)))))
    refine ⟨T, hT, γ, ⟨hT, hc, fun t ht ↦ ⟨hp t ht, hd t (Ioo_subset_Ico_self ht)⟩,
      by simp [hg0'], by simp [hgT]⟩, hg0', hgT, hball, hsm, hbd1, hbd2⟩
  have hpair_left : ∀ x ∈ Ico a₀ 0, ∃ x₂ ∈ Ioc 0 b₀, Y₀ x = Y₀ x₂ := fun x hx ↦ by
    have hYx : Y₀ x ∈ Y₀ '' Icc 0 b₀ := by
      rw [him_b, ← him_a]; exact mem_image_of_mem Y₀ ⟨hx.1, hx.2.le⟩
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := hYx
    have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂.1 fun h0 ↦ by
      have hYx_pos := hY₀_anti_a ⟨hx.1, hx.2.le⟩ ⟨ha₀_neg.le, le_rfl⟩ hx.2
      change Y₀ 0 < Y₀ x at hYx_pos
      rw [← h0, hY₀_zero] at hx₂_eq; linarith [hYx_pos, hY₀_zero, hx₂_eq]
    exact ⟨x₂, ⟨hx₂_pos, hx₂.2⟩, hx₂_eq.symm⟩
  have hpair_right : ∀ x ∈ Ioc 0 b₀, ∃ x₁ ∈ Ico a₀ 0, Y₀ x₁ = Y₀ x := fun x hx ↦ by
    have hYx : Y₀ x ∈ Y₀ '' Icc a₀ 0 := by
      rw [him_a, ← him_b]; exact mem_image_of_mem Y₀ ⟨hx.1.le, hx.2⟩
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := hYx
    have hx₁_neg : x₁ < 0 := lt_of_le_of_ne hx₁.2 fun h0 ↦ by
      have hYx_pos := hY₀_mono_b ⟨le_rfl, hb₀_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
      change Y₀ 0 < Y₀ x at hYx_pos
      rw [h0, hY₀_zero] at hx₁_eq; linarith [hYx_pos, hY₀_zero, hx₁_eq]
    exact ⟨x₁, ⟨hx₁.1, hx₁_neg⟩, hx₁_eq⟩
  have hconn : ∀ x₁ x₂, x₁ ∈ Ico a₀ 0 → x₂ ∈ Ioc 0 b₀ → Y₀ x₁ = Y₀ x₂ →
      upperReturnMap F x₁ = x₂ ∧ upperReturnMap F x₂ = x₁ := fun x₁ x₂ hx₁ hx₂ heq ↦ by
    obtain ⟨_, _, γ, hγ, hg0, hgT, _, hsm, _, _⟩ := harc_pair x₁ x₂ hx₁ hx₂ heq
    exact upperReturnMap_eq_of_connects hx₁.2 hx₂.1 ⟨0, _, γ, hγ, hsm, hg0, hgT⟩
  refine ⟨Y₀, a₀, b₀, R, hR_pos, hR_le, ha₀_neg, hb₀_pos, by linarith [ha₀_mem.1],
    by linarith [hb₀_mem.2], hY₀_cd, hY₀_zero, hY₀_anti_a, hY₀_mono_b, ?_, ?_, ?_, ?_, ?_,
    ?_, fun _ ↦ upperFlow_strong_Y0_limit hR_pos hr₂_pos hw_lip (hUuR.of_le hm1) hΦ_cd1
      hdψ_rel hFf⟩
  · intro x hx
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · obtain ⟨x₂, hx₂, heq⟩ := hpair_left x ⟨hx.1, hxn⟩
      rw [(hconn x x₂ ⟨hx.1, hxn⟩ hx₂ heq).1, heq]
    · simp [hY₀_zero]
    · obtain ⟨x₁, hx₁, heq⟩ := hpair_right x ⟨hxp, hx.2⟩
      rw [(hconn x₁ x hx₁ ⟨hxp, hx.2⟩ heq).2, heq]
  · intro x hx
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · obtain ⟨x₂, hx₂, heq⟩ := hpair_left x ⟨hx.1, hxn⟩
      obtain ⟨e1, e2⟩ := hconn x x₂ ⟨hx.1, hxn⟩ hx₂ heq; rw [e1, e2]
    · simp
    · obtain ⟨x₁, hx₁, heq⟩ := hpair_right x ⟨hxp, hx.2⟩
      obtain ⟨e1, e2⟩ := hconn x₁ x hx₁ ⟨hxp, hx.2⟩ heq; rw [e2, e1]
  · intro x hx
    obtain ⟨x₂, hx₂, heq⟩ := hpair_left x ⟨hx.1.le, hx.2⟩
    have hx₂_lt : x₂ < b₀ := lt_of_le_of_ne hx₂.2 fun hEq ↦ by
      rw [hEq, hb₀_eq, ← ha₀_eq] at heq
      have := hY₀_anti_a.injOn ⟨le_rfl, ha₀_neg.le⟩ ⟨hx.1.le, hx.2.le⟩ heq.symm
      linarith [hx.1]
    rw [(hconn x x₂ ⟨hx.1.le, hx.2⟩ hx₂ heq).1]; exact ⟨hx₂.1, hx₂_lt⟩
  · intro x hx
    obtain ⟨x₁, hx₁, heq⟩ := hpair_right x ⟨hx.1, hx.2.le⟩
    have hx₁_gt : a₀ < x₁ := lt_of_le_of_ne hx₁.1 fun hEq ↦ by
      rw [← hEq, ha₀_eq, ← hb₀_eq] at heq
      have := hY₀_mono_b.injOn ⟨hb₀_pos.le, le_rfl⟩ ⟨hx.1.le, hx.2.le⟩ heq
      linarith [hx.2]
    rw [(hconn x₁ x hx₁ ⟨hx.1, hx.2.le⟩ heq).2]; exact ⟨hx₁_gt, hx₁.2⟩
  · intro x hx
    obtain ⟨x₂, hx₂, heq⟩ := hpair_left x ⟨hx.1.le, hx.2⟩
    obtain ⟨T, hT, γ, hγ, hg0, hgT, hball, hsm, hbd1, hbd2⟩ :=
      harc_pair x x₂ ⟨hx.1.le, hx.2⟩ hx₂ heq
    rw [(hconn x x₂ ⟨hx.1.le, hx.2⟩ hx₂ heq).1]
    exact ⟨T, hT, γ, hγ, hg0, hgT, hball, hsm, by simpa [hbmax_eq] using hbd1,
      by simpa [hbmin_eq] using hbd2⟩
  · intro x hx hne
    exact hdne_r2 x ⟨ha₀_mem.1.trans_lt hx.1, hx.2.trans_le hb₀_mem.2⟩ hne

/-- Local upper half-plane entry onto `Σ \ {(0, 0)}`: for any `C¹_*` forward sewed focus `F` and
target radius `ε > 0`, there exists `ρ > 0` such that every `(x₀, y₀) ∈ ball (0 : ℝ × ℝ) ρ` with
`0 < y₀` flows forward along a `C¹`-regular upper trajectory inside `ball (0 : ℝ × ℝ) ε` to hit
`(x₁, 0)` with `0 < x₁ < ε` in finite time `T > 0`. -/
theorem exists_upperHalfPlane_entry {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x₀ y₀ : ℝ, (x₀, y₀) ∈ ball (0 : ℝ × ℝ) ρ → 0 < y₀ →
      ∃ T > 0, ∃ x₁ ∈ Ioo 0 ε, ∃ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Icc 0 T) ∧
        (∀ t ∈ Ico 0 T, 0 < (γ t).2 ∧ HasDerivAt γ (F.upperVec (γ t)) t) ∧
        γ 0 = (x₀, y₀) ∧ γ T = (x₁, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ε) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) := by
  obtain ⟨R, b_min, _, K, hR_pos, hR_le, hbmin_pos, _, hbmax_eq, hw_cd, hw_lip,
    hUuR, hR_p, hR_q⟩ := exists_upperFlow_setup (le_refl 1) hFm hFf ε hε
  obtain ⟨hΦ_cd, δ, hδ_pos, hδ_le, hΦ_in, hΦ_fst⟩ :=
    upperFlow_box_coords (le_refl 1) hR_pos hw_lip hw_cd
  obtain ⟨r₂, hr₂_pos, hr₂_delta, hr₂_R, hY₀_bd, hψ_Y₀, hY₀_anti, hY₀_mono,
    hYr_pos, hYl_pos, _, _⟩ := exists_upperY0_monotone_box (le_refl 1) hR_pos hbmin_pos
      hw_lip (fun z hz ↦ by simpa [hbmax_eq] using hR_p z hz) hR_q hΦ_cd hδ_pos hδ_le
      hΦ_in hΦ_fst
  let w := upperSlopeExt F R
  let Φ := ODE.globalSolution w hw_lip
  let ψ : ℝ → ℝ → ℝ := fun h x ↦ (Φ (0, h) x).2
  let Y₀ : ℝ → ℝ := fun x ↦ (Φ (x, 0) (-x)).2
  have hY₀_zero : Y₀ 0 = 0 := by simp [Y₀, Φ]
  have hψ_sep := upperFlow_psi_sep hw_lip hΦ_fst
  let h₁ := min (Y₀ (-r₂)) (Y₀ r₂)
  have hh₁_pos : 0 < h₁ := lt_min hYl_pos hYr_pos
  let H₀ : ℝ × ℝ → ℝ := fun z ↦ (Φ z (-z.1)).2
  have hH₀_cont : Continuous H₀ :=
    (hΦ_cd.continuous.comp (continuous_id.prodMk continuous_fst.neg)).snd
  have hH₀_zero : H₀ (0, 0) = 0 := by simp [H₀, Φ]
  have hH₀_nhds : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), |H₀ z| ≤ min (h₁ / 2) (δ / 4) := by
    refine hH₀_cont.continuousAt.abs.eventually (Iic_mem_nhds ?_)
    change |H₀ (0, 0)| < min (h₁ / 2) (δ / 4)
    rw [hH₀_zero, abs_zero]
    exact lt_min (half_pos hh₁_pos) (by positivity)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hH₀_nhds
  refine ⟨min ρ₁ (min r₂ (δ / 4)), lt_min hρ₁_pos (lt_min hr₂_pos (by positivity)),
    fun x₀ y₀ hz hy₀ ↦ ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  have hx₀_r2 : |x₀| ≤ r₂ := hz.1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx₀_d4 : |x₀| ≤ δ / 4 := hz.1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh₀_bd : |H₀ (x₀, y₀)| ≤ min (h₁ / 2) (δ / 4) := hρ₁_sub (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hz.1.trans_le (min_le_left _ _), hz.2.trans_le (min_le_left _ _)⟩)
  let h₀ := H₀ (x₀, y₀)
  have hh₀_lt_h1 : |h₀| < h₁ :=
    hh₀_bd.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₁_pos))
  have hh₀_d4 : |h₀| ≤ δ / 4 := hh₀_bd.trans (min_le_right _ _)
  have hzz : ‖(x₀, y₀)‖ ≤ δ := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hx₀_d4.trans (by linarith),
      (hz.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by linarith)⟩
  have hf1 : Φ (x₀, y₀) (-x₀) = (0, h₀) := by
    refine Prod.ext ?_ rfl
    simpa [Φ, w] using hΦ_fst (x₀, y₀) hzz (-x₀)
      (by simpa [abs_neg] using hx₀_d4.trans (by linarith))
  have hflow : (x₀, y₀) = Φ (Φ (x₀, y₀) (-x₀)) x₀ := by
    simpa [Φ, w, neg_add_cancel, ODE.globalSolution_zero] using
      ODE.globalSolution_add w hw_lip (x₀, y₀) (-x₀) x₀
  rw [hf1] at hflow
  have hψ_x0 : ψ h₀ x₀ = y₀ := (congrArg Prod.snd hflow).symm
  have hY₀_lt_h0 : Y₀ x₀ < h₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · have h0 := hψ_Y₀ x₀ (hx₀_d4.trans (by linarith))
      change ψ (Y₀ x₀) x₀ = 0 at h0
      rw [← hEq, hψ_x0] at h0; linarith
    · have hsep := hψ_sep h₀ (Y₀ x₀) x₀ (hh₀_d4.trans (by linarith))
        ((hY₀_bd x₀ hx₀_r2).trans (by linarith)) hlt (hx₀_d4.trans (by linarith))
      have h0 := hψ_Y₀ x₀ (hx₀_d4.trans (by linarith))
      dsimp only [ψ, Y₀, Φ, w] at h0 hψ_x0 hsep
      rw [h0, hψ_x0] at hsep
      have := mul_pos (sub_pos.mpr hlt) (Real.exp_pos (-K * |x₀|)); linarith
  have hh₀_pos : 0 < h₀ := by
    have hY_nn : 0 ≤ Y₀ x₀ := by
      rcases le_or_gt x₀ 0 with hx0 | hx0
      · have h := hY₀_anti.antitoneOn ⟨(abs_le.mp hx₀_r2).1, hx0⟩
          (right_mem_Icc.mpr (neg_nonpos.mpr hr₂_pos.le)) hx0
        change Y₀ 0 ≤ Y₀ x₀ at h; linarith [hY₀_zero]
      · have h := hY₀_mono.monotoneOn (left_mem_Icc.mpr hr₂_pos.le)
          ⟨hx0.le, (abs_le.mp hx₀_r2).2⟩ hx0.le
        change Y₀ 0 ≤ Y₀ x₀ at h; linarith [hY₀_zero]
    linarith
  have hY₀_cont : Continuous Y₀ :=
    (hΦ_cd.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_neg)).snd
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hr₂_pos.le hY₀_cont.continuousOn
    (by rw [hY₀_zero]
        exact ⟨hh₀_pos.le, ((le_abs_self h₀).trans hh₀_lt_h1.le).trans (min_le_right _ _)⟩)
  have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h0 ↦ by
    rw [← h0, hY₀_zero] at hx₂_eq; linarith
  have hx₂_lt_r2 : x₂ < r₂ := lt_of_le_of_ne hx₂_mem.2 fun hEq ↦ by
    rw [hEq] at hx₂_eq
    have := hh₀_lt_h1.trans_le (min_le_right _ _)
    linarith [abs_of_pos hh₀_pos]
  have hx₂_abs : |x₂| ≤ r₂ := abs_le.mpr ⟨by linarith, hx₂_mem.2⟩
  have hx₀_lt_x2 : x₀ < x₂ := by
    rcases le_or_gt x₀ 0 with hx0 | hx0
    · exact hx0.trans_lt hx₂_pos
    · by_contra hle; push Not at hle
      have h := hY₀_mono.monotoneOn ⟨hx₂_pos.le, hx₂_mem.2⟩
        ⟨hx0.le, (abs_le.mp hx₀_r2).2⟩ hle
      change Y₀ x₂ ≤ Y₀ x₀ at h; linarith
  have hψ_end2 : (Φ (0, h₀) x₂).2 = 0 := by
    dsimp only [Y₀] at hx₂_eq ⊢; rw [← hx₂_eq]
    exact hψ_Y₀ x₂ (hx₂_abs.trans (hr₂_delta.trans (by linarith)))
  obtain ⟨T, hT, γ, hγ_cont, hγ_pos, hγ_inner, hg0, hgT, hball, hsm, _, _⟩ :=
    upperFlow_lt_Y0_arc hR_pos hbmin_pos hr₂_delta hx₀_r2 hx₂_abs hx₀_lt_x2 hw_lip hUuR hR_p
      hΦ_in hΦ_fst hY₀_bd hψ_Y₀ hψ_sep hh₀_d4 hψ_end2 fun u hu ↦ by
    rcases le_or_gt u 0 with hu0 | hu0
    · have hx₀_le0 : x₀ ≤ 0 := by linarith [(abs_le.mp hx₀_r2).1, hu.1, hu0]
      have h := hY₀_anti.antitoneOn ⟨(abs_le.mp hx₀_r2).1, hx₀_le0⟩
        ⟨(abs_le.mp hx₀_r2).1.trans hu.1.le, hu0⟩ hu.1.le
      change Y₀ u ≤ Y₀ x₀ at h; exact h.trans_lt hY₀_lt_h0
    · have h := hY₀_mono ⟨hu0.le, (hu.2.trans hx₂_lt_r2).le⟩ ⟨hx₂_pos.le, hx₂_mem.2⟩ hu.2
      change Y₀ u < Y₀ x₂ at h; exact h.trans_eq hx₂_eq
  have hψ_x0' : (ODE.globalSolution (upperSlopeExt F R) hw_lip (0, h₀) x₀).2 = y₀ := hψ_x0
  refine ⟨T, hT, x₂, ⟨hx₂_pos, hx₂_lt_r2.trans (hr₂_R.trans_le hR_le)⟩, γ, hγ_cont,
    fun t ht ↦ ⟨?_, hγ_inner t ht⟩, by rw [hg0, hψ_x0'], hgT,
    fun t ht ↦ ball_subset_ball hR_le (hball t ht), hsm⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · rw [hg0, hψ_x0']; exact hy₀
  · exact hγ_pos t ⟨htpos, ht.2⟩

end Papers.arxiv_2306_09743
