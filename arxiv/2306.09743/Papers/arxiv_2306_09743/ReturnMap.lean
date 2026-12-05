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
public import Papers.arxiv_2306_09743.FlowBox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Return-Map Regularity, Slope Eq. (7), and Figure 82 Reflection

Proves local structural properties of Filippov's return maps `σ⁺` (`upperReturnMap`), `σ⁻`
(`lowerReturnMap`), and displacement `χ = σ⁺ - σ⁻` (`returnDiff`) around any `C^m_*`
(`1 ≤ m ≤ ∞`) forward sewed focus (`IsCkStarNearOrigin m F`, `IsForwardSewedFocus F`):

* `exists_upperReturnMap_props`, `exists_lowerReturnMap_props`: on local intervals
  `(a₀, b₀)` inside `(-R₀, R₀)`, `σ^±` are `StrictAntiOn` continuous involutions swapping
  `(a₀, 0)` and `(0, b₀)`, `C^m` on `(a₀, 0)` and `(0, b₀)`, and realized by `C¹`-regular crossing
  arcs inside `ball 0 R₀` with explicit traversal-time bounds.
* `hasDerivAt_upperReturnMap_zero_of_differentiableAt`,
  `hasDerivAt_upperReturnMap_zero_of_strong`, `hasDerivAt_lowerReturnMap_zero_of_strong`,
  `hasDerivAt_returnDiff_zero_of_strong`: proofs of Eq. (7) (`σ^±'(0) = -1`) and
  Eq. (9) (`χ'(0) = 0`).
* `exists_returnDiff_props`, `exists_returnDiff_sign_symm`: common domain and the
  Figure 82 punctured sign-reflection law between `x < 0` and `x > 0`.
* `isPiecewiseCrossingSol_of_isUpperOrbitArc`, `isPiecewiseCrossingSol_of_isLowerOrbitArc`,
  `exists_lowerHalfPlane_entry`, `exists_entry_to_Sigma_Ioo`: piecewise crossing-solution
  lifts and 2D forward-time entry arcs onto `Σ \ {(0, 0)}`.

## Source correspondence

* Section 2 (Eq. (6), Eq. (7), Eq. (9), and Figure 82) in
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Regularity and Derivative Eq. (7) for `σ⁺` -/

private lemma contDiffAt_upperReturnMap_of_Y0 {F : PlanarSwitchedField} {Y₀ : ℝ → ℝ}
    {a₀ b₀ x : ℝ} {m : ℕ∞} (hm : 1 ≤ m) (hY₀_cd : ContDiff ℝ m Y₀)
    (hσ_cont : ContinuousOn (upperReturnMap F) (Ioo a₀ b₀))
    (hσ_maps_neg : MapsTo (upperReturnMap F) (Ioo a₀ 0) (Ioo 0 b₀))
    (hσ_maps_pos : MapsTo (upperReturnMap F) (Ioo 0 b₀) (Ioo a₀ 0))
    (hY₀_eq : ∀ u ∈ Ioo a₀ b₀, Y₀ (upperReturnMap F u) = Y₀ u)
    (hderiv_ne : ∀ u ∈ Ioo a₀ b₀, u ≠ 0 → deriv Y₀ u ≠ 0)
    (hx : x ∈ Ioo a₀ b₀) (hne : x ≠ 0) :
    ContDiffAt ℝ m (upperReturnMap F) x := by
  let y := upperReturnMap F x
  have hy_mem : y ∈ Ioo a₀ b₀ := by
    rcases lt_or_gt_of_ne hne with hxn | hxp
    · have h := hσ_maps_neg ⟨hx.1, hxn⟩
      exact ⟨by linarith [h.1, hx.1], h.2⟩
    · have h := hσ_maps_pos ⟨hxp, hx.2⟩
      exact ⟨h.1, by linarith [h.2, hx.2]⟩
  have hy_ne : y ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hxn | hxp
    · exact (hσ_maps_neg ⟨hx.1, hxn⟩).1.ne'
    · exact (hσ_maps_pos ⟨hxp, hx.2⟩).2.ne
  let G : ℝ × ℝ → ℝ := fun p ↦ Y₀ p.2 - Y₀ p.1
  have hm1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have hG_cd : ContDiff ℝ m G := (hY₀_cd.comp contDiff_snd).sub (hY₀_cd.comp contDiff_fst)
  have hG_at : ContDiffAt ℝ m G (x, y) := hG_cd.contDiffAt
  have hm_ne : (m : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by simp) hm1).ne'
  have hy_diff : HasDerivAt Y₀ (deriv Y₀ y) y :=
    ((hY₀_cd.of_le hm1).differentiable one_ne_zero y).hasDerivAt
  have hGx_diff : HasFDerivAt G (fderiv ℝ G (x, y)) (x, y) :=
    ((hG_cd.of_le hm1).differentiable one_ne_zero (x, y)).hasFDerivAt
  have hL_deriv : HasDerivAt (fun z ↦ G (x, z)) (deriv Y₀ y) y := by
    simpa [G] using hy_diff.sub_const (Y₀ x)
  have hL_comp : HasDerivAt (fun z ↦ G (x, z)) ((fderiv ℝ G (x, y) ∘L .inr ℝ ℝ ℝ) 1) y :=
    (hGx_diff.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).hasDerivAt
  have hL1 : (fderiv ℝ G (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = deriv Y₀ y :=
    hL_comp.unique hL_deriv
  have hinv : (fderiv ℝ G (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv Y₀ y) (hderiv_ne y hy_mem hy_ne))
    refine ⟨e, ContinuousLinearMap.ext_ring ?_⟩
    simpa [e] using hL1.symm
  let φ := hG_at.implicitFunction hm_ne hinv
  have hφ_cd : ContDiffAt ℝ m φ x := hG_at.contDiffAt_implicitFunction hm_ne hinv
  have hG_iff := hG_at.eventually_apply_eq_iff_implicitFunction hm_ne hinv
  have hG0 : G (x, y) = 0 := sub_eq_zero.mpr (hY₀_eq x hx)
  have hpair_tend : Tendsto (fun t ↦ (t, upperReturnMap F t)) (𝓝 x) (𝓝 (x, y)) :=
    continuousAt_id.prodMk (hσ_cont.continuousAt (isOpen_Ioo.mem_nhds hx))
  have heq : φ =ᶠ[𝓝 x] upperReturnMap F := by
    filter_upwards [hpair_tend.eventually hG_iff, isOpen_Ioo.mem_nhds hx] with t ht htx
    have hGt : G (t, upperReturnMap F t) = G (x, y) := by
      rw [hG0]
      exact sub_eq_zero.mpr (hY₀_eq t htx)
    exact ht.mp hGt
  exact hφ_cd.congr_of_eventuallyEq heq.symm

/-- For any `1 ≤ m ≤ ∞`, `C^m_*` forward sewed focus `F`, and target radius `R₀ > 0`, `σ⁺`
(`upperReturnMap F`) is locally a `StrictAntiOn` continuous involution swapping `(a₀, 0)` and
`(0, b₀)` inside `(-R₀, R₀)`, `C^m` on `(a₀, 0)` and `(0, b₀)`, and realized on `(a₀, 0)` by
`C¹`-regular upper crossing arcs inside `ball 0 R₀` with explicit traversal-time bounds. -/
theorem exists_upperReturnMap_props {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    (hFm : IsCkStarNearOrigin m F) (hFf : IsForwardSewedFocus F) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ a₀ b₀ : ℝ, -R₀ < a₀ ∧ a₀ < 0 ∧ 0 < b₀ ∧ b₀ < R₀ ∧
      MapsTo (upperReturnMap F) (Ioo a₀ 0) (Ioo 0 b₀) ∧
      MapsTo (upperReturnMap F) (Ioo 0 b₀) (Ioo a₀ 0) ∧
      (∀ x ∈ Ioo a₀ b₀, upperReturnMap F (upperReturnMap F x) = x) ∧
      StrictAntiOn (upperReturnMap F) (Ioo a₀ b₀) ∧
      ContinuousOn (upperReturnMap F) (Ioo a₀ b₀) ∧
      ContDiffOn ℝ m (upperReturnMap F) (Ioo a₀ 0) ∧
      ContDiffOn ℝ m (upperReturnMap F) (Ioo 0 b₀) ∧
      (∀ x ∈ Ioo a₀ 0, ∃ T > 0, ∃ γ, IsUpperOrbitArc F 0 T γ ∧
        γ 0 = (x, 0) ∧ γ T = (upperReturnMap F x, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R₀) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
        (upperReturnMap F x - x) / (2 * F.pPlus (0, 0)) ≤ T ∧
        T ≤ (upperReturnMap F x - x) / (F.pPlus (0, 0) / 2)) := by
  obtain ⟨Y₀, a₀, b₀, R, _, hR_le, ha₀, hb₀, hRa₀, hb₀R, hY₀_cd, _, hY₀_anti, hY₀_mono,
    hY₀_eq, hinv, hmaps_neg, hmaps_pos, harc, hdne, _⟩ :=
    exists_upperReturnY0_box hm hFm hFf R₀ hR₀
  have hanti : StrictAntiOn (upperReturnMap F) (Ioo a₀ b₀) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · rcases lt_trichotomy y 0 with hyn | rfl | hyp
      · have hYx : Y₀ y < Y₀ x := hY₀_anti ⟨hx.1.le, hxn.le⟩ ⟨hy.1.le, hyn.le⟩ hxy
        rw [← hY₀_eq x (Ioo_subset_Icc_self hx), ← hY₀_eq y (Ioo_subset_Icc_self hy)] at hYx
        have hsy := hmaps_neg ⟨hy.1, hyn⟩
        have hsx := hmaps_neg ⟨hx.1, hxn⟩
        by_contra hle; push Not at hle
        exact hYx.not_ge (hY₀_mono.monotoneOn ⟨hsx.1.le, hsx.2.le⟩ ⟨hsy.1.le, hsy.2.le⟩ hle)
      · rw [upperReturnMap_zero]; exact (hmaps_neg ⟨hx.1, hxn⟩).1
      · exact (hmaps_pos ⟨hyp, hy.2⟩).2.trans (hmaps_neg ⟨hx.1, hxn⟩).1
    · rw [upperReturnMap_zero]
      exact (hmaps_pos ⟨hxy, hy.2⟩).2
    · have hyx : Y₀ x < Y₀ y := hY₀_mono ⟨hxp.le, hx.2.le⟩ ⟨(hxp.trans hxy).le, hy.2.le⟩ hxy
      rw [← hY₀_eq x (Ioo_subset_Icc_self hx), ← hY₀_eq y (Ioo_subset_Icc_self hy)] at hyx
      have hsy : upperReturnMap F y ∈ Ioo a₀ 0 := hmaps_pos ⟨hxp.trans hxy, hy.2⟩
      have hsx := hmaps_pos ⟨hxp, hx.2⟩
      by_contra hle; push Not at hle
      exact hyx.not_ge (hY₀_anti.antitoneOn ⟨hsx.1.le, hsx.2.le⟩ ⟨hsy.1.le, hsy.2.le⟩ hle)
  have hmaps_all : MapsTo (upperReturnMap F) (Ioo a₀ b₀) (Ioo a₀ b₀) := by
    intro x hx
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact ⟨ha₀.trans (hmaps_neg ⟨hx.1, hxn⟩).1, (hmaps_neg ⟨hx.1, hxn⟩).2⟩
    · simp [ha₀, hb₀]
    · exact ⟨(hmaps_pos ⟨hxp, hx.2⟩).1, (hmaps_pos ⟨hxp, hx.2⟩).2.trans hb₀⟩
  have him : (fun x ↦ -upperReturnMap F x) '' Ioo a₀ b₀ = Ioo (-b₀) (-a₀) := by
    ext z
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := hmaps_all hx
      exact ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨upperReturnMap F (-z), hmaps_all ⟨by linarith, by linarith⟩, ?_⟩
      rw [hinv (-z) (Ioo_subset_Icc_self ⟨by linarith, by linarith⟩)]; ring
  have hcont : ContinuousOn (upperReturnMap F) (Ioo a₀ b₀) := by
    intro x hx
    have hneg_mono : StrictMonoOn (fun u ↦ -upperReturnMap F u) (Ioo a₀ b₀) := hanti.neg
    have hx_neg_mem : -upperReturnMap F x ∈ Ioo (-b₀) (-a₀) := by
      have h := hmaps_all hx
      exact ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩
    have hcat := hneg_mono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hx.1 hx.2)
      (by rw [him]; exact Ioo_mem_nhds hx_neg_mem.1 hx_neg_mem.2)
    exact (hcat.neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)).continuousWithinAt
  have hcd_neg : ContDiffOn ℝ m (upperReturnMap F) (Ioo a₀ 0) := fun x hx ↦
    (contDiffAt_upperReturnMap_of_Y0 hm hY₀_cd hcont hmaps_neg hmaps_pos
      (fun u hu ↦ hY₀_eq u (Ioo_subset_Icc_self hu)) hdne ⟨hx.1, hx.2.trans hb₀⟩
      hx.2.ne).contDiffWithinAt
  have hcd_pos : ContDiffOn ℝ m (upperReturnMap F) (Ioo 0 b₀) := fun x hx ↦
    (contDiffAt_upperReturnMap_of_Y0 hm hY₀_cd hcont hmaps_neg hmaps_pos
      (fun u hu ↦ hY₀_eq u (Ioo_subset_Icc_self hu)) hdne ⟨ha₀.trans hx.1, hx.2⟩
      hx.1.ne').contDiffWithinAt
  refine ⟨a₀, b₀, by linarith, ha₀, hb₀, by linarith, hmaps_neg, hmaps_pos,
    fun x hx ↦ hinv x (Ioo_subset_Icc_self hx), hanti, hcont, hcd_neg, hcd_pos, fun x hx ↦ ?_⟩
  obtain ⟨T, hT, γ, hγ, hg0, hgT, hball, hsm, hbd1, hbd2⟩ := harc x hx
  exact ⟨T, hT, γ, hγ, hg0, hgT, fun t ht ↦ ball_subset_ball hR_le (hball t ht), hsm, hbd1, hbd2⟩

/-- Proof of Eq. (7) via differentiating Eq. (6) when `σ⁺` is differentiable at
`0`: if `σ⁺` is differentiable at `0` with `σ⁺(σ⁺(x)) = x` and `x σ⁺(x) < 0` near `0`, then
`σ⁺'(0) = -1`. -/
theorem hasDerivAt_upperReturnMap_zero_of_differentiableAt {F : PlanarSwitchedField}
    (hdiff : DifferentiableAt ℝ (upperReturnMap F) 0)
    (hinv : ∀ᶠ x in 𝓝 (0 : ℝ), upperReturnMap F (upperReturnMap F x) = x)
    (hsign : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x * upperReturnMap F x < 0) :
    HasDerivAt (upperReturnMap F) (-1) 0 := by
  have hd0 := hdiff.hasDerivAt
  have hcomp : HasDerivAt (fun x ↦ upperReturnMap F (upperReturnMap F x))
      (deriv (upperReturnMap F) (upperReturnMap F 0) * deriv (upperReturnMap F) 0) 0 := by
    have hd0' : HasDerivAt (upperReturnMap F) (deriv (upperReturnMap F) (upperReturnMap F 0))
        (upperReturnMap F 0) := by
      simpa [upperReturnMap_zero] using hd0
    exact hd0'.comp 0 hd0
  have hid : HasDerivAt (fun x : ℝ ↦ upperReturnMap F (upperReturnMap F x)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hinv
  have hsq : deriv (upperReturnMap F) 0 ^ 2 = 1 := by
    have h := hcomp.unique hid
    rw [upperReturnMap_zero, ← sq] at h
    exact h
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hslope : Tendsto (fun x : ℝ ↦ upperReturnMap F x / x) (𝓝[≠] 0) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp (h1 ▸ hd0)).congr fun x ↦ by simp [slope_def_field]
    obtain ⟨x, hxneg, hpos⟩ := (hsign.and (hslope.eventually (Ioi_mem_nhds zero_lt_one))).exists
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxneg; exact lt_irrefl 0 hxneg
    have hmul : 0 < x * upperReturnMap F x :=
      calc 0 < x ^ 2 * (upperReturnMap F x / x) := mul_pos (sq_pos_of_ne_zero hx_ne) hpos
        _ = x * upperReturnMap F x := by field_simp [hx_ne]
    linarith
  · exact hm1 ▸ hd0

/-- Unconditional proof of Eq. (7) for every `C¹_*` strong forward sewed focus (`Q⁺_x < 0`):
`σ⁺` (`upperReturnMap F`) is differentiable at `0` with `HasDerivAt (upperReturnMap F) (-1) 0`. -/
theorem hasDerivAt_upperReturnMap_zero_of_strong {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFs : IsForwardSewedFocusStrong F) :
    HasDerivAt (upperReturnMap F) (-1) 0 := by
  have hFf : IsForwardSewedFocus F := hFs.isForwardSewedFocus
  obtain ⟨Y₀, a₀, b₀, _, _, _, ha₀, hb₀, _, _, hY₀_cd, hY₀_zero, hY₀_anti, hY₀_mono,
    hY₀_eq, _, hmaps_neg, hmaps_pos, _, _, hlim⟩ :=
    exists_upperReturnY0_box (le_refl 1) hFm hFf 1 zero_lt_one
  have hlim_pos := hlim hFs
  let L : ℝ := -deriv (fun x ↦ F.qPlus (x, 0)) 0 / (2 * F.pPlus (0, 0))
  have hL_pos : 0 < L :=
    div_pos (neg_pos.mpr hFs.2.2.2.2.1) (by linarith [hFs.1])
  obtain ⟨a₁, b₁, _, ha₁, hb₁, _, _, _, _, _, hcont, _⟩ :=
    exists_upperReturnMap_props (le_refl 1) hFm hFf zero_lt_one
  have hσ_tend0 : Tendsto (upperReturnMap F) (𝓝[≠] 0) (𝓝 0) := by
    have h0 := (hcont.continuousAt (Ioo_mem_nhds ha₁ hb₁)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa [upperReturnMap_zero] using h0
  let r := min (-a₀) b₀
  have hr_pos : 0 < r := lt_min (neg_pos.mpr ha₀) hb₀
  have hIoo_sub : Ioo (-r) r ⊆ Ioo a₀ b₀ := fun _ hx ↦
    ⟨by linarith [hx.1, min_le_left (-a₀) b₀], by linarith [hx.2, min_le_right (-a₀) b₀]⟩
  have hσ_props : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      x ∈ Ioo a₀ b₀ ∧ upperReturnMap F x ≠ 0 ∧ x * upperReturnMap F x < 0 ∧
        Y₀ x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos),
      self_mem_nhdsWithin] with x hx hxne
    have hxne' : x ≠ 0 := mem_compl_singleton_iff.mp hxne
    have hxab := hIoo_sub hx
    refine ⟨hxab, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hxne' with hxn | hxp
      · exact (hmaps_neg ⟨hxab.1, hxn⟩).1.ne'
      · exact (hmaps_pos ⟨hxp, hxab.2⟩).2.ne
    · rcases lt_or_gt_of_ne hxne' with hxn | hxp
      · exact mul_neg_of_neg_of_pos hxn (hmaps_neg ⟨hxab.1, hxn⟩).1
      · exact mul_neg_of_pos_of_neg hxp (hmaps_pos ⟨hxp, hxab.2⟩).2
    · rcases lt_or_gt_of_ne hxne' with hxn | hxp
      · have hpos := hY₀_anti ⟨hxab.1.le, hxn.le⟩ ⟨ha₀.le, le_rfl⟩ hxn
        rw [hY₀_zero] at hpos; exact hpos.ne'
      · have hpos := hY₀_mono ⟨le_rfl, hb₀.le⟩ ⟨hxp.le, hxab.2.le⟩ hxp
        rw [hY₀_zero] at hpos; exact hpos.ne'
  have hσ_tend_ne : Tendsto (upperReturnMap F) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσ_tend0
      (hσ_props.mono fun _ h ↦ h.2.1)
  have hlim_comp : Tendsto (fun x ↦ Y₀ (upperReturnMap F x) / upperReturnMap F x ^ 2)
      (𝓝[≠] 0) (𝓝 L) := hlim_pos.comp hσ_tend_ne
  have hratio : Tendsto (fun x ↦ (upperReturnMap F x / x) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have hdiv : Tendsto (fun x ↦ (Y₀ x / x ^ 2) /
        (Y₀ (upperReturnMap F x) / upperReturnMap F x ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
      have hdiv' := hlim_pos.div hlim_comp hL_pos.ne'
      change Tendsto (fun x ↦ (Y₀ x / x ^ 2) /
        (Y₀ (upperReturnMap F x) / upperReturnMap F x ^ 2)) (𝓝[≠] 0) (𝓝 (L / L)) at hdiv'
      rwa [div_self hL_pos.ne'] at hdiv'
    refine hdiv.congr' ?_
    filter_upwards [hσ_props, self_mem_nhdsWithin] with x hx hxne
    have hxne' : x ≠ 0 := mem_compl_singleton_iff.mp hxne
    rw [hY₀_eq x (Ioo_subset_Icc_self hx.1)]
    field_simp [hx.2.2.2, hxne', hx.2.1]
  have hslope_tend : Tendsto (fun x ↦ upperReturnMap F x / x) (𝓝[≠] 0) (𝓝 (-1)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hzero : Tendsto (fun x ↦ |(upperReturnMap F x / x) ^ 2 - 1|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hratio.sub_const 1).abs
    refine squeeze_zero' (Eventually.of_forall fun x ↦ norm_nonneg _) ?_ hzero
    filter_upwards [hσ_props, self_mem_nhdsWithin] with x hx hxne
    have hxne' : x ≠ 0 := mem_compl_singleton_iff.mp hxne
    have hq_neg : upperReturnMap F x / x < 0 := by
      have : upperReturnMap F x / x = (x * upperReturnMap F x) / x ^ 2 := by field_simp [hxne']
      rw [this]; exact div_neg_of_neg_of_pos hx.2.2.1 (sq_pos_of_ne_zero hxne')
    have h1u : 1 ≤ |upperReturnMap F x / x - 1| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hmul := le_mul_of_one_le_right (abs_nonneg (upperReturnMap F x / x + 1)) h1u
    rw [← abs_mul] at hmul
    simpa [Real.norm_eq_abs, sub_neg_eq_add, mul_comm, show (upperReturnMap F x / x + 1) *
      (upperReturnMap F x / x - 1) = (upperReturnMap F x / x) ^ 2 - 1 by ring] using hmul
  rw [hasDerivAt_iff_tendsto_slope]
  exact hslope_tend.congr fun x ↦ by simp [slope_def_field]

/-! ### 2. Lower Return Map `σ⁻`, Displacement `χ`, and Figure 82 Reflection -/

/-- Local structural properties of `σ⁻` (`lowerReturnMap F`), obtained from
`exists_upperReturnMap_props` via `F.lowerFlip`. -/
theorem exists_lowerReturnMap_props {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    (hFm : IsCkStarNearOrigin m F) (hFf : IsForwardSewedFocus F) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ a₀ b₀ : ℝ, -R₀ < a₀ ∧ a₀ < 0 ∧ 0 < b₀ ∧ b₀ < R₀ ∧
      MapsTo (lowerReturnMap F) (Ioo 0 b₀) (Ioo a₀ 0) ∧
      MapsTo (lowerReturnMap F) (Ioo a₀ 0) (Ioo 0 b₀) ∧
      (∀ x ∈ Ioo a₀ b₀, lowerReturnMap F (lowerReturnMap F x) = x) ∧
      StrictAntiOn (lowerReturnMap F) (Ioo a₀ b₀) ∧
      ContinuousOn (lowerReturnMap F) (Ioo a₀ b₀) ∧
      ContDiffOn ℝ m (lowerReturnMap F) (Ioo a₀ 0) ∧
      ContDiffOn ℝ m (lowerReturnMap F) (Ioo 0 b₀) ∧
      (∀ x ∈ Ioo 0 b₀, ∃ T > 0, ∃ γ, IsLowerOrbitArc F 0 T γ ∧
        γ 0 = (x, 0) ∧ γ T = (lowerReturnMap F x, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R₀) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.lowerVec (γ t)) ∧
        (x - lowerReturnMap F x) / (2 * (-F.pMinus (0, 0))) ≤ T ∧
        T ≤ (x - lowerReturnMap F x) / ((-F.pMinus (0, 0)) / 2)) := by
  obtain ⟨a₀, b₀, ha₀R, ha₀, hb₀, hb₀R, hneg, hpos, hinv, hanti, hcont, hcd_neg, hcd_pos, harc⟩ :=
    exists_upperReturnMap_props hm hFm.lowerFlip (isForwardSewedFocus_lowerFlip_iff.mpr hFf) hR₀
  have hmaps : ∀ x, lowerReturnMap F x = upperReturnMap F.lowerFlip x :=
    fun x ↦ lowerReturnMap_def F x
  simp only [← hmaps] at hneg hpos hinv hanti hcont hcd_neg hcd_pos harc
  refine ⟨a₀, b₀, ha₀R, ha₀, hb₀, hb₀R, hpos, hneg, hinv, hanti, hcont, hcd_neg, hcd_pos,
    fun x hx ↦ ?_⟩
  let x₁ := lowerReturnMap F x
  have hx₁ : x₁ ∈ Ioo a₀ 0 := hpos hx
  obtain ⟨T, hT, η, hη, hη0, hηT, hball, hsm, hbd1, hbd2⟩ := harc x₁ hx₁
  have hx_eq : lowerReturnMap F x₁ = x := hinv x ⟨ha₀.trans hx.1, hx.2⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ ((η (T - t)).1, -(η (T - t)).2)
  have hγ_arc : IsLowerOrbitArc F 0 T γ := by
    refine isLowerOrbitArc_iff_lowerFlip.mpr ?_
    have heq : (fun s ↦ ((γ (-s)).1, -(γ (-s)).2)) = fun s ↦ η (s + T) := by
      ext s <;> simp [γ, add_comm, sub_neg_eq_add]
    rw [heq]
    have hmap : MapsTo (fun s ↦ s + T) (Icc (-T) (-0)) (Icc 0 T) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨by linarith, hη.2.1.comp (continuousOn_id.add continuousOn_const) hmap,
      fun s hs ↦ ?_, by simpa using congrArg Prod.snd hη0, by simpa using congrArg Prod.snd hηT⟩
    have hs' : s + T ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hy, hd⟩ := hη.2.2.1 (s + T) hs'
    refine ⟨hy, ?_⟩
    have haddT : HasDerivAt (fun u ↦ u + T) 1 s := (hasDerivAt_id' s).add_const T
    simpa [Function.comp_def] using hd.scomp s haddT
  refine ⟨T, hT, γ, hγ_arc, by simp [γ, hηT, hx_eq], by simp [γ, hη0, x₁], fun t ht ↦ ?_,
    fun t ht ↦ ?_, ?_, ?_⟩
  · have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [γ, mem_ball_zero_iff, Prod.norm_def] using hball (T - t) ht'
  · have ht' : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    let flipY : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, -z.2)
    let flipXVec : ℝ × ℝ → ℝ × ℝ := fun w ↦ (-w.1, w.2)
    have hcd1 : ContDiffAt ℝ 1 F.lowerFlip.upperVec (flipY (γ t)) := by
      simpa [flipY, γ] using hsm (T - t) ht'
    have hflipY : ContDiffAt ℝ 1 flipY (γ t) :=
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffAt
    have hflipX : ContDiffAt ℝ 1 flipXVec (F.lowerFlip.upperVec (flipY (γ t))) :=
      (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt
    refine (hflipX.comp (γ t) (hcd1.comp (γ t) hflipY)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    ext <;> simp [flipXVec, flipY]
  · simpa [hx_eq] using hbd1
  · simpa [hx_eq] using hbd2

/-- Proof of Eq. (7) for `σ⁻`: `HasDerivAt (lowerReturnMap F) (-1) 0` for every `C¹_*`
strong forward sewed focus (`Q⁻_x < 0`). -/
theorem hasDerivAt_lowerReturnMap_zero_of_strong {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFs : IsForwardSewedFocusStrong F) :
    HasDerivAt (lowerReturnMap F) (-1) 0 := by
  have heq : lowerReturnMap F = upperReturnMap F.lowerFlip := funext (lowerReturnMap_def F)
  rw [heq]
  exact hasDerivAt_upperReturnMap_zero_of_strong hFm.lowerFlip
    (isForwardSewedFocusStrong_lowerFlip_iff.mpr hFs)

/-- Proof of Eq. (9): `χ(0) = 0` and `HasDerivAt (returnDiff F) 0 0` for every `C¹_*`
strong forward sewed focus. -/
theorem hasDerivAt_returnDiff_zero_of_strong {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFs : IsForwardSewedFocusStrong F) :
    HasDerivAt (returnDiff F) 0 0 := by
  have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
    funext (returnDiff_def F)
  rw [heq]
  exact ((hasDerivAt_upperReturnMap_zero_of_strong hFm hFs).sub
    (hasDerivAt_lowerReturnMap_zero_of_strong hFm hFs)).congr_deriv (by ring)

/-- Combined local package for `σ⁺`, `σ⁻`, and `χ` on symmetric intervals `(-δ₀, δ₀) ⊆ (-r₀, r₀)
⊆ (-R₀, R₀)`: monotonicity, involutivity, `C^m` regularity away from `0`, `ball 0 R₀` crossing-arc
realizations with time bounds, and the Figure 82 punctured sign/zero reflection laws. -/
theorem exists_returnDiff_props {F : PlanarSwitchedField} {m : ℕ∞} (hm : 1 ≤ m)
    (hFm : IsCkStarNearOrigin m F) (hFf : IsForwardSewedFocus F) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ r₀ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ r₀ ∧ r₀ < R₀ ∧
      MapsTo (upperReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀) ∧
      MapsTo (upperReturnMap F) (Ioo 0 δ₀) (Ioo (-r₀) 0) ∧
      MapsTo (lowerReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀) ∧
      MapsTo (lowerReturnMap F) (Ioo 0 δ₀) (Ioo (-r₀) 0) ∧
      (∀ x ∈ Ioo (-r₀) r₀, upperReturnMap F (upperReturnMap F x) = x) ∧
      (∀ x ∈ Ioo (-r₀) r₀, lowerReturnMap F (lowerReturnMap F x) = x) ∧
      StrictAntiOn (upperReturnMap F) (Ioo (-r₀) r₀) ∧
      StrictAntiOn (lowerReturnMap F) (Ioo (-r₀) r₀) ∧
      ContinuousOn (upperReturnMap F) (Ioo (-r₀) r₀) ∧
      ContinuousOn (lowerReturnMap F) (Ioo (-r₀) r₀) ∧
      ContinuousOn (returnDiff F) (Ioo (-r₀) r₀) ∧
      ContDiffOn ℝ m (upperReturnMap F) (Ioo (-r₀) 0) ∧
      ContDiffOn ℝ m (upperReturnMap F) (Ioo 0 r₀) ∧
      ContDiffOn ℝ m (lowerReturnMap F) (Ioo (-r₀) 0) ∧
      ContDiffOn ℝ m (lowerReturnMap F) (Ioo 0 r₀) ∧
      ContDiffOn ℝ m (returnDiff F) (Ioo (-r₀) 0) ∧
      ContDiffOn ℝ m (returnDiff F) (Ioo 0 r₀) ∧
      (∀ x ∈ Ioo (-r₀) r₀, x ≠ 0 →
        x * upperReturnMap F x < 0 ∧ x * lowerReturnMap F x < 0) ∧
      (∀ x ∈ Ioo (-r₀) 0, ∃ T > 0, ∃ γ, IsUpperOrbitArc F 0 T γ ∧
        γ 0 = (x, 0) ∧ γ T = (upperReturnMap F x, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R₀) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
        (upperReturnMap F x - x) / (2 * F.pPlus (0, 0)) ≤ T ∧
        T ≤ (upperReturnMap F x - x) / (F.pPlus (0, 0) / 2)) ∧
      (∀ x ∈ Ioo 0 r₀, ∃ T > 0, ∃ γ, IsLowerOrbitArc F 0 T γ ∧
        γ 0 = (x, 0) ∧ γ T = (lowerReturnMap F x, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) R₀) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.lowerVec (γ t)) ∧
        (x - lowerReturnMap F x) / (2 * (-F.pMinus (0, 0))) ≤ T ∧
        T ≤ (x - lowerReturnMap F x) / ((-F.pMinus (0, 0)) / 2)) ∧
      ((∀ x ∈ Ioo (-r₀) 0, 0 < returnDiff F x) → ∀ y ∈ Ioo 0 δ₀, 0 < returnDiff F y) ∧
      ((∀ x ∈ Ioo (-r₀) 0, returnDiff F x < 0) → ∀ y ∈ Ioo 0 δ₀, returnDiff F y < 0) ∧
      ((∀ y ∈ Ioo 0 r₀, 0 < returnDiff F y) → ∀ x ∈ Ioo (-δ₀) 0, 0 < returnDiff F x) ∧
      ((∀ y ∈ Ioo 0 r₀, returnDiff F y < 0) → ∀ x ∈ Ioo (-δ₀) 0, returnDiff F x < 0) ∧
      ((∀ x ∈ Ioo (-r₀) 0, returnDiff F x = 0) → ∀ y ∈ Ioo 0 δ₀, returnDiff F y = 0) ∧
      ((∀ y ∈ Ioo 0 r₀, returnDiff F y = 0) → ∀ x ∈ Ioo (-δ₀) 0, returnDiff F x = 0) := by
  obtain ⟨a₁, b₁, ha₁R, ha₁, hb₁, hb₁R, hu_n, hu_p, hu_inv, hu_anti, hu_cont,
    hucd_n, hucd_p, hu_arc⟩ := exists_upperReturnMap_props hm hFm hFf hR₀
  obtain ⟨a₂, b₂, ha₂R, ha₂, hb₂, hb₂R, hl_p, hl_n, hl_inv, hl_anti, hl_cont,
    hlcd_n, hlcd_p, hl_arc⟩ := exists_lowerReturnMap_props hm hFm hFf hR₀
  let r₀ := min (min (-a₁) b₁) (min (-a₂) b₂)
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (neg_pos.mpr ha₁) hb₁) (lt_min (neg_pos.mpr ha₂) hb₂)
  have hr₀_R : r₀ < R₀ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt hb₁R)
  have hsub1 : Ioo (-r₀) r₀ ⊆ Ioo a₁ b₁ := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (min (-a₁) b₁) (min (-a₂) b₂), min_le_left (-a₁) b₁],
      by linarith [hx.2, min_le_left (min (-a₁) b₁) (min (-a₂) b₂), min_le_right (-a₁) b₁]⟩
  have hsub2 : Ioo (-r₀) r₀ ⊆ Ioo a₂ b₂ := fun x hx ↦
    ⟨by linarith [hx.1, min_le_right (min (-a₁) b₁) (min (-a₂) b₂), min_le_left (-a₂) b₂],
      by linarith [hx.2, min_le_right (min (-a₁) b₁) (min (-a₂) b₂), min_le_right (-a₂) b₂]⟩
  have hsub1n : Ioo (-r₀) 0 ⊆ Ioo a₁ 0 :=
    fun x hx ↦ ⟨(hsub1 ⟨hx.1, hx.2.trans hr₀_pos⟩).1, hx.2⟩
  have hsub1p : Ioo 0 r₀ ⊆ Ioo 0 b₁ :=
    fun x hx ↦ ⟨hx.1, (hsub1 ⟨(neg_lt_zero.mpr hr₀_pos).trans hx.1, hx.2⟩).2⟩
  have hsub2n : Ioo (-r₀) 0 ⊆ Ioo a₂ 0 :=
    fun x hx ↦ ⟨(hsub2 ⟨hx.1, hx.2.trans hr₀_pos⟩).1, hx.2⟩
  have hsub2p : Ioo 0 r₀ ⊆ Ioo 0 b₂ :=
    fun x hx ↦ ⟨hx.1, (hsub2 ⟨(neg_lt_zero.mpr hr₀_pos).trans hx.1, hx.2⟩).2⟩
  have hchi_cont : ContinuousOn (returnDiff F) (Ioo (-r₀) r₀) := by
    have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
      funext (returnDiff_def F)
    rw [heq]; exact (hu_cont.mono hsub1).sub (hl_cont.mono hsub2)
  have hchicd_n : ContDiffOn ℝ m (returnDiff F) (Ioo (-r₀) 0) := by
    have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
      funext (returnDiff_def F)
    rw [heq]; exact (hucd_n.mono hsub1n).sub (hlcd_n.mono hsub2n)
  have hchicd_p : ContDiffOn ℝ m (returnDiff F) (Ioo 0 r₀) := by
    have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
      funext (returnDiff_def F)
    rw [heq]; exact (hucd_p.mono hsub1p).sub (hlcd_p.mono hsub2p)
  have hu_at0 : ContinuousAt (upperReturnMap F) 0 :=
    hu_cont.continuousAt (Ioo_mem_nhds ha₁ hb₁)
  have hl_at0 : ContinuousAt (lowerReturnMap F) 0 :=
    hl_cont.continuousAt (Ioo_mem_nhds ha₂ hb₂)
  have hu0 : Tendsto (upperReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [upperReturnMap_zero] using hu_at0.tendsto
  have hl0 : Tendsto (lowerReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [lowerReturnMap_zero] using hl_at0.tendsto
  have hnh : ∀ᶠ x in 𝓝 (0 : ℝ),
      |upperReturnMap F x| < r₀ ∧ |lowerReturnMap F x| < r₀ :=
    ((hu0.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos)).and
      (hl0.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr₀_pos) hr₀_pos))).mono fun x hx ↦
      ⟨abs_lt.mpr hx.1, abs_lt.mpr hx.2⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hnh
  let δ₀ := min r₀ δ₁
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀_pos hδ₁_pos
  have hδ₀_le : δ₀ ≤ r₀ := min_le_left _ _
  have hu_mn : MapsTo (upperReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀) := fun x hx ↦ by
    have hx_ball : x ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right r₀ δ₁], by linarith [hx.2, hδ₀_pos]⟩
    have hb := (hδ₁_sub hx_ball).1
    exact ⟨(hu_n (hsub1n ⟨by linarith [hx.1, hδ₀_le], hx.2⟩)).1, (abs_lt.mp hb).2⟩
  have hu_mp : MapsTo (upperReturnMap F) (Ioo 0 δ₀) (Ioo (-r₀) 0) := fun x hx ↦ by
    have hx_ball : x ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, hδ₀_pos], by linarith [hx.2, min_le_right r₀ δ₁]⟩
    have hb := (hδ₁_sub hx_ball).1
    exact ⟨(abs_lt.mp hb).1, (hu_p (hsub1p ⟨hx.1, hx.2.trans_le hδ₀_le⟩)).2⟩
  have hl_mn : MapsTo (lowerReturnMap F) (Ioo (-δ₀) 0) (Ioo 0 r₀) := fun x hx ↦ by
    have hx_ball : x ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right r₀ δ₁], by linarith [hx.2, hδ₀_pos]⟩
    have hb := (hδ₁_sub hx_ball).2
    exact ⟨(hl_n (hsub2n ⟨by linarith [hx.1, hδ₀_le], hx.2⟩)).1, (abs_lt.mp hb).2⟩
  have hl_mp : MapsTo (lowerReturnMap F) (Ioo 0 δ₀) (Ioo (-r₀) 0) := fun x hx ↦ by
    have hx_ball : x ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1, hδ₀_pos], by linarith [hx.2, min_le_right r₀ δ₁]⟩
    have hb := (hδ₁_sub hx_ball).2
    exact ⟨(abs_lt.mp hb).1, (hl_p (hsub2p ⟨hx.1, hx.2.trans_le hδ₀_le⟩)).2⟩
  have hiu_r0 : ∀ x ∈ Ioo (-r₀) r₀, upperReturnMap F (upperReturnMap F x) = x :=
    fun x hx ↦ hu_inv x (hsub1 hx)
  have hil_r0 : ∀ x ∈ Ioo (-r₀) r₀, lowerReturnMap F (lowerReturnMap F x) = x :=
    fun x hx ↦ hl_inv x (hsub2 hx)
  have hanti_u : StrictAntiOn (upperReturnMap F) (Ioo (-r₀) r₀) := hu_anti.mono hsub1
  refine ⟨r₀, δ₀, hδ₀_pos, hδ₀_le, hr₀_R, hu_mn, hu_mp, hl_mn, hl_mp, hiu_r0, hil_r0,
    hanti_u, hl_anti.mono hsub2, hu_cont.mono hsub1, hl_cont.mono hsub2, hchi_cont,
    hucd_n.mono hsub1n, hucd_p.mono hsub1p, hlcd_n.mono hsub2n, hlcd_p.mono hsub2p,
    hchicd_n, hchicd_p, fun x hx hne ↦ ?_, fun x hx ↦ hu_arc x (hsub1n hx),
    fun x hx ↦ hl_arc x (hsub2p hx), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hxn | hxp
    · exact ⟨mul_neg_of_neg_of_pos hxn (hu_n (hsub1n ⟨hx.1, hxn⟩)).1,
        mul_neg_of_neg_of_pos hxn (hl_n (hsub2n ⟨hx.1, hxn⟩)).1⟩
    · exact ⟨mul_neg_of_pos_of_neg hxp (hu_p (hsub1p ⟨hxp, hx.2⟩)).2,
        mul_neg_of_pos_of_neg hxp (hl_p (hsub2p ⟨hxp, hx.2⟩)).2⟩
  · intro hpos y hy
    let x := lowerReturnMap F y
    have hx_mem : x ∈ Ioo (-r₀) 0 := hl_mp hy
    have hlt : x < upperReturnMap F y := by
      have hxpos := hpos x hx_mem
      rw [returnDiff_def, sub_pos] at hxpos
      have hil_y : lowerReturnMap F x = y :=
        hil_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy.1, hy.2.trans_le hδ₀_le⟩
      rw [hil_y] at hxpos
      by_contra hle; push Not at hle
      have huy : upperReturnMap F y ∈ Ioo (-r₀) r₀ := by
        have h := hu_mp hy
        exact ⟨h.1, h.2.trans hr₀_pos⟩
      have h2 := hanti_u.antitoneOn huy ⟨hx_mem.1, hx_mem.2.trans hr₀_pos⟩ hle
      rw [hiu_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy.1, hy.2.trans_le hδ₀_le⟩] at h2
      linarith
    rw [returnDiff_def, sub_pos]; exact hlt
  · intro hneg y hy
    let x := lowerReturnMap F y
    have hx_mem : x ∈ Ioo (-r₀) 0 := hl_mp hy
    have hlt : upperReturnMap F y < x := by
      have hxneg := hneg x hx_mem
      rw [returnDiff_def, sub_neg] at hxneg
      have hil_y : lowerReturnMap F x = y :=
        hil_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy.1, hy.2.trans_le hδ₀_le⟩
      rw [hil_y] at hxneg
      by_contra hle; push Not at hle
      have huy : upperReturnMap F y ∈ Ioo (-r₀) r₀ := by
        have h := hu_mp hy
        exact ⟨h.1, h.2.trans hr₀_pos⟩
      have h2 := hanti_u.antitoneOn ⟨hx_mem.1, hx_mem.2.trans hr₀_pos⟩ huy hle
      rw [hiu_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy.1, hy.2.trans_le hδ₀_le⟩] at h2
      linarith
    rw [returnDiff_def, sub_neg]; exact hlt
  · intro hpos x hx
    let y := lowerReturnMap F x
    have hy_mem : y ∈ Ioo 0 r₀ := hl_mn hx
    have hlt : y < upperReturnMap F x := by
      have hypos := hpos y hy_mem
      rw [returnDiff_def, sub_pos] at hypos
      have hil_x : lowerReturnMap F y = x :=
        hil_r0 x ⟨by linarith [hx.1, hδ₀_le], hx.2.trans hr₀_pos⟩
      rw [hil_x] at hypos
      by_contra hle; push Not at hle
      have hux : upperReturnMap F x ∈ Ioo (-r₀) r₀ := by
        have h := hu_mn hx
        exact ⟨(neg_lt_zero.mpr hr₀_pos).trans h.1, h.2⟩
      have h2 := hanti_u.antitoneOn hux ⟨(neg_lt_zero.mpr hr₀_pos).trans hy_mem.1, hy_mem.2⟩ hle
      rw [hiu_r0 x ⟨by linarith [hx.1, hδ₀_le], hx.2.trans hr₀_pos⟩] at h2
      linarith
    rw [returnDiff_def, sub_pos]; exact hlt
  · intro hneg x hx
    let y := lowerReturnMap F x
    have hy_mem : y ∈ Ioo 0 r₀ := hl_mn hx
    have hlt : upperReturnMap F x < y := by
      have hyneg := hneg y hy_mem
      rw [returnDiff_def, sub_neg] at hyneg
      have hil_x : lowerReturnMap F y = x :=
        hil_r0 x ⟨by linarith [hx.1, hδ₀_le], hx.2.trans hr₀_pos⟩
      rw [hil_x] at hyneg
      by_contra hle; push Not at hle
      have hux : upperReturnMap F x ∈ Ioo (-r₀) r₀ := by
        have h := hu_mn hx
        exact ⟨(neg_lt_zero.mpr hr₀_pos).trans h.1, h.2⟩
      have h2 := hanti_u.antitoneOn ⟨(neg_lt_zero.mpr hr₀_pos).trans hy_mem.1, hy_mem.2⟩ hux hle
      rw [hiu_r0 x ⟨by linarith [hx.1, hδ₀_le], hx.2.trans hr₀_pos⟩] at h2
      linarith
    rw [returnDiff_def, sub_neg]; exact hlt
  · intro hzero y hy
    let x := lowerReturnMap F y
    have hx_mem : x ∈ Ioo (-r₀) 0 := hl_mp hy
    have h0 := hzero x hx_mem
    rw [returnDiff_def, sub_eq_zero] at h0
    have hyx : upperReturnMap F x = y := by
      rw [h0]; exact hil_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy.1, hy.2.trans_le hδ₀_le⟩
    have huy : upperReturnMap F y = x := by
      rw [← hyx]; exact hiu_r0 x ⟨hx_mem.1, hx_mem.2.trans hr₀_pos⟩
    rw [returnDiff_def, huy, sub_self]
  · intro hzero x hx
    let y := lowerReturnMap F x
    have hy_mem : y ∈ Ioo 0 r₀ := hl_mn hx
    have h0 := hzero y hy_mem
    rw [returnDiff_def, sub_eq_zero] at h0
    have hxy : upperReturnMap F y = x := by
      rw [h0]; exact hil_r0 x ⟨by linarith [hx.1, hδ₀_le], hx.2.trans hr₀_pos⟩
    have hux : upperReturnMap F x = y := by
      rw [← hxy]; exact hiu_r0 y ⟨(neg_lt_zero.mpr hr₀_pos).trans hy_mem.1, hy_mem.2⟩
    rw [returnDiff_def, hux, sub_self]

/-- Figure 82 punctured sign and zero symmetry for `χ = σ⁺ - σ⁻`: one-sided positivity,
negativity, or vanishing on a punctured interval around `0` holds iff it holds on a two-sided
neighborhood of `0`. -/
theorem exists_returnDiff_sign_symm {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) :
    ((∃ r > 0, ∀ x ∈ Ioo (-r) 0, 0 < returnDiff F x) ↔
      (∃ r > 0, ∀ y ∈ Ioo 0 r, 0 < returnDiff F y)) ∧
    ((∃ r > 0, ∀ x ∈ Ioo (-r) 0, returnDiff F x < 0) ↔
      (∃ r > 0, ∀ y ∈ Ioo 0 r, returnDiff F y < 0)) ∧
    ((∃ r > 0, ∀ x ∈ Ioo (-r) 0, returnDiff F x = 0) ↔
      (∃ r > 0, ∀ x ∈ Ioo (-r) r, returnDiff F x = 0)) ∧
    ((∃ r > 0, ∀ y ∈ Ioo 0 r, returnDiff F y = 0) ↔
      (∃ r > 0, ∀ x ∈ Ioo (-r) r, returnDiff F x = 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr, hpos⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hp1, _, _, _, _, _⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    exact ⟨δ₀, hδ₀, hp1 fun x hx ↦ hpos x ⟨by linarith [hx.1, hr₀_r], hx.2⟩⟩
  · rintro ⟨r, hr, hpos⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hp2, _, _, _⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    exact ⟨δ₀, hδ₀, hp2 fun y hy ↦ hpos y ⟨hy.1, hy.2.trans hr₀_r⟩⟩
  · rintro ⟨r, hr, hneg⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hn1, _, _, _, _⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    exact ⟨δ₀, hδ₀, hn1 fun x hx ↦ hneg x ⟨by linarith [hx.1, hr₀_r], hx.2⟩⟩
  · rintro ⟨r, hr, hneg⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hn2, _, _⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    exact ⟨δ₀, hδ₀, hn2 fun y hy ↦ hneg y ⟨hy.1, hy.2.trans hr₀_r⟩⟩
  · rintro ⟨r, hr, hz⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hz1, _⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    refine ⟨min r δ₀, lt_min hr hδ₀, fun x hx ↦ ?_⟩
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact hz x ⟨by linarith [hx.1, min_le_left r δ₀], hxn⟩
    · exact returnDiff_zero F
    · exact hz1 (fun u hu ↦ hz u ⟨by linarith [hu.1, hr₀_r], hu.2⟩) x
        ⟨hxp, hx.2.trans_le (min_le_right r δ₀)⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨r, hr, fun x hx ↦ hz x ⟨hx.1, hx.2.trans hr⟩⟩
  · rintro ⟨r, hr, hz⟩
    obtain ⟨r₀, δ₀, hδ₀, _, hr₀_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, hz2⟩ := exists_returnDiff_props (le_refl 1) hFm hFf hr
    refine ⟨min r δ₀, lt_min hr hδ₀, fun x hx ↦ ?_⟩
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · exact hz2 (fun u hu ↦ hz u ⟨hu.1, hu.2.trans hr₀_r⟩) x
        ⟨by linarith [hx.1, min_le_right r δ₀], hxn⟩
    · exact returnDiff_zero F
    · exact hz x ⟨hxp, hx.2.trans_le (min_le_left r δ₀)⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨r, hr, fun x hx ↦ hz x ⟨(neg_lt_zero.mpr hr).trans hx.1, hx.2⟩⟩

/-! ### 3. Crossing-Solution Lifts and 2D Entry Arcs onto `Σ \ {(0, 0)}` -/

/-- Any upper half-plane crossing arc `IsUpperOrbitArc F a b γ` defines a piecewise crossing
solution of `F` on `Icc a b`. -/
theorem isPiecewiseCrossingSol_of_isUpperOrbitArc {F : PlanarSwitchedField} {a b : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsUpperOrbitArc F a b γ) :
    IsPiecewiseCrossingSol F (Icc a b) γ := by
  refine ⟨hγ.2.1, ?_, ?_, ?_⟩
  · intro t ht hy
    have h1 : a < t :=
      lt_of_le_of_ne ht.1 fun h ↦ by rw [← h, hγ.2.2.2.1] at hy; exact lt_irrefl 0 hy
    have h2 : t < b :=
      lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hγ.2.2.2.2] at hy; exact lt_irrefl 0 hy
    exact (hγ.2.2.1 t ⟨h1, h2⟩).2.hasDerivWithinAt
  · intro t ht hy
    exfalso
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · rw [hγ.2.2.2.1] at hy; exact lt_irrefl 0 hy
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · rw [hγ.2.2.2.2] at hy; exact lt_irrefl 0 hy
      · linarith [(hγ.2.2.1 t ⟨h1, h2⟩).1]
  · intro t ht hy0 _
    have htb : t = a ∨ t = b := by
      by_contra hne
      push Not at hne
      have h1 : a < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
      have h2 : t < b := lt_of_le_of_ne ht.2 hne.2
      linarith [(hγ.2.2.1 t ⟨h1, h2⟩).1]
    refine ⟨b - a, sub_pos.mpr hγ.1, fun s hs hst hdist ↦ ?_⟩
    have hd := abs_lt.mp hdist
    have hs' : s ∈ Ioo a b := by
      rcases htb with rfl | rfl
      · exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hst), by linarith [hd.2]⟩
      · exact ⟨by linarith [hd.1], lt_of_le_of_ne hs.2 hst⟩
    exact (hγ.2.2.1 s hs').1.ne'

/-- Any lower half-plane crossing arc `IsLowerOrbitArc F a b γ` defines a piecewise crossing
solution of `F` on `Icc a b`. -/
theorem isPiecewiseCrossingSol_of_isLowerOrbitArc {F : PlanarSwitchedField} {a b : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsLowerOrbitArc F a b γ) :
    IsPiecewiseCrossingSol F (Icc a b) γ := by
  refine ⟨hγ.2.1, ?_, ?_, ?_⟩
  · intro t ht hy
    exfalso
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · rw [hγ.2.2.2.1] at hy; exact lt_irrefl 0 hy
    · rcases eq_or_lt_of_le ht.2 with rfl | h2
      · rw [hγ.2.2.2.2] at hy; exact lt_irrefl 0 hy
      · linarith [(hγ.2.2.1 t ⟨h1, h2⟩).1]
  · intro t ht hy
    have h1 : a < t :=
      lt_of_le_of_ne ht.1 fun h ↦ by rw [← h, hγ.2.2.2.1] at hy; exact lt_irrefl 0 hy
    have h2 : t < b :=
      lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hγ.2.2.2.2] at hy; exact lt_irrefl 0 hy
    exact (hγ.2.2.1 t ⟨h1, h2⟩).2.hasDerivWithinAt
  · intro t ht hy0 _
    have htb : t = a ∨ t = b := by
      by_contra hne
      push Not at hne
      have h1 : a < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
      have h2 : t < b := lt_of_le_of_ne ht.2 hne.2
      linarith [(hγ.2.2.1 t ⟨h1, h2⟩).1]
    refine ⟨b - a, sub_pos.mpr hγ.1, fun s hs hst hdist ↦ ?_⟩
    have hd := abs_lt.mp hdist
    have hs' : s ∈ Ioo a b := by
      rcases htb with rfl | rfl
      · exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hst), by linarith [hd.2]⟩
      · exact ⟨by linarith [hd.1], lt_of_le_of_ne hs.2 hst⟩
    exact (hγ.2.2.1 s hs').1.ne

/-- Local lower half-plane entry onto `Σ \ {(0, 0)}`: for any `C¹_*` forward sewed focus `F` and
target radius `ε > 0`, there exists `ρ > 0` such that every `(x₀, y₀) ∈ ball (0 : ℝ × ℝ) ρ` with
`y₀ < 0` flows forward along a `C¹`-regular lower trajectory inside `ball (0 : ℝ × ℝ) ε` to hit
`(x₁, 0)` with `-ε < x₁ < 0` in finite time `T > 0`. -/
theorem exists_lowerHalfPlane_entry {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x₀ y₀ : ℝ, (x₀, y₀) ∈ ball (0 : ℝ × ℝ) ρ → y₀ < 0 →
      ∃ T > 0, ∃ x₁ ∈ Ioo (-ε) 0, ∃ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Icc 0 T) ∧
        (∀ t ∈ Ico 0 T, (γ t).2 < 0 ∧ HasDerivAt γ (F.lowerVec (γ t)) t) ∧
        γ 0 = (x₀, y₀) ∧ γ T = (x₁, 0) ∧
        (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ε) ∧
        (∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F.lowerVec (γ t)) := by
  have hFm' : IsCkStarNearOrigin 1 F.lowerFlip.xFlip := hFm.lowerFlip.xFlip
  have hFf' : IsForwardSewedFocus F.lowerFlip.xFlip :=
    isForwardSewedFocus_xFlip_iff.mpr (isForwardSewedFocus_lowerFlip_iff.mpr hFf)
  obtain ⟨ρ, hρ_pos, hupper⟩ := exists_upperHalfPlane_entry hFm' hFf' hε
  refine ⟨ρ, hρ_pos, fun x₀ y₀ hz hy₀ ↦ ?_⟩
  have hzn : (-x₀, -y₀) ∈ ball (0 : ℝ × ℝ) ρ := by
    simpa [mem_ball_zero_iff, Prod.norm_def] using hz
  obtain ⟨T, hT, x₁, hx₁, η, hη_cont, hη_in, hη0, hηT, hball, hsm⟩ :=
    hupper (-x₀) (-y₀) hzn (neg_pos.mpr hy₀)
  let N : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (-(η t).1, -(η t).2)
  have hγ_eq : γ = fun t ↦ N (η t) := by ext t <;> simp [γ, N]
  refine ⟨T, hT, -x₁, ⟨neg_lt_neg hx₁.2, neg_lt_zero.mpr hx₁.1⟩, γ, ?_, fun t ht ↦ ?_,
    by simp [γ, hη0], by simp [γ, hηT], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hγ_eq]; exact N.continuous.continuousOn.comp hη_cont (fun _ _ ↦ mem_univ _)
  · obtain ⟨hy, hd⟩ := hη_in t ht
    refine ⟨neg_lt_zero.mpr hy, ?_⟩
    have hdN : HasDerivAt (fun s ↦ N (η s)) (N (F.lowerFlip.xFlip.upperVec (η t))) t :=
      N.hasFDerivAt.comp_hasDerivAt t hd
    rw [← hγ_eq] at hdN
    refine hdN.congr_deriv ?_
    ext <;> simp [γ, N]
  · simpa [γ, mem_ball_zero_iff, Prod.norm_def] using hball t ht
  · let flipN : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.1, -z.2)
    have hfl : ContDiffAt ℝ 1 flipN (γ t) := (contDiff_fst.neg.prodMk contDiff_snd.neg).contDiffAt
    have hfl' : ContDiffAt ℝ 1 flipN (F.lowerFlip.xFlip.upperVec (flipN (γ t))) :=
      (contDiff_fst.neg.prodMk contDiff_snd.neg).contDiffAt
    have hcd : ContDiffAt ℝ 1 F.lowerFlip.xFlip.upperVec (flipN (γ t)) := by
      simpa [flipN, γ] using hsm t ht
    refine (hfl'.comp (γ t) (hcd.comp (γ t) hfl)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    ext <;> simp [flipN]

/-- Local 2D entry onto `Σ \ {(0, 0)}`: for any `C¹_*` forward sewed focus `F` and `ε > 0`,
there exists `ρ > 0` (`ρ ≤ ε`) such that every nonzero point `z₀ ∈ ball 0 ρ` flows forward
inside `ball 0 ε` along a piecewise crossing solution `γ` on `[0, T]` (`T ≥ 0`) to a punctured
axis point `(x₁, 0)` with `x₁ ∈ Ioo (-ε) ε \ {0}`. -/
theorem exists_entry_to_Sigma_Ioo {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ ε ∧ ∀ z₀ ∈ ball (0 : ℝ × ℝ) ρ, z₀ ≠ (0 : ℝ × ℝ) →
      ∃ T ≥ 0, ∃ x₁ ∈ Ioo (-ε) ε, x₁ ≠ 0 ∧ ∃ γ : ℝ → ℝ × ℝ,
        IsPiecewiseCrossingSol F (Icc 0 T) γ ∧
        γ 0 = z₀ ∧ γ T = (x₁, 0) ∧
        ∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ε := by
  obtain ⟨ρ₁, hρ₁, hup⟩ := exists_upperHalfPlane_entry hFm hFf hε
  obtain ⟨ρ₂, hρ₂, hlo⟩ := exists_lowerHalfPlane_entry hFm hFf hε
  let ρ := min ε (min ρ₁ ρ₂)
  have hρ_pos : 0 < ρ := lt_min hε (lt_min hρ₁ hρ₂)
  refine ⟨ρ, hρ_pos, min_le_left _ _, fun z₀ hz hne ↦ ?_⟩
  rcases lt_trichotomy z₀.2 0 with hyneg | hy0 | hypos
  · have hz2 : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
    obtain ⟨T, hT, x₁, hx₁, γ, hcont, hin, hg0, hgT, hball, _⟩ := hlo z₀.1 z₀.2 hz2 hyneg
    refine ⟨T, hT.le, x₁, ⟨hx₁.1, hx₁.2.trans hε⟩, hx₁.2.ne, γ,
      ⟨hcont, ?_, ?_, ?_⟩, by simpa using hg0, hgT, hball⟩
    · intro t ht hy
      exfalso
      rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [hgT] at hy; exact lt_irrefl 0 hy
      · linarith [(hin t ⟨ht.1, htT⟩).1]
    · intro t ht hy
      have htT : t < T := lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hgT] at hy; exact lt_irrefl 0 hy
      exact (hin t ⟨ht.1, htT⟩).2.hasDerivWithinAt
    · intro t ht _ _
      have htT : t = T := by
        by_contra hne'
        linarith [(hin t ⟨ht.1, lt_of_le_of_ne ht.2 hne'⟩).1]
      refine ⟨1, zero_lt_one, fun s hs hst _ ↦ ?_⟩
      have hsT : s < T := lt_of_le_of_ne hs.2 (by rwa [← htT])
      exact (hin s ⟨hs.1, hsT⟩).1.ne
  · have hx0 : z₀.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hy0)
    have hzx : z₀.1 ∈ Ioo (-ε) ε := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
      have h1 : |z₀.1| < ε := by
        simpa [Real.norm_eq_abs] using hz.1.trans_le (min_le_left _ _)
      exact abs_lt.mp h1
    refine ⟨0, le_rfl, z₀.1, hzx, hx0, fun _ ↦ z₀, ?_, rfl,
      Prod.ext rfl hy0, fun _ _ ↦ ball_subset_ball (min_le_left _ _) hz⟩
    refine ⟨continuousOn_const, fun t _ hy ↦ by exfalso; linarith,
      fun t _ hy ↦ by exfalso; linarith, fun t ht _ _ ↦ ⟨1, zero_lt_one, fun s hs hst _ ↦ ?_⟩⟩
    exfalso; exact hst (by linarith [ht.1, ht.2, hs.1, hs.2])
  · have hz1 : (z₀.1, z₀.2) ∈ ball (0 : ℝ × ℝ) ρ₁ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
    obtain ⟨T, hT, x₁, hx₁, γ, hcont, hin, hg0, hgT, hball, _⟩ := hup z₀.1 z₀.2 hz1 hypos
    refine ⟨T, hT.le, x₁, ⟨(neg_lt_zero.mpr hε).trans hx₁.1, hx₁.2⟩, hx₁.1.ne', γ,
      ⟨hcont, ?_, ?_, ?_⟩, by simpa using hg0, hgT, hball⟩
    · intro t ht hy
      have htT : t < T := lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hgT] at hy; exact lt_irrefl 0 hy
      exact (hin t ⟨ht.1, htT⟩).2.hasDerivWithinAt
    · intro t ht hy
      exfalso
      rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [hgT] at hy; exact lt_irrefl 0 hy
      · linarith [(hin t ⟨ht.1, htT⟩).1]
    · intro t ht _ _
      have htT : t = T := by
        by_contra hne'
        linarith [(hin t ⟨ht.1, lt_of_le_of_ne ht.2 hne'⟩).1]
      refine ⟨1, zero_lt_one, fun s hs hst _ ↦ ?_⟩
      have hsT : s < T := lt_of_le_of_ne hs.2 (by rwa [← htT])
      exact (hin s ⟨hs.1, hsT⟩).1.ne'

end Papers.arxiv_2306_09743
