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

public import Papers.arxiv_2306_09743.ArcUniqueness

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Uniqueness of Piecewise Crossing Solutions

Proves forward uniqueness in a neighborhood of the origin for piecewise crossing solutions of any
`C¹_*` sewed focus (`isPiecewiseCrossingSol_eqOn_of_mem_ball`), defines phase-space periodic
crossing orbits and local sewed centres (`IsPeriodicCrossingOrbitFrom`,
`IsLocalSewedCentre`), and provides arc-following uniqueness lemmas used for periodic-orbit and
infinite-time trajectory constructions.

## Main declarations

* `isPiecewiseCrossingSol_eqOn_of_mem_ball`: forward uniqueness of `IsPiecewiseCrossingSol`
  inside `ball (0 : ℝ × ℝ) ρ₀` up to reaching `(0, 0)` for any `C¹_*` sewed focus.
* `IsPeriodicCrossingOrbitFrom`, `IsLocalSewedCentre`: phase-space periodic crossing
  orbit predicate and local sewed centre property.
* `isPiecewiseCrossingSol_follow_upperArc`, `isPiecewiseCrossingSol_follow_lowerArc`:
  uniqueness along `C¹`-regular upper and lower half-plane crossing arcs.
* `isPiecewiseCrossingSol_congr`, `isPiecewiseCrossingSol_glue_Icc`,
  `isPiecewiseCrossingSol_glue_Ici`: congruence and finite/infinite gluing along crossing
  points on `Σ \ {(0, 0)}`.

## Source correspondence

* Sections 2 and 3 (forward trajectory uniqueness and sewed-centre characterization setup) of
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Local Forward Uniqueness of Smooth and Piecewise Crossing Solutions -/

private lemma hasDerivWithinAt_Ici_of_continuousOn_Icc {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (v (γ t)) t) (hv : ContinuousAt v (γ a)) :
    HasDerivWithinAt γ (v (γ a)) (Ici a) a := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    ((hcont.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT hab) ?_
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
  have hγa : Tendsto γ (𝓝[>] a) (𝓝 (γ a)) :=
    (hcont.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left hle
  refine (hv.tendsto.comp hγa).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact (hderiv t ht).deriv.symm

private lemma sol_eq_on_of_contDiffAt {v : ℝ × ℝ → ℝ × ℝ} {Δ : ℝ} {γ η : ℝ → ℝ × ℝ}
    (hγc : ContinuousOn γ (Icc 0 Δ)) (hηc : ContinuousOn η (Icc 0 Δ))
    (hγd : ∀ t ∈ Ioo 0 Δ, HasDerivAt γ (v (γ t)) t)
    (hηd : ∀ t ∈ Ioo 0 Δ, HasDerivAt η (v (η t)) t)
    (hγv : ∀ t ∈ Icc 0 Δ, ContDiffAt ℝ 1 v (γ t))
    (hstart : γ 0 = η 0) :
    ∀ s ∈ Icc 0 Δ, γ s = η s := by
  let D : Set ℝ := {s ∈ Icc 0 Δ | γ s ≠ η s}
  by_contra hne_all
  push Not at hne_all
  obtain ⟨s_bad, hs_bad_mem, hs_bad_ne⟩ := hne_all
  have hD_ne : D.Nonempty := ⟨s_bad, hs_bad_mem, hs_bad_ne⟩
  have hD_bdd : BddBelow D := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf D
  have ht₁_mem : t₁ ∈ Icc 0 Δ :=
    ⟨le_csInf hD_ne fun _ hs ↦ hs.1.1,
      (csInf_le hD_bdd ⟨hs_bad_mem, hs_bad_ne⟩).trans hs_bad_mem.2⟩
  have heq_left : ∀ s ∈ Ico 0 t₁, γ s = η s := fun s hs ↦ by
    by_contra hne
    exact notMem_of_lt_csInf hs.2 hD_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, hne⟩
  have ht₁_eq : γ t₁ = η t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with ht0 | htpos
    · simpa [← ht0] using hstart
    · have hle : 𝓝[<] t₁ ≤ 𝓝[Icc 0 Δ] t₁ :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT htpos)
          fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.2⟩)
      have hγt : Tendsto γ (𝓝[<] t₁) (𝓝 (γ t₁)) :=
        (hγc.continuousWithinAt ht₁_mem).mono_left hle
      have hηt : Tendsto η (𝓝[<] t₁) (𝓝 (η t₁)) :=
        (hηc.continuousWithinAt ht₁_mem).mono_left hle
      have hagree : γ =ᶠ[𝓝[<] t₁] η := by
        filter_upwards [Ico_mem_nhdsLT htpos] with s hs
        exact heq_left s hs
      exact tendsto_nhds_unique hγt (hηt.congr' hagree.symm)
  have ht₁_lt : t₁ < Δ := by
    refine lt_of_le_of_ne ht₁_mem.2 fun hEq ↦ ?_
    have hΔ_not : Δ ∉ D := fun ⟨_, hne⟩ ↦ hne (hEq ▸ ht₁_eq)
    have hs_lt : s_bad < Δ := lt_of_le_of_ne hs_bad_mem.2 fun hEq2 ↦
      hΔ_not (hEq2 ▸ ⟨hs_bad_mem, hs_bad_ne⟩)
    have hle : t₁ ≤ s_bad := csInf_le hD_bdd ⟨hs_bad_mem, hs_bad_ne⟩
    linarith
  have hv_at : ContDiffAt ℝ 1 v (γ t₁) := hγv t₁ ht₁_mem
  obtain ⟨K, u, hu, hlip⟩ := hv_at.exists_lipschitzOnWith
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp hu
  have hle_right : 𝓝[≥] t₁ ≤ 𝓝[Icc 0 Δ] t₁ :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsGE ht₁_lt)
      fun _ hs ↦ ⟨ht₁_mem.1.trans hs.1, hs.2.le⟩)
  have hγt_mem : ∀ᶠ s in 𝓝[≥] t₁, γ s ∈ ball (γ t₁) ρ :=
    ((hγc.continuousWithinAt ht₁_mem).mono_left hle_right).eventually (ball_mem_nhds _ hρpos)
  have hηt_mem : ∀ᶠ s in 𝓝[≥] t₁, η s ∈ ball (γ t₁) ρ := by
    rw [ht₁_eq]
    exact ((hηc.continuousWithinAt ht₁_mem).mono_left hle_right).eventually
      (ball_mem_nhds _ hρpos)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hγt_mem.and hηt_mem)
  let δ := min (δ₁ - t₁) (Δ - t₁)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁_lt)
  have htδ_le : t₁ + δ ≤ Δ := by linarith [min_le_right (δ₁ - t₁) (Δ - t₁)]
  have htδ_le1 : t₁ + δ ≤ δ₁ := by linarith [min_le_left (δ₁ - t₁) (Δ - t₁)]
  have hsub_Icc : Icc t₁ (t₁ + δ) ⊆ Icc 0 Δ := fun _ hs ↦
    ⟨ht₁_mem.1.trans hs.1, hs.2.trans htδ_le⟩
  have heq_right : EqOn γ η (Icc t₁ (t₁ + δ)) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ v z)
      (s := fun _ ↦ ball (γ t₁) ρ) (K := K) (fun _ _ ↦ hlip.mono hρsub)
      (hγc.mono hsub_Icc) (fun s hs ↦ ?_) (fun s hs ↦ (hsub₁ ⟨hs.1, hs.2.le.trans htδ_le1⟩).1)
      (hηc.mono hsub_Icc) (fun s hs ↦ ?_) (fun s hs ↦ (hsub₁ ⟨hs.1, hs.2.le.trans htδ_le1⟩).2)
      ht₁_eq
    · rcases eq_or_lt_of_le hs.1 with rfl | hslt
      · exact hasDerivWithinAt_Ici_of_continuousOn_Icc (by linarith) (hγc.mono hsub_Icc)
          (fun w hw ↦ hγd w ⟨ht₁_mem.1.trans_lt hw.1, hw.2.trans_le htδ_le⟩) hv_at.continuousAt
      · exact (hγd s ⟨ht₁_mem.1.trans_lt hslt, hs.2.trans_le htδ_le⟩).hasDerivWithinAt
    · rcases eq_or_lt_of_le hs.1 with rfl | hslt
      · have hvη : ContinuousAt v (η t₁) := by rw [← ht₁_eq]; exact hv_at.continuousAt
        exact hasDerivWithinAt_Ici_of_continuousOn_Icc (by linarith) (hηc.mono hsub_Icc)
          (fun w hw ↦ hηd w ⟨ht₁_mem.1.trans_lt hw.1, hw.2.trans_le htδ_le⟩) hvη
      · exact (hηd s ⟨ht₁_mem.1.trans_lt hslt, hs.2.trans_le htδ_le⟩).hasDerivWithinAt
  have hle_t₁ : t₁ + δ ≤ t₁ := by
    refine le_csInf hD_ne fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge s t₁ with hslt | hsge
    · exact hs.2 (heq_left s ⟨hs.1.1, hslt⟩)
    · exact hs.2 (heq_right ⟨hsge, hlt.le⟩)
  linarith

private lemma same_sign_near_zero_of_isSewedFocus {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFs : IsSewedFocus F) :
    ∃ ρ₀ > 0, ContDiffOn ℝ 1 F.upperVec (ball (0 : ℝ × ℝ) ρ₀) ∧
      ContDiffOn ℝ 1 F.lowerVec (ball (0 : ℝ × ℝ) ρ₀) ∧
      ∀ x ∈ Ioo (-ρ₀) ρ₀, x ≠ 0 →
        (0 < F.qPlus (x, 0) ∧ 0 < F.qMinus (x, 0)) ∨
        (F.qPlus (x, 0) < 0 ∧ F.qMinus (x, 0) < 0) := by
  obtain ⟨U, hU, _, hUk⟩ := hFm
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hV : ∃ r₂ > 0, ∀ x ∈ Ioo (-r₂) r₂, x ≠ 0 →
      (0 < F.qPlus (x, 0) ∧ 0 < F.qMinus (x, 0)) ∨
      (F.qPlus (x, 0) < 0 ∧ F.qMinus (x, 0) < 0) := by
    rw [isSewedFocus_def] at hFs
    rcases hFs with hFf | hFr
    · obtain ⟨V, hV, hVq⟩ := hFf.2.2.2.2
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨r₂, hr₂, fun x hx hne ↦ ?_⟩
      have hmem : x ∈ ball (0 : ℝ) r₂ := by simpa [Real.dist_eq, abs_lt] using hx
      obtain ⟨hq1, hq2⟩ := hVq x (hr₂_sub hmem) hne
      rcases lt_or_gt_of_ne hne with hxn | hxp
      · exact Or.inl ⟨pos_of_mul_neg_right hq1 hxn.le, pos_of_mul_neg_right hq2 hxn.le⟩
      · exact Or.inr ⟨neg_of_mul_neg_right hq1 hxp.le, neg_of_mul_neg_right hq2 hxp.le⟩
    · obtain ⟨V, hV, hVq⟩ := hFr.2.2.2.2
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨r₂, hr₂, fun x hx hne ↦ ?_⟩
      have hmem : x ∈ ball (0 : ℝ) r₂ := by simpa [Real.dist_eq, abs_lt] using hx
      obtain ⟨hq1, hq2⟩ := hVq x (hr₂_sub hmem) hne
      rw [F.timeReverse_qPlus] at hq1
      rw [F.timeReverse_qMinus] at hq2
      have hq1' : 0 < x * F.qPlus (x, 0) := by linarith
      have hq2' : 0 < x * F.qMinus (x, 0) := by linarith
      rcases lt_or_gt_of_ne hne with hxn | hxp
      · exact Or.inr ⟨neg_of_mul_pos_right hq1' hxn.le, neg_of_mul_pos_right hq2' hxn.le⟩
      · exact Or.inl ⟨pos_of_mul_pos_right hq1' hxp.le, pos_of_mul_pos_right hq2' hxp.le⟩
  obtain ⟨r₂, hr₂, hsign⟩ := hV
  let ρ₀ := min r₁ r₂
  have hρ₀ : 0 < ρ₀ := lt_min hr₁ hr₂
  have hball : ball (0 : ℝ × ℝ) ρ₀ ⊆ U :=
    (ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  exact ⟨ρ₀, hρ₀, hUk.1.mono hball, hUk.2.mono hball, fun x hx hne ↦
    hsign x ⟨by linarith [hx.1, min_le_right r₁ r₂],
      by linarith [hx.2, min_le_right r₁ r₂]⟩ hne⟩

private lemma crossing_const_sign_Ioc {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b)) (hnz : ∀ t ∈ Ioc a b, (γ t).2 ≠ 0) :
    (∀ t ∈ Ioc a b, 0 < (γ t).2) ∨ (∀ t ∈ Ioc a b, (γ t).2 < 0) := by
  have hb_ne := hnz b (right_mem_Ioc.mpr hab)
  rcases lt_or_gt_of_ne hb_ne with hbn | hbp
  · right
    intro t ht
    by_contra hge
    have hpos : 0 < (γ t).2 := lt_of_le_of_ne (not_lt.mp hge) (hnz t ht).symm
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exact absurd hpos (not_lt_of_gt hbn)
    · have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1.le
      obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc' htb.le
        (continuous_snd.comp_continuousOn (hcont.mono hsub)) ⟨hbn.le, hpos.le⟩
      exact hnz s ⟨ht.1.trans_le hs_mem.1, hs_mem.2⟩ hs_zero
  · left
    intro t ht
    by_contra hle
    have hneg : (γ t).2 < 0 := lt_of_le_of_ne (not_lt.mp hle) (hnz t ht)
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exact absurd hneg (not_lt_of_gt hbp)
    · have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1.le
      obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc htb.le
        (continuous_snd.comp_continuousOn (hcont.mono hsub)) ⟨hneg.le, hbp.le⟩
      exact hnz s ⟨ht.1.trans_le hs_mem.1, hs_mem.2⟩ hs_zero

private lemma crossing_upper_of_q_pos {F : PlanarSwitchedField} {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hnz : ∀ t ∈ Ioc a b, (γ t).2 ≠ 0)
    (hlo : ∀ t ∈ Ioo a b, (γ t).2 < 0 → HasDerivAt γ (F.lowerVec (γ t)) t)
    (hqm : ∀ t ∈ Ioo a b, 0 < F.qMinus (γ t))
    (ha0 : (γ a).2 = 0) :
    ∀ t ∈ Ioc a b, 0 < (γ t).2 := by
  rcases crossing_const_sign_Ioc hab hcont hnz with hpos | hneg
  · exact hpos
  · exfalso
    have hmono : StrictMonoOn (fun t ↦ (γ t).2) (Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        (continuous_snd.comp_continuousOn hcont) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hderiv_y : HasDerivAt (fun s ↦ (γ s).2) (F.qMinus (γ t)) t :=
        (hlo t ht (hneg t (Ioo_subset_Ioc_self ht))).snd
      rw [hderiv_y.deriv]
      exact hqm t ht
    have hlt := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    have hbn := hneg b (right_mem_Ioc.mpr hab)
    linarith

private lemma crossing_lower_of_q_neg {F : PlanarSwitchedField} {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hnz : ∀ t ∈ Ioc a b, (γ t).2 ≠ 0)
    (hup : ∀ t ∈ Ioo a b, 0 < (γ t).2 → HasDerivAt γ (F.upperVec (γ t)) t)
    (hqp : ∀ t ∈ Ioo a b, F.qPlus (γ t) < 0)
    (ha0 : (γ a).2 = 0) :
    ∀ t ∈ Ioc a b, (γ t).2 < 0 := by
  rcases crossing_const_sign_Ioc hab hcont hnz with hpos | hneg
  · exfalso
    have hanti : StrictAntiOn (fun t ↦ (γ t).2) (Icc a b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a b)
        (continuous_snd.comp_continuousOn hcont) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hderiv_y : HasDerivAt (fun s ↦ (γ s).2) (F.qPlus (γ t)) t :=
        (hup t ht (hpos t (Ioo_subset_Ioc_self ht))).snd
      rw [hderiv_y.deriv]
      exact hqp t ht
    have hlt := hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    have hbp := hpos b (right_mem_Ioc.mpr hab)
    linarith
  · exact hneg

private lemma sol_eq_on_shift_Icc {v : ℝ × ℝ → ℝ × ℝ} {ρ₀ t₁ δ T : ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (ball (0 : ℝ × ℝ) ρ₀)) (ht₁ : 0 ≤ t₁) (htδ : t₁ + δ ≤ T)
    {γ η : ℝ → ℝ × ℝ} (hγc : ContinuousOn γ (Icc 0 T)) (hηc : ContinuousOn η (Icc 0 T))
    (hγd : ∀ t ∈ Ioo t₁ (t₁ + δ), HasDerivAt γ (v (γ t)) t)
    (hηd : ∀ t ∈ Ioo t₁ (t₁ + δ), HasDerivAt η (v (η t)) t)
    (hγb : ∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ρ₀) (heq : γ t₁ = η t₁) :
    EqOn γ η (Icc t₁ (t₁ + δ)) := by
  have hIcc : Icc t₁ (t₁ + δ) ⊆ Icc 0 T := fun _ hs ↦ ⟨ht₁.trans hs.1, hs.2.trans htδ⟩
  intro t ht
  have heq_shift := sol_eq_on_of_contDiffAt (v := v) (Δ := δ)
    (γ := fun s ↦ γ (t₁ + s)) (η := fun s ↦ η (t₁ + s))
    (hγc.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
      hIcc ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (hηc.comp (continuousOn_const.add continuousOn_id) fun s hs ↦
      hIcc ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s hs ↦ by
      have hts : t₁ + s ∈ Ioo t₁ (t₁ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [Function.comp_def] using (hγd (t₁ + s) hts).scomp s ((hasDerivAt_id s).const_add t₁))
    (fun s hs ↦ by
      have hts : t₁ + s ∈ Ioo t₁ (t₁ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simpa [Function.comp_def] using (hηd (t₁ + s) hts).scomp s ((hasDerivAt_id s).const_add t₁))
    (fun s hs ↦ hv_cd.contDiffAt (isOpen_ball.mem_nhds
      (hγb (t₁ + s) (hIcc ⟨by linarith [hs.1], by linarith [hs.2]⟩))))
    (by simpa using heq) (t - t₁) ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  simpa [add_sub_cancel] using heq_shift

private lemma isPiecewiseCrossingSol_local_eq_right {F : PlanarSwitchedField} {ρ₀ T t₁ : ℝ}
    (hup_cd : ContDiffOn ℝ 1 F.upperVec (ball (0 : ℝ × ℝ) ρ₀))
    (hlo_cd : ContDiffOn ℝ 1 F.lowerVec (ball (0 : ℝ × ℝ) ρ₀))
    (hsign : ∀ x ∈ Ioo (-ρ₀) ρ₀, x ≠ 0 →
      (0 < F.qPlus (x, 0) ∧ 0 < F.qMinus (x, 0)) ∨
      (F.qPlus (x, 0) < 0 ∧ F.qMinus (x, 0) < 0))
    {γ η : ℝ → ℝ × ℝ} (ht₁ : t₁ ∈ Ico 0 T)
    (hγ : IsPiecewiseCrossingSol F (Icc 0 T) γ) (hη : IsPiecewiseCrossingSol F (Icc 0 T) η)
    (heq : γ t₁ = η t₁) (hne0 : γ t₁ ≠ (0, 0))
    (hγb : ∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ρ₀) :
    ∃ δ > 0, t₁ + δ ≤ T ∧ EqOn γ η (Icc t₁ (t₁ + δ)) := by
  have ht₁_mem : t₁ ∈ Icc 0 T := Ico_subset_Icc_self ht₁
  have hle_right : 𝓝[≥] t₁ ≤ 𝓝[Icc 0 T] t₁ :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsGE ht₁.2)
      fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2.le⟩)
  have hγ_tend : Tendsto γ (𝓝[≥] t₁) (𝓝 (γ t₁)) :=
    (hγ.1.continuousWithinAt ht₁_mem).mono_left hle_right
  have hη_tend : Tendsto η (𝓝[≥] t₁) (𝓝 (γ t₁)) := by
    rw [heq]; exact (hη.1.continuousWithinAt ht₁_mem).mono_left hle_right
  have hup_deriv : ∀ t ∈ Ioo 0 T, 0 < (γ t).2 → HasDerivAt γ (F.upperVec (γ t)) t :=
    fun t ht hy ↦ (hγ.2.1 t (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hup_deriv_η : ∀ t ∈ Ioo 0 T, 0 < (η t).2 → HasDerivAt η (F.upperVec (η t)) t :=
    fun t ht hy ↦ (hη.2.1 t (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hlo_deriv : ∀ t ∈ Ioo 0 T, (γ t).2 < 0 → HasDerivAt γ (F.lowerVec (γ t)) t :=
    fun t ht hy ↦ (hγ.2.2.1 t (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hlo_deriv_η : ∀ t ∈ Ioo 0 T, (η t).2 < 0 → HasDerivAt η (F.lowerVec (η t)) t :=
    fun t ht hy ↦ (hη.2.2.1 t (Ioo_subset_Icc_self ht) hy).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rcases lt_trichotomy (γ t₁).2 0 with hyneg | hy0 | hypos
  · have hmem_ev := (hγ_tend.eventually ((continuous_snd.continuousAt (x := γ t₁)).preimage_mem_nhds
        (Iio_mem_nhds hyneg))).and
      (hη_tend.eventually ((continuous_snd.continuousAt (x := γ t₁)).preimage_mem_nhds
        (Iio_mem_nhds hyneg)))
    obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem_ev
    let δ := min (δ₁ - t₁) (T - t₁)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁.2)
    have htδ : t₁ + δ ≤ T := by linarith [min_le_right (δ₁ - t₁) (T - t₁)]
    have htδ1 : t₁ + δ ≤ δ₁ := by linarith [min_le_left (δ₁ - t₁) (T - t₁)]
    refine ⟨δ, hδ, htδ, sol_eq_on_shift_Icc hlo_cd ht₁.1 htδ hγ.1 hη.1
      (fun t ht ↦ hlo_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
        (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).1)
      (fun t ht ↦ hlo_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
        (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).2)
      hγb heq⟩
  · have hη_eq : η t₁ = γ t₁ := heq.symm
    have hη_y0 : (η t₁).2 = 0 := by rw [hη_eq]; exact hy0
    have hη_ne0 : η t₁ ≠ (0, 0) := by rw [hη_eq]; exact hne0
    obtain ⟨ε₁, hε₁, hloc₁⟩ := hγ.2.2.2 t₁ ht₁_mem hy0 hne0
    obtain ⟨ε₂, hε₂, hloc₂⟩ := hη.2.2.2 t₁ ht₁_mem hη_y0 hη_ne0
    have hx_ne : (γ t₁).1 ≠ 0 := fun h0 ↦ hne0 (Prod.ext h0 hy0)
    have hγt_ball := hγb t₁ ht₁_mem
    have hpt_eq : ((γ t₁).1, (0 : ℝ)) = γ t₁ := Prod.ext rfl hy0.symm
    have hx_mem : (γ t₁).1 ∈ Ioo (-ρ₀) ρ₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hγt_ball
      simpa [Real.norm_eq_abs] using abs_lt.mp hγt_ball.1
    have hq_cont_up : ContinuousAt F.upperVec (γ t₁) :=
      (hup_cd.continuousOn.continuousWithinAt hγt_ball).continuousAt (isOpen_ball.mem_nhds hγt_ball)
    have hq_cont_lo : ContinuousAt F.lowerVec (γ t₁) :=
      (hlo_cd.continuousOn.continuousWithinAt hγt_ball).continuousAt (isOpen_ball.mem_nhds hγt_ball)
    have hqp_cont : ContinuousAt F.qPlus (γ t₁) := continuous_snd.continuousAt.comp hq_cont_up
    have hqm_cont : ContinuousAt F.qMinus (γ t₁) := continuous_snd.continuousAt.comp hq_cont_lo
    rcases hsign (γ t₁).1 hx_mem hx_ne with ⟨hqp, hqm⟩ | ⟨hqp, hqm⟩
    · rw [hpt_eq] at hqp hqm
      have hmem_ev :=
        ((hγ_tend.eventually (hqp_cont.preimage_mem_nhds (Ioi_mem_nhds hqp))).and
          (hγ_tend.eventually (hqm_cont.preimage_mem_nhds (Ioi_mem_nhds hqm)))).and
        ((hη_tend.eventually (hqp_cont.preimage_mem_nhds (Ioi_mem_nhds hqp))).and
          (hη_tend.eventually (hqm_cont.preimage_mem_nhds (Ioi_mem_nhds hqm))))
      obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem_ev
      let δ := min (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2))
      have hδ : 0 < δ :=
        lt_min (lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁.2))
          (lt_min (half_pos hε₁) (half_pos hε₂))
      have htδ : t₁ + δ ≤ T :=
        by linarith [min_le_left (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_right (δ₁ - t₁) (T - t₁)]
      have htδ1 : t₁ + δ ≤ δ₁ :=
        by linarith [min_le_left (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_left (δ₁ - t₁) (T - t₁)]
      have hδe1 : δ < ε₁ :=
        by linarith [min_le_right (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_left (ε₁ / 2) (ε₂ / 2)]
      have hδe2 : δ < ε₂ :=
        by linarith [min_le_right (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_right (ε₁ / 2) (ε₂ / 2)]
      have hIcc : Icc t₁ (t₁ + δ) ⊆ Icc 0 T := fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans htδ⟩
      have hγ_pos : ∀ t ∈ Ioc t₁ (t₁ + δ), 0 < (γ t).2 :=
        crossing_upper_of_q_pos (by linarith [hδ]) (hγ.1.mono hIcc)
          (fun t ht ↦ hloc₁ t (hIcc (Ioc_subset_Icc_self ht)) ht.1.ne'
            (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hδe1]))
          (fun t ht ↦ hlo_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩)
          (fun t ht ↦ (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).1.2) hy0
      have hη_pos : ∀ t ∈ Ioc t₁ (t₁ + δ), 0 < (η t).2 :=
        crossing_upper_of_q_pos (by linarith [hδ]) (hη.1.mono hIcc)
          (fun t ht ↦ hloc₂ t (hIcc (Ioc_subset_Icc_self ht)) ht.1.ne'
            (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hδe2]))
          (fun t ht ↦ hlo_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩)
          (fun t ht ↦ (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).2.2) hη_y0
      refine ⟨δ, hδ, htδ, sol_eq_on_shift_Icc hup_cd ht₁.1 htδ hγ.1 hη.1
        (fun t ht ↦ hup_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
          (hγ_pos t (Ioo_subset_Ioc_self ht)))
        (fun t ht ↦ hup_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
          (hη_pos t (Ioo_subset_Ioc_self ht)))
        hγb heq⟩
    · rw [hpt_eq] at hqp hqm
      have hmem_ev :=
        ((hγ_tend.eventually (hqp_cont.preimage_mem_nhds (Iio_mem_nhds hqp))).and
          (hγ_tend.eventually (hqm_cont.preimage_mem_nhds (Iio_mem_nhds hqm)))).and
        ((hη_tend.eventually (hqp_cont.preimage_mem_nhds (Iio_mem_nhds hqp))).and
          (hη_tend.eventually (hqm_cont.preimage_mem_nhds (Iio_mem_nhds hqm))))
      obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem_ev
      let δ := min (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2))
      have hδ : 0 < δ :=
        lt_min (lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁.2))
          (lt_min (half_pos hε₁) (half_pos hε₂))
      have htδ : t₁ + δ ≤ T :=
        by linarith [min_le_left (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_right (δ₁ - t₁) (T - t₁)]
      have htδ1 : t₁ + δ ≤ δ₁ :=
        by linarith [min_le_left (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_left (δ₁ - t₁) (T - t₁)]
      have hδe1 : δ < ε₁ :=
        by linarith [min_le_right (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_left (ε₁ / 2) (ε₂ / 2)]
      have hδe2 : δ < ε₂ :=
        by linarith [min_le_right (min (δ₁ - t₁) (T - t₁)) (min (ε₁ / 2) (ε₂ / 2)),
          min_le_right (ε₁ / 2) (ε₂ / 2)]
      have hIcc : Icc t₁ (t₁ + δ) ⊆ Icc 0 T := fun _ hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans htδ⟩
      have hγ_neg : ∀ t ∈ Ioc t₁ (t₁ + δ), (γ t).2 < 0 :=
        crossing_lower_of_q_neg (by linarith [hδ]) (hγ.1.mono hIcc)
          (fun t ht ↦ hloc₁ t (hIcc (Ioc_subset_Icc_self ht)) ht.1.ne'
            (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hδe1]))
          (fun t ht ↦ hup_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩)
          (fun t ht ↦ (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).1.1) hy0
      have hη_neg : ∀ t ∈ Ioc t₁ (t₁ + δ), (η t).2 < 0 :=
        crossing_lower_of_q_neg (by linarith [hδ]) (hη.1.mono hIcc)
          (fun t ht ↦ hloc₂ t (hIcc (Ioc_subset_Icc_self ht)) ht.1.ne'
            (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hδe2]))
          (fun t ht ↦ hup_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩)
          (fun t ht ↦ (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).2.1) hη_y0
      refine ⟨δ, hδ, htδ, sol_eq_on_shift_Icc hlo_cd ht₁.1 htδ hγ.1 hη.1
        (fun t ht ↦ hlo_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
          (hγ_neg t (Ioo_subset_Ioc_self ht)))
        (fun t ht ↦ hlo_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
          (hη_neg t (Ioo_subset_Ioc_self ht)))
        hγb heq⟩
  · have hmem_ev := (hγ_tend.eventually ((continuous_snd.continuousAt (x := γ t₁)).preimage_mem_nhds
        (Ioi_mem_nhds hypos))).and
      (hη_tend.eventually ((continuous_snd.continuousAt (x := γ t₁)).preimage_mem_nhds
        (Ioi_mem_nhds hypos)))
    obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hmem_ev
    let δ := min (δ₁ - t₁) (T - t₁)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁.2)
    have htδ : t₁ + δ ≤ T := by linarith [min_le_right (δ₁ - t₁) (T - t₁)]
    have htδ1 : t₁ + δ ≤ δ₁ := by linarith [min_le_left (δ₁ - t₁) (T - t₁)]
    refine ⟨δ, hδ, htδ, sol_eq_on_shift_Icc hup_cd ht₁.1 htδ hγ.1 hη.1
      (fun t ht ↦ hup_deriv t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
        (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).1)
      (fun t ht ↦ hup_deriv_η t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le htδ⟩
        (hsub ⟨ht.1.le, ht.2.le.trans htδ1⟩).2)
      hγb heq⟩

/-- Forward uniqueness of piecewise crossing solutions in a ball around the origin for any
`C¹_*` sewed focus: any two solutions starting at the same point agree on `[0, T]` provided
`γ` remains in `ball (0 : ℝ × ℝ) ρ₀` on `[0, T]` and avoids `(0, 0)` on `[0, T)`. -/
theorem isPiecewiseCrossingSol_eqOn_of_mem_ball {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFs : IsSewedFocus F) :
    ∃ ρ₀ > 0, ∀ {T : ℝ} {γ η : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) γ → IsPiecewiseCrossingSol F (Icc 0 T) η →
      γ 0 = η 0 →
      (∀ t ∈ Icc 0 T, γ t ∈ ball (0 : ℝ × ℝ) ρ₀) →
      (∀ t ∈ Ico 0 T, γ t ≠ (0, 0)) →
      ∀ t ∈ Icc 0 T, γ t = η t := by
  obtain ⟨ρ₀, hρ₀, hup_cd, hlo_cd, hsign⟩ := same_sign_near_zero_of_isSewedFocus hFm hFs
  refine ⟨ρ₀, hρ₀, fun {T γ η} _ hγ hη hstart hγb hγnz ↦ ?_⟩
  let D : Set ℝ := {t ∈ Icc 0 T | γ t ≠ η t}
  by_contra hne_all
  push Not at hne_all
  obtain ⟨t_bad, ht_bad_mem, ht_bad_ne⟩ := hne_all
  have hD_ne : D.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_ne⟩
  have hD_bdd : BddBelow D := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf D
  have ht₁_mem : t₁ ∈ Icc 0 T :=
    ⟨le_csInf hD_ne fun _ hs ↦ hs.1.1,
      (csInf_le hD_bdd ⟨ht_bad_mem, ht_bad_ne⟩).trans ht_bad_mem.2⟩
  have heq_left : ∀ s ∈ Ico 0 t₁, γ s = η s := fun s hs ↦ by
    by_contra hne
    exact notMem_of_lt_csInf hs.2 hD_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, hne⟩
  have ht₁_eq : γ t₁ = η t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with ht0 | htpos
    · simpa [← ht0] using hstart
    · have hle : 𝓝[<] t₁ ≤ 𝓝[Icc 0 T] t₁ :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT htpos)
          fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.2⟩)
      have hγt : Tendsto γ (𝓝[<] t₁) (𝓝 (γ t₁)) :=
        (hγ.1.continuousWithinAt ht₁_mem).mono_left hle
      have hηt : Tendsto η (𝓝[<] t₁) (𝓝 (η t₁)) :=
        (hη.1.continuousWithinAt ht₁_mem).mono_left hle
      have hagree : γ =ᶠ[𝓝[<] t₁] η := by
        filter_upwards [Ico_mem_nhdsLT htpos] with s hs
        exact heq_left s hs
      exact tendsto_nhds_unique hγt (hηt.congr' hagree.symm)
  have ht₁_lt : t₁ < T := by
    refine lt_of_le_of_ne ht₁_mem.2 fun hEq ↦ ?_
    have hT_not : T ∉ D := fun ⟨_, hne⟩ ↦ hne (hEq ▸ ht₁_eq)
    have hs_lt : t_bad < T := lt_of_le_of_ne ht_bad_mem.2 fun hEq2 ↦
      hT_not (hEq2 ▸ ⟨ht_bad_mem, ht_bad_ne⟩)
    have hle : t₁ ≤ t_bad := csInf_le hD_bdd ⟨ht_bad_mem, ht_bad_ne⟩
    exact absurd (hle.trans_lt hs_lt) (not_lt_of_ge hEq.ge)
  obtain ⟨δ, hδ, _, heq_right⟩ := isPiecewiseCrossingSol_local_eq_right hup_cd hlo_cd hsign
    ⟨ht₁_mem.1, ht₁_lt⟩ hγ hη ht₁_eq (hγnz t₁ ⟨ht₁_mem.1, ht₁_lt⟩) hγb
  have hle_t₁ : t₁ + δ ≤ t₁ := by
    refine le_csInf hD_ne fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge s t₁ with hslt | hsge
    · exact hs.2 (heq_left s ⟨hs.1.1, hslt⟩)
    · exact hs.2 (heq_right ⟨hsge, hlt.le⟩)
  exact absurd hle_t₁ (not_le_of_gt (lt_add_of_pos_right t₁ hδ))

/-! ### 2. Crossing-Solution Transformations, Arc Following, and Local Sewed Centres -/

/-- A point `z₀ : ℝ × ℝ` lies on a nonconstant periodic piecewise crossing orbit of `F` contained
inside `W`. -/
def IsPeriodicCrossingOrbitFrom (F : PlanarSwitchedField) (W : Set (ℝ × ℝ))
    (z₀ : ℝ × ℝ) : Prop :=
  ∃ T > 0, ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F univ γ ∧
    γ 0 = z₀ ∧ (∀ t, γ (t + T) = γ t) ∧ (∀ t, γ t ∈ W) ∧ ¬ (∀ t, γ t = γ 0)

/-- Explicit defining formula for `IsPeriodicCrossingOrbitFrom`. -/
theorem isPeriodicCrossingOrbitFrom_def (F : PlanarSwitchedField) (W : Set (ℝ × ℝ))
    (z₀ : ℝ × ℝ) :
    IsPeriodicCrossingOrbitFrom F W z₀ =
      (∃ T > 0, ∃ γ : ℝ → ℝ × ℝ, IsPiecewiseCrossingSol F univ γ ∧
        γ 0 = z₀ ∧ (∀ t, γ (t + T) = γ t) ∧ (∀ t, γ t ∈ W) ∧ ¬ (∀ t, γ t = γ 0)) := rfl

/-- Restricting a piecewise crossing solution `γ` on `I` to any subset `J ⊆ I`. -/
theorem isPiecewiseCrossingSol_mono {F : PlanarSwitchedField} {I J : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsPiecewiseCrossingSol F I γ) (hJI : J ⊆ I) :
    IsPiecewiseCrossingSol F J γ := by
  refine ⟨hγ.1.mono hJI, fun t ht hy ↦ (hγ.2.1 t (hJI ht) hy).mono hJI,
    fun t ht hy ↦ (hγ.2.2.1 t (hJI ht) hy).mono hJI, fun t ht hy hne ↦ ?_⟩
  obtain ⟨ε, hε, hloc⟩ := hγ.2.2.2 t (hJI ht) hy hne
  exact ⟨ε, hε, fun s hs ↦ hloc s (hJI hs)⟩

/-- Time-shifting a piecewise crossing solution `γ` by `+ t₀`. -/
theorem isPiecewiseCrossingSol_comp_add_const {F : PlanarSwitchedField}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ : IsPiecewiseCrossingSol F I γ) :
    IsPiecewiseCrossingSol F ((fun t ↦ t + t₀) ⁻¹' I) (fun t ↦ γ (t + t₀)) := by
  refine ⟨hγ.1.comp (continuous_id.add continuous_const).continuousOn (fun _ ht ↦ ht),
    ?_, ?_, ?_⟩
  · intro t ht hy
    have hd : HasDerivWithinAt (fun s ↦ s + t₀) 1 ((fun s ↦ s + t₀) ⁻¹' I) t :=
      ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using (hγ.2.1 (t + t₀) ht hy).scomp t hd (fun _ hs ↦ hs)
  · intro t ht hy
    have hd : HasDerivWithinAt (fun s ↦ s + t₀) 1 ((fun s ↦ s + t₀) ⁻¹' I) t :=
      ((hasDerivAt_id t).add_const t₀).hasDerivWithinAt
    simpa [Function.comp_def, one_smul] using (hγ.2.2.1 (t + t₀) ht hy).scomp t hd (fun _ hs ↦ hs)
  · intro t ht hy hne
    obtain ⟨ε, hε, hloc⟩ := hγ.2.2.2 (t + t₀) ht hy hne
    refine ⟨ε, hε, fun s hs hst hdist ↦ hloc (s + t₀) hs (fun h ↦ hst (by linarith)) ?_⟩
    rwa [show s + t₀ - (t + t₀) = s - t by ring]

/-- Time-reversing a global piecewise crossing solution on `univ`. -/
theorem isPiecewiseCrossingSol_comp_neg_univ {F : PlanarSwitchedField} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPiecewiseCrossingSol F univ γ) :
    IsPiecewiseCrossingSol F.timeReverse univ (fun t ↦ γ (-t)) := by
  simpa [preimage_univ] using hγ.comp_neg

/-- Any `C¹`-regular half-plane entry arc `[0, T]` touching `y = 0` only at `T` defines a
piecewise crossing solution on `[0, T]`. -/
theorem isPiecewiseCrossingSol_of_halfPlaneEntry {F : PlanarSwitchedField} {T : ℝ}
    {γ : ℝ → ℝ × ℝ} (hT : 0 < T) (hcont : ContinuousOn γ (Icc 0 T)) (hT0 : (γ T).2 = 0)
    (hcase : (∀ t ∈ Ico 0 T, 0 < (γ t).2 ∧ HasDerivAt γ (F.upperVec (γ t)) t) ∨
      (∀ t ∈ Ico 0 T, (γ t).2 < 0 ∧ HasDerivAt γ (F.lowerVec (γ t)) t)) :
    IsPiecewiseCrossingSol F (Icc 0 T) γ := by
  rcases hcase with hin | hin
  · refine ⟨hcont, fun t ht hy ↦ ?_, fun t ht hy ↦ ?_, fun t ht _ _ ↦ ?_⟩
    · have htT : t < T := lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hT0] at hy; exact lt_irrefl 0 hy
      exact (hin t ⟨ht.1, htT⟩).2.hasDerivWithinAt
    · exfalso; rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [hT0] at hy; exact lt_irrefl 0 hy
      · linarith [(hin t ⟨ht.1, htT⟩).1]
    · have htT : t = T := by
        by_contra hne; linarith [(hin t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).1]
      exact ⟨1, zero_lt_one, fun s hs hst _ ↦
        (hin s ⟨hs.1, lt_of_le_of_ne hs.2 (by rwa [← htT])⟩).1.ne'⟩
  · refine ⟨hcont, fun t ht hy ↦ ?_, fun t ht hy ↦ ?_, fun t ht _ _ ↦ ?_⟩
    · exfalso; rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [hT0] at hy; exact lt_irrefl 0 hy
      · linarith [(hin t ⟨ht.1, htT⟩).1]
    · have htT : t < T := lt_of_le_of_ne ht.2 fun h ↦ by rw [h, hT0] at hy; exact lt_irrefl 0 hy
      exact (hin t ⟨ht.1, htT⟩).2.hasDerivWithinAt
    · have htT : t = T := by
        by_contra hne; linarith [(hin t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩).1]
      exact ⟨1, zero_lt_one, fun s hs hst _ ↦
        (hin s ⟨hs.1, lt_of_le_of_ne hs.2 (by rwa [← htT])⟩).1.ne⟩

/-- Uniqueness forcing a piecewise crossing solution `γ` (starting at `α 0` at `s₀ < T_end`
and ending on `Σ` at `T_end`) to traverse a full arc `α` staying inside the uniqueness ball. -/
theorem isPiecewiseCrossingSol_follow_arc {F : PlanarSwitchedField} {R s₀ T_end τ : ℝ}
    {γ α : ℝ → ℝ × ℝ}
    (huniq : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t)
    (hs₀ : s₀ < T_end) (hτ : 0 < τ) (hγ_sol : IsPiecewiseCrossingSol F univ γ)
    (hα_sol : IsPiecewiseCrossingSol F (Icc 0 τ) α)
    (hα_b : ∀ t ∈ Icc 0 τ, α t ∈ ball (0 : ℝ × ℝ) R)
    (hα_nz : ∀ t ∈ Ico 0 τ, α t ≠ (0, 0))
    (hα_in_nz : ∀ t ∈ Ioo 0 τ, (α t).2 ≠ 0)
    (hstart : γ s₀ = α 0) (hTend : (γ T_end).2 = 0) :
    s₀ + τ ≤ T_end ∧ γ (s₀ + τ) = α τ ∧ (∀ s ∈ Icc 0 τ, γ (s₀ + s) = α s) := by
  let Δ := min τ (T_end - s₀)
  have hΔ : 0 ≤ Δ := le_min hτ.le (sub_nonneg.mpr hs₀.le)
  have hα_sub : IsPiecewiseCrossingSol F (Icc 0 Δ) α :=
    isPiecewiseCrossingSol_mono hα_sol (Icc_subset_Icc_right (min_le_left _ _))
  have hγ_shift : IsPiecewiseCrossingSol F (Icc 0 Δ) (fun s ↦ γ (s₀ + s)) := by
    have h1 := isPiecewiseCrossingSol_comp_add_const hγ_sol (t₀ := s₀)
    have h2 : IsPiecewiseCrossingSol F univ (fun s ↦ γ (s₀ + s)) := by
      simpa [add_comm s₀] using h1
    exact isPiecewiseCrossingSol_mono h2 (subset_univ _)
  have heq : ∀ s ∈ Icc 0 Δ, α s = γ (s₀ + s) :=
    huniq hΔ hα_sub hγ_shift (by simpa using hstart.symm)
      (fun t ht ↦ hα_b t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      (fun t ht ↦ hα_nz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  have hle : τ ≤ T_end - s₀ := by
    by_contra hlt
    have hlt' : T_end - s₀ < τ := not_le.mp hlt
    have hmin : Δ = T_end - s₀ := min_eq_right hlt'.le
    have hTend_eq := heq (T_end - s₀) ⟨sub_nonneg.mpr hs₀.le, hmin.ge⟩
    have hy0 : (α (T_end - s₀)).2 = 0 := by
      rw [show s₀ + (T_end - s₀) = T_end by ring] at hTend_eq
      rw [hTend_eq, hTend]
    exact hα_in_nz (T_end - s₀) ⟨sub_pos.mpr hs₀, hlt'⟩ hy0
  have hmin : Δ = τ := min_eq_left hle
  have h_all : ∀ s ∈ Icc 0 τ, γ (s₀ + s) = α s := fun s hs ↦
    (heq s ⟨hs.1, hs.2.trans hmin.ge⟩).symm
  exact ⟨by linarith, h_all τ (right_mem_Icc.mpr hτ.le), h_all⟩

/-- Specialization of `isPiecewiseCrossingSol_follow_arc` to an upper orbit arc from `x < 0`
inside `ball 0 R` when `IsPiecewiseCrossingSol F (Icc 0 T₁) γ₁` lifts via `ReturnMap`. -/
theorem isPiecewiseCrossingSol_follow_upperArc {F : PlanarSwitchedField} {R s₀ T_end T₁ : ℝ}
    {γ γ₁ : ℝ → ℝ × ℝ}
    (huniq : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t)
    (hs₀ : s₀ < T_end) (hγ_sol : IsPiecewiseCrossingSol F univ γ)
    (hγ₁ : IsUpperOrbitArc F 0 T₁ γ₁)
    (hγ₁_sol : IsPiecewiseCrossingSol F (Icc 0 T₁) γ₁)
    (hγ₁_b : ∀ t ∈ Icc 0 T₁, γ₁ t ∈ ball (0 : ℝ × ℝ) R)
    (hγ₁_0 : (γ₁ 0).1 < 0) (hstart : γ s₀ = γ₁ 0) (hTend : (γ T_end).2 = 0) :
    s₀ + T₁ ≤ T_end ∧ γ (s₀ + T₁) = γ₁ T₁ := by
  have hnz : ∀ t ∈ Ico 0 T₁, γ₁ t ≠ (0, 0) := fun t ht h0 ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith [congrArg Prod.fst h0]
    · exact (hγ₁.2.2.1 t ⟨ht0, ht.2⟩).1.ne' (congrArg Prod.snd h0)
  have h := isPiecewiseCrossingSol_follow_arc huniq hs₀ hγ₁.1 hγ_sol hγ₁_sol hγ₁_b hnz
    (fun t ht ↦ (hγ₁.2.2.1 t ht).1.ne') hstart hTend
  exact ⟨h.1, h.2.1⟩

/-- Specialization of `isPiecewiseCrossingSol_follow_arc` to a lower orbit arc from `x > 0`
inside `ball 0 R`. -/
theorem isPiecewiseCrossingSol_follow_lowerArc {F : PlanarSwitchedField} {R s₀ T_end T₂ : ℝ}
    {γ γ₂ : ℝ → ℝ × ℝ}
    (huniq : ∀ {T : ℝ} {g h : ℝ → ℝ × ℝ}, 0 ≤ T →
      IsPiecewiseCrossingSol F (Icc 0 T) g → IsPiecewiseCrossingSol F (Icc 0 T) h →
      g 0 = h 0 → (∀ t ∈ Icc 0 T, g t ∈ ball (0 : ℝ × ℝ) R) →
      (∀ t ∈ Ico 0 T, g t ≠ (0, 0)) → ∀ t ∈ Icc 0 T, g t = h t)
    (hs₀ : s₀ < T_end) (hγ_sol : IsPiecewiseCrossingSol F univ γ)
    (hγ₂ : IsLowerOrbitArc F 0 T₂ γ₂)
    (hγ₂_sol : IsPiecewiseCrossingSol F (Icc 0 T₂) γ₂)
    (hγ₂_b : ∀ t ∈ Icc 0 T₂, γ₂ t ∈ ball (0 : ℝ × ℝ) R)
    (hγ₂_0 : 0 < (γ₂ 0).1) (hstart : γ s₀ = γ₂ 0) (hTend : (γ T_end).2 = 0) :
    s₀ + T₂ ≤ T_end ∧ γ (s₀ + T₂) = γ₂ T₂ := by
  have hnz : ∀ t ∈ Ico 0 T₂, γ₂ t ≠ (0, 0) := fun t ht h0 ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith [congrArg Prod.fst h0]
    · exact (hγ₂.2.2.1 t ⟨ht0, ht.2⟩).1.ne (congrArg Prod.snd h0)
  have h := isPiecewiseCrossingSol_follow_arc huniq hs₀ hγ₂.1 hγ_sol hγ₂_sol hγ₂_b hnz
    (fun t ht ↦ (hγ₂.2.2.1 t ht).1.ne) hstart hTend
  exact ⟨h.1, h.2.1⟩

/-- Backward ODE uniqueness showing any half-plane entry trajectory ending at an arc endpoint
lies strictly inside the time interval `(0, T₁)` of that arc. -/
theorem entry_lies_on_arc {v : ℝ × ℝ → ℝ × ℝ} {T_e T₁ : ℝ} {γ_e γ₁ : ℝ → ℝ × ℝ}
    (hT_e : 0 < T_e) (hT₁ : 0 < T₁)
    (hγe_c : ContinuousOn γ_e (Icc 0 T_e))
    (hγe_nz : ∀ t ∈ Ico 0 T_e, (γ_e t).2 ≠ 0)
    (hγe_d : ∀ t ∈ Ioo 0 T_e, HasDerivAt γ_e (v (γ_e t)) t)
    (hγ₁_c : ContinuousOn γ₁ (Icc 0 T₁))
    (hγ₁_d : ∀ t ∈ Ioo 0 T₁, HasDerivAt γ₁ (v (γ₁ t)) t)
    (hγ₁_0 : (γ₁ 0).2 = 0) (hend : γ_e T_e = γ₁ T₁)
    (hγ₁_v : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 v (γ₁ t)) :
    T_e < T₁ ∧ γ_e 0 = γ₁ (T₁ - T_e) := by
  let Δ := min T_e T₁
  let γ_er : ℝ → ℝ × ℝ := fun s ↦ γ_e (T_e - s)
  let γ₁r : ℝ → ℝ × ℝ := fun s ↦ γ₁ (T₁ - s)
  have hrev : ∀ s ∈ Icc 0 Δ, γ₁r s = γ_er s := sol_eq_on_of_contDiffAt (v := -v) (Δ := Δ)
    (γ := γ₁r) (η := γ_er)
    (hγ₁_c.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦
      ⟨by linarith [hs.2, min_le_right T_e T₁], by linarith [hs.1]⟩)
    (hγe_c.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦
      ⟨by linarith [hs.2, min_le_left T_e T₁], by linarith [hs.1]⟩)
    (fun s hs ↦ by
      have ht : T₁ - s ∈ Ioo 0 T₁ := ⟨by linarith [hs.2, min_le_right T_e T₁], by linarith [hs.1]⟩
      simpa [γ₁r, Function.comp_def, neg_smul] using
        (hγ₁_d (T₁ - s) ht).scomp s ((hasDerivAt_id s).const_sub T₁))
    (fun s hs ↦ by
      have ht : T_e - s ∈ Ioo 0 T_e := ⟨by linarith [hs.2, min_le_left T_e T₁], by linarith [hs.1]⟩
      simpa [γ_er, Function.comp_def, neg_smul] using
        (hγe_d (T_e - s) ht).scomp s ((hasDerivAt_id s).const_sub T_e))
    (fun s hs ↦ (hγ₁_v (T₁ - s) ⟨by linarith [hs.2, min_le_right T_e T₁], by linarith [hs.1]⟩).neg)
    (by simp [γ₁r, γ_er, hend])
  have hlt : T_e < T₁ := by
    by_contra hle
    have hle' : T₁ ≤ T_e := not_lt.mp hle
    have hmin : Δ = T₁ := min_eq_right hle'
    have heq := hrev T₁ ⟨hT₁.le, hmin.ge⟩
    have hy0 : (γ_e (T_e - T₁)).2 = 0 := by
      have := congrArg Prod.snd heq.symm
      simpa [γ_er, γ₁r, hγ₁_0] using this
    exact hγe_nz (T_e - T₁) ⟨by linarith, by linarith⟩ hy0
  have hmin : Δ = T_e := min_eq_left hlt.le
  have heq := hrev T_e ⟨hT_e.le, hmin.ge⟩
  exact ⟨hlt, by simpa [γ_er, γ₁r] using heq.symm⟩

/-- Pointwise agreement on `I` preserves `IsPiecewiseCrossingSol F I`. -/
theorem isPiecewiseCrossingSol_congr {F : PlanarSwitchedField} {I : Set ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : IsPiecewiseCrossingSol F I γ₁) (heq : EqOn γ₁ γ₂ I) :
    IsPiecewiseCrossingSol F I γ₂ := by
  refine ⟨hγ₁.1.congr fun _ ht ↦ (heq ht).symm, ?_, ?_, ?_⟩
  · intro t ht hy
    have hy1 : 0 < (γ₁ t).2 := by rwa [heq ht]
    rw [← heq ht]
    exact (hγ₁.2.1 t ht hy1).congr (fun _ hs ↦ (heq hs).symm) (heq ht).symm
  · intro t ht hy
    have hy1 : (γ₁ t).2 < 0 := by rwa [heq ht]
    rw [← heq ht]
    exact (hγ₁.2.2.1 t ht hy1).congr (fun _ hs ↦ (heq hs).symm) (heq ht).symm
  · intro t ht hy0 hne
    rw [← heq ht] at hy0 hne
    obtain ⟨ε, hε, hloc⟩ := hγ₁.2.2.2 t ht hy0 hne
    exact ⟨ε, hε, fun s hs hst hd ↦ by rw [← heq hs]; exact hloc s hs hst hd⟩

private lemma glue_hasDerivWithinAt_aux {I J : Set ℝ} {t₀ : ℝ}
    (hI_nonneg : ∀ x ∈ I, 0 ≤ x) (hI_right : ∀ x, t₀ ≤ x → (x ∈ I ↔ x - t₀ ∈ J))
    {γ₀ γ₁ : ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ × ℝ} {P : ℝ → Prop} (hP0 : ¬ P 0)
    (h0 : ∀ t ∈ Icc 0 t₀, P (γ₀ t).2 → HasDerivWithinAt γ₀ (v (γ₀ t)) (Icc 0 t₀) t)
    (h1 : ∀ t ∈ J, P (γ₁ t).2 → HasDerivWithinAt γ₁ (v (γ₁ t)) J t)
    (hy : (γ₀ t₀).2 = 0) {t : ℝ} (ht : t ∈ I)
    (hPt : P (if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)).2) :
    HasDerivWithinAt (fun s ↦ if s ≤ t₀ then γ₀ s else γ₁ (s - t₀))
      (v (if t ≤ t₀ then γ₀ t else γ₁ (t - t₀))) I t := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ if s ≤ t₀ then γ₀ s else γ₁ (s - t₀)
  change HasDerivWithinAt γ (v (γ t)) I t
  have hne_t : t ≠ t₀ := fun h ↦ hP0 (by simpa [γ, h, hy] using hPt)
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · have hd0 := h0 t ⟨hI_nonneg t ht, hlt.le⟩ (by simpa [γ, hlt.le] using hPt)
    have hev : γ =ᶠ[𝓝[I] t] γ₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
      simp [γ, (mem_Iio.mp hs).le]
    have hmem : Icc 0 t₀ ∈ 𝓝[I] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio t₀, Iio_mem_nhds hlt, fun s hs ↦ ⟨hI_nonneg s hs.2, hs.1.le⟩⟩
    exact ((hd0.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (by simp [γ, hlt.le])).congr_deriv (by simp [γ, hlt.le])
  · have htJ : t - t₀ ∈ J := (hI_right t hgt.le).mp ht
    have hd1 := h1 (t - t₀) htJ (by simpa [γ, hgt.not_ge] using hPt)
    let R : Set ℝ := I ∩ Ici t₀
    have hsub : HasDerivWithinAt (fun s ↦ γ₁ (s - t₀)) (v (γ t)) R t := by
      have hd_sub : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 R t :=
        ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
      have hmap : MapsTo (fun s : ℝ ↦ s - t₀) R J :=
        fun s hs ↦ (hI_right s hs.2).mp hs.1
      simpa [γ, hgt.not_ge, Function.comp_def, one_smul] using hd1.scomp t hd_sub hmap
    have hev : γ =ᶠ[𝓝[I] t] fun s ↦ γ₁ (s - t₀) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
      simp [γ, (mem_Ioi.mp hs).not_ge]
    have hmem : R ∈ 𝓝[I] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi t₀, Ioi_mem_nhds hgt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact (hsub.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev (by simp [γ, hgt.not_ge])

private lemma isPiecewiseCrossingSol_glue_aux {F : PlanarSwitchedField} {I J : Set ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hI_sub : Icc 0 t₀ ⊆ I) (hI_nonneg : ∀ x ∈ I, 0 ≤ x)
    (hI_right : ∀ x, t₀ ≤ x → (x ∈ I ↔ x - t₀ ∈ J)) (hR_closed : IsClosed (I ∩ Ici t₀))
    {γ₀ γ₁ : ℝ → ℝ × ℝ} (hγ₀ : IsPiecewiseCrossingSol F (Icc 0 t₀) γ₀)
    (hγ₁ : IsPiecewiseCrossingSol F J γ₁) (hglue : γ₀ t₀ = γ₁ 0) (hy : (γ₀ t₀).2 = 0)
    (hne : γ₀ t₀ ≠ (0, 0)) :
    IsPiecewiseCrossingSol F I (fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)
  change IsPiecewiseCrossingSol F I γ
  have hcont0 : ContinuousOn γ (Icc 0 t₀) := hγ₀.1.congr fun _ ht ↦ by simp [γ, ht.2]
  have hmap_r : MapsTo (fun s : ℝ ↦ s - t₀) (I ∩ Ici t₀) J :=
    fun s hs ↦ (hI_right s hs.2).mp hs.1
  have hcont1 : ContinuousOn γ (I ∩ Ici t₀) := by
    have hc := hγ₁.1.comp (continuousOn_id.sub continuousOn_const) hmap_r
    refine hc.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hgt
    · simp [γ, hglue]
    · simp [γ, hgt.not_ge]
  have hunion : Icc 0 t₀ ∪ (I ∩ Ici t₀) = I := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hI_sub hx
      · exact hx.1
    · intro hx
      rcases le_or_gt x t₀ with hle | hgt
      · exact Or.inl ⟨hI_nonneg x hx, hle⟩
      · exact Or.inr ⟨hx, hgt.le⟩
  have hcont : ContinuousOn γ I :=
    hunion ▸ hcont0.union_of_isClosed hcont1 isClosed_Icc hR_closed
  refine ⟨hcont,
    fun t ht hy_pos ↦ glue_hasDerivWithinAt_aux (P := (0 < ·)) hI_nonneg hI_right (lt_irrefl 0)
      hγ₀.2.1 hγ₁.2.1 hy ht hy_pos,
    fun t ht hy_neg ↦ glue_hasDerivWithinAt_aux (P := (· < 0)) hI_nonneg hI_right (lt_irrefl 0)
      hγ₀.2.2.1 hγ₁.2.2.1 hy ht hy_neg,
    fun t ht hy0 hne_t ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | hteq | hgt
  · obtain ⟨ε, hε, hloc⟩ := hγ₀.2.2.2 t ⟨hI_nonneg t ht, hlt.le⟩
      (by simpa [γ, hlt.le] using hy0) (by simpa [γ, hlt.le] using hne_t)
    refine ⟨min ε (t₀ - t), lt_min hε (sub_pos.mpr hlt), fun s hs hst hd ↦ ?_⟩
    have hs_lt : s < t₀ := by linarith [(abs_lt.mp hd).2, min_le_right ε (t₀ - t)]
    simpa [γ, hs_lt.le] using hloc s ⟨hI_nonneg s hs, hs_lt.le⟩ hst (hd.trans_le (min_le_left _ _))
  · subst hteq
    have h0J : (0 : ℝ) ∈ J := by
      simpa using (hI_right t le_rfl).mp (hI_sub ⟨ht₀.le, le_rfl⟩)
    obtain ⟨ε₀, hε₀, hloc₀⟩ := hγ₀.2.2.2 t ⟨ht₀.le, le_rfl⟩ hy hne
    obtain ⟨ε₁, hε₁, hloc₁⟩ := hγ₁.2.2.2 0 h0J (hglue ▸ hy) (hglue ▸ hne)
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s hs hst hd ↦ ?_⟩
    rcases lt_or_gt_of_ne hst with hslt | hsgt
    · simpa [γ, hslt.le] using
        hloc₀ s ⟨hI_nonneg s hs, hslt.le⟩ hst (hd.trans_le (min_le_left _ _))
    · simpa [γ, hsgt.not_ge] using
        hloc₁ (s - t) ((hI_right s hsgt.le).mp hs) (sub_ne_zero.mpr hst)
          (by simpa using hd.trans_le (min_le_right _ _))
  · obtain ⟨ε, hε, hloc⟩ := hγ₁.2.2.2 (t - t₀) ((hI_right t hgt.le).mp ht)
      (by simpa [γ, hgt.not_ge] using hy0) (by simpa [γ, hgt.not_ge] using hne_t)
    refine ⟨min ε (t - t₀), lt_min hε (sub_pos.mpr hgt), fun s hs hst hd ↦ ?_⟩
    have hs_gt : t₀ < s := by linarith [(abs_lt.mp hd).1, min_le_right ε (t - t₀)]
    simpa [γ, hs_gt.not_ge] using hloc (s - t₀) ((hI_right s hs_gt.le).mp hs)
      (fun h ↦ hst (by linarith)) (by
        rw [show (s - t₀) - (t - t₀) = s - t by ring]; exact hd.trans_le (min_le_left _ _))

/-- Concatenates two finite piecewise crossing solutions on `[0, t₀]` and `[0, T₁]` at a
non-origin crossing point on `Σ \ {(0, 0)}`. -/
theorem isPiecewiseCrossingSol_glue_Icc {F : PlanarSwitchedField} {t₀ T₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hT₁ : 0 ≤ T₁) {γ₀ γ₁ : ℝ → ℝ × ℝ}
    (hγ₀ : IsPiecewiseCrossingSol F (Icc 0 t₀) γ₀)
    (hγ₁ : IsPiecewiseCrossingSol F (Icc 0 T₁) γ₁)
    (hglue : γ₀ t₀ = γ₁ 0) (hy : (γ₀ t₀).2 = 0) (hne : γ₀ t₀ ≠ (0, 0)) :
    IsPiecewiseCrossingSol F (Icc 0 (t₀ + T₁))
      (fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · have hI : Icc (0 : ℝ) (0 + T₁) = Icc 0 T₁ := by rw [zero_add]
    rw [hI]
    refine isPiecewiseCrossingSol_congr hγ₁ fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hglue.symm
    · simp [ht_pos.not_ge]
  · have hsub : Icc 0 t₀ ⊆ Icc 0 (t₀ + T₁) :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hT₁)⟩
    have hnn : ∀ x ∈ Icc 0 (t₀ + T₁), 0 ≤ x := fun _ hx ↦ hx.1
    have hright : ∀ x, t₀ ≤ x → (x ∈ Icc 0 (t₀ + T₁) ↔ x - t₀ ∈ Icc 0 T₁) := fun _ hx ↦
      ⟨fun h ↦ ⟨sub_nonneg.mpr hx, by linarith [h.2]⟩,
        fun h ↦ ⟨ht₀_pos.le.trans hx, by linarith [h.2]⟩⟩
    have hR : Icc 0 (t₀ + T₁) ∩ Ici t₀ = Icc t₀ (t₀ + T₁) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht₀_pos.le.trans h.1, h.2⟩, h.1⟩⟩
    exact isPiecewiseCrossingSol_glue_aux ht₀_pos hsub hnn hright (hR ▸ isClosed_Icc)
      hγ₀ hγ₁ hglue hy hne

/-- Concatenates a finite piecewise crossing solution on `[0, t₀]` with an infinite forward
solution on `[0, ∞)` at a non-origin crossing point on `Σ \ {(0, 0)}`. -/
theorem isPiecewiseCrossingSol_glue_Ici {F : PlanarSwitchedField} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {γ₀ γ₁ : ℝ → ℝ × ℝ}
    (hγ₀ : IsPiecewiseCrossingSol F (Icc 0 t₀) γ₀)
    (hγ₁ : IsPiecewiseCrossingSol F (Ici 0) γ₁)
    (hglue : γ₀ t₀ = γ₁ 0) (hy : (γ₀ t₀).2 = 0) (hne : γ₀ t₀ ≠ (0, 0)) :
    IsPiecewiseCrossingSol F (Ici 0) (fun t ↦ if t ≤ t₀ then γ₀ t else γ₁ (t - t₀)) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · refine isPiecewiseCrossingSol_congr hγ₁ fun t ht ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simpa using hglue.symm
    · simp [ht_pos.not_ge]
  · have hsub : Icc 0 t₀ ⊆ Ici 0 := fun _ hx ↦ hx.1
    have hnn : ∀ x ∈ Ici (0 : ℝ), (0 : ℝ) ≤ x := fun _ hx ↦ hx
    have hright : ∀ x, t₀ ≤ x → (x ∈ Ici 0 ↔ x - t₀ ∈ Ici 0) := fun _ hx ↦
      ⟨fun _ ↦ sub_nonneg.mpr hx, fun _ ↦ ht₀_pos.le.trans hx⟩
    exact isPiecewiseCrossingSol_glue_aux ht₀_pos hsub hnn hright (isClosed_Ici.inter isClosed_Ici)
      hγ₀ hγ₁ hglue hy hne

@[simp]
theorem isPeriodicCrossingOrbitFrom_timeReverse_iff {F : PlanarSwitchedField}
    {W : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ} :
    IsPeriodicCrossingOrbitFrom F.timeReverse W z₀ ↔ IsPeriodicCrossingOrbitFrom F W z₀ := by
  constructor
  · rintro ⟨T, hT, γ, hsol, h0, hper, hmem, hnc⟩
    refine ⟨T, hT, fun t ↦ γ (-t), ?_, by simpa using h0, fun t ↦ ?_, fun t ↦ hmem (-t),
      fun hc ↦ hnc fun t ↦ ?_⟩
    · simpa [F.timeReverse_timeReverse] using isPiecewiseCrossingSol_comp_neg_univ hsol
    · dsimp only
      rw [show -(t + T) = (-t - T) by ring]
      calc γ (-t - T) = γ (-t - T + T) := (hper (-t - T)).symm
      _ = γ (-t) := by ring_nf
    · simpa using hc (-t)
  · rintro ⟨T, hT, γ, hsol, h0, hper, hmem, hnc⟩
    refine ⟨T, hT, fun t ↦ γ (-t), isPiecewiseCrossingSol_comp_neg_univ hsol,
      by simpa using h0, fun t ↦ ?_, fun t ↦ hmem (-t), fun hc ↦ hnc fun t ↦ ?_⟩
    · dsimp only
      rw [show -(t + T) = (-t - T) by ring]
      calc γ (-t - T) = γ (-t - T + T) := (hper (-t - T)).symm
      _ = γ (-t) := by ring_nf
    · simpa using hc (-t)

/-- Compatibility of `IsPeriodicCrossingOrbitFrom` with `IsPeriodicCrossingOrbitWithin` along
the switching manifold `Σ = {y = 0}`. -/
theorem isPeriodicCrossingOrbitWithin_iff_from {F : PlanarSwitchedField} {W : Set (ℝ × ℝ)}
    {x₀ : ℝ} :
    IsPeriodicCrossingOrbitWithin F W x₀ ↔ IsPeriodicCrossingOrbitFrom F W (x₀, 0) :=
  Iff.rfl

/-- `F` has a local sewed centre at the origin when every neighborhood `W` of `(0, 0)` contains
a sub-neighborhood `U` whose nonzero points all lie on nonconstant periodic piecewise crossing
orbits inside `W`. -/
def IsLocalSewedCentre (F : PlanarSwitchedField) : Prop :=
  ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
    ∀ z₀ ∈ U, z₀ ≠ (0, 0) → IsPeriodicCrossingOrbitFrom F W z₀

/-- Explicit defining formula for `IsLocalSewedCentre`. -/
theorem isLocalSewedCentre_def (F : PlanarSwitchedField) :
    IsLocalSewedCentre F =
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ∀ z₀ ∈ U, z₀ ≠ (0, 0) → IsPeriodicCrossingOrbitFrom F W z₀) := rfl

@[simp]
theorem isLocalSewedCentre_timeReverse_iff {F : PlanarSwitchedField} :
    IsLocalSewedCentre F.timeReverse ↔ IsLocalSewedCentre F := by
  simp only [isLocalSewedCentre_def, isPeriodicCrossingOrbitFrom_timeReverse_iff]

end Papers.arxiv_2306_09743
