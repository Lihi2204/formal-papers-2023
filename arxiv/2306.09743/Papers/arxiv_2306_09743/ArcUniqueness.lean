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
public import Papers.arxiv_2306_09743.SewedFocus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Reflection Symmetry, Orbit-Arc Uniqueness, and Canonical Return Maps

Develops the `y ↦ -y` time-reversing reflection symmetry `PlanarSwitchedField.lowerFlip`
exchanging upper and lower half-plane dynamics and the `x ↦ -x` time-reversing reflection
symmetry `PlanarSwitchedField.xFlip` reversing the orientation of `χ`, proves forward and
backward ODE uniqueness for half-plane crossing arcs (`IsUpperOrbitArc`, `IsLowerOrbitArc`), and
defines Filippov's canonical upper and lower return maps `σ⁺` (`upperReturnMap`), `σ⁻`
(`lowerReturnMap`), and their displacement `χ = σ⁺ - σ⁻` (`returnDiff`).

## Main declarations

* `PlanarSwitchedField.lowerFlip`: time-reversing reflection `(x, y) ↦ (x, -y)` mapping lower
  half-plane dynamics to upper half-plane dynamics.
* `PlanarSwitchedField.xFlip`: time-reversing reflection `(x, y) ↦ (-x, y)` preserving
  `IsForwardSewedFocus` and sending `χ(x)` to `-χ(-x)`.
* `isUpperOrbitArc_unique_start`, `isUpperOrbitArc_unique_end`: forward and backward
  uniqueness of upper crossing arcs inside the `C¹` locus of `F.upperVec`.
* `isLowerOrbitArc_unique_start`, `isLowerOrbitArc_unique_end`: forward and backward
  uniqueness of lower crossing arcs inside the `C¹` locus of `F.lowerVec`.
* `UpperArcConnects`, `LowerArcConnects`: existence of `C¹`-regular upper and lower
  crossing arcs joining points on `Σ = {y = 0}`.
* `upperReturnMap`, `lowerReturnMap`, `returnDiff`: Filippov's canonical half-plane
  return maps `σ⁺`, `σ⁻` and displacement `χ = σ⁺ - σ⁻`.

## Source correspondence

* Definitions of `σ⁺`, `σ⁻`, Eq. (6), and Eq. (8) in
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Reflection Symmetry `lowerFlip` -/

/-- Reflects `(x, y) ↦ (x, -y)` and reverses time so lower half-plane dynamics of `F` become
upper half-plane dynamics of `F.lowerFlip`. -/
def PlanarSwitchedField.lowerFlip (F : PlanarSwitchedField) : PlanarSwitchedField where
  pPlus z := -F.pMinus (z.1, -z.2)
  qPlus z := F.qMinus (z.1, -z.2)
  pMinus z := -F.pPlus (z.1, -z.2)
  qMinus z := F.qPlus (z.1, -z.2)

namespace PlanarSwitchedField

@[simp]
theorem lowerFlip_pPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.lowerFlip.pPlus z = -F.pMinus (z.1, -z.2) := rfl

@[simp]
theorem lowerFlip_qPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.lowerFlip.qPlus z = F.qMinus (z.1, -z.2) := rfl

@[simp]
theorem lowerFlip_pMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.lowerFlip.pMinus z = -F.pPlus (z.1, -z.2) := rfl

@[simp]
theorem lowerFlip_qMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.lowerFlip.qMinus z = F.qPlus (z.1, -z.2) := rfl

@[simp]
theorem lowerFlip_lowerFlip (F : PlanarSwitchedField) :
    F.lowerFlip.lowerFlip = F := by
  ext z <;> simp

end PlanarSwitchedField

private def flipY (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

private def flipXVec (w : ℝ × ℝ) : ℝ × ℝ := (-w.1, w.2)

private lemma contDiff_flipY {k : ℕ∞ω} : ContDiff ℝ k flipY :=
  contDiff_fst.prodMk contDiff_snd.neg

private lemma analyticAt_flipY (z : ℝ × ℝ) : AnalyticAt ℝ flipY z :=
  analyticAt_fst.prod analyticAt_snd.neg

private lemma contDiff_flipXVec {k : ℕ∞ω} : ContDiff ℝ k flipXVec :=
  contDiff_fst.neg.prodMk contDiff_snd

private lemma analyticAt_flipXVec (w : ℝ × ℝ) : AnalyticAt ℝ flipXVec w :=
  analyticAt_fst.neg.prod analyticAt_snd

private lemma lowerFlip_upperVec_eq (F : PlanarSwitchedField) :
    F.lowerFlip.upperVec = fun z ↦ flipXVec (F.lowerVec (flipY z)) := rfl

private lemma lowerFlip_lowerVec_eq (F : PlanarSwitchedField) :
    F.lowerFlip.lowerVec = fun z ↦ flipXVec (F.upperVec (flipY z)) := rfl

/-- Local `C^k_*` regularity at the origin is preserved by `lowerFlip`. -/
theorem IsCkStarNearOrigin.lowerFlip {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearOrigin k F) : IsCkStarNearOrigin k F.lowerFlip := by
  obtain ⟨U, hU, hUo, hUu, hUl⟩ := hF
  have hfc : Continuous flipY := (contDiff_flipY (k := ⊤)).continuous
  refine ⟨flipY ⁻¹' U, hfc.continuousAt.preimage_mem_nhds (by simpa [flipY] using hU),
    hUo.preimage hfc, ?_, ?_⟩
  · rw [lowerFlip_upperVec_eq]
    have hcomp : ContDiffOn ℝ k (fun z ↦ F.lowerVec (flipY z)) (flipY ⁻¹' U) :=
      hUl.comp contDiff_flipY.contDiffOn (fun _ hz ↦ hz)
    exact contDiff_flipXVec.comp_contDiffOn hcomp
  · rw [lowerFlip_lowerVec_eq]
    have hcomp : ContDiffOn ℝ k (fun z ↦ F.upperVec (flipY z)) (flipY ⁻¹' U) :=
      hUu.comp contDiff_flipY.contDiffOn (fun _ hz ↦ hz)
    exact contDiff_flipXVec.comp_contDiffOn hcomp

/-- Real-analyticity `C^ω_*` at the origin is preserved by `lowerFlip`. -/
theorem IsComegaStarNearOrigin.lowerFlip {F : PlanarSwitchedField}
    (hF : IsComegaStarNearOrigin F) : IsComegaStarNearOrigin F.lowerFlip := by
  refine ⟨?_, ?_⟩
  · rw [lowerFlip_upperVec_eq]
    have h1 : AnalyticAt ℝ (fun z ↦ F.lowerVec (flipY z)) (0, 0) :=
      hF.2.comp_of_eq (analyticAt_flipY (0, 0)) (by simp [flipY])
    exact (analyticAt_flipXVec _).comp h1
  · rw [lowerFlip_lowerVec_eq]
    have h2 : AnalyticAt ℝ (fun z ↦ F.upperVec (flipY z)) (0, 0) :=
      hF.1.comp_of_eq (analyticAt_flipY (0, 0)) (by simp [flipY])
    exact (analyticAt_flipXVec _).comp h2

@[simp, grind =]
theorem isForwardSewedFocus_lowerFlip_iff {F : PlanarSwitchedField} :
    IsForwardSewedFocus F.lowerFlip ↔ IsForwardSewedFocus F := by
  rw [isForwardSewedFocus_def, isForwardSewedFocus_def]
  simp only [PlanarSwitchedField.lowerFlip_pPlus,
    PlanarSwitchedField.lowerFlip_pMinus, PlanarSwitchedField.lowerFlip_qPlus,
    PlanarSwitchedField.lowerFlip_qMinus, neg_zero, neg_pos, neg_lt_zero]
  constructor
  · rintro ⟨hp, hm, hqp, hqm, V, hV, hxy⟩
    exact ⟨hm, hp, hqm, hqp, V, hV, fun x hx hne ↦ (hxy x hx hne).symm⟩
  · rintro ⟨hp, hm, hqp, hqm, V, hV, hxy⟩
    exact ⟨hm, hp, hqm, hqp, V, hV, fun x hx hne ↦ (hxy x hx hne).symm⟩

@[simp, grind =]
theorem isForwardSewedFocusStrong_lowerFlip_iff {F : PlanarSwitchedField} :
    IsForwardSewedFocusStrong F.lowerFlip ↔ IsForwardSewedFocusStrong F := by
  rw [isForwardSewedFocusStrong_def, isForwardSewedFocusStrong_def]
  simp only [PlanarSwitchedField.lowerFlip_pPlus,
    PlanarSwitchedField.lowerFlip_pMinus, PlanarSwitchedField.lowerFlip_qPlus,
    PlanarSwitchedField.lowerFlip_qMinus, neg_zero, neg_pos, neg_lt_zero]
  exact ⟨fun ⟨hp, hm, hqp, hqm, hdq1, hdq2⟩ ↦ ⟨hm, hp, hqm, hqp, hdq2, hdq1⟩,
    fun ⟨hp, hm, hqp, hqm, hdq1, hdq2⟩ ↦ ⟨hm, hp, hqm, hqp, hdq2, hdq1⟩⟩

/-- Lower half-plane crossing arcs of `F` correspond via `(t, x, y) ↦ (-t, x, -y)` to upper
half-plane crossing arcs of `F.lowerFlip`. -/
theorem isLowerOrbitArc_iff_lowerFlip {F : PlanarSwitchedField} {a b : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsLowerOrbitArc F a b γ ↔
      IsUpperOrbitArc F.lowerFlip (-b) (-a) (fun s ↦ ((γ (-s)).1, -(γ (-s)).2)) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  constructor
  · rintro ⟨hab, hcont, hinner, hga, hgb⟩
    have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
      fun _ hs ↦ ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    refine ⟨neg_lt_neg hab, ?_, ?_, by simp [hgb], by simp [hga]⟩
    · have hc : ContinuousOn (fun s ↦ γ (-s)) (Icc (-b) (-a)) :=
        hcont.comp continuousOn_neg hmap
      exact (L.continuous.continuousOn.comp hc (fun _ _ ↦ mem_univ _))
    · intro s hs
      have hneg : -s ∈ Ioo a b := ⟨lt_neg.mp hs.2, neg_lt.mp hs.1⟩
      obtain ⟨hylt, hd⟩ := hinner (-s) hneg
      refine ⟨neg_pos.mpr hylt, ?_⟩
      have hdc : HasDerivAt (fun t ↦ γ (-t)) ((-1 : ℝ) • F.lowerVec (γ (-s))) s := by
        simpa [Function.comp_def] using hd.scomp s (hasDerivAt_neg s)
      refine (L.hasFDerivAt.comp_hasDerivAt s hdc).congr_deriv ?_
      ext <;> simp [L]
  · rintro ⟨hab, hcont, hinner, hga, hgb⟩
    have hmap : MapsTo Neg.neg (Icc a b) (Icc (-b) (-a)) :=
      fun _ ht ↦ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    refine ⟨lt_of_neg_lt_neg hab, ?_, ?_, ?_, ?_⟩
    · have hc : ContinuousOn (fun t ↦ ((γ (-(-t))).1, -(γ (-(-t))).2)) (Icc a b) :=
        hcont.comp continuousOn_neg hmap
      exact (L.continuous.continuousOn.comp hc (fun _ _ ↦ mem_univ _)).congr
        fun _ _ ↦ by simp [L]
    · intro t ht
      have hneg : -t ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
      obtain ⟨hypos, hd⟩ := hinner (-t) hneg
      refine ⟨neg_pos.mp (by simpa [neg_neg] using hypos), ?_⟩
      have hdc : HasDerivAt (fun u ↦ ((γ u).1, -(γ u).2))
          ((-1 : ℝ) • F.lowerFlip.upperVec ((γ t).1, -(γ t).2)) t := by
        simpa [Function.comp_def, neg_neg] using hd.scomp t (hasDerivAt_neg t)
      have hp : HasDerivAt (fun u ↦ L ((γ u).1, -(γ u).2)) (F.lowerVec (γ t)) t := by
        refine (L.hasFDerivAt.comp_hasDerivAt t hdc).congr_deriv ?_
        ext <;> simp [L]
      exact hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [L])
    · have hgb' : -(γ a).2 = 0 := by simpa using hgb
      linarith
    · have hga' : -(γ b).2 = 0 := by simpa using hga
      linarith

/-! ### 2. Crossing-Arc Uniqueness and Canonical Return Maps `σ⁺`, `σ⁻`, `χ` -/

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

private lemma sol_eq_on_min_of_contDiffAt {v : ℝ × ℝ → ℝ × ℝ} {a b a' b' : ℝ}
    {γ η : ℝ → ℝ × ℝ}
    (hγc : ContinuousOn γ (Icc a b)) (hηc : ContinuousOn η (Icc a' b'))
    (hγd : ∀ t ∈ Ioo a b, HasDerivAt γ (v (γ t)) t)
    (hηd : ∀ t ∈ Ioo a' b', HasDerivAt η (v (η t)) t)
    (hγv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 v (γ t))
    (hstart : γ a = η a') :
    ∀ s ∈ Icc 0 (min (b - a) (b' - a')), γ (a + s) = η (a' + s) := by
  let Δ := min (b - a) (b' - a')
  let γ₀ : ℝ → ℝ × ℝ := fun s ↦ γ (a + s)
  let η₀ : ℝ → ℝ × ℝ := fun s ↦ η (a' + s)
  have hγ₀c : ContinuousOn γ₀ (Icc 0 Δ) :=
    hγc.comp (continuousOn_const.add continuousOn_id) fun _ hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (b - a) (b' - a')]⟩
  have hη₀c : ContinuousOn η₀ (Icc 0 Δ) :=
    hηc.comp (continuousOn_const.add continuousOn_id) fun _ hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, min_le_right (b - a) (b' - a')]⟩
  have hγ₀d : ∀ s ∈ Ioo 0 Δ, HasDerivAt γ₀ (v (γ₀ s)) s := fun s hs ↦ by
    have ht : a + s ∈ Ioo a b :=
      ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (b - a) (b' - a')]⟩
    simpa [γ₀, Function.comp_def] using (hγd (a + s) ht).scomp s ((hasDerivAt_id s).const_add a)
  have hη₀d : ∀ s ∈ Ioo 0 Δ, HasDerivAt η₀ (v (η₀ s)) s := fun s hs ↦ by
    have ht : a' + s ∈ Ioo a' b' :=
      ⟨by linarith [hs.1], by linarith [hs.2, min_le_right (b - a) (b' - a')]⟩
    simpa [η₀, Function.comp_def] using (hηd (a' + s) ht).scomp s ((hasDerivAt_id s).const_add a')
  let D : Set ℝ := {s ∈ Icc 0 Δ | γ₀ s ≠ η₀ s}
  by_contra hne_all
  push Not at hne_all
  obtain ⟨s_bad, hs_bad_mem, hs_bad_ne⟩ := hne_all
  have hs_bad_mem' : s_bad ∈ Icc 0 Δ := hs_bad_mem
  have hD_ne : D.Nonempty := ⟨s_bad, hs_bad_mem', hs_bad_ne⟩
  have hD_bdd : BddBelow D := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf D
  have ht₁_mem : t₁ ∈ Icc 0 Δ :=
    ⟨le_csInf hD_ne fun _ hs ↦ hs.1.1,
      (csInf_le hD_bdd ⟨hs_bad_mem', hs_bad_ne⟩).trans hs_bad_mem'.2⟩
  have heq_left : ∀ s ∈ Ico 0 t₁, γ₀ s = η₀ s := fun s hs ↦ by
    by_contra hne
    exact notMem_of_lt_csInf hs.2 hD_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.2⟩, hne⟩
  have ht₁_eq : γ₀ t₁ = η₀ t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with ht0 | htpos
    · simpa [← ht0, γ₀, η₀] using hstart
    · have hle : 𝓝[<] t₁ ≤ 𝓝[Icc 0 Δ] t₁ :=
        nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT htpos)
          fun _ hs ↦ ⟨hs.1, hs.2.le.trans ht₁_mem.2⟩)
      have hγt : Tendsto γ₀ (𝓝[<] t₁) (𝓝 (γ₀ t₁)) :=
        (hγ₀c.continuousWithinAt ht₁_mem).mono_left hle
      have hηt : Tendsto η₀ (𝓝[<] t₁) (𝓝 (η₀ t₁)) :=
        (hη₀c.continuousWithinAt ht₁_mem).mono_left hle
      have hagree : γ₀ =ᶠ[𝓝[<] t₁] η₀ := by
        filter_upwards [Ico_mem_nhdsLT htpos] with s hs
        exact heq_left s hs
      exact tendsto_nhds_unique hγt (hηt.congr' hagree.symm)
  have ht₁_lt : t₁ < Δ := by
    refine lt_of_le_of_ne ht₁_mem.2 fun hEq ↦ ?_
    have hΔ_not : Δ ∉ D := by
      rintro ⟨_, hne⟩
      exact hne (hEq ▸ ht₁_eq)
    have hs_lt : s_bad < Δ := lt_of_le_of_ne hs_bad_mem'.2 fun hEq2 ↦
      hΔ_not (hEq2 ▸ ⟨hs_bad_mem', hs_bad_ne⟩)
    have hle : t₁ ≤ s_bad := csInf_le hD_bdd ⟨hs_bad_mem', hs_bad_ne⟩
    linarith
  have ht₁_a : a + t₁ ∈ Icc a b :=
    ⟨by linarith [ht₁_mem.1], by linarith [ht₁_mem.2, min_le_left (b - a) (b' - a')]⟩
  have hv_at : ContDiffAt ℝ 1 v (γ₀ t₁) := hγv (a + t₁) ht₁_a
  obtain ⟨K, u, hu, hlip⟩ := hv_at.exists_lipschitzOnWith
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp hu
  have hle_right : 𝓝[≥] t₁ ≤ 𝓝[Icc 0 Δ] t₁ :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsGE ht₁_lt)
      fun _ hs ↦ ⟨ht₁_mem.1.trans hs.1, hs.2.le⟩)
  have hγt_mem : ∀ᶠ s in 𝓝[≥] t₁, γ₀ s ∈ ball (γ₀ t₁) ρ :=
    ((hγ₀c.continuousWithinAt ht₁_mem).mono_left hle_right).eventually (ball_mem_nhds _ hρpos)
  have hηt_mem : ∀ᶠ s in 𝓝[≥] t₁, η₀ s ∈ ball (γ₀ t₁) ρ := by
    rw [ht₁_eq]
    exact ((hη₀c.continuousWithinAt ht₁_mem).mono_left hle_right).eventually
      (ball_mem_nhds _ hρpos)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (hγt_mem.and hηt_mem)
  let δ := min (δ₁ - t₁) (Δ - t₁)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hδ₁) (sub_pos.mpr ht₁_lt)
  have htδ_le : t₁ + δ ≤ Δ := by linarith [min_le_right (δ₁ - t₁) (Δ - t₁)]
  have htδ_le1 : t₁ + δ ≤ δ₁ := by linarith [min_le_left (δ₁ - t₁) (Δ - t₁)]
  have hsub_Icc : Icc t₁ (t₁ + δ) ⊆ Icc 0 Δ := fun _ hs ↦
    ⟨ht₁_mem.1.trans hs.1, hs.2.trans htδ_le⟩
  have heq_right : EqOn γ₀ η₀ (Icc t₁ (t₁ + δ)) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ v z)
      (s := fun _ ↦ ball (γ₀ t₁) ρ) (K := K) (fun _ _ ↦ hlip.mono hρsub)
      (hγ₀c.mono hsub_Icc) (fun s hs ↦ ?_) (fun s hs ↦ (hsub₁ ⟨hs.1, hs.2.le.trans htδ_le1⟩).1)
      (hη₀c.mono hsub_Icc) (fun s hs ↦ ?_) (fun s hs ↦ (hsub₁ ⟨hs.1, hs.2.le.trans htδ_le1⟩).2)
      ht₁_eq
    · rcases eq_or_lt_of_le hs.1 with rfl | hslt
      · exact hasDerivWithinAt_Ici_of_continuousOn_Icc (by linarith) (hγ₀c.mono hsub_Icc)
          (fun w hw ↦ hγ₀d w ⟨ht₁_mem.1.trans_lt hw.1, hw.2.trans_le htδ_le⟩)
          hv_at.continuousAt
      · exact (hγ₀d s ⟨ht₁_mem.1.trans_lt hslt, hs.2.trans_le htδ_le⟩).hasDerivWithinAt
    · rcases eq_or_lt_of_le hs.1 with rfl | hslt
      · have hvη : ContinuousAt v (η₀ t₁) := by rw [← ht₁_eq]; exact hv_at.continuousAt
        exact hasDerivWithinAt_Ici_of_continuousOn_Icc (by linarith) (hη₀c.mono hsub_Icc)
          (fun w hw ↦ hη₀d w ⟨ht₁_mem.1.trans_lt hw.1, hw.2.trans_le htδ_le⟩) hvη
      · exact (hη₀d s ⟨ht₁_mem.1.trans_lt hslt, hs.2.trans_le htδ_le⟩).hasDerivWithinAt
  have hle_t₁ : t₁ + δ ≤ t₁ := by
    refine le_csInf hD_ne fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge s t₁ with hslt | hsge
    · exact hs.2 (heq_left s ⟨hs.1.1, hslt⟩)
    · exact hs.2 (heq_right ⟨hsge, hlt.le⟩)
  linarith

/-- Forward uniqueness of upper half-plane crossing arcs starting at the same point in the `C¹`
locus of `F.upperVec`. -/
theorem isUpperOrbitArc_unique_start {F : PlanarSwitchedField} {a b a' b' : ℝ}
    {γ η : ℝ → ℝ × ℝ} (hγ : IsUpperOrbitArc F a b γ) (hη : IsUpperOrbitArc F a' b' η)
    (hγv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.upperVec (γ t))
    (hstart : γ a = η a') :
    b - a = b' - a' ∧ ∀ s ∈ Icc 0 (b - a), γ (a + s) = η (a' + s) := by
  have heq := sol_eq_on_min_of_contDiffAt hγ.2.1 hη.2.1
    (fun t ht ↦ (hγ.2.2.1 t ht).2) (fun t ht ↦ (hη.2.2.1 t ht).2) hγv hstart
  have hdur : b - a = b' - a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : min (b - a) (b' - a') = b - a := min_eq_left hlt.le
      have h0 : γ b = η (a' + (b - a)) := by
        simpa [hmem] using heq (b - a) ⟨by linarith [hγ.1], by rw [hmem]⟩
      have hpos : 0 < (η (a' + (b - a))).2 := (hη.2.2.1 _ ⟨by linarith [hγ.1], by linarith⟩).1
      rw [← h0, hγ.2.2.2.2] at hpos
      exact lt_irrefl 0 hpos
    · have hmem : min (b - a) (b' - a') = b' - a' := min_eq_right hgt.le
      have h0 : γ (a + (b' - a')) = η b' := by
        simpa [hmem] using heq (b' - a') ⟨by linarith [hη.1], by rw [hmem]⟩
      have hpos : 0 < (γ (a + (b' - a'))).2 := (hγ.2.2.1 _ ⟨by linarith [hη.1], by linarith⟩).1
      rw [h0, hη.2.2.2.2] at hpos
      exact lt_irrefl 0 hpos
  refine ⟨hdur, fun s hs ↦ heq s ⟨hs.1, ?_⟩⟩
  rw [min_eq_left (by linarith)]
  exact hs.2

/-- Backward uniqueness of upper half-plane crossing arcs ending at the same point in the `C¹`
locus of `F.upperVec`. -/
theorem isUpperOrbitArc_unique_end {F : PlanarSwitchedField} {a b a' b' : ℝ}
    {γ η : ℝ → ℝ × ℝ} (hγ : IsUpperOrbitArc F a b γ) (hη : IsUpperOrbitArc F a' b' η)
    (hγv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.upperVec (γ t))
    (hend : γ b = η b') :
    b - a = b' - a' ∧ γ a = η a' := by
  let γr : ℝ → ℝ × ℝ := fun t ↦ γ (-t)
  let ηr : ℝ → ℝ × ℝ := fun t ↦ η (-t)
  have hmapγ : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hmapη : MapsTo Neg.neg (Icc (-b') (-a')) (Icc a' b') :=
    fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hγrc : ContinuousOn γr (Icc (-b) (-a)) := hγ.2.1.comp continuousOn_neg hmapγ
  have hηrc : ContinuousOn ηr (Icc (-b') (-a')) := hη.2.1.comp continuousOn_neg hmapη
  have hγrd : ∀ t ∈ Ioo (-b) (-a), HasDerivAt γr (-F.upperVec (γr t)) t := fun t ht ↦ by
    have ht' : -t ∈ Ioo a b := ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
    simpa [γr, Function.comp_def] using (hγ.2.2.1 (-t) ht').2.scomp t (hasDerivAt_neg t)
  have hηrd : ∀ t ∈ Ioo (-b') (-a'), HasDerivAt ηr (-F.upperVec (ηr t)) t := fun t ht ↦ by
    have ht' : -t ∈ Ioo a' b' := ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
    simpa [ηr, Function.comp_def] using (hη.2.2.1 (-t) ht').2.scomp t (hasDerivAt_neg t)
  have hγrv : ∀ t ∈ Icc (-b) (-a), ContDiffAt ℝ 1 (-F.upperVec) (γr t) := fun t ht ↦
    (hγv (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩).neg
  have heq := sol_eq_on_min_of_contDiffAt hγrc hηrc hγrd hηrd hγrv
    (by simpa [γr, ηr] using hend)
  have hdur : b - a = b' - a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : min (-a - -b) (-a' - -b') = b - a := by
        rw [min_eq_left (by linarith)]
        ring
      have h0 : γ a = η (b' - (b - a)) := by
        have h1 : -(-b + (b - a)) = a := by ring
        have h2 : -(-b' + (b - a)) = b' - (b - a) := by ring
        have := heq (b - a) ⟨by linarith [hγ.1], by rw [hmem]⟩
        simpa [γr, ηr, h1, h2] using this
      have hpos : 0 < (η (b' - (b - a))).2 :=
        (hη.2.2.1 (b' - (b - a)) ⟨by linarith, by linarith [hγ.1]⟩).1
      rw [← h0, hγ.2.2.2.1] at hpos
      exact lt_irrefl 0 hpos
    · have hmem : min (-a - -b) (-a' - -b') = b' - a' := by
        rw [min_eq_right (by linarith)]
        ring
      have h0 : γ (b - (b' - a')) = η a' := by
        have h1 : -(-b + (b' - a')) = b - (b' - a') := by ring
        have h2 : -(-b' + (b' - a')) = a' := by ring
        have := heq (b' - a') ⟨by linarith [hη.1], by rw [hmem]⟩
        simpa [γr, ηr, h1, h2] using this
      have hpos : 0 < (γ (b - (b' - a'))).2 :=
        (hγ.2.2.1 (b - (b' - a')) ⟨by linarith, by linarith [hη.1]⟩).1
      rw [h0, hη.2.2.2.1] at hpos
      exact lt_irrefl 0 hpos
  have heq0 := heq (b - a) ⟨by linarith [hγ.1], by rw [min_eq_left (by linarith)]; linarith⟩
  refine ⟨hdur, ?_⟩
  have ha1 : -(-b + (b - a)) = a := by ring
  have ha2 : -(-b' + (b - a)) = a' := by linarith [hdur]
  simpa [γr, ηr, ha1, ha2] using heq0

/-- Forward uniqueness of lower half-plane crossing arcs starting at the same point in the `C¹`
locus of `F.lowerVec`. -/
theorem isLowerOrbitArc_unique_start {F : PlanarSwitchedField} {a b a' b' : ℝ}
    {γ η : ℝ → ℝ × ℝ} (hγ : IsLowerOrbitArc F a b γ) (hη : IsLowerOrbitArc F a' b' η)
    (hγv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.lowerVec (γ t))
    (hstart : γ a = η a') :
    b - a = b' - a' ∧ ∀ s ∈ Icc 0 (b - a), γ (a + s) = η (a' + s) := by
  have heq := sol_eq_on_min_of_contDiffAt hγ.2.1 hη.2.1
    (fun t ht ↦ (hγ.2.2.1 t ht).2) (fun t ht ↦ (hη.2.2.1 t ht).2) hγv hstart
  have hdur : b - a = b' - a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : min (b - a) (b' - a') = b - a := min_eq_left hlt.le
      have h0 : γ b = η (a' + (b - a)) := by
        simpa [hmem] using heq (b - a) ⟨by linarith [hγ.1], by rw [hmem]⟩
      have hneg : (η (a' + (b - a))).2 < 0 := (hη.2.2.1 _ ⟨by linarith [hγ.1], by linarith⟩).1
      rw [← h0, hγ.2.2.2.2] at hneg
      exact lt_irrefl 0 hneg
    · have hmem : min (b - a) (b' - a') = b' - a' := min_eq_right hgt.le
      have h0 : γ (a + (b' - a')) = η b' := by
        simpa [hmem] using heq (b' - a') ⟨by linarith [hη.1], by rw [hmem]⟩
      have hneg : (γ (a + (b' - a'))).2 < 0 := (hγ.2.2.1 _ ⟨by linarith [hη.1], by linarith⟩).1
      rw [h0, hη.2.2.2.2] at hneg
      exact lt_irrefl 0 hneg
  refine ⟨hdur, fun s hs ↦ heq s ⟨hs.1, ?_⟩⟩
  rw [min_eq_left (by linarith)]
  exact hs.2

/-- Backward uniqueness of lower half-plane crossing arcs ending at the same point in the `C¹`
locus of `F.lowerVec`. -/
theorem isLowerOrbitArc_unique_end {F : PlanarSwitchedField} {a b a' b' : ℝ}
    {γ η : ℝ → ℝ × ℝ} (hγ : IsLowerOrbitArc F a b γ) (hη : IsLowerOrbitArc F a' b' η)
    (hγv : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.lowerVec (γ t))
    (hend : γ b = η b') :
    b - a = b' - a' ∧ γ a = η a' := by
  let γf : ℝ → ℝ × ℝ := fun s ↦ ((γ (-s)).1, -(γ (-s)).2)
  let ηf : ℝ → ℝ × ℝ := fun s ↦ ((η (-s)).1, -(η (-s)).2)
  have hγf : IsUpperOrbitArc F.lowerFlip (-b) (-a) γf := isLowerOrbitArc_iff_lowerFlip.mp hγ
  have hηf : IsUpperOrbitArc F.lowerFlip (-b') (-a') ηf := isLowerOrbitArc_iff_lowerFlip.mp hη
  have hsm : ∀ s ∈ Icc (-b) (-a), ContDiffAt ℝ 1 F.lowerFlip.upperVec (γf s) := by
    intro s hs
    have h1 : ContDiffAt ℝ 1 F.lowerVec (flipY (γf s)) := by
      simpa [γf, flipY] using hγv (-s) ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    have hcomp := contDiff_flipXVec.contDiffAt.comp (γf s)
      (h1.comp (γf s) contDiff_flipY.contDiffAt)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    ext <;> simp [flipXVec, flipY]
  obtain ⟨hdur, heq⟩ := isUpperOrbitArc_unique_start hγf hηf hsm (by simp [γf, ηf, hend])
  refine ⟨by linarith, ?_⟩
  have ha := heq (b - a) ⟨by linarith [hγ.1], by linarith⟩
  have h1 : γf (-b + (b - a)) = ((γ a).1, -(γ a).2) := by
    have : -(-b + (b - a)) = a := by ring
    simp [γf, this]
  have h2 : ηf (-b' + (b - a)) = ((η a').1, -(η a').2) := by
    have : -(-b' + (b - a)) = a' := by linarith
    simp [ηf, this]
  rw [h1, h2, Prod.mk.injEq] at ha
  exact Prod.ext ha.1 (by linarith [ha.2])

/-- `(x₁, 0)` connects to `(x₂, 0)` in forward time by an upper half-plane crossing arc inside the
`C¹`-regularity locus of `F.upperVec`. -/
def UpperArcConnects (F : PlanarSwitchedField) (x₁ x₂ : ℝ) : Prop :=
  ∃ a b γ, IsUpperOrbitArc F a b γ ∧
    (∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.upperVec (γ t)) ∧
    γ a = (x₁, 0) ∧ γ b = (x₂, 0)

/-- `(x₀, 0)` connects to `(x₁, 0)` in forward time by a lower half-plane crossing arc inside the
`C¹`-regularity locus of `F.lowerVec`. -/
def LowerArcConnects (F : PlanarSwitchedField) (x₀ x₁ : ℝ) : Prop :=
  ∃ a b γ, IsLowerOrbitArc F a b γ ∧
    (∀ t ∈ Icc a b, ContDiffAt ℝ 1 F.lowerVec (γ t)) ∧
    γ a = (x₀, 0) ∧ γ b = (x₁, 0)

theorem lowerArcConnects_iff_upperArcConnects_lowerFlip {F : PlanarSwitchedField}
    {x₀ x₁ : ℝ} : LowerArcConnects F x₀ x₁ ↔ UpperArcConnects F.lowerFlip x₁ x₀ := by
  constructor
  · rintro ⟨a, b, γ, hγ, hsm, hga, hgb⟩
    let η : ℝ → ℝ × ℝ := fun s ↦ ((γ (-s)).1, -(γ (-s)).2)
    refine ⟨-b, -a, η, isLowerOrbitArc_iff_lowerFlip.mp hγ, fun s hs ↦ ?_,
      by simp [η, hgb], by simp [η, hga]⟩
    have hsm_at : ContDiffAt ℝ 1 F.lowerVec (flipY (η s)) := by
      simpa [η, flipY] using hsm (-s) ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    have hcomp := contDiff_flipXVec.contDiffAt.comp (η s)
      (hsm_at.comp (η s) contDiff_flipY.contDiffAt)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    ext <;> simp [flipXVec, flipY]
  · rintro ⟨a, b, γ, hγ, hsm, hga, hgb⟩
    let η : ℝ → ℝ × ℝ := fun t ↦ ((γ (-t)).1, -(γ (-t)).2)
    have hη : IsLowerOrbitArc F (-b) (-a) η :=
      isLowerOrbitArc_iff_lowerFlip.mpr (by simpa [η] using hγ)
    refine ⟨-b, -a, η, hη, fun t ht ↦ ?_, by simp [η, hgb], by simp [η, hga]⟩
    have hsm_at : ContDiffAt ℝ 1 F.lowerFlip.upperVec (flipY (η t)) := by
      simpa [η, flipY] using hsm (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
    have hcomp := contDiff_flipXVec.contDiffAt.comp (η t)
      (hsm_at.comp (η t) contDiff_flipY.contDiffAt)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    ext <;> simp [flipXVec, flipY]

/-- Forward uniqueness of upper half-plane connection endpoints. -/
theorem UpperArcConnects.unique_right {F : PlanarSwitchedField} {x₁ x₂ x₂' : ℝ}
    (h₁ : UpperArcConnects F x₁ x₂) (h₂ : UpperArcConnects F x₁ x₂') : x₂ = x₂' := by
  obtain ⟨a, b, γ, hγ, hsm, hga, hgb⟩ := h₁
  obtain ⟨a', b', η, hη, _, hηa, hηb⟩ := h₂
  obtain ⟨hdur, heq⟩ := isUpperOrbitArc_unique_start hγ hη hsm (by rw [hga, hηa])
  have hend := heq (b - a) ⟨by linarith [hγ.1], le_rfl⟩
  rw [show a + (b - a) = b by ring, hdur, show a' + (b' - a') = b' by ring, hgb, hηb] at hend
  exact congrArg Prod.fst hend

/-- Backward uniqueness of upper half-plane connection starting points. -/
theorem UpperArcConnects.unique_left {F : PlanarSwitchedField} {x₁ x₁' x₂ : ℝ}
    (h₁ : UpperArcConnects F x₁ x₂) (h₂ : UpperArcConnects F x₁' x₂) : x₁ = x₁' := by
  obtain ⟨a, b, γ, hγ, hsm, hga, hgb⟩ := h₁
  obtain ⟨a', b', η, hη, _, hηa, hηb⟩ := h₂
  obtain ⟨_, hstart⟩ := isUpperOrbitArc_unique_end hγ hη hsm (by rw [hgb, hηb])
  rw [hga, hηa] at hstart
  exact congrArg Prod.fst hstart

/-- Forward uniqueness of lower half-plane connection endpoints. -/
theorem LowerArcConnects.unique_right {F : PlanarSwitchedField} {x₀ x₁ x₁' : ℝ}
    (h₁ : LowerArcConnects F x₀ x₁) (h₂ : LowerArcConnects F x₀ x₁') : x₁ = x₁' :=
  (lowerArcConnects_iff_upperArcConnects_lowerFlip.mp h₁).unique_left
    (lowerArcConnects_iff_upperArcConnects_lowerFlip.mp h₂)

/-- Backward uniqueness of lower half-plane connection starting points. -/
theorem LowerArcConnects.unique_left {F : PlanarSwitchedField} {x₀ x₀' x₁ : ℝ}
    (h₁ : LowerArcConnects F x₀ x₁) (h₂ : LowerArcConnects F x₀' x₁) : x₀ = x₀' :=
  (lowerArcConnects_iff_upperArcConnects_lowerFlip.mp h₁).unique_right
    (lowerArcConnects_iff_upperArcConnects_lowerFlip.mp h₂)

/-- Canonical upper half-plane return map `σ⁺`: sends `x < 0` to its forward crossing `x₂ > 0`,
`0` to `0`, and `x > 0` to its backward predecessor `x₁ < 0`. -/
noncomputable def upperReturnMap (F : PlanarSwitchedField) (x : ℝ) : ℝ := by
  classical
  exact
    if x < 0 then
      if h : ∃ x₂ > 0, UpperArcConnects F x x₂ then Classical.choose h else 0
    else if 0 < x then
      if h : ∃ x₁ < 0, UpperArcConnects F x₁ x then Classical.choose h else 0
    else 0

theorem upperReturnMap_def (F : PlanarSwitchedField) (x : ℝ) :
    upperReturnMap F x =
      (by classical
        exact if x < 0 then
          if h : ∃ x₂ > 0, UpperArcConnects F x x₂ then Classical.choose h else 0
        else if 0 < x then
          if h : ∃ x₁ < 0, UpperArcConnects F x₁ x then Classical.choose h else 0
        else 0) := rfl

/-- Canonical lower half-plane return map `σ⁻` (Eq. (1)), obtained by reflection
symmetry `F.lowerFlip`. -/
noncomputable def lowerReturnMap (F : PlanarSwitchedField) (x : ℝ) : ℝ :=
  upperReturnMap F.lowerFlip x

theorem lowerReturnMap_def (F : PlanarSwitchedField) (x : ℝ) :
    lowerReturnMap F x = upperReturnMap F.lowerFlip x := rfl

/-- Displacement function `χ(x) := σ⁺(x) - σ⁻(x)` (Eq. (8)). -/
noncomputable def returnDiff (F : PlanarSwitchedField) (x : ℝ) : ℝ :=
  upperReturnMap F x - lowerReturnMap F x

theorem returnDiff_def (F : PlanarSwitchedField) (x : ℝ) :
    returnDiff F x = upperReturnMap F x - lowerReturnMap F x := rfl

@[simp]
theorem upperReturnMap_zero (F : PlanarSwitchedField) : upperReturnMap F 0 = 0 := by
  simp [upperReturnMap]

@[simp]
theorem lowerReturnMap_zero (F : PlanarSwitchedField) : lowerReturnMap F 0 = 0 := by
  simp [lowerReturnMap]

@[simp]
theorem returnDiff_zero (F : PlanarSwitchedField) : returnDiff F 0 = 0 := by
  simp [returnDiff]

/-- Whenever a `C¹`-regular upper crossing arc connects `x₁ < 0` to `x₂ > 0`, the canonical
map `upperReturnMap F` swaps `x₁` and `x₂`. -/
theorem upperReturnMap_eq_of_connects {F : PlanarSwitchedField} {x₁ x₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hc : UpperArcConnects F x₁ x₂) :
    upperReturnMap F x₁ = x₂ ∧ upperReturnMap F x₂ = x₁ := by
  classical
  have hpos : ∃ y > 0, UpperArcConnects F x₁ y := ⟨x₂, hx₂, hc⟩
  have hneg : ∃ y < 0, UpperArcConnects F y x₂ := ⟨x₁, hx₁, hc⟩
  refine ⟨?_, ?_⟩
  · simp only [upperReturnMap, hx₁, ↓reduceIte, hpos, ↓reduceDIte]
    exact (Classical.choose_spec hpos).2.unique_right hc
  · simp only [upperReturnMap, hx₂.not_gt, ↓reduceIte, hx₂, hneg, ↓reduceDIte]
    exact (Classical.choose_spec hneg).2.unique_left hc

/-- Whenever a `C¹`-regular lower crossing arc connects `x₀ > 0` to `x₁ < 0`, the canonical
map `lowerReturnMap F` swaps `x₀` and `x₁`. -/
theorem lowerReturnMap_eq_of_connects {F : PlanarSwitchedField} {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₁ < 0) (hc : LowerArcConnects F x₀ x₁) :
    lowerReturnMap F x₀ = x₁ ∧ lowerReturnMap F x₁ = x₀ := by
  have hc' := lowerArcConnects_iff_upperArcConnects_lowerFlip.mp hc
  exact ⟨(upperReturnMap_eq_of_connects hx₁ hx₀ hc').2,
    (upperReturnMap_eq_of_connects hx₁ hx₀ hc').1⟩

/-! ### 3. Horizontal-Time-Reversing Reflection `xFlip` -/

/-- Reflects `(x, y) ↦ (-x, y)` and reverses time so `IsForwardSewedFocus` is preserved while
`χ(x)` is negated and reflected to `-χ(-x)`. -/
def PlanarSwitchedField.xFlip (F : PlanarSwitchedField) : PlanarSwitchedField where
  pPlus z := F.pPlus (-z.1, z.2)
  qPlus z := -F.qPlus (-z.1, z.2)
  pMinus z := F.pMinus (-z.1, z.2)
  qMinus z := -F.qMinus (-z.1, z.2)

namespace PlanarSwitchedField

@[simp]
theorem xFlip_pPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.xFlip.pPlus z = F.pPlus (-z.1, z.2) := rfl

@[simp]
theorem xFlip_qPlus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.xFlip.qPlus z = -F.qPlus (-z.1, z.2) := rfl

@[simp]
theorem xFlip_pMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.xFlip.pMinus z = F.pMinus (-z.1, z.2) := rfl

@[simp]
theorem xFlip_qMinus (F : PlanarSwitchedField) (z : ℝ × ℝ) :
    F.xFlip.qMinus z = -F.qMinus (-z.1, z.2) := rfl

@[simp]
theorem xFlip_xFlip (F : PlanarSwitchedField) : F.xFlip.xFlip = F := by
  ext z <;> simp

theorem xFlip_lowerFlip (F : PlanarSwitchedField) :
    F.xFlip.lowerFlip = F.lowerFlip.xFlip := by
  ext z <;> simp

end PlanarSwitchedField

private def flipX (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)

private def flipYVec (w : ℝ × ℝ) : ℝ × ℝ := (w.1, -w.2)

private lemma contDiff_flipX {k : ℕ∞ω} : ContDiff ℝ k flipX :=
  contDiff_fst.neg.prodMk contDiff_snd

private lemma analyticAt_flipX (z : ℝ × ℝ) : AnalyticAt ℝ flipX z :=
  analyticAt_fst.neg.prod analyticAt_snd

private lemma contDiff_flipYVec {k : ℕ∞ω} : ContDiff ℝ k flipYVec :=
  contDiff_fst.prodMk contDiff_snd.neg

private lemma analyticAt_flipYVec (w : ℝ × ℝ) : AnalyticAt ℝ flipYVec w :=
  analyticAt_fst.prod analyticAt_snd.neg

private lemma xFlip_upperVec_eq (F : PlanarSwitchedField) :
    F.xFlip.upperVec = fun z ↦ flipYVec (F.upperVec (flipX z)) := rfl

private lemma xFlip_lowerVec_eq (F : PlanarSwitchedField) :
    F.xFlip.lowerVec = fun z ↦ flipYVec (F.lowerVec (flipX z)) := rfl

/-- Local `C^k_*` regularity at the origin is preserved by `xFlip`. -/
theorem IsCkStarNearOrigin.xFlip {k : ℕ∞ω} {F : PlanarSwitchedField}
    (hF : IsCkStarNearOrigin k F) : IsCkStarNearOrigin k F.xFlip := by
  obtain ⟨U, hU, hUo, hUu, hUl⟩ := hF
  have hfc : Continuous flipX := (contDiff_flipX (k := ⊤)).continuous
  refine ⟨flipX ⁻¹' U, hfc.continuousAt.preimage_mem_nhds (by simpa [flipX] using hU),
    hUo.preimage hfc, ?_, ?_⟩
  · rw [xFlip_upperVec_eq]
    exact contDiff_flipYVec.comp_contDiffOn (hUu.comp contDiff_flipX.contDiffOn fun _ hz ↦ hz)
  · rw [xFlip_lowerVec_eq]
    exact contDiff_flipYVec.comp_contDiffOn (hUl.comp contDiff_flipX.contDiffOn fun _ hz ↦ hz)

/-- Real-analyticity `C^ω_*` at the origin is preserved by `xFlip`. -/
theorem IsComegaStarNearOrigin.xFlip {F : PlanarSwitchedField}
    (hF : IsComegaStarNearOrigin F) : IsComegaStarNearOrigin F.xFlip := by
  refine ⟨?_, ?_⟩
  · rw [xFlip_upperVec_eq]
    exact (analyticAt_flipYVec _).comp
      (hF.1.comp_of_eq (analyticAt_flipX (0, 0)) (by simp [flipX]))
  · rw [xFlip_lowerVec_eq]
    exact (analyticAt_flipYVec _).comp
      (hF.2.comp_of_eq (analyticAt_flipX (0, 0)) (by simp [flipX]))

@[simp, grind =]
theorem isForwardSewedFocus_xFlip_iff {F : PlanarSwitchedField} :
    IsForwardSewedFocus F.xFlip ↔ IsForwardSewedFocus F := by
  rw [isForwardSewedFocus_def, isForwardSewedFocus_def]
  simp only [PlanarSwitchedField.xFlip_pPlus,
    PlanarSwitchedField.xFlip_pMinus, PlanarSwitchedField.xFlip_qPlus,
    PlanarSwitchedField.xFlip_qMinus, neg_zero]
  constructor
  · rintro ⟨hp, hm, hqp, hqm, V, hV, hxy⟩
    refine ⟨hp, hm, neg_eq_zero.mp hqp, neg_eq_zero.mp hqm,
      Neg.neg ⁻¹' V, continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV), ?_⟩
    intro x hx hne
    have hneg := hxy (-x) hx (neg_ne_zero.mpr hne)
    exact ⟨by simpa [neg_mul, mul_neg] using hneg.1, by simpa [neg_mul, mul_neg] using hneg.2⟩
  · rintro ⟨hp, hm, hqp, hqm, V, hV, hxy⟩
    refine ⟨hp, hm, by simp [hqp], by simp [hqm],
      Neg.neg ⁻¹' V, continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV), ?_⟩
    intro x hx hne
    have hneg := hxy (-x) hx (neg_ne_zero.mpr hne)
    exact ⟨by simpa [neg_mul, mul_neg] using hneg.1, by simpa [neg_mul, mul_neg] using hneg.2⟩

/-- Upper half-plane crossing arcs of `F` correspond via `(t, x, y) ↦ (-t, -x, y)` to upper
half-plane crossing arcs of `F.xFlip`. -/
theorem isUpperOrbitArc_iff_xFlip {F : PlanarSwitchedField} {a b : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsUpperOrbitArc F a b γ ↔
      IsUpperOrbitArc F.xFlip (-b) (-a) (fun s ↦ (-(γ (-s)).1, (γ (-s)).2)) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  constructor
  · rintro ⟨hab, hcont, hinner, hga, hgb⟩
    have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
      fun _ hs ↦ ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    refine ⟨neg_lt_neg hab, ?_, ?_, by simp [hgb], by simp [hga]⟩
    · have hc : ContinuousOn (fun s ↦ γ (-s)) (Icc (-b) (-a)) :=
        hcont.comp continuousOn_neg hmap
      exact L.continuous.continuousOn.comp hc (fun _ _ ↦ mem_univ _)
    · intro s hs
      have hneg : -s ∈ Ioo a b := ⟨lt_neg.mp hs.2, neg_lt.mp hs.1⟩
      obtain ⟨hypos, hd⟩ := hinner (-s) hneg
      refine ⟨hypos, ?_⟩
      have hdc : HasDerivAt (fun t ↦ γ (-t)) ((-1 : ℝ) • F.upperVec (γ (-s))) s := by
        simpa [Function.comp_def] using hd.scomp s (hasDerivAt_neg s)
      refine (L.hasFDerivAt.comp_hasDerivAt s hdc).congr_deriv ?_
      ext <;> simp [L]
  · rintro ⟨hab, hcont, hinner, hga, hgb⟩
    have hmap : MapsTo Neg.neg (Icc a b) (Icc (-b) (-a)) :=
      fun _ ht ↦ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    refine ⟨lt_of_neg_lt_neg hab, ?_, ?_, ?_, ?_⟩
    · have hc : ContinuousOn (fun t ↦ (-(γ (-(-t))).1, (γ (-(-t))).2)) (Icc a b) :=
        hcont.comp continuousOn_neg hmap
      exact (L.continuous.continuousOn.comp hc (fun _ _ ↦ mem_univ _)).congr
        fun _ _ ↦ by simp [L]
    · intro t ht
      have hneg : -t ∈ Ioo (-b) (-a) := ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
      obtain ⟨hypos, hd⟩ := hinner (-t) hneg
      refine ⟨by simpa [neg_neg] using hypos, ?_⟩
      have hdc : HasDerivAt (fun u ↦ (-(γ u).1, (γ u).2))
          ((-1 : ℝ) • F.xFlip.upperVec (-(γ t).1, (γ t).2)) t := by
        simpa [Function.comp_def, neg_neg] using hd.scomp t (hasDerivAt_neg t)
      have hp : HasDerivAt (fun u ↦ L (-(γ u).1, (γ u).2)) (F.upperVec (γ t)) t := by
        refine (L.hasFDerivAt.comp_hasDerivAt t hdc).congr_deriv ?_
        ext <;> simp [L]
      exact hp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [L])
    · simpa using hgb
    · simpa using hga

theorem upperArcConnects_iff_xFlip {F : PlanarSwitchedField} {x₁ x₂ : ℝ} :
    UpperArcConnects F x₁ x₂ ↔ UpperArcConnects F.xFlip (-x₂) (-x₁) := by
  constructor
  · rintro ⟨a, b, γ, hγ, hsm, hga, hgb⟩
    let η : ℝ → ℝ × ℝ := fun s ↦ (-(γ (-s)).1, (γ (-s)).2)
    refine ⟨-b, -a, η, isUpperOrbitArc_iff_xFlip.mp hγ, fun s hs ↦ ?_,
      by simp [η, hgb], by simp [η, hga]⟩
    have hsm_at : ContDiffAt ℝ 1 F.upperVec (flipX (η s)) := by
      simpa [η, flipX] using hsm (-s) ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    have hcomp := contDiff_flipYVec.contDiffAt.comp (η s)
      (hsm_at.comp (η s) contDiff_flipX.contDiffAt)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    ext <;> simp [flipX, flipYVec]
  · rintro ⟨a, b, γ, hγ, hsm, hga, hgb⟩
    let η : ℝ → ℝ × ℝ := fun t ↦ (-(γ (-t)).1, (γ (-t)).2)
    have hη : IsUpperOrbitArc F (-b) (-a) η :=
      isUpperOrbitArc_iff_xFlip.mpr (by simpa [η] using hγ)
    refine ⟨-b, -a, η, hη, fun t ht ↦ ?_, by simp [η, hgb], by simp [η, hga]⟩
    have hsm_at : ContDiffAt ℝ 1 F.xFlip.upperVec (flipX (η t)) := by
      simpa [η, flipX] using hsm (-t) ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
    have hcomp := contDiff_flipYVec.contDiffAt.comp (η t)
      (hsm_at.comp (η t) contDiff_flipX.contDiffAt)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    ext <;> simp [flipX, flipYVec]

@[simp]
theorem upperReturnMap_xFlip (F : PlanarSwitchedField) (x : ℝ) :
    upperReturnMap F.xFlip x = -upperReturnMap F (-x) := by
  classical
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hnx' : ¬ -x < 0 := not_lt.mpr hnx.le
    have heq : (∃ y > 0, UpperArcConnects F.xFlip x y) ↔
        (∃ y₁ < 0, UpperArcConnects F y₁ (-x)) := by
      constructor
      · rintro ⟨y, hy, hc⟩
        exact ⟨-y, neg_lt_zero.mpr hy, upperArcConnects_iff_xFlip.mpr (by simpa using hc)⟩
      · rintro ⟨y₁, hy₁, hc⟩
        exact ⟨-y₁, neg_pos.mpr hy₁, by simpa using upperArcConnects_iff_xFlip.mp hc⟩
    rw [upperReturnMap_def, upperReturnMap_def]
    simp only [hx, ↓reduceIte, hnx', hnx]
    by_cases h1 : ∃ y > 0, UpperArcConnects F.xFlip x y
    · have h2 := heq.mp h1
      simp only [h1, h2, ↓reduceDIte]
      have hc1 : UpperArcConnects F (-(Classical.choose h1)) (-x) :=
        upperArcConnects_iff_xFlip.mpr (by simpa using (Classical.choose_spec h1).2)
      have hsame := (Classical.choose_spec h2).2.unique_left hc1
      linarith
    · have h2 : ¬ ∃ y₁ < 0, UpperArcConnects F y₁ (-x) := fun h ↦ h1 (heq.mpr h)
      simp only [h1, h2, ↓reduceDIte, neg_zero]
  · simp
  · have hnx : -x < 0 := neg_lt_zero.mpr hx
    have heq : (∃ y₁ < 0, UpperArcConnects F.xFlip y₁ x) ↔
        (∃ y > 0, UpperArcConnects F (-x) y) := by
      constructor
      · rintro ⟨y₁, hy₁, hc⟩
        exact ⟨-y₁, neg_pos.mpr hy₁, upperArcConnects_iff_xFlip.mpr (by simpa using hc)⟩
      · rintro ⟨y, hy, hc⟩
        exact ⟨-y, neg_lt_zero.mpr hy, by simpa using upperArcConnects_iff_xFlip.mp hc⟩
    rw [upperReturnMap_def, upperReturnMap_def]
    simp only [hx.not_gt, ↓reduceIte, hx, hnx]
    by_cases h1 : ∃ y₁ < 0, UpperArcConnects F.xFlip y₁ x
    · have h2 := heq.mp h1
      simp only [h1, h2, ↓reduceDIte]
      have hc1 : UpperArcConnects F (-x) (-(Classical.choose h1)) :=
        upperArcConnects_iff_xFlip.mpr (by simpa using (Classical.choose_spec h1).2)
      have hsame := (Classical.choose_spec h2).2.unique_right hc1
      linarith
    · have h2 : ¬ ∃ y > 0, UpperArcConnects F (-x) y := fun h ↦ h1 (heq.mpr h)
      simp only [h1, h2, ↓reduceDIte, neg_zero]

@[simp]
theorem lowerReturnMap_xFlip (F : PlanarSwitchedField) (x : ℝ) :
    lowerReturnMap F.xFlip x = -lowerReturnMap F (-x) := by
  rw [lowerReturnMap, PlanarSwitchedField.xFlip_lowerFlip, upperReturnMap_xFlip, lowerReturnMap]

@[simp]
theorem returnDiff_xFlip (F : PlanarSwitchedField) (x : ℝ) :
    returnDiff F.xFlip x = -returnDiff F (-x) := by
  simp [returnDiff, sub_eq_add_neg]
  ring

/-- Horizontal reflection `(x, y) ↦ (-x, y)` turns piecewise crossing solutions of
`F.timeReverse` on `I` into piecewise crossing solutions of `F.xFlip` on `I`. -/
theorem isPiecewiseCrossingSol_timeReverse_iff_xFlip {F : PlanarSwitchedField} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} :
    IsPiecewiseCrossingSol F.timeReverse I γ ↔
      IsPiecewiseCrossingSol F.xFlip I (fun t ↦ (-(γ t).1, (γ t).2)) := by
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hMM : ∀ z : ℝ × ℝ, M (M z) = z := fun z ↦ Prod.ext (neg_neg z.1) rfl
  constructor
  · rintro ⟨hcont, hu, hl, hiso⟩
    refine ⟨M.continuous.continuousOn.comp hcont (fun _ _ ↦ mem_univ _), ?_, ?_, ?_⟩
    · intro t ht hy
      refine (M.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht hy)).congr_deriv ?_
      ext <;> simp [M]
    · intro t ht hy
      refine (M.hasFDerivAt.comp_hasDerivWithinAt t (hl t ht hy)).congr_deriv ?_
      ext <;> simp [M]
    · intro t ht hy hne
      have hne' : γ t ≠ (0, 0) := fun h ↦ hne (by simp [h])
      obtain ⟨ε, hε, hloc⟩ := hiso t ht hy hne'
      exact ⟨ε, hε, fun s hs hst hd ↦ hloc s hs hst hd⟩
  · rintro ⟨hcont, hu, hl, hiso⟩
    refine ⟨(M.continuous.continuousOn.comp hcont (fun _ _ ↦ mem_univ _)).congr
      (fun t _ ↦ (hMM (γ t)).symm), ?_, ?_, ?_⟩
    · intro t ht hy
      have hd : HasDerivWithinAt (fun s ↦ M (-(γ s).1, (γ s).2))
          (F.timeReverse.upperVec (γ t)) I t := by
        refine (M.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht hy)).congr_deriv ?_
        ext <;> simp [M]
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hMM (γ s)).symm)
        (hMM (γ t)).symm
    · intro t ht hy
      have hd : HasDerivWithinAt (fun s ↦ M (-(γ s).1, (γ s).2))
          (F.timeReverse.lowerVec (γ t)) I t := by
        refine (M.hasFDerivAt.comp_hasDerivWithinAt t (hl t ht hy)).congr_deriv ?_
        ext <;> simp [M]
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hMM (γ s)).symm)
        (hMM (γ t)).symm
    · intro t ht hy hne
      have hne' : (-(γ t).1, (γ t).2) ≠ (0, 0) := by
        intro h
        have hf : -(γ t).1 = 0 := congrArg Prod.fst h
        have hs : (γ t).2 = 0 := congrArg Prod.snd h
        exact hne (Prod.ext (by linarith) hs)
      exact hiso t ht hy hne'

end Papers.arxiv_2306_09743
