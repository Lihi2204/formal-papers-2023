module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v2 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2303_06265.Defs

import PaperLib.Geometry.Convex.Epigraph.Recession
import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2303_06265.C11Boundary
import Papers.arxiv_2303_06265.C11BoundaryBridge
import Papers.arxiv_2303_06265.ConvexEnvelopeReg
import Papers.arxiv_2303_06265.GlobalCoercive
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# $C^{1,1}_{\mathrm{loc}}$ Approximation of Line-Free Closed Convex Bodies (`arXiv:2303.06265v2`)

This module formalizes the geometric core of Section 7 of Daniel Azagra, Anthony Cappello, and
Piotr Hajłasz, *A geometric approach to second-order differentiability of convex functions*
(`arXiv:2303.06265v2`), culminating in Remark `\label{R2}`:

- `Papers.arxiv_2303_06265.containsLine_frontier_iff_containsLine`: for a closed convex body `W`
  with nonempty frontier, `frontier W` contains a line if and only if `W` contains a line.
- `Papers.arxiv_2303_06265.exists_closedConvexBody_c11_subset_symmDiff_lt` (Remark `\label{R2}`):
  every (possibly unbounded) line-free closed convex body $W \subseteq \mathbb{R}^n$ ($n \ge 1$) can
  be approximated from inside by a closed convex body $W_\varepsilon \subseteq W$ with
  $C^{1,1}_{\mathrm{loc}}$ boundary $\partial W_\varepsilon$ satisfying
  $\mathcal{H}^{n-1}(\partial W \triangle \partial W_\varepsilon) < \varepsilon$.

It also provides the shared orthogonal-projection, translation/isometry-invariance, and
low-dimensional regularity lemmas used by `Papers.arxiv_2303_06265.ConvexHypersurface`.

## Main declarations

- `Papers.arxiv_2303_06265.containsLine_frontier_iff_containsLine`
- `Papers.arxiv_2303_06265.exists_closedConvexBody_c11_subset_symmDiff_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Remark `\label{R2}` (Section 1, lines 272–275; proof Section 7, lines 936–984):
  `Papers.arxiv_2303_06265.exists_closedConvexBody_c11_subset_symmDiff_lt`.
- Line-free boundary characterization (Section 7, lines 936–984):
  `Papers.arxiv_2303_06265.containsLine_frontier_iff_containsLine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter MeasureTheory Metric Module Set Topology
open Optimization (metricProj)
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Orthogonal Projections, Invariance, Lines, and Low-Dimensional Regularity -/

section BasicGeometry

private lemma finrank_orth_singleton {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    finrank ℝ (Submodule.span ℝ {ν})ᗮ = n - 1 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {ν})
  have h2 : finrank ℝ (Submodule.span ℝ {ν}) = 1 :=
    finrank_span_singleton (fun h ↦ by simp [h] at hν)
  rw [finrank_euclideanSpace_fin, h2] at h1; omega

private noncomputable def unitOrthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (x : E) : (Submodule.span ℝ {ν})ᗮ :=
  ⟨x - ⟪x, ν⟫_ℝ • ν, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp⟩

private lemma unitOrthProj_add_inner_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    (unitOrthProj hν x : E) + ⟪x, ν⟫_ℝ • ν = x := sub_add_cancel _ _

private lemma unitOrthProj_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (u : (Submodule.span ℝ {ν})ᗮ) (t : ℝ) :
    unitOrthProj hν ((u : E) + t • ν) = u := Subtype.ext <| by
  change (u : E) + t • ν - ⟪(u : E) + t • ν, ν⟫_ℝ • ν = (u : E)
  rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2, zero_add,
    inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp

private lemma unitOrthProj_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (x y : E) :
    unitOrthProj hν (x - y) = unitOrthProj hν x - unitOrthProj hν y := Subtype.ext <| by
  change x - y - ⟪x - y, ν⟫_ℝ • ν = (x - ⟪x, ν⟫_ℝ • ν) - (y - ⟪y, ν⟫_ℝ • ν)
  rw [inner_sub_left, sub_smul]; abel

private lemma norm_sq_unitOrthProj_add_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    ‖unitOrthProj hν x‖ ^ 2 + ⟪x, ν⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_sq_add_smul_unit hν (unitOrthProj hν x) ⟪x, ν⟫_ℝ, unitOrthProj_add_inner_smul]

private lemma norm_unitOrthProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (x : E) : ‖unitOrthProj hν x‖ ≤ ‖x‖ := by
  have h := norm_sq_unitOrthProj_add_inner hν x
  nlinarith [sq_nonneg ⟪x, ν⟫_ℝ, norm_nonneg (unitOrthProj hν x), norm_nonneg x]

private lemma norm_unitOrthProj_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (x y : E) :
    ‖unitOrthProj hν x - unitOrthProj hν y‖ ≤ ‖x - y‖ := by
  rw [← unitOrthProj_sub]; exact norm_unitOrthProj_le hν (x - y)

private lemma norm_split_le_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (p : E → E) (u : E → (Submodule.span ℝ {ν})ᗮ)
    (hp : ∀ x y, p x - p y = ((u x - u y : (Submodule.span ℝ {ν})ᗮ) : E) + ⟪x - y, ν⟫_ℝ • ν)
    (hu : ∀ x y, ‖u x - u y‖ ≤ ‖unitOrthProj hν (x - y)‖) :
    LipschitzWith 1 p := LipschitzWith.of_dist_le_mul fun x y ↦ by
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq1 : ‖p x - p y‖ ^ 2 = ‖u x - u y‖ ^ 2 + ⟪x - y, ν⟫_ℝ ^ 2 := by
    rw [hp x y, norm_sq_add_smul_unit hν]
  have hsq2 := norm_sq_unitOrthProj_add_inner hν (x - y)
  have hle : ‖u x - u y‖ ^ 2 ≤ ‖unitOrthProj hν (x - y)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu x y) 2
  nlinarith [norm_nonneg (p x - p y), norm_nonneg (x - y)]

private lemma isometry_orthRefl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : E} (hν : ‖ν‖ = 1) (x : E) :
    Isometry (fun z : E ↦ x - (unitOrthProj hν (z - x) : E) + ⟪z - x, ν⟫_ℝ • ν) :=
  isometry_iff_dist_eq.mpr fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (x - (unitOrthProj hν (z₁ - x) : E) + ⟪z₁ - x, ν⟫_ℝ • ν) -
        (x - (unitOrthProj hν (z₂ - x) : E) + ⟪z₂ - x, ν⟫_ℝ • ν) =
        ((-unitOrthProj hν (z₁ - z₂) : (Submodule.span ℝ {ν})ᗮ) : E) + ⟪z₁ - z₂, ν⟫_ℝ • ν := by
      have h1 : (unitOrthProj hν (z₁ - z₂) : E) =
          (unitOrthProj hν (z₁ - x) : E) - (unitOrthProj hν (z₂ - x) : E) := by
        rw [← Submodule.coe_sub, ← unitOrthProj_sub, sub_sub_sub_cancel_right]
      have h2 : ⟪z₁ - z₂, ν⟫_ℝ = ⟪z₁ - x, ν⟫_ℝ - ⟪z₂ - x, ν⟫_ℝ := by
        rw [← inner_sub_left, sub_sub_sub_cancel_right]
      rw [h2, sub_smul]; change _ = -(unitOrthProj hν (z₁ - z₂) : E) + _; rw [h1]; abel
    have hsq1 : ‖(x - (unitOrthProj hν (z₁ - x) : E) + ⟪z₁ - x, ν⟫_ℝ • ν) -
        (x - (unitOrthProj hν (z₂ - x) : E) + ⟪z₂ - x, ν⟫_ℝ • ν)‖ ^ 2 =
        ‖unitOrthProj hν (z₁ - z₂)‖ ^ 2 + ⟪z₁ - z₂, ν⟫_ℝ ^ 2 := by
      rw [hsub, norm_sq_add_smul_unit hν, norm_neg]
    have hsq2 := norm_sq_unitOrthProj_add_inner hν (z₁ - z₂)
    nlinarith [norm_nonneg ((x - (unitOrthProj hν (z₁ - x) : E) + ⟪z₁ - x, ν⟫_ℝ • ν) -
      (x - (unitOrthProj hν (z₂ - x) : E) + ⟪z₂ - x, ν⟫_ℝ • ν)), norm_nonneg (z₁ - z₂)]

private lemma containsLine_vadd_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (a : E) : ContainsLine (a +ᵥ S) ↔ ContainsLine S := by
  constructor
  · rintro ⟨x₀, v, hv, h⟩; refine ⟨x₀ - a, v, hv, fun t ↦ ?_⟩
    have ht := h t; rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at ht
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ht
  · rintro ⟨x₀, v, hv, h⟩; refine ⟨a + x₀, v, hv, fun t ↦ ?_⟩
    rw [add_assoc]; exact Set.vadd_mem_vadd_set (h t)

private lemma containsLine_linearIsometryEquiv_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {S : Set E} : ContainsLine (e '' S) ↔ ContainsLine S := by
  constructor
  · rintro ⟨y₀, w, hw, hline⟩
    refine ⟨e.symm y₀, e.symm w, fun h0 ↦ hw (by simpa using congrArg e h0), fun t ↦ ?_⟩
    rcases hline t with ⟨z, hz, hzeq⟩
    have h1 : e.symm y₀ + t • e.symm w = z :=
      e.injective (by simpa [map_add, map_smul] using hzeq.symm)
    exact h1 ▸ hz
  · rintro ⟨x₀, v, hv, hline⟩
    exact ⟨e x₀, e v, fun h0 ↦ hv (e.injective (by simpa using h0)),
      fun t ↦ ⟨x₀ + t • v, hline t, by simp [map_add, map_smul]⟩⟩

private lemma isClosedConvexBody_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) (a : E) : IsClosedConvexBody (a +ᵥ W) := by
  have heq : a +ᵥ W = (fun x ↦ (-a) + x) ⁻¹' W := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  refine ⟨heq ▸ hW.isClosed.preimage (continuous_const.add continuous_id), hW.convex.vadd a, ?_⟩
  rcases hW.nonempty_interior with ⟨x, hx⟩
  have hpre_sub : (fun z ↦ (-a) + z) ⁻¹' interior W ⊆ a +ᵥ W :=
    heq ▸ Set.preimage_mono interior_subset
  exact ⟨a + x, interior_maximal hpre_sub
    (isOpen_interior.preimage (continuous_const.add continuous_id)) (by simpa using hx)⟩

private lemma isClosedConvexBody_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) {c : ℝ} (hc : 0 < c) :
    IsClosedConvexBody (c • W) := by
  refine ⟨(Homeomorph.smulOfNeZero c hc.ne').isClosed_image.mpr hW.isClosed, hW.convex.smul c, ?_⟩
  rcases hW.nonempty_interior with ⟨x, hx⟩
  exact ⟨c • x, interior_maximal (Set.smul_set_mono interior_subset)
    (isOpen_interior.smul₀ hc.ne') (Set.smul_mem_smul_set hx)⟩

private lemma isClosedConvexBody_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {W : Set E} (hW : IsClosedConvexBody W) :
    IsClosedConvexBody (e '' W) := by
  refine ⟨e.toHomeomorph.isClosed_image.mpr hW.isClosed, hW.convex.linear_image e.toLinearMap, ?_⟩
  rcases hW.nonempty_interior with ⟨x, hx⟩
  exact ⟨e x, interior_maximal (Set.image_mono interior_subset)
    (e.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩⟩

private lemma frontier_vadd {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (a : E) : frontier (a +ᵥ S) = a +ᵥ frontier S := by
  have hpre : a +ᵥ S = (fun x ↦ (-a) + x) ⁻¹' S := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  have hf : a +ᵥ frontier S = (fun x ↦ (-a) + x) ⁻¹' frontier S := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [hpre, hf]; exact ((Homeomorph.addLeft (-a)).preimage_frontier S).symm

private lemma frontier_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) {c : ℝ} (hc : 0 < c) : frontier (c • S) = c • frontier S := by
  rw [frontier, frontier, closure_smul₀' hc.ne', interior_smul₀ hc.ne', smul_set_sdiff₀ hc.ne']

private lemma mem_linealitySpace_of_line_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hWcl : IsClosed W) (hWcvx : Convex ℝ W)
    {x₀ v : E} (hline : ∀ t : ℝ, x₀ + t • v ∈ W) : v ∈ linealitySpace W :=
  mem_linealitySpace.mpr
    ⟨mem_recessionCone_of_ray_mem hWcvx hWcl (by simpa using hline 0) (fun t _ ↦ hline t),
     mem_recessionCone_of_ray_mem hWcvx hWcl (by simpa using hline 0)
      (fun t _ ↦ by simpa [smul_neg, neg_smul] using hline (-t))⟩

/-- A line-free characterization for boundaries of closed convex bodies: if `W` is a closed convex
body with nonempty frontier, then `frontier W` contains a line if and only if `W` contains a line.
-/
theorem containsLine_frontier_iff_containsLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) (hfr : (frontier W).Nonempty) :
    ContainsLine (frontier W) ↔ ContainsLine W := by
  constructor
  · rintro ⟨x₀, v, hv, hline⟩; exact ⟨x₀, v, hv, fun t ↦ (hW.frontier_eq_diff_interior ▸ hline t).1⟩
  · rintro ⟨x₀, v, hv, hline⟩
    have hv_lin := mem_linealitySpace_of_line_subset hW.isClosed hW.convex hline
    obtain ⟨p, hp⟩ := hfr; refine ⟨p, v, hv, fun t ↦ ?_⟩
    refine ⟨subset_closure (mem_linealitySpace_iff_forall.mp hv_lin p
      (hW.frontier_eq_diff_interior ▸ hp).1 t), fun hpt_int ↦ hp.2 ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpt_int)
    exact interior_maximal (fun z hz ↦ by
      have hz' : z + t • v ∈ ball (p + t • v) r := by
        simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hz
      simpa [add_assoc, ← add_smul] using
        mem_linealitySpace_iff_forall.mp hv_lin (z + t • v) (hball hz') (-t))
      isOpen_ball (mem_ball_self hr)

private lemma hasC11LocGraph_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {S : Set E} (hS : HasC11LocGraph S) :
    HasC11LocGraph (e '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  rcases hS p hp with ⟨ν, hν, a, b, ha, hb, φ, hφ, hφ0, hφa, hgraph⟩
  let V := (Submodule.span ℝ {ν})ᗮ; let V' := (Submodule.span ℝ {e ν})ᗮ
  let f : V' ≃ₗᵢ[ℝ] V :=
    { toFun := fun u ↦ ⟨e.symm u.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
        rw [← e.inner_map_map, e.apply_symm_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2⟩
      invFun := fun u ↦ ⟨e u.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
        rw [e.inner_map_map]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e.symm _ _)
      left_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
      right_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      norm_map' := fun u ↦ e.symm.norm_map u.1 }
  let ψ : V' → ℝ := fun u ↦ φ (f u)
  have hf_ball : MapsTo f (ball (0 : V') b) (ball (0 : V) b) := fun u hu ↦ by
    simpa only [mem_ball_zero_iff, f.norm_map] using hu
  let fCLM := f.toLinearIsometry.toContinuousLinearMap
  obtain ⟨L, hL⟩ := hφ.exists_lipschitzOnWith
  have hψ_c11 : IsC11On (ball (0 : V') b) ψ := by
    refine ⟨isOpen_ball, hφ.contDiffOn.comp fCLM.contDiff.contDiffOn hf_ball, L,
      LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have hfd : ∀ u ∈ ball (0 : V') b, fderiv ℝ ψ u = (fderiv ℝ φ (f u)).comp fCLM := fun u hu ↦
      ((hφ.differentiableAt (hf_ball hu)).hasFDerivAt.comp u fCLM.hasFDerivAt).fderiv
    rw [hfd u₁ hu₁, hfd u₂ hu₂, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    have hf_norm : ‖fCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [fCLM]
    calc ‖(fderiv ℝ φ (f u₁) - fderiv ℝ φ (f u₂)).comp fCLM‖
        ≤ ‖fderiv ℝ φ (f u₁) - fderiv ℝ φ (f u₂)‖ * ‖fCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ dist (fderiv ℝ φ (f u₁)) (fderiv ℝ φ (f u₂)) := by
          rw [dist_eq_norm]; exact mul_le_of_le_one_right (norm_nonneg _) hf_norm
      _ ≤ (L : ℝ) * dist (f u₁) (f u₂) :=
          hL.dist_le_mul (f u₁) (hf_ball hu₁) (f u₂) (hf_ball hu₂)
      _ = (L : ℝ) * dist u₁ u₂ := by rw [f.isometry.dist_eq]
  refine ⟨e ν, by simpa using hν, a, b, ha, hb, ψ, hψ_c11, by simp [ψ, hφ0],
    fun u hu ↦ hφa (f u) (hf_ball hu), fun u hu t ht ↦ ?_⟩
  have heq : e p + (u : F) + t • e ν = e (p + ((f u : V) : E) + t • ν) := by
    have h1 : e ((f u : V) : E) = (u : F) := e.apply_symm_apply u.1
    rw [map_add, map_add, map_smul, h1]
  rw [heq, e.injective.mem_set_image]
  exact hgraph (f u) (by simpa [f.norm_map] using hu) t ht

private lemma mem_frontier_ray_iff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) {p ν : E} {d : ℝ} (hd : 0 < d)
    (hp : p ∈ frontier W) (hq : p + d • ν ∈ interior W) {t : ℝ} (ht : t < d) :
    p + t • ν ∈ frontier W ↔ t = 0 := by
  constructor
  · intro hpt_fr; by_contra ht0
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · have hpW' : p + t • ν ∈ W := (hW.frontier_eq_diff_interior ▸ hpt_fr).1
      have hpos : 0 < d - t := by linarith
      have h1 : (-t) / (d - t) + d / (d - t) = 1 := by field_simp [hpos.ne']; ring
      have h2 : (-t) / (d - t) * d + d / (d - t) * t = 0 := by field_simp [hpos.ne']; ring
      have hcomb : ((-t) / (d - t)) • (p + d • ν) + (d / (d - t)) • (p + t • ν) = p := by
        calc _ = ((-t) / (d - t) + d / (d - t)) • p +
              ((-t) / (d - t) * d + d / (d - t) * t) • ν := by module
          _ = p := by rw [h1, h2, one_smul, zero_smul, add_zero]
      exact hp.2 <| hW.convex.openSegment_interior_closure_subset_interior hq (subset_closure hpW')
        ⟨(-t) / (d - t), d / (d - t), div_pos (neg_pos.mpr hlt) hpos, div_pos hd hpos, h1, hcomb⟩
    · have hpW : p ∈ W := (hW.frontier_eq_diff_interior ▸ hp).1
      have h1 : t / d + (d - t) / d = 1 := by field_simp [hd.ne']; ring
      have h2 : t / d * d = t := div_mul_cancel₀ t hd.ne'
      have hcomb : (t / d) • (p + d • ν) + ((d - t) / d) • p = p + t • ν := by
        calc _ = (t / d + (d - t) / d) • p + (t / d * d) • ν := by module
          _ = p + t • ν := by rw [h1, h2, one_smul]
      exact hpt_fr.2 <| hW.convex.openSegment_interior_closure_subset_interior hq
        (subset_closure hpW)
        ⟨t / d, (d - t) / d, div_pos hgt hd, div_pos (sub_pos.mpr ht) hd, h1, hcomb⟩
  · rintro rfl; simpa using hp

private lemma hasC11LocGraph_frontier_of_dim_one {W : Set (EuclideanSpace ℝ (Fin 1))}
    (hW : IsClosedConvexBody W) : HasC11LocGraph (frontier W) := by
  intro p hp; obtain ⟨q, hq_int⟩ := hW.nonempty_interior
  let ν : EuclideanSpace ℝ (Fin 1) := ‖q - p‖⁻¹ • (q - p)
  have hν_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hp.2 (h ▸ hq_int)))
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν_pos), inv_mul_cancel₀ hν_pos.ne']
  have : Subsingleton (Submodule.span ℝ {ν})ᗮ := ⟨fun u v ↦ Subtype.ext <| by
    have hbot : (Submodule.span ℝ {ν})ᗮ = ⊥ :=
      Submodule.finrank_eq_zero.mp (finrank_orth_singleton hν)
    rw [show (u : EuclideanSpace ℝ (Fin 1)) = 0 by simpa [hbot] using u.2,
      show (v : EuclideanSpace ℝ (Fin 1)) = 0 by simpa [hbot] using v.2]⟩
  have hqeq : p + ‖q - p‖ • ν = q := by dsimp [ν]; rw [smul_inv_smul₀ hν_pos.ne', add_sub_cancel]
  have h0_c11 : IsC11On (ball (0 : (Submodule.span ℝ {ν})ᗮ) 1) (fun _ ↦ (0 : ℝ)) :=
    ⟨isOpen_ball, contDiffOn_const, 0,
      LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by rw [Subsingleton.elim u v]; simp⟩
  refine ⟨ν, hν, ‖q - p‖ / 2, 1, half_pos hν_pos, zero_lt_one, fun _ ↦ 0, h0_c11, rfl,
    fun _ _ ↦ by simpa using half_pos hν_pos, fun u _ t ht ↦ ?_⟩
  rw [show (u : EuclideanSpace ℝ (Fin 1)) = 0 by rw [Subsingleton.elim u 0]; rfl, add_zero]
  exact mem_frontier_ray_iff_zero hW hν_pos hp (hqeq.symm ▸ hq_int)
    (ht.2.trans (half_lt_self hν_pos))

private lemma hasC11LocGraph_frontier_of_dim_two_containsLine {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : IsClosedConvexBody W) (hline : ContainsLine W) : HasC11LocGraph (frontier W) := by
  rcases hline with ⟨_, v₀, hv₀, hv₀_line⟩
  let u : EuclideanSpace ℝ (Fin 2) := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hu_lin : u ∈ linealitySpace W :=
    Submodule.smul_mem _ _ (mem_linealitySpace_of_line_subset hW.isClosed hW.convex hv₀_line)
  obtain ⟨w_sub, hw1⟩ : ∃ w : (Submodule.span ℝ {u})ᗮ, ‖w‖ = 1 := by
    have : Nontrivial (Submodule.span ℝ {u})ᗮ :=
      Module.nontrivial_of_finrank_eq_succ (finrank_orth_singleton hu_norm)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : (Submodule.span ℝ {u})ᗮ)
    refine ⟨‖w₀‖⁻¹ • w₀, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let w : EuclideanSpace ℝ (Fin 2) := w_sub
  have hw_norm : ‖w‖ = 1 := hw1
  have hw_u : ⟪w, u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w_sub.2
  have hW_shift : ∀ (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ), y + c • u ∈ W ↔ y ∈ W := fun y c ↦
    ⟨fun h ↦ by
        simpa [add_assoc, ← add_smul] using mem_linealitySpace_iff_forall.mp hu_lin _ h (-c),
     fun h ↦ mem_linealitySpace_iff_forall.mp hu_lin y h c⟩
  have hInt_shift : ∀ (y : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      y + c • u ∈ interior W ↔ y ∈ interior W := fun y c ↦ by
    constructor <;> intro hy
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      exact interior_maximal (fun z hz ↦ (hW_shift z c).mp (hball <| by
        simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hz))
        isOpen_ball (mem_ball_self hr)
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      exact interior_maximal (fun z hz ↦ by
        have : z - c • u ∈ ball y r := by
          simpa [mem_ball, dist_eq_norm, sub_sub, add_comm] using hz
        simpa using (hW_shift (z - c • u) c).mpr (hball this)) isOpen_ball (mem_ball_self hr)
  intro p hp; obtain ⟨q, hq_int⟩ := hW.nonempty_interior
  have hqw_ne : ⟪q - p, w⟫_ℝ ≠ 0 := fun h0 ↦ by
    have hspan_eq : (Submodule.span ℝ {w})ᗮ = Submodule.span ℝ {u} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <|
          Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rw [real_inner_comm, hw_u]))
      · rw [finrank_orth_singleton hw_norm, finrank_span_singleton (fun h ↦ by simp [h] at hu_norm)]
    rcases Submodule.mem_span_singleton.mp
        (hspan_eq ▸ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h0) with ⟨c, hc⟩
    exact hp.2 ((hInt_shift p c).mp (by rw [hc, add_sub_cancel]; exact hq_int))
  let sgn : ℝ := if 0 < ⟪q - p, w⟫_ℝ then 1 else -1
  let ν : EuclideanSpace ℝ (Fin 2) := sgn • w
  have hsgn_abs : |sgn| = 1 := by by_cases h : 0 < ⟪q - p, w⟫_ℝ <;> simp [sgn, h]
  have hν : ‖ν‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hsgn_abs, hw_norm, mul_one]
  have hqν_pos : 0 < ⟪q - p, ν⟫_ℝ := by
    rw [inner_smul_right]; by_cases h : 0 < ⟪q - p, w⟫_ℝ <;> [simp [sgn, h];
      (have hlt := lt_of_le_of_ne (not_lt.mp h) hqw_ne; simp [sgn, h]; linarith)]
  have horth_eq : (Submodule.span ℝ {ν})ᗮ = Submodule.span ℝ {u} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <|
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
          rw [inner_smul_right, real_inner_comm, hw_u, mul_zero])
    · rw [finrank_orth_singleton hν, finrank_span_singleton (fun h ↦ by simp [h] at hu_norm)]
  have hq_shift : p + ⟪q - p, ν⟫_ℝ • ν ∈ interior W := by
    have hdiff_orth : (q - p) - ⟪q - p, ν⟫_ℝ • ν ∈ Submodule.span ℝ {u} := by
      rw [← horth_eq]; exact (unitOrthProj hν (q - p)).2
    rcases Submodule.mem_span_singleton.mp hdiff_orth with ⟨c, hc⟩
    have hq_eq : (p + ⟪q - p, ν⟫_ℝ • ν) + c • u = q := by rw [hc]; abel
    exact (hInt_shift (p + ⟪q - p, ν⟫_ℝ • ν) c).mp (hq_eq.symm ▸ hq_int)
  refine ⟨ν, hν, ⟪q - p, ν⟫_ℝ / 2, 1, half_pos hqν_pos, zero_lt_one, fun _ ↦ 0,
    ⟨isOpen_ball, contDiffOn_const, 0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩,
    rfl, fun _ _ ↦ by simpa using half_pos hqν_pos, fun z _ t ht ↦ ?_⟩
  have hz2 : (z : EuclideanSpace ℝ (Fin 2)) ∈ Submodule.span ℝ {u} := by rw [← horth_eq]; exact z.2
  rcases Submodule.mem_span_singleton.mp hz2 with ⟨c, hc⟩
  have htrans_fr : ∀ x : EuclideanSpace ℝ (Fin 2),
      x + c • u ∈ frontier W ↔ x ∈ frontier W := fun x ↦ by
    rw [hW.frontier_eq_diff_interior, Set.mem_sdiff, Set.mem_sdiff, hW_shift, hInt_shift]
  have hz_eq : (z : EuclideanSpace ℝ (Fin 2)) = c • u := hc.symm
  rw [show p + (z : EuclideanSpace ℝ (Fin 2)) + t • ν = (p + t • ν) + c • u by
      rw [hz_eq]; abel, htrans_fr]
  exact mem_frontier_ray_iff_zero hW hqν_pos hp hq_shift (ht.2.trans (half_lt_self hqν_pos))

end BasicGeometry

/-! ### 2. Minkowski Gauge Properties, Half-Cylinder Surjectivity, and Remark `\label{R2}` -/

section RemarkR2

private lemma convexOn_gauge_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : Convex ℝ W) (h0 : W ∈ 𝓝 (0 : E)) : ConvexOn ℝ Set.univ (gauge W) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    calc gauge W (a • x + b • y)
        ≤ gauge W (a • x) + gauge W (b • y) :=
          gauge_add_le hW (absorbent_nhds_zero h0) (a • x) (b • y)
      _ = a * gauge W x + b * gauge W y := by
          rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]; rfl⟩

private lemma not_containsLine_epigraph_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsClosedConvexBody W) (h0 : (0 : E) ∈ interior W) (hno : ¬ ContainsLine W) :
    ¬ ContainsLine (epigraphOn Set.univ (gauge W)) := by
  have hW_nhds := mem_interior_iff_mem_nhds.mp h0
  rintro ⟨p₀, w, hw, hline⟩
  let x₀ := p₀.fst; let y₀ := p₀.snd; let v := w.fst; let a := w.snd
  have hle : ∀ t : ℝ, gauge W (x₀ + t • v) ≤ y₀ + t * a := fun t ↦ by
    simpa [x₀, y₀, v, a, smul_eq_mul] using (hline t).2
  have ha0 : a = 0 := by
    by_contra hne; have hbad := hle ((-y₀ - 1) / a); rw [div_mul_cancel₀ _ hne] at hbad
    linarith [gauge_nonneg (s := W) (x₀ + ((-y₀ - 1) / a) • v)]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hw (WithLp.ofLp_injective 2 (Prod.ext hv0 ha0))
  let c : ℝ := max y₀ 1; have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right y₀ 1)
  apply hno; refine ⟨c⁻¹ • x₀, v, hv_ne, fun t ↦ ?_⟩
  rw [← hW.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure hW.convex hW_nhds,
    show c⁻¹ • x₀ + t • v = c⁻¹ • (x₀ + (c * t) • v) by
      rw [smul_add, smul_smul, inv_mul_cancel_left₀ hc_pos.ne'],
    gauge_smul_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  calc c⁻¹ * gauge W (x₀ + (c * t) • v) ≤ c⁻¹ * y₀ :=
        mul_le_mul_of_nonneg_left (by simpa [ha0] using hle (c * t)) (inv_nonneg.mpr hc_pos.le)
    _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (le_max_left y₀ 1) (inv_nonneg.mpr hc_pos.le)
    _ = 1 := inv_mul_cancel₀ hc_pos.ne'

private lemma euclideanHausdorffMeasure_halfCylinder_eq_top {n : ℕ} (hn : 2 ≤ n)
    (x ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    μHE[n - 1] {z : EuclideanSpace ℝ (Fin n) |
      ∃ u : (Submodule.span ℝ {ν})ᗮ, ‖u‖ = δ ∧
        ∃ t : ℝ, 0 < t ∧ z = x + (u : EuclideanSpace ℝ (Fin n)) + t • ν} = ⊤ := by
  let H := (Submodule.span ℝ {ν})ᗮ
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [finrank_orth_singleton hν]; omega)
  obtain ⟨u₁, hu₁⟩ := exists_ne (0 : H)
  let e₁ : H := ‖u₁‖⁻¹ • u₁
  have he₁E_norm : ‖(e₁ : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    change ‖e₁‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (norm_nonneg u₁)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁)]
  let e₁E : EuclideanSpace ℝ (Fin n) := e₁
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {e₁E})ᗮ
  have hfinL : finrank ℝ L = n - 1 := finrank_orth_singleton he₁E_norm
  have hν_mem_L : ν ∈ L := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp e₁.2
  let proj : EuclideanSpace ℝ (Fin n) → L := fun z ↦ unitOrthProj he₁E_norm (z - x)
  have hP_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_sub_cancel_right] using
      norm_unitOrthProj_sub_le he₁E_norm (z₁ - x) (z₂ - x)
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ u : H, ‖u‖ = δ ∧ ∃ t : ℝ, 0 < t ∧ z = x + (u : EuclideanSpace ℝ (Fin n)) + t • ν}
  let S : Set L := {w : L |
    ‖(w : EuclideanSpace ℝ (Fin n)) - ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν‖ < δ / 2 ∧
    0 < ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ}
  have hS_sub : S ⊆ proj '' C := by
    rintro w ⟨hw_norm, hw_pos⟩
    let t := ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ
    let w₀ := (w : EuclideanSpace ℝ (Fin n)) - t • ν
    have hw₀_orth_ν : ⟪w₀, ν⟫_ℝ = 0 := by
      dsimp [w₀, t]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp
    have hw₀_orth_e₁ : ⟪w₀, e₁E⟫_ℝ = 0 := by
      dsimp [w₀]; rw [inner_sub_left, inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hν_mem_L]; simp
    have hsq_pos : 0 < δ ^ 2 - ‖w₀‖ ^ 2 := by
      have : ‖w₀‖ < δ / 2 := hw_norm; nlinarith [norm_nonneg w₀]
    let s := Real.sqrt (δ ^ 2 - ‖w₀‖ ^ 2); let uE := w₀ + s • e₁E
    have huE_H : uE ∈ H := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      dsimp [uE]; rw [inner_add_left, inner_smul_left, hw₀_orth_ν,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp e₁.2]; simp
    have hu_norm : ‖(⟨uE, huE_H⟩ : H)‖ = δ := by
      have hsq : ‖uE‖ ^ 2 = δ ^ 2 := by
        dsimp [uE]; rw [norm_add_sq_real, inner_smul_right, hw₀_orth_e₁, mul_zero, mul_zero,
          add_zero, norm_smul, Real.norm_eq_abs, he₁E_norm, mul_one, sq_abs,
          Real.sq_sqrt hsq_pos.le]; ring
      change ‖uE‖ = δ; nlinarith [norm_nonneg uE]
    refine ⟨x + uE + t • ν, ⟨⟨uE, huE_H⟩, hu_norm, t, hw_pos, rfl⟩, ?_⟩
    dsimp [proj]; rw [show x + uE + t • ν - x = (w : EuclideanSpace ℝ (Fin n)) + s • e₁E by
      dsimp [uE, w₀]; abel]
    exact unitOrthProj_add_smul he₁E_norm w s
  let νL : L := ⟨ν, hν_mem_L⟩
  let B : Set L := {w : L |
    ‖(w : EuclideanSpace ℝ (Fin n)) - ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν‖ < δ / 2 ∧
    0 < ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ ∧ ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ < 1}
  have hB_open : IsOpen B := by
    let g₁ : L → EuclideanSpace ℝ (Fin n) := fun w ↦
      (w : EuclideanSpace ℝ (Fin n)) - ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν
    exact (isOpen_lt (show Continuous (fun w : L ↦ ‖g₁ w‖) by fun_prop) continuous_const).inter
      ((isOpen_lt continuous_const (show Continuous fun w : L ↦
        ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ by fun_prop)).inter
        (isOpen_lt (show Continuous fun w : L ↦
          ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ by fun_prop) continuous_const))
  have hB_ne : B.Nonempty := ⟨(1 / 2 : ℝ) • νL, by
    have hinner : ⟪(((1 / 2 : ℝ) • νL : L) : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ = 1 / 2 := by
      change ⟪(1 / 2 : ℝ) • ν, ν⟫_ℝ = 1 / 2
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hν]; norm_num
    refine ⟨?_, by rw [hinner]; norm_num, by rw [hinner]; norm_num⟩
    rw [hinner]; change ‖(1 / 2 : ℝ) • ν - (1 / 2 : ℝ) • ν‖ < δ / 2
    rw [sub_self, norm_zero]; exact half_pos hδ⟩
  let T : ℕ → Set L := fun k ↦ ((k : ℝ) • νL) +ᵥ B
  have hinner_shift : ∀ (k : ℕ) (w : L),
      ⟪(((k : ℝ) • νL +ᵥ w : L) : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ =
        (k : ℝ) + ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ := fun k w ↦ by
    change ⟪(k : ℝ) • ν + (w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ = _
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp
  have hT_sub : ∀ k : ℕ, T k ⊆ S := by
    rintro k _ ⟨w, ⟨hw1, hw2, _⟩, rfl⟩
    refine ⟨?_, by rw [hinner_shift k w]; positivity⟩
    rw [hinner_shift k w]; change ‖(k : ℝ) • ν + (w : EuclideanSpace ℝ (Fin n)) -
      ((k : ℝ) + ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ) • ν‖ < δ / 2
    rw [add_smul, show (k : ℝ) • ν + (w : EuclideanSpace ℝ (Fin n)) -
      ((k : ℝ) • ν + ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν) =
        (w : EuclideanSpace ℝ (Fin n)) - ⟪(w : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ • ν by abel]
    exact hw1
  have hT_disj : Pairwise (Function.onFun Disjoint T) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ ⟨wi, ⟨_, hwi0, hwi1⟩, hzi⟩ ⟨wj, ⟨_, hwj0, hwj1⟩, hzj⟩ ↦ hij <| by
      have hval : (i : ℝ) + ⟪(wi : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ =
          (j : ℝ) + ⟪(wj : EuclideanSpace ℝ (Fin n)), ν⟫_ℝ := by
        rw [← hinner_shift i wi, ← hinner_shift j wj]; congr 1
        exact congrArg Subtype.val (hzi.trans hzj.symm)
      have h1 : i < j + 1 := by exact_mod_cast (show (i : ℝ) < (j : ℝ) + 1 by linarith)
      have h2 : j < i + 1 := by exact_mod_cast (show (j : ℝ) < (i : ℝ) + 1 by linarith)
      omega
  have hS_top : volume S = ⊤ := top_unique <| calc
    (⊤ : ENNReal) = ∑' (_ : ℕ), volume B :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (hB_open.measure_pos volume hB_ne).ne').symm
    _ = ∑' k : ℕ, volume (T k) := by
          congr 1; ext k; exact (measure_vadd volume ((k : ℝ) • νL) B).symm
    _ = volume (⋃ k : ℕ, T k) :=
          (measure_iUnion hT_disj fun k ↦ (hB_open.vadd ((k : ℝ) • νL)).measurableSet).symm
    _ ≤ volume S := measure_mono (Set.iUnion_subset hT_sub)
  exact top_unique <| calc (⊤ : ENNReal) = volume S := hS_top.symm
    _ = μHE[n - 1] S := by rw [← hfinL, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    _ ≤ μHE[n - 1] (proj '' C) := measure_mono hS_sub
    _ ≤ μHE[n - 1] C := by
        simpa using hP_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)

private lemma metricProj_closedBall_zero_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ) {u : E} (hu : δ ≤ ‖u‖) :
    metricProj (closedBall (0 : E) δ) u = (δ / ‖u‖) • u := by
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hδ hu
  symm; refine (Optimization.eq_metricProj_iff ⟨0, mem_closedBall_self hδ.le⟩ isClosed_closedBall
    (convex_closedBall 0 δ)).mpr ⟨?_, fun w hw ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hδ hu_pos), div_mul_cancel₀ _ hu_pos.ne']
  · rw [show u - (δ / ‖u‖) • u = (1 - δ / ‖u‖) • u by rw [sub_smul, one_smul],
      inner_smul_left, conj_trivial]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hu_pos).mpr hu)) ?_
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 := (real_inner_le_norm u w).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hu_pos.le)
    have h2 : (δ / ‖u‖) * ‖u‖ ^ 2 = ‖u‖ * δ := by field_simp [hu_pos.ne']
    linarith

private lemma metricProj_frontier_eq_frontier_of_c11_subset {n : ℕ} (hn : 2 ≤ n)
    {W Wε : Set (EuclideanSpace ℝ (Fin n))} (hW : IsClosedConvexBody W)
    (hWε : IsClosedConvexBody Wε) (hsub : Wε ⊆ W) (hno : ¬ ContainsLine W)
    (hC11 : HasC11LocGraph (frontier Wε))
    (hfin : μHE[n - 1] (frontier W \ frontier Wε) < ⊤) :
    metricProj Wε '' frontier W = frontier Wε := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy_fr, rfl⟩
    by_cases hyWε : y ∈ Wε
    · rw [Optimization.metricProj_eq_self hyWε]
      exact ⟨subset_closure hyWε, fun hy_int ↦ hy_fr.2 (interior_mono hsub hy_int)⟩
    · exact metricProj_mem_frontier_of_notMem hWε.nonempty hWε.isClosed hWε.convex hyWε
  · intro x hx_fr
    have hxWε : x ∈ Wε := (hWε.frontier_eq_diff_interior ▸ hx_fr).1
    have hsup := Set.isInwardSupportingNormal_inwardUnitNormal
      (hasUniqueInwardNormal_of_hasC11LocGraph hWε hC11 hx_fr)
    let ν : EuclideanSpace ℝ (Fin n) := -(interior Wε).inwardUnitNormal x
    have hν : ‖ν‖ = 1 := by simpa [ν] using hsup.1
    have hν_out : ∀ w ∈ Wε, ⟪ν, w - x⟫_ℝ ≤ 0 := fun w hw ↦ by
      have h1 := (Set.isInwardSupportingNormal_iff_closure isOpen_interior x _).mp hsup
      have h2 := h1.2 w (hWε.closure_interior_eq.symm ▸ hw)
      dsimp [ν]; rw [inner_neg_left]; linarith
    suffices hray : ∃ t : ℝ, 0 ≤ t ∧ x + t • ν ∈ frontier W by
      rcases hray with ⟨t, ht, hz_fr⟩
      exact ⟨x + t • ν, hz_fr,
        metricProj_add_smul_eq hWε.nonempty hWε.isClosed hWε.convex hxWε hν_out ht⟩
    by_contra hmiss; push Not at hmiss
    have hR_int : ∀ t : ℝ, 0 ≤ t → x + t • ν ∈ interior W := by
      have hR_conn : IsPreconnected ((fun t : ℝ ↦ x + t • ν) '' Set.Ici 0) :=
        (convex_Ici (0 : ℝ)).isPreconnected.image _ (by fun_prop)
      have hdisj : Disjoint ((fun t : ℝ ↦ x + t • ν) '' Set.Ici 0) (frontier W) :=
        Set.disjoint_left.mpr fun _ ⟨t, ht, htx⟩ hfr ↦ by subst htx; exact hmiss t ht hfr
      have hcov : (fun t : ℝ ↦ x + t • ν) '' Set.Ici 0 ⊆ interior W ∪ Wᶜ := fun z hz ↦ by
        by_cases hzW : z ∈ W
        · left; by_contra hzi; exact Set.disjoint_left.mp hdisj hz ⟨subset_closure hzW, hzi⟩
        · exact Or.inr hzW
      have hx_int : x ∈ interior W := by
        by_contra hni
        have h0 := hmiss 0 le_rfl; rw [zero_smul, add_zero] at h0
        exact h0 ⟨subset_closure (hsub hxWε), hni⟩
      exact fun t ht ↦ (hR_conn.subset_left_of_subset_union isOpen_interior
        hW.isClosed.isOpen_compl
        (Set.disjoint_left.mpr fun _ hzi hzW ↦ hzW (interior_subset hzi))
        hcov ⟨x, ⟨0, le_rfl, by simp⟩, hx_int⟩) ⟨t, ht, rfl⟩
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (by simpa using hR_int 0 le_rfl))
    let δ : ℝ := r₀ / 3; have hδ : 0 < δ := by positivity
    let H := (Submodule.span ℝ {ν})ᗮ
    have hcyl_int : ∀ u : H, ‖u‖ ≤ δ → ∀ t : ℝ, 0 < t →
        x + (u : EuclideanSpace ℝ (Fin n)) + t • ν ∈ interior W := fun u hu t ht ↦ by
      have hu2_int : x + (2 : ℝ) • (u : EuclideanSpace ℝ (Fin n)) ∈ interior W :=
        interior_maximal hball₀ isOpen_ball <| by
          rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
          have : ‖(u : EuclideanSpace ℝ (Fin n))‖ ≤ r₀ / 3 := hu; linarith
      have hcomb : (1 / 2 : ℝ) • (x + (2 : ℝ) • (u : EuclideanSpace ℝ (Fin n))) +
          (1 / 2 : ℝ) • (x + (2 * t) • ν) = x + (u : EuclideanSpace ℝ (Fin n)) + t • ν := by
        module
      exact hcomb ▸ hW.convex.interior hu2_int (hR_int (2 * t) (by positivity))
        (by norm_num) (by norm_num) (by norm_num)
    let B_δ : Set H := closedBall (0 : H) δ
    let π_cyl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      x + ((metricProj B_δ (unitOrthProj hν (y - x)) : H) : EuclideanSpace ℝ (Fin n)) +
        ⟪y - x, ν⟫_ℝ • ν
    have hπ_lip : LipschitzWith 1 π_cyl :=
      norm_split_le_sq hν π_cyl (fun y ↦ metricProj B_δ (unitOrthProj hν (y - x)))
        (fun y₁ y₂ ↦ by
          dsimp [π_cyl]
          have h1 : ⟪y₁ - y₂, ν⟫_ℝ = ⟪y₁ - x, ν⟫_ℝ - ⟪y₂ - x, ν⟫_ℝ := by
            rw [← inner_sub_left, sub_sub_sub_cancel_right]
          rw [h1, sub_smul]; change _ = ((metricProj B_δ (unitOrthProj hν (y₁ - x)) : H) :
              EuclideanSpace ℝ (Fin n)) - ((metricProj B_δ (unitOrthProj hν (y₂ - x)) : H) :
              EuclideanSpace ℝ (Fin n)) + _; abel)
        (fun y₁ y₂ ↦ by
          have h1 := norm_metricProj_sub_le B_δ (unitOrthProj hν (y₁ - x))
            (unitOrthProj hν (y₂ - x))
          rwa [← unitOrthProj_sub, sub_sub_sub_cancel_right] at h1)
    let A : Set (EuclideanSpace ℝ (Fin n)) :=
      {q ∈ frontier W | 0 < ⟪q - x, ν⟫_ℝ ∧ δ ≤ ‖unitOrthProj hν (q - x)‖}
    have hA_sub : A ⊆ frontier W \ frontier Wε := fun q ⟨hq_fr, hq_pos, _⟩ ↦
      ⟨hq_fr, fun hq_frε ↦ by
        have hle := hν_out q (hWε.frontier_eq_diff_interior ▸ hq_frε).1
        rw [real_inner_comm] at hle; linarith⟩
    let C_x : Set (EuclideanSpace ℝ (Fin n)) :=
      {z | ∃ u : H, ‖u‖ = δ ∧ ∃ t : ℝ, 0 < t ∧ z = x + (u : EuclideanSpace ℝ (Fin n)) + t • ν}
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
      x - (unitOrthProj hν (z - x) : EuclideanSpace ℝ (Fin n)) + ⟪z - x, ν⟫_ℝ • ν
    have hΦ_iso : Isometry Φ := isometry_orthRefl hν x
    have hC_cover : C_x ⊆ (π_cyl '' A) ∪ Φ '' (π_cyl '' A) := by
      rintro z ⟨u, hu_norm, t, ht_pos, rfl⟩
      have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
        have : ‖u‖ = 0 := by change ‖(u : EuclideanSpace ℝ (Fin n))‖ = 0; simp [h0]
        linarith
      obtain ⟨s₀, hs₀_out⟩ : ∃ s : ℝ, x + t • ν + s • (u : EuclideanSpace ℝ (Fin n)) ∉ W := by
        by_contra hall; push Not at hall
        exact hno ⟨x + t • ν, (u : EuclideanSpace ℝ (Fin n)), hu_ne, hall⟩
      have hray_exit : ∀ v : H, ‖v‖ = δ →
          (∃ s : ℝ, 0 < s ∧ x + t • ν + s • (v : EuclideanSpace ℝ (Fin n)) ∉ W) →
          x + (v : EuclideanSpace ℝ (Fin n)) + t • ν ∈ π_cyl '' A := by
        intro v hv_norm ⟨s₁, hs₁_pos, hs₁_out⟩
        let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ x + t • ν + s • (v : EuclideanSpace ℝ (Fin n)) ∈ W}
        have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset (hR_int t ht_pos.le)⟩
        have hSbdd : BddAbove S := ⟨s₁, fun s ⟨_, hsW⟩ ↦ by
          by_contra hlt; push Not at hlt
          have hs_pos : 0 < s := lt_trans hs₁_pos hlt
          have h1 : (1 - s₁ / s) + s₁ / s = 1 := sub_add_cancel 1 _
          have hcomb : (1 - s₁ / s) • (x + t • ν) +
              (s₁ / s) • (x + t • ν + s • (v : EuclideanSpace ℝ (Fin n))) =
                x + t • ν + s₁ • (v : EuclideanSpace ℝ (Fin n)) := by
            rw [smul_add (s₁ / s), smul_smul, div_mul_cancel₀ _ hs_pos.ne',
              ← add_assoc, ← add_smul, h1, one_smul]
          exact hs₁_out (hcomb ▸ hW.convex (interior_subset (hR_int t ht_pos.le)) hsW
            (sub_nonneg.mpr ((div_le_one hs_pos).mpr hlt.le))
            (div_nonneg hs₁_pos.le hs_pos.le) h1)⟩
        let s : ℝ := sSup S
        have hsS : s ∈ S :=
          (isClosed_Ici.inter (hW.isClosed.preimage (by fun_prop))).csSup_mem hSne hSbdd
        have hs_ge1 : 1 ≤ s := le_csSup hSbdd ⟨zero_le_one, by
          have := interior_subset (hcyl_int v hv_norm.le t ht_pos)
          simpa [one_smul, add_assoc, add_comm, add_left_comm] using this⟩
        let q : EuclideanSpace ℝ (Fin n) := x + t • ν + s • (v : EuclideanSpace ℝ (Fin n))
        have hq_fr : q ∈ frontier W := ⟨subset_closure hsS.2, fun hqi ↦ by
          obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hqi)
          have hmem' : s + ε / (2 * δ) ∈ S := ⟨by positivity, hball <| by
            rw [mem_ball, dist_eq_norm,
              show x + t • ν + (s + ε / (2 * δ)) • (v : EuclideanSpace ℝ (Fin n)) - q =
                (ε / (2 * δ)) • (v : EuclideanSpace ℝ (Fin n)) by dsimp [q]; rw [add_smul]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hv' : ‖(v : EuclideanSpace ℝ (Fin n))‖ = δ := hv_norm
            rw [hv']; field_simp [hδ.ne']; linarith⟩
          have hle : s + ε / (2 * δ) ≤ s := le_csSup hSbdd hmem'
          have hpos : 0 < ε / (2 * δ) := by positivity
          linarith⟩
        have hq_sub : q - x = ((s • v : H) : EuclideanSpace ℝ (Fin n)) + t • ν := by
          dsimp [q]; simp [add_assoc, add_comm]
        have hq_inner : ⟪q - x, ν⟫_ℝ = t := by
          rw [hq_sub, inner_add_left,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (s • v).2, zero_add,
            inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp
        have hq_PH : unitOrthProj hν (q - x) = s • v := by
          rw [hq_sub]; exact unitOrthProj_add_smul hν (s • v) t
        have hPH_norm : ‖unitOrthProj hν (q - x)‖ = s * δ := by
          rw [hq_PH, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hv_norm]
        refine ⟨q, ⟨hq_fr, hq_inner.symm ▸ ht_pos, by rw [hPH_norm]; nlinarith⟩, ?_⟩
        dsimp [π_cyl]; rw [hq_inner, metricProj_closedBall_zero_eq hδ (by rw [hPH_norm]; nlinarith),
          hPH_norm, hq_PH, smul_smul,
          show δ / (s * δ) * s = 1 by field_simp [hδ.ne', (show 0 < s by linarith).ne'], one_smul]
      rcases lt_trichotomy s₀ 0 with hs₀_neg | rfl | hs₀_pos
      · refine Or.inr ⟨x + ((-u : H) : EuclideanSpace ℝ (Fin n)) + t • ν,
          hray_exit (-u) (by simpa using hu_norm) ⟨-s₀, neg_pos.mpr hs₀_neg, by
            simpa [Submodule.coe_neg, smul_neg, neg_smul] using hs₀_out⟩, ?_⟩
        dsimp [Φ]
        have hdiff : x + -(u : EuclideanSpace ℝ (Fin n)) + t • ν - x =
            ((-u : H) : EuclideanSpace ℝ (Fin n)) + t • ν := by rw [Submodule.coe_neg]; abel
        have hinner : ⟪x + -(u : EuclideanSpace ℝ (Fin n)) + t • ν - x, ν⟫_ℝ = t := by
          rw [hdiff, inner_add_left,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (-u).2, zero_add,
            inner_smul_left, real_inner_self_eq_norm_sq, hν]; simp
        have hPH_neg :
            unitOrthProj hν (x + -(u : EuclideanSpace ℝ (Fin n)) + t • ν - x) = -u := by
          rw [hdiff]; exact unitOrthProj_add_smul hν (-u) t
        simp [hPH_neg, hinner]
      · exfalso; exact hs₀_out (by simpa using interior_subset (hR_int t ht_pos.le))
      · exact Or.inl (hray_exit u hu_norm ⟨s₀, hs₀_pos, hs₀_out⟩)
    have hle_top : (⊤ : ENNReal) ≤
        μHE[n - 1] (frontier W \ frontier Wε) + μHE[n - 1] (frontier W \ frontier Wε) := calc
      (⊤ : ENNReal) = μHE[n - 1] C_x :=
          (euclideanHausdorffMeasure_halfCylinder_eq_top hn x ν hν hδ).symm
      _ ≤ μHE[n - 1] ((π_cyl '' A) ∪ Φ '' (π_cyl '' A)) := measure_mono hC_cover
      _ ≤ μHE[n - 1] (π_cyl '' A) + μHE[n - 1] (Φ '' (π_cyl '' A)) := measure_union_le _ _
      _ = μHE[n - 1] (π_cyl '' A) + μHE[n - 1] (π_cyl '' A) := by
            rw [hΦ_iso.euclideanHausdorffMeasure_image]
      _ ≤ μHE[n - 1] A + μHE[n - 1] A := by
            have h1 : μHE[n - 1] (π_cyl '' A) ≤ μHE[n - 1] A := by
              simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
            exact add_le_add h1 h1
      _ ≤ μHE[n - 1] (frontier W \ frontier Wε) + μHE[n - 1] (frontier W \ frontier Wε) :=
            add_le_add (measure_mono hA_sub) (measure_mono hA_sub)
    exact not_lt_of_ge hle_top (ENNReal.add_lt_top.mpr ⟨hfin, hfin⟩)

/-- One-sided $C^{1,1}_{\mathrm{loc}}$ approximation of line-free closed convex bodies: if
`W ⊆ ℝⁿ` (`1 ≤ n`) is a (possibly unbounded) closed convex body containing no line, then for every
`ε > 0` there exists a closed convex body `Wε ⊆ W` with $C^{1,1}_{\mathrm{loc}}$ boundary
`frontier Wε` such that `μHE[n - 1] (symmDiff (frontier W) (frontier Wε)) < ENNReal.ofReal ε`. -/
theorem exists_closedConvexBody_c11_subset_symmDiff_lt {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsClosedConvexBody W)
    (hno : ¬ ContainsLine W) {ε : ℝ} (hε : 0 < ε) :
    ∃ Wε : Set (EuclideanSpace ℝ (Fin n)),
      IsClosedConvexBody Wε ∧ Wε ⊆ W ∧ HasC11LocGraph (frontier Wε) ∧
      μHE[n - 1] (symmDiff (frontier W) (frontier Wε)) < ENNReal.ofReal ε := by
  by_cases hn1 : n = 1
  · subst hn1; refine ⟨W, hW, Subset.rfl, hasC11LocGraph_frontier_of_dim_one hW, ?_⟩
    rw [symmDiff_self, Set.bot_eq_empty, measure_empty]; exact ENNReal.ofReal_pos.mpr hε
  have hn2 : 2 ≤ n := by omega
  obtain ⟨c, hc_int⟩ := hW.nonempty_interior
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := (-c) +ᵥ W
  have hW₀ : IsClosedConvexBody W₀ := isClosedConvexBody_vadd hW (-c)
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior W₀ := by
    have heq : W₀ = (fun x ↦ c + x) ⁻¹' W := by
      ext x; simp [W₀, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact interior_maximal (heq ▸ Set.preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.add continuous_id)) (by simpa using hc_int)
  have hno₀ : ¬ ContainsLine W₀ := fun h ↦ hno ((containsLine_vadd_iff (-c)).mp h)
  have hW₀_nhds := mem_interior_iff_mem_nhds.mp h0_int
  let μ : EuclideanSpace ℝ (Fin n) → ℝ := gauge W₀
  have hμ_conv : ConvexOn ℝ Set.univ μ := convexOn_gauge_univ hW₀.convex hW₀_nhds
  obtain ⟨K, hK_lip⟩ := hW₀.convex.lipschitz_gauge hW₀_nhds
  have hμ_ess : IsEssentiallyCoercive μ :=
    (isEssentiallyCoercive_iff_not_containsLine_epigraph hμ_conv).mpr
      (not_containsLine_epigraph_gauge hW₀ h0_int hno₀)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hW₀_nhds
  have hball_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr₀⟩
  have hball_ne_top : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ≠ ⊤ := measure_ball_lt_top.ne
  let c_norm : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) / 2 ^ (n - 1)
  let c_n : ℝ≥0∞ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n)⁻¹
  let C_eil : ℝ≥0∞ := c_norm * (volume (ball (0 : ℝ) 1) * (K : ℝ≥0∞) ^ finrank ℝ ℝ) * c_n
  have hC_ne_top : C_eil ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (EuclideanSpace.volume_ball_div_two_pow_ne_top (n - 1))
      (ENNReal.mul_ne_top measure_ball_lt_top.ne (ENNReal.pow_ne_top ENNReal.coe_ne_top)))
    (ENNReal.inv_ne_top.mpr (EuclideanSpace.volume_ball_div_two_pow_ne_zero n))
  let C_real : ℝ := C_eil.toReal + 1; have hC_real_pos : 0 < C_real := by positivity
  let η : ℝ := min ((ε / 2) / C_real) ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)).toReal / 2)
  have hη_pos : 0 < η := lt_min (div_pos (half_pos hε) hC_real_pos)
    (half_pos (ENNReal.toReal_pos hball_pos.ne' hball_ne_top))
  obtain ⟨g, hg_conv, hg_c11, hμg_le, hvol_lt⟩ :=
    exists_convex_isC11LocOn_univ_ge_and_volume_lt_of_isEssentiallyCoercive hμ_conv hμ_ess hη_pos
  let E : Set (EuclideanSpace ℝ (Fin n)) := {x | μ x ≠ g x}
  have hη_lt_ball : ENNReal.ofReal η < volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀) := by
    let vball := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r₀)).toReal
    exact ((ENNReal.ofReal_le_ofReal (min_le_right ((ε / 2) / C_real) (vball / 2))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hball_pos.ne' hball_ne_top)).mpr
        (half_lt_self (ENNReal.toReal_pos hball_pos.ne' hball_ne_top)))).trans_eq
      (ENNReal.ofReal_toReal hball_ne_top)
  obtain ⟨x₀, hx₀_ball, hx₀_eq⟩ : ∃ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, g x₀ = μ x₀ := by
    by_contra hnone; push Not at hnone
    exact not_lt_of_ge ((measure_mono (fun x hx ↦ (hnone x hx).symm)).trans_lt hvol_lt).le
      hη_lt_ball
  have hgx₀_lt : g x₀ < 1 := hx₀_eq ▸ (gauge_lt_one_iff_mem_interior hW₀.convex hW₀_nhds).mpr
    (interior_maximal hball₀ isOpen_ball hx₀_ball)
  have hE_raw : μH[finrank ℝ ℝ + ((n - 1 : ℕ) : ℝ)] E = c_n * volume E := by
    have hdim : (finrank ℝ ℝ : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
      rw [Module.finrank_self]; norm_cast; omega
    have hvol := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure n) E)
    rw [smul_apply, smul_eq_mul] at hvol; rw [hdim, hvol]
    change μH[(n : ℝ)] E = (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n)⁻¹ *
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n * μH[(n : ℝ)] E)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (EuclideanSpace.volume_ball_div_two_pow_ne_zero n)
      (EuclideanSpace.volume_ball_div_two_pow_ne_top n), one_mul]
  obtain ⟨G, hGm, hGle, hGint⟩ :=
    (hK_lip.lipschitzOnWith (s := E)).exists_measurable_hausdorffMeasure_inter_preimage_le
      (t := (n - 1 : ℕ)) volume
  have hset_int_lt : ∫⁻ t in Set.Ioo (1 : ℝ) 2, c_norm * G t ∂volume <
      ENNReal.ofReal (ε / 2) := by
    have h1 : ∫⁻ t in Set.Ioo (1 : ℝ) 2, c_norm * G t ∂volume ≤ C_eil * volume E := calc
      ∫⁻ t in Set.Ioo (1 : ℝ) 2, c_norm * G t ∂volume
          ≤ ∫⁻ t : ℝ, c_norm * G t ∂volume := setLIntegral_le_lintegral _ _
      _ = c_norm * ∫⁻ t : ℝ, G t ∂volume := lintegral_const_mul _ hGm
      _ ≤ c_norm * (volume (ball (0 : ℝ) 1) * (K : ℝ≥0∞) ^ finrank ℝ ℝ *
            μH[finrank ℝ ℝ + ((n - 1 : ℕ) : ℝ)] E) := by gcongr
      _ = C_eil * volume E := by rw [hE_raw]; dsimp [C_eil]; ring
    have hC_le : C_eil ≤ ENNReal.ofReal C_real := by
      rw [← ENNReal.ofReal_toReal hC_ne_top]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C_real]; linarith)
    exact h1.trans_lt <| calc C_eil * volume E ≤ ENNReal.ofReal C_real * volume E := by gcongr
      _ < ENNReal.ofReal C_real * ENNReal.ofReal η := ENNReal.mul_lt_mul_right
          (ENNReal.ofReal_pos.mpr hC_real_pos).ne' ENNReal.ofReal_ne_top hvol_lt
      _ = ENNReal.ofReal (C_real * η) := (ENNReal.ofReal_mul hC_real_pos.le).symm
      _ ≤ ENNReal.ofReal (C_real * ((ε / 2) / C_real)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_real_pos.le)
      _ = ENNReal.ofReal (ε / 2) := by rw [mul_div_cancel₀ _ hC_real_pos.ne']
  obtain ⟨t₀, ht₀_Ioo, ht₀_lt⟩ : ∃ t₀ ∈ Set.Ioo (1 : ℝ) 2,
      μHE[n - 1] (E ∩ μ ⁻¹' {t₀}) < ENNReal.ofReal (ε / 2) := by
    by_contra hnone; push Not at hnone
    have hge : ENNReal.ofReal (ε / 2) ≤ ∫⁻ t in Set.Ioo (1 : ℝ) 2, c_norm * G t ∂volume := calc
      ENNReal.ofReal (ε / 2) = ENNReal.ofReal (ε / 2) * volume (Set.Ioo (1 : ℝ) 2) := by
          rw [Real.volume_Ioo]; norm_num
      _ = ∫⁻ _t in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (ε / 2) ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in Set.Ioo (1 : ℝ) 2, c_norm * G t ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ (hnone t ht).trans ?_
          rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (n - 1),
            smul_apply, smul_eq_mul]
          exact mul_le_mul_right (hGle t) c_norm
    exact not_lt_of_ge hge hset_int_lt
  have ht₀_gt1 : 1 < t₀ := ht₀_Ioo.1
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt1
  let V : Set (EuclideanSpace ℝ (Fin n)) := {x | g x ≤ t₀}
  have ⟨hV_body, hV_fr, hV_c11⟩ :=
    hasC11LocGraph_frontier_sublevel_of_isC11LocOn hg_conv hg_c11 ⟨x₀, hgx₀_lt.trans ht₀_gt1⟩
  let Wε₀ : Set (EuclideanSpace ℝ (Fin n)) := t₀⁻¹ • V
  have hWε₀_body : IsClosedConvexBody Wε₀ :=
    isClosedConvexBody_smul_of_pos hV_body (inv_pos.mpr ht₀_pos)
  have hWε₀_c11 : HasC11LocGraph (frontier Wε₀) := by
    change HasC11LocGraph (frontier (t₀⁻¹ • V))
    rw [frontier_smul_of_pos V (inv_pos.mpr ht₀_pos)]
    exact hV_c11.smul_of_pos (inv_pos.mpr ht₀_pos)
  have hWε₀_sub : Wε₀ ⊆ W₀ := by
    rintro x ⟨y, hyV, rfl⟩
    rw [← hW₀.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure hW₀.convex hW₀_nhds]
    change gauge W₀ (t₀⁻¹ • y) ≤ 1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht₀_pos.le), smul_eq_mul, inv_mul_le_iff₀ ht₀_pos,
      mul_one]
    exact (hμg_le y).trans hyV
  have hsdiff_sub : t₀ • (frontier W₀ \ frontier Wε₀) ⊆ E ∩ μ ⁻¹' {t₀} := by
    rintro _ ⟨y, ⟨hy_fr0, hy_not_frε⟩, rfl⟩
    have hμy : μ y = 1 := (gauge_eq_one_iff_mem_frontier hW₀.convex hW₀_nhds).mpr hy_fr0
    have hμty : μ (t₀ • y) = t₀ := by
      change gauge W₀ (t₀ • y) = t₀
      rw [gauge_smul_of_nonneg ht₀_pos.le, smul_eq_mul]; change t₀ * μ y = t₀; rw [hμy, mul_one]
    refine ⟨fun heq ↦ hy_not_frε ?_, hμty⟩
    change y ∈ frontier (t₀⁻¹ • V)
    rw [frontier_smul_of_pos V (inv_pos.mpr ht₀_pos), hV_fr]
    exact ⟨t₀ • y, Eq.trans (by simpa [μ] using heq.symm) hμty, inv_smul_smul₀ ht₀_pos.ne' y⟩
  have hmeas_sdiff0 : μHE[n - 1] (frontier W₀ \ frontier Wε₀) < ENNReal.ofReal (ε / 2) := by
    have h1 : (1 : ℝ≥0) ≤ ‖t₀‖₊ := by
      rw [← NNReal.coe_le_coe]; simp [abs_of_pos ht₀_pos, ht₀_gt1.le]
    have hpow_ge : (1 : ℝ≥0∞) ≤ (‖t₀‖₊ : ℝ≥0∞) ^ (n - 1) := by exact_mod_cast one_le_pow₀ h1
    calc μHE[n - 1] (frontier W₀ \ frontier Wε₀)
        = 1 * μHE[n - 1] (frontier W₀ \ frontier Wε₀) := (one_mul _).symm
      _ ≤ (‖t₀‖₊ : ℝ≥0∞) ^ (n - 1) * μHE[n - 1] (frontier W₀ \ frontier Wε₀) := by gcongr
      _ = μHE[n - 1] (t₀ • (frontier W₀ \ frontier Wε₀)) := by
            rw [Measure.euclideanHausdorffMeasure_smul₀ (n - 1) ht₀_pos.ne', ENNReal.smul_def,
              smul_eq_mul, ENNReal.coe_pow]
      _ ≤ μHE[n - 1] (E ∩ μ ⁻¹' {t₀}) := measure_mono hsdiff_sub
      _ < ENNReal.ofReal (ε / 2) := ht₀_lt
  have hproj : metricProj Wε₀ '' frontier W₀ = frontier Wε₀ :=
    metricProj_frontier_eq_frontier_of_c11_subset hn2 hW₀ hWε₀_body hWε₀_sub hno₀ hWε₀_c11
      (hmeas_sdiff0.trans ENNReal.ofReal_lt_top)
  have hsub_img : frontier Wε₀ \ frontier W₀ ⊆ metricProj Wε₀ '' (frontier W₀ \ frontier Wε₀) := by
    intro y ⟨hyε, hy0⟩
    rcases (hproj.symm ▸ hyε : y ∈ metricProj Wε₀ '' frontier W₀) with ⟨z, hz0, rfl⟩
    refine ⟨z, ⟨hz0, fun hzε ↦ ?_⟩, rfl⟩
    have hfix : metricProj Wε₀ z = z :=
      Optimization.metricProj_eq_self (hWε₀_body.frontier_eq_diff_interior ▸ hzε).1
    exact hy0 (hfix.symm ▸ hz0)
  have hmeas_sdiff1 : μHE[n - 1] (frontier Wε₀ \ frontier W₀) ≤
      μHE[n - 1] (frontier W₀ \ frontier Wε₀) := (measure_mono hsub_img).trans <| by
    have hlip := (lipschitzWith_one_metricProj Wε₀).lipschitzOnWith
      (s := frontier W₀ \ frontier Wε₀)
    simpa using hlip.euclideanHausdorffMeasure_image_le (n - 1)
  have hmeas_symm0 : μHE[n - 1] (symmDiff (frontier W₀) (frontier Wε₀)) < ENNReal.ofReal ε := by
    rw [Set.symmDiff_def]
    calc μHE[n - 1] ((frontier W₀ \ frontier Wε₀) ∪ (frontier Wε₀ \ frontier W₀))
        ≤ μHE[n - 1] (frontier W₀ \ frontier Wε₀) + μHE[n - 1] (frontier Wε₀ \ frontier W₀) :=
          measure_union_le _ _
      _ ≤ μHE[n - 1] (frontier W₀ \ frontier Wε₀) + μHE[n - 1] (frontier W₀ \ frontier Wε₀) :=
          add_le_add le_rfl hmeas_sdiff1
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hmeas_sdiff0 hmeas_sdiff0
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  let Wε : Set (EuclideanSpace ℝ (Fin n)) := c +ᵥ Wε₀
  refine ⟨Wε, isClosedConvexBody_vadd hWε₀_body c, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩; rcases hWε₀_sub hy with ⟨z, hz, hyz⟩; simpa [← hyz, vadd_eq_add] using hz
  · rw [frontier_vadd]; exact hWε₀_c11.vadd c
  · have hW_eq : W = c +ᵥ W₀ := by simp [W₀, vadd_vadd]
    have hsymm_eq : symmDiff (frontier W) (frontier Wε) =
        c +ᵥ symmDiff (frontier W₀) (frontier Wε₀) := by
      rw [show frontier W = c +ᵥ frontier W₀ by rw [hW_eq, frontier_vadd], frontier_vadd Wε₀ c]
      ext z; simp only [Set.mem_symmDiff, Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [hsymm_eq, measure_vadd]; exact hmeas_symm0

end RemarkR2

end Papers.arxiv_2303_06265
