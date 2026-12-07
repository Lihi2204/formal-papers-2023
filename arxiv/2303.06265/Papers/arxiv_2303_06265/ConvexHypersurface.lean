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
import Papers.arxiv_2303_06265.ConvexBodyApprox
import Papers.arxiv_2303_06265.ConvexEnvelopeReg
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# $C^{1,1}_{\mathrm{loc}}$ Approximation of Convex Hypersurfaces (`arXiv:2303.06265v2`)

This module completes the formalization of Section 7 of Daniel Azagra, Anthony Cappello, and
Piotr Hajłasz, *A geometric approach to second-order differentiability of convex functions*
(`arXiv:2303.06265v2`), proving the two main global characterization theorems built on
`Papers.arxiv_2303_06265.ConvexBodyApprox`:

- **Theorem `\label{corollary for convex hypersurfaces}`** (`Papers.arxiv_2303_06265.`
  `forall_exists_c11_convexHypersurface_symmDiff_lt_iff_not_containsLine`):
  a convex hypersurface $S \subseteq \mathbb{R}^n$ ($n \ge 1$) that is not of class
  $C^{1,1}_{\mathrm{loc}}$ can be approximated in $\mathcal{H}^{n-1}$ symmetric difference by
  $C^{1,1}_{\mathrm{loc}}$ convex hypersurfaces if and only if $S$ contains no line.
- **Theorem `\label{global theorem for arbitrary U}`** (`Papers.arxiv_2303_06265.`
  `exists_convex_isC11LocOn_ge_and_volume_lt_of_not_containsLine_graphOn` and
  `Papers.arxiv_2303_06265.`
  `forall_exists_isC11LocOn_volume_inter_lt_iff_not_containsLine_graphOn`):
  a convex function $f : U \to \mathbb{R}$ on an open convex set $U \subseteq \mathbb{R}^n$ with
  $f \notin C^{1,1}_{\mathrm{loc}}(U)$ admits global $C^{1,1}_{\mathrm{loc}}(U)$ convex Lusin
  approximations if and only if its graph over $U$ contains no line in $\mathbb{R}^{n+1}$;
  moreover, whenever the graph is line-free, the approximant can be chosen with $g \ge f$ on $U$.

## Main declarations

- `Papers.arxiv_2303_06265.forall_exists_c11_convexHypersurface_symmDiff_lt_iff_not_containsLine`
- `Papers.arxiv_2303_06265.exists_convex_isC11LocOn_ge_and_volume_lt_of_not_containsLine_graphOn`
- `Papers.arxiv_2303_06265.forall_exists_isC11LocOn_volume_inter_lt_iff_not_containsLine_graphOn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Theorem `\label{corollary for convex hypersurfaces}` (Section 1, lines 262–270; proof Section 7,
  lines 936–984):
  `Papers.arxiv_2303_06265.forall_exists_c11_convexHypersurface_symmDiff_lt_iff_not_containsLine`.
- Theorem `\label{global theorem for arbitrary U}` (Section 1, lines 279–291; proof Section 7,
  lines 987–998):
  `Papers.arxiv_2303_06265.exists_convex_isC11LocOn_ge_and_volume_lt_of_not_containsLine_graphOn`,
  `Papers.arxiv_2303_06265.forall_exists_isC11LocOn_volume_inter_lt_iff_not_containsLine_graphOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Shared Orthogonal Projection and Invariance Helpers -/

section Helpers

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

private lemma mem_linealitySpace_of_line_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hWcl : IsClosed W) (hWcvx : Convex ℝ W)
    {x₀ v : E} (hline : ∀ t : ℝ, x₀ + t • v ∈ W) : v ∈ linealitySpace W :=
  mem_linealitySpace.mpr
    ⟨mem_recessionCone_of_ray_mem hWcvx hWcl (by simpa using hline 0) (fun t _ ↦ hline t),
     mem_recessionCone_of_ray_mem hWcvx hWcl (by simpa using hline 0)
      (fun t _ ↦ by simpa [smul_neg, neg_smul] using hline (-t))⟩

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

private lemma isClosedConvexBody_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {W : Set E} (hW : IsClosedConvexBody W) :
    IsClosedConvexBody (e '' W) := by
  refine ⟨e.toHomeomorph.isClosed_image.mpr hW.isClosed, hW.convex.linear_image e.toLinearMap, ?_⟩
  rcases hW.nonempty_interior with ⟨x, hx⟩
  exact ⟨e x, interior_maximal (Set.image_mono interior_subset)
    (e.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩⟩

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

end Helpers

/-! ### 2. Theorem `\label{corollary for convex hypersurfaces}` -/

section ConvexHypersurfacesTheorem

private lemma frontier_eq_of_containsLine_of_symmDiff_lt_top {n : ℕ} (hn : 2 ≤ n)
    {W Wε : Set (EuclideanSpace ℝ (Fin n))} (hW : IsClosedConvexBody W)
    (hWε : IsClosedConvexBody Wε) (hfr_ne : (frontier W).Nonempty)
    (hline : ContainsLine W)
    (hfin : μHE[n - 1] (symmDiff (frontier W) (frontier Wε)) < ⊤) :
    frontier W = frontier Wε := by
  rcases hline with ⟨_, v₀, hv₀, hv₀_line⟩
  let u : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hu_lin : u ∈ linealitySpace W :=
    Submodule.smul_mem _ _ (mem_linealitySpace_of_line_subset hW.isClosed hW.convex hv₀_line)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
  have hfinH : finrank ℝ H = n - 1 := finrank_orth_singleton hu_norm
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (by rw [hfinH]; omega)
  let sectionBody (K : Set (EuclideanSpace ℝ (Fin n))) : Set H :=
    {z : H | (z : EuclideanSpace ℝ (Fin n)) ∈ K}
  have hsection_props : ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsClosedConvexBody K →
      u ∈ linealitySpace K →
      IsClosedConvexBody (sectionBody K) ∧
      ∀ z : H, ∀ t : ℝ, (z : EuclideanSpace ℝ (Fin n)) + t • u ∈ frontier K ↔
        z ∈ frontier (sectionBody K) := by
    intro K hK huK
    have hK_shift : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), y + t • u ∈ K ↔ y ∈ K := fun y t ↦
      ⟨fun h ↦ by simpa [add_assoc, ← add_smul] using
          mem_linealitySpace_iff_forall.mp huK _ h (-t),
       fun h ↦ mem_linealitySpace_iff_forall.mp huK y h t⟩
    have hK_int_shift : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        y + t • u ∈ interior K ↔ y ∈ interior K := fun y t ↦ by
      constructor <;> intro hy
      · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
        exact interior_maximal (fun w hw ↦ (hK_shift w t).mp (hball <| by
          simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hw))
          isOpen_ball (mem_ball_self hr)
      · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
        exact interior_maximal (fun w hw ↦ by
          have : w - t • u ∈ ball y r := by
            simpa [mem_ball, dist_eq_norm, sub_sub, add_comm] using hw
          simpa using (hK_shift (w - t • u) t).mpr (hball this)) isOpen_ball (mem_ball_self hr)
    have hsec_cl : IsClosed (sectionBody K) := hK.isClosed.preimage continuous_subtype_val
    have hsec_conv : Convex ℝ (sectionBody K) := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
      hK.convex hz₁ hz₂ ha hb hab
    have hsec_int_eq : interior (sectionBody K) =
        {z : H | (z : EuclideanSpace ℝ (Fin n)) ∈ interior K} := by
      refine Subset.antisymm ?_ ?_
      · intro z hz
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
        refine interior_maximal (fun w hw ↦ ?_) isOpen_ball (mem_ball_self hr)
        have hpw : unitOrthProj hu_norm w ∈ ball z r := by
          rw [mem_ball, dist_eq_norm] at hw ⊢
          rw [← show unitOrthProj hu_norm (z : EuclideanSpace ℝ (Fin n)) = z by
            simpa using unitOrthProj_add_smul hu_norm z 0, ← unitOrthProj_sub]
          exact (norm_unitOrthProj_le hu_norm _).trans_lt hw
        exact (unitOrthProj_add_inner_smul hu_norm w) ▸ (hK_shift _ ⟪w, u⟫_ℝ).mpr (hball hpw)
      · exact interior_maximal ((Set.preimage_mono interior_subset :
          (Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' interior K ⊆ sectionBody K))
          (isOpen_interior.preimage continuous_subtype_val)
    have hsec_int_ne : (interior (sectionBody K)).Nonempty := by
      obtain ⟨y, hy⟩ := hK.nonempty_interior; refine ⟨unitOrthProj hu_norm y, ?_⟩
      rw [hsec_int_eq]; change (unitOrthProj hu_norm y : EuclideanSpace ℝ (Fin n)) ∈ interior K
      exact (hK_int_shift _ ⟪y, u⟫_ℝ).mp ((unitOrthProj_add_inner_smul hu_norm y).symm ▸ hy)
    refine ⟨⟨hsec_cl, hsec_conv, hsec_int_ne⟩, fun z t ↦ ?_⟩
    rw [hK.frontier_eq_diff_interior,
      (IsClosedConvexBody.frontier_eq_diff_interior ⟨hsec_cl, hsec_conv, hsec_int_ne⟩),
      Set.mem_sdiff, Set.mem_sdiff, hK_shift, hK_int_shift, hsec_int_eq]; rfl
  have ⟨hW₀_body, hW₀_fr⟩ := hsection_props hW hu_lin
  have hchart_proj : ∀ {K₀ : Set H}, IsClosedConvexBody K₀ → ∀ {p : H}, p ∈ frontier K₀ →
      ∀ {r : ℝ}, 0 < r →
      ∃ (B : Set (EuclideanSpace ℝ (Fin (n - 2))))
        (q : EuclideanSpace ℝ (Fin (n - 2)) → H)
        (proj : EuclideanSpace ℝ (Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin (n - 2)) × ℝ)),
        IsOpen B ∧ B.Nonempty ∧ Continuous q ∧ LipschitzWith 1 proj ∧
        (∀ y ∈ B, q y ∈ frontier K₀ ∩ ball p r) ∧
        (∀ y ∈ B, ∀ t : ℝ,
          proj ((q y : EuclideanSpace ℝ (Fin n)) + t • u) = WithLp.toLp 2 (y, t)) := by
    intro K₀ hK₀ p hp r hr
    have hfeq_K₀ : frontier (interior K₀) = frontier K₀ := by
      rw [frontier, frontier, interior_interior, hK₀.closure_interior_eq, hK₀.isClosed.closure_eq]
    obtain ⟨L, e, φ, a, b, hep, hchart, hlt, -, -⟩ :=
      hK₀.convex.interior.exists_convex_isLipschitzChartWith isOpen_interior (hfeq_K₀ ▸ hp)
    let M : ℕ := finrank ℝ H - 1
    have hM_eq : M = n - 2 := by dsimp [M]; omega
    let castE : EuclideanSpace ℝ (Fin (n - 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin M) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hM_eq.symm)
    let b' : ℝ := min b (r / (2 * ((L : ℝ) + 1)))
    have hb'_pos : 0 < b' := lt_min hchart.toIsLipschitzChart.radius_pos (by positivity)
    let B : Set (EuclideanSpace ℝ (Fin (n - 2))) := ball 0 b'
    let q : EuclideanSpace ℝ (Fin (n - 2)) → H := fun y ↦
      e.symm (WithLp.toLp 2 (φ (castE y), castE y))
    have hq_cont : Continuous q := e.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ _).comp
      ((hchart.lipschitzWith.continuous.comp castE.continuous).prodMk castE.continuous))
    have hq_mem : ∀ y ∈ B, q y ∈ frontier K₀ ∩ ball p r := fun y hy ↦ by
      have hy_norm : ‖castE y‖ < b' := by simpa [B, castE.norm_map] using mem_ball_zero_iff.mp hy
      have hy_b : castE y ∈ ball (0 : EuclideanSpace ℝ (Fin M)) b :=
        mem_ball_zero_iff.mpr (hy_norm.trans_le (min_le_left _ _))
      have hφ_abs := hchart.abs_lt_of_two_mul_lt hlt hy_b
      have hcyl : WithLp.toLp 2 (φ (castE y), castE y) ∈ TauCeti.normalCylinder a b := by
        rw [TauCeti.mem_normalCylinder]
        exact ⟨(abs_lt.mp hφ_abs).1, (abs_lt.mp hφ_abs).2, mem_ball_zero_iff.mp hy_b⟩
      have hmem_fr : q y ∈ frontier K₀ := by
        have hpt : WithLp.toLp 2 (φ (castE y), castE y) ∈
            e '' frontier (interior K₀) ∩ TauCeti.normalCylinder a b := by
          rw [hchart.toIsLipschitzChart.image_frontier_inter_normalCylinder]; exact ⟨rfl, hcyl⟩
        rcases hpt.1 with ⟨z, hz, hzeq⟩
        exact hfeq_K₀ ▸ (by dsimp [q]; rw [← hzeq, e.symm_apply_apply] : z = q y) ▸ hz
      refine ⟨hmem_fr, ?_⟩
      rw [mem_ball, ← e.isometry.dist_eq, hep,
        show dist (e (q y)) 0 = ‖WithLp.toLp 2 (φ (castE y), castE y)‖ by
          dsimp [q]; rw [e.apply_symm_apply, dist_zero_right]]
      have hφ_le : |φ (castE y)| ≤ (L : ℝ) * ‖castE y‖ := by
        simpa [hchart.apply_zero, Real.dist_eq, dist_zero_right] using
          hchart.lipschitzWith.dist_le_mul (castE y) 0
      have hsq : ‖WithLp.toLp 2 (φ (castE y), castE y)‖ ^ 2 ≤
          (((L : ℝ) + 1) * ‖castE y‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h1 : |φ (castE y)| ^ 2 ≤ ((L : ℝ) * ‖castE y‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hφ_le 2
        change ‖φ (castE y)‖ ^ 2 + ‖castE y‖ ^ 2 ≤ _; rw [Real.norm_eq_abs]
        nlinarith [norm_nonneg (castE y), L.coe_nonneg]
      have hle_norm : ‖WithLp.toLp 2 (φ (castE y), castE y)‖ ≤ ((L : ℝ) + 1) * ‖castE y‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (φ (castE y), castE y)),
          show 0 ≤ ((L : ℝ) + 1) * ‖castE y‖ by positivity]
      calc ‖WithLp.toLp 2 (φ (castE y), castE y)‖ ≤ ((L : ℝ) + 1) * ‖castE y‖ := hle_norm
        _ < ((L : ℝ) + 1) * b' := mul_lt_mul_of_pos_left hy_norm (by positivity)
        _ ≤ ((L : ℝ) + 1) * (r / (2 * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = r / 2 := by field_simp [(show (0 : ℝ) < (L : ℝ) + 1 by positivity).ne']
        _ < r := half_lt_self hr
    let proj : EuclideanSpace ℝ (Fin n) → WithLp 2 (EuclideanSpace ℝ (Fin (n - 2)) × ℝ) := fun x ↦
      WithLp.toLp 2 (castE.symm (e (unitOrthProj hu_norm x)).snd, ⟪x, u⟫_ℝ)
    have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq_p : ‖proj x₁ - proj x₂‖ ^ 2 =
          ‖(e (unitOrthProj hu_norm x₁)).snd - (e (unitOrthProj hu_norm x₂)).snd‖ ^ 2 +
            ⟪x₁ - x₂, u⟫_ℝ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖castE.symm (e (unitOrthProj hu_norm x₁)).snd -
            castE.symm (e (unitOrthProj hu_norm x₂)).snd‖ ^ 2 +
          ‖⟪x₁, u⟫_ℝ - ⟪x₂, u⟫_ℝ‖ ^ 2 = _
        rw [← map_sub, castE.symm.norm_map, ← inner_sub_left, Real.norm_eq_abs, sq_abs]
      have hsnd_le : ‖(e (unitOrthProj hu_norm x₁)).snd -
          (e (unitOrthProj hu_norm x₂)).snd‖ ^ 2 ≤ ‖unitOrthProj hu_norm (x₁ - x₂)‖ ^ 2 := by
        have h1 : ‖e (unitOrthProj hu_norm x₁) - e (unitOrthProj hu_norm x₂)‖ ^ 2 =
            ‖(e (unitOrthProj hu_norm x₁)).fst - (e (unitOrthProj hu_norm x₂)).fst‖ ^ 2 +
            ‖(e (unitOrthProj hu_norm x₁)).snd - (e (unitOrthProj hu_norm x₂)).snd‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        rw [← dist_eq_norm, e.isometry.dist_eq, dist_eq_norm, ← unitOrthProj_sub] at h1
        nlinarith [sq_nonneg ‖(e (unitOrthProj hu_norm x₁)).fst -
          (e (unitOrthProj hu_norm x₂)).fst‖]
      have hsq_x := norm_sq_unitOrthProj_add_inner hu_norm (x₁ - x₂)
      nlinarith [norm_nonneg (proj x₁ - proj x₂), norm_nonneg (x₁ - x₂)]
    refine ⟨B, q, proj, isOpen_ball, ⟨0, mem_ball_self hb'_pos⟩, hq_cont, hproj_lip, hq_mem,
      fun y _ t ↦ ?_⟩
    have hinner : ⟪(q y : EuclideanSpace ℝ (Fin n)) + t • u, u⟫_ℝ = t := by
      rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (q y).2, zero_add,
        inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; simp
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ hinner
    change castE.symm (e (unitOrthProj hu_norm ((q y : EuclideanSpace ℝ (Fin n)) + t • u))).snd = y
    rw [unitOrthProj_add_smul hu_norm (q y) t]; dsimp [q]; rw [e.apply_symm_apply]; simp
  obtain ⟨p₀, hp₀⟩ : (frontier (sectionBody W)).Nonempty := by
    obtain ⟨y, hy⟩ := hfr_ne
    refine ⟨unitOrthProj hu_norm y, (hW₀_fr (unitOrthProj hu_norm y) ⟪y, u⟫_ℝ).mp ?_⟩
    rw [unitOrthProj_add_inner_smul hu_norm y]; exact hy
  have hfinrank_prod : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin (n - 2)) × ℝ)) = n - 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 2)) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; omega
  obtain ⟨B, q, proj, hB_open, hB_ne, hq_cont, hproj_lip, hq_mem, hproj_eval⟩ :=
    hchart_proj hW₀_body hp₀ zero_lt_one
  have hu_lin_Wε : u ∈ linealitySpace Wε := by
    let D' : Set (EuclideanSpace ℝ (Fin (n - 2)) × ℝ) :=
      {z | z.1 ∈ B ∧ (q z.1 : EuclideanSpace ℝ (Fin n)) + z.2 • u ∉ frontier Wε}
    let D : Set (WithLp 2 (EuclideanSpace ℝ (Fin (n - 2)) × ℝ)) := (WithLp.equiv 2 _) ⁻¹' D'
    have hD'_open : IsOpen D' := (hB_open.preimage continuous_fst).inter
      (isClosed_frontier.isOpen_compl.preimage ((continuous_subtype_val.comp
        (hq_cont.comp continuous_fst)).add (continuous_snd.smul continuous_const)))
    have hD_sub : D ⊆ proj '' (symmDiff (frontier W) (frontier Wε)) := by
      rintro z ⟨hzB, hz_not_frε⟩
      refine ⟨(q z.fst : EuclideanSpace ℝ (Fin n)) + z.snd • u, Or.inl ⟨?_, hz_not_frε⟩,
        hproj_eval z.fst hzB z.snd⟩
      exact (hW₀_fr (q z.fst) z.snd).mpr (hq_mem z.fst hzB).1
    have hD'_vol_lt : volume D' < ⊤ := by
      have hmp := WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (n - 2))) ℝ
      have hpre_eq := hmp.measure_preimage ((hD'_open.preimage
        (WithLp.prod_continuous_ofLp 2 _ ℝ)).measurableSet).nullMeasurableSet
      change volume D' = volume D at hpre_eq; rw [hpre_eq]
      calc volume D = μHE[n - 1] D := by
              rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfinrank_prod]
        _ ≤ μHE[n - 1] (proj '' (symmDiff (frontier W) (frontier Wε))) := measure_mono hD_sub
        _ ≤ μHE[n - 1] (symmDiff (frontier W) (frontier Wε)) := by
              simpa using hproj_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
        _ < ⊤ := hfin
    obtain ⟨y, hyB, hy_fin⟩ : ∃ y ∈ B,
        volume {t : ℝ | (q y : EuclideanSpace ℝ (Fin n)) + t • u ∉ frontier Wε} < ⊤ := by
      by_contra hnone; push Not at hnone
      have htop_le : (⊤ : ENNReal) ≤ volume D' := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hD'_open.measurableSet]
        calc (⊤ : ENNReal) = ⊤ * volume B :=
                (ENNReal.top_mul (hB_open.measure_pos volume hB_ne).ne').symm
          _ = ∫⁻ _y in B, (⊤ : ENNReal) ∂volume := (setLIntegral_const _ _).symm
          _ = ∫⁻ y in B, volume (Prod.mk y ⁻¹' D') ∂volume :=
              setLIntegral_congr_fun hB_open.measurableSet fun y hy ↦ by
                have hslice : Prod.mk y ⁻¹' D' =
                    {t : ℝ | (q y : EuclideanSpace ℝ (Fin n)) + t • u ∉ frontier Wε} := by
                  ext t; simp [D', hy]
                rw [hslice]; exact (top_unique (hnone y hy)).symm
          _ ≤ ∫⁻ y, volume (Prod.mk y ⁻¹' D') ∂volume := setLIntegral_le_lintegral _ _
      exact not_lt_of_ge htop_le hD'_vol_lt
    have hex_gt : ∀ a : ℝ, ∃ t : ℝ, a < t ∧ (q y : EuclideanSpace ℝ (Fin n)) + t • u ∈ Wε := by
      intro a; by_contra h; push Not at h
      have hinf := measure_mono (μ := volume) (show Set.Ioi a ⊆
          {t : ℝ | (q y : EuclideanSpace ℝ (Fin n)) + t • u ∉ frontier Wε} from
        fun t ht hfr ↦ h t ht (hWε.frontier_eq_diff_interior ▸ hfr).1)
      rw [Real.volume_Ioi] at hinf; exact not_lt_of_ge hinf hy_fin
    have hex_lt : ∀ a : ℝ, ∃ t : ℝ, t < a ∧ (q y : EuclideanSpace ℝ (Fin n)) + t • u ∈ Wε := by
      intro a; by_contra h; push Not at h
      have hinf := measure_mono (μ := volume) (show Set.Iio a ⊆
          {t : ℝ | (q y : EuclideanSpace ℝ (Fin n)) + t • u ∉ frontier Wε} from
        fun t ht hfr ↦ h t ht (hWε.frontier_eq_diff_interior ▸ hfr).1)
      rw [Real.volume_Iio] at hinf; exact not_lt_of_ge hinf hy_fin
    refine mem_linealitySpace_of_line_subset hWε.isClosed hWε.convex
      (x₀ := (q y : EuclideanSpace ℝ (Fin n))) fun t ↦ ?_
    obtain ⟨t₁, ht₁, hmem₁⟩ := hex_lt t; obtain ⟨t₂, ht₂, hmem₂⟩ := hex_gt t
    have hden : 0 < t₂ - t₁ := by linarith
    have h1 : (t₂ - t) / (t₂ - t₁) + (t - t₁) / (t₂ - t₁) = 1 := by field_simp [hden.ne']; ring
    have h2 : (t₂ - t) / (t₂ - t₁) * t₁ + (t - t₁) / (t₂ - t₁) * t₂ = t := by
      field_simp [hden.ne']; ring
    have hcomb : ((t₂ - t) / (t₂ - t₁)) • ((q y : EuclideanSpace ℝ (Fin n)) + t₁ • u) +
        ((t - t₁) / (t₂ - t₁)) • ((q y : EuclideanSpace ℝ (Fin n)) + t₂ • u) =
          (q y : EuclideanSpace ℝ (Fin n)) + t • u := by
      calc _ = ((t₂ - t) / (t₂ - t₁) + (t - t₁) / (t₂ - t₁)) •
            (q y : EuclideanSpace ℝ (Fin n)) +
            ((t₂ - t) / (t₂ - t₁) * t₁ + (t - t₁) / (t₂ - t₁) * t₂) • u := by module
        _ = (q y : EuclideanSpace ℝ (Fin n)) + t • u := by rw [h1, h2, one_smul]
    exact hcomb ▸ hWε.convex hmem₁ hmem₂ (div_nonneg (by linarith) hden.le)
      (div_nonneg (by linarith) hden.le) h1
  have ⟨hWε₀_body, hWε₀_fr⟩ := hsection_props hWε hu_lin_Wε
  have hdisj_chart : ∀ {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))},
      IsClosedConvexBody (sectionBody K₁) →
      (∀ z : H, ∀ t : ℝ, (z : EuclideanSpace ℝ (Fin n)) + t • u ∈ frontier K₁ ↔
        z ∈ frontier (sectionBody K₁)) →
      (∀ z : H, ∀ t : ℝ, (z : EuclideanSpace ℝ (Fin n)) + t • u ∈ frontier K₂ ↔
        z ∈ frontier (sectionBody K₂)) →
      μHE[n - 1] (frontier K₁ \ frontier K₂) < ⊤ →
      frontier (sectionBody K₁) ⊆ frontier (sectionBody K₂) := by
    intro K₁ K₂ hK₁ hK₁_fr hK₂_fr hlt p hp₁
    by_contra hp₂
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl p hp₂
    obtain ⟨B₁, q₁, proj₁, hB₁_open, hB₁_ne, -, hproj₁_lip, hq₁_mem, hproj₁_eval⟩ :=
      hchart_proj hK₁ hp₁ hr
    let S₁ : Set (WithLp 2 (EuclideanSpace ℝ (Fin (n - 2)) × ℝ)) :=
      (WithLp.equiv 2 _) ⁻¹' (B₁ ×ˢ Set.univ)
    have hS₁_sub : S₁ ⊆ proj₁ '' (frontier K₁ \ frontier K₂) := by
      rintro z ⟨hzB₁, -⟩
      refine ⟨(q₁ z.fst : EuclideanSpace ℝ (Fin n)) + z.snd • u, ⟨?_, ?_⟩,
        hproj₁_eval z.fst hzB₁ z.snd⟩
      · exact (hK₁_fr (q₁ z.fst) z.snd).mpr (hq₁_mem z.fst hzB₁).1
      · rw [hK₂_fr]; exact hball (hq₁_mem z.fst hzB₁).2
    have hS₁_top : volume S₁ = ⊤ := by
      have hmp := WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (n - 2))) ℝ
      have hpre_eq := hmp.measure_preimage (((hB₁_open.prod isOpen_univ).preimage
        (WithLp.prod_continuous_ofLp 2 _ ℝ)).measurableSet).nullMeasurableSet
      change volume (B₁ ×ˢ Set.univ) = volume S₁ at hpre_eq
      rw [← hpre_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ,
        ENNReal.mul_top (hB₁_open.measure_pos volume hB₁_ne).ne']
    have htop_le : (⊤ : ENNReal) ≤ μHE[n - 1] (frontier K₁ \ frontier K₂) := calc
      (⊤ : ENNReal) = volume S₁ := hS₁_top.symm
      _ = μHE[n - 1] S₁ := by
            rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfinrank_prod]
      _ ≤ μHE[n - 1] (proj₁ '' (frontier K₁ \ frontier K₂)) := measure_mono hS₁_sub
      _ ≤ μHE[n - 1] (frontier K₁ \ frontier K₂) := by
            simpa using hproj₁_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (n - 1)
    exact not_lt_of_ge htop_le hlt
  have hsub1 := hdisj_chart hW₀_body hW₀_fr hWε₀_fr
    ((measure_mono (Set.subset_union_left (s := frontier W \ frontier Wε)
      (t := frontier Wε \ frontier W))).trans_lt (by rwa [← Set.symmDiff_def]))
  have hsub2 := hdisj_chart hWε₀_body hWε₀_fr hW₀_fr
    ((measure_mono (Set.subset_union_right (s := frontier W \ frontier Wε)
      (t := frontier Wε \ frontier W))).trans_lt (by rwa [← Set.symmDiff_def]))
  ext y; rw [← unitOrthProj_add_inner_smul hu_norm y, hW₀_fr, hWε₀_fr, Subset.antisymm hsub1 hsub2]

/-- Let `S ⊆ ℝⁿ` (`1 ≤ n`) be a convex hypersurface that is not of class
$C^{1,1}_{\mathrm{loc}}$. Then `S` can be approximated in symmetric difference by
$C^{1,1}_{\mathrm{loc}}$ convex hypersurfaces in `μHE[n - 1]` if and only if `S` does not contain
any line. -/
theorem forall_exists_c11_convexHypersurface_symmDiff_lt_iff_not_containsLine {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsConvexHypersurface S)
    (hS_not_c11 : ¬ HasC11LocGraph S) :
    (∀ ε > 0, ∃ Sε : Set (EuclideanSpace ℝ (Fin n)),
      IsConvexHypersurface Sε ∧ HasC11LocGraph Sε ∧
      μHE[n - 1] (symmDiff S Sε) < ENNReal.ofReal ε) ↔
    ¬ ContainsLine S := by
  rcases hS with ⟨W, hW, rfl⟩
  have hfr_ne : (frontier W).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hS_not_c11 (by rw [hempty]; intro p hp; exact False.elim hp)
  constructor
  · intro happrox hline_fr
    have hline_W := (containsLine_frontier_iff_containsLine hW hfr_ne).mp hline_fr
    by_cases hn1 : n = 1
    · subst hn1; exact hS_not_c11 (hasC11LocGraph_frontier_of_dim_one hW)
    by_cases hn2 : n = 2
    · subst hn2; exact hS_not_c11 (hasC11LocGraph_frontier_of_dim_two_containsLine hW hline_W)
    obtain ⟨Sε, ⟨Wε, hWε, rfl⟩, hSε_c11, hmeas⟩ := happrox 1 zero_lt_one
    exact hS_not_c11 ((frontier_eq_of_containsLine_of_symmDiff_lt_top (by omega) hW hWε hfr_ne
      hline_W (hmeas.trans ENNReal.ofReal_lt_top)) ▸ hSε_c11)
  · intro hno_fr ε hε
    obtain ⟨Wε, hWε, -, hWε_c11, hmeas⟩ := exists_closedConvexBody_c11_subset_symmDiff_lt hn hW
      (fun h ↦ hno_fr ((containsLine_frontier_iff_containsLine hW hfr_ne).mpr h)) hε
    exact ⟨frontier Wε, hWε.isConvexHypersurface_frontier, hWε_c11, hmeas⟩

end ConvexHypersurfacesTheorem

/-! ### 3. Theorem `\label{global theorem for arbitrary U}` -/

section ArbitraryOpenConvexDomain

private def prodRealEquivEuclidean (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp p.fst) p.snd)
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ x i.castSucc, x (Fin.last n))
  map_add' p q := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c p := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  left_inv p := (WithLp.ext_iff 2).mpr (Prod.ext (by ext i; simp) (by simp))
  right_inv x := by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp

private lemma isOpen_fst_lt_snd_of_continuousOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {φ₁ φ₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    (hφ₁ : ContinuousOn φ₁ {q | q.fst ∈ U}) (hφ₂ : ContinuousOn φ₂ {q | q.fst ∈ U}) :
    IsOpen {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) | q.fst ∈ U ∧ φ₁ q < φ₂ q} := by
  have hopen := (hφ₂.sub hφ₁).isOpen_inter_preimage
    (hU_open.preimage (WithLp.continuous_fst 2 _ ℝ)) (isOpen_Ioi (a := (0 : ℝ)))
  convert hopen using 1; ext q; simp [sub_pos]

private lemma mem_frontier_epigraphOn_at {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcl : ∀ p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ), p.fst ∈ U →
      p ∈ closure (epigraphOn U f) → f p.fst ≤ p.snd) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    WithLp.toLp 2 (x, f x) ∈ frontier (closure (epigraphOn U f)) := by
  refine ⟨subset_closure (subset_closure ⟨hx, le_rfl⟩), fun hp_int ↦ ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  have hmem : WithLp.toLp 2 (x, f x - ρ / 2) ∈ closure (epigraphOn U f) := hball <| by
    rw [mem_ball, dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 (x, f x - ρ / 2) - WithLp.toLp 2 (x, f x)‖ ^ 2 = (ρ / 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x - x‖ ^ 2 + ‖f x - ρ / 2 - f x‖ ^ 2 = _
      simp [Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg (WithLp.toLp 2 (x, f x - ρ / 2) - WithLp.toLp 2 (x, f x))]
  have hle := hcl (WithLp.toLp 2 (x, f x - ρ / 2)) hx hmem
  change f x ≤ f x - ρ / 2 at hle; linarith

private lemma closure_epigraphOn_inter_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} (hpU : p.fst ∈ U) :
    p ∈ closure (epigraphOn U f) ↔ f p.fst ≤ p.snd := by
  constructor
  · intro hp_cl; by_contra hlt; push Not at hlt
    have hV_open := isOpen_fst_lt_snd_of_continuousOn hU_open
      (WithLp.continuous_snd 2 _ ℝ).continuousOn
      ((hf.continuousOn hU_open).comp (WithLp.continuous_fst 2 _ ℝ).continuousOn fun _ h ↦ h)
    obtain ⟨q, hqV, hqE⟩ := mem_closure_iff.mp hp_cl _ hV_open ⟨hpU, hlt⟩
    change q.fst ∈ U ∧ q.snd < f q.fst at hqV
    linarith [hqV.2, hqE.2]
  · intro hle; exact subset_closure ⟨hpU, hle⟩

private lemma isClosedConvexBody_closure_epigraphOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f) :
    IsClosedConvexBody (closure (epigraphOn U f)) := by
  refine ⟨isClosed_closure, (convex_epigraphOn hf).closure, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hU_ne
  have hV_open := isOpen_fst_lt_snd_of_continuousOn hU_open
    ((hf.continuousOn hU_open).comp (WithLp.continuous_fst 2 _ ℝ).continuousOn fun _ h ↦ h)
    (WithLp.continuous_snd 2 _ ℝ).continuousOn
  have hV_sub : {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) | q.fst ∈ U ∧ f q.fst < q.snd} ⊆
      closure (epigraphOn U f) := fun _ hq ↦ subset_closure ⟨hq.1, hq.2.le⟩
  exact ⟨WithLp.toLp 2 (x₀, f x₀ + 1), interior_maximal hV_sub hV_open
    (show x₀ ∈ U ∧ f x₀ < f x₀ + 1 from ⟨hx₀, by linarith⟩)⟩

private lemma not_containsLine_closure_epigraphOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    (hno : ¬ ContainsLine (graphOn U f)) :
    ¬ ContainsLine (closure (epigraphOn U f)) := by
  set V_f : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := closure (epigraphOn U f)
  have hVf_body := isClosedConvexBody_closure_epigraphOn hU_open hU_ne hf
  rintro ⟨p₀, w, hw, hline⟩
  have hw_lin := mem_linealitySpace_of_line_subset hVf_body.isClosed hVf_body.convex hline
  let v := w.fst; let a := w.snd
  obtain ⟨x₁, hx₁⟩ := hU_ne
  have hshift : ∀ t : ℝ, WithLp.toLp 2 (x₁ + t • v, f x₁ + t * a) ∈ V_f := fun t ↦ by
    have heq : WithLp.toLp 2 (x₁, f x₁) + t • w =
        WithLp.toLp 2 (x₁ + t • v, f x₁ + t * a) := (WithLp.ext_iff 2).mpr (Prod.ext rfl rfl)
    exact heq ▸ mem_linealitySpace_iff_forall.mp hw_lin (WithLp.toLp 2 (x₁, f x₁))
      (subset_closure ⟨hx₁, le_rfl⟩) t
  have hline_U : ∀ t : ℝ, x₁ + t • v ∈ U := fun t ↦ by
    have hcl_sub : V_f ⊆ {p | p.fst ∈ closure U} := closure_minimal
      (fun (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) hp ↦ subset_closure hp.1)
      (isClosed_closure.preimage (WithLp.continuous_fst 2 _ ℝ))
    have hcomb : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • (x₁ + (2 * t) • v) = x₁ + t • v := by module
    exact hcomb ▸ interior_subset (hU_conv.openSegment_interior_closure_subset_interior
      (by rwa [hU_open.interior_eq]) (hcl_sub (hshift (2 * t)))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have ha_ne : a ≠ 0 := fun ha0 ↦ hw (WithLp.ofLp_injective 2 (Prod.ext hv0 ha0))
    have hmem : WithLp.toLp 2 (x₁, f x₁ + (-1)) ∈ V_f := by
      have h := hshift ((-1) / a); rwa [hv0, smul_zero, add_zero, div_mul_cancel₀ _ ha_ne] at h
    have hle := (closure_epigraphOn_inter_eq hU_open hf
      (p := WithLp.toLp 2 (x₁, f x₁ + (-1))) hx₁).mp hmem
    change f x₁ ≤ f x₁ + (-1) at hle; linarith
  have hle_line : ∀ t : ℝ, f (x₁ + t • v) ≤ f x₁ + t * a := fun t ↦
    (closure_epigraphOn_inter_eq hU_open hf
      (p := WithLp.toLp 2 (x₁ + t • v, f x₁ + t * a)) (hline_U t)).mp (hshift t)
  let φ : ℝ → ℝ := fun t ↦ f (x₁ + t • v) - (f x₁ + t * a)
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun t₁ _ t₂ _ c d hc hd hcd ↦ by
    have hx : x₁ + (c * t₁ + d * t₂) • v = c • (x₁ + t₁ • v) + d • (x₁ + t₂ • v) := by
      calc x₁ + (c * t₁ + d * t₂) • v = (c + d) • x₁ + (c * t₁ + d * t₂) • v := by
            rw [hcd, one_smul]
        _ = c • (x₁ + t₁ • v) + d • (x₁ + t₂ • v) := by module
    have hf' := hf.2 (hline_U t₁) (hline_U t₂) hc hd hcd
    simp only [smul_eq_mul] at hf' ⊢; dsimp [φ]; rw [hx]
    have hlin : f x₁ + (c * t₁ + d * t₂) * a = c * (f x₁ + t₁ * a) + d * (f x₁ + t₂ * a) := by
      calc f x₁ + (c * t₁ + d * t₂) * a = (c + d) * f x₁ + (c * t₁ + d * t₂) * a := by
            rw [hcd, one_mul]
        _ = c * (f x₁ + t₁ * a) + d * (f x₁ + t₂ * a) := by ring
    linarith⟩
  have hφ_zero : ∀ t : ℝ, φ t = 0 := fun t ↦ by
    have hle0 : ∀ s : ℝ, φ s ≤ 0 := fun s ↦ sub_nonpos.mpr (hle_line s)
    by_contra hne; have hlt : φ t < 0 := lt_of_le_of_ne (hle0 t) hne
    have hcvx := hφ_conv.2 (mem_univ t) (mem_univ (-t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcvx
    rw [show (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * (-t) = 0 by ring, show φ 0 = 0 by simp [φ]] at hcvx
    linarith [hle0 (-t)]
  apply hno; refine ⟨WithLp.toLp 2 (x₁, f x₁), w, hw, fun t ↦ ⟨hline_U t, ?_⟩⟩
  change f x₁ + t * a = f (x₁ + t • v); have ht := hφ_zero t; dsimp [φ] at ht; linarith

private lemma euclideanHausdorffMeasure_frontier_closure_epigraphOn_halfSpace_eq_top {n : ℕ}
    (hn : 1 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    {v x₂ : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {c : ℝ} (hx₂U : x₂ ∈ U)
    (hx₂c : c < ⟪x₂, v⟫_ℝ) :
    μHE[n] (frontier (closure (epigraphOn U f)) ∩ {p | c < ⟪p.fst, v⟫_ℝ}) = ⊤ := by
  set V_f : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := closure (epigraphOn U f)
  have hVf_body := isClosedConvexBody_closure_epigraphOn hU_open ⟨x₂, hx₂U⟩ hf
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {v})ᗮ
  have hfinH : finrank ℝ H = n - 1 := finrank_orth_singleton hv
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₂U)
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall x₂ r ⊆ U := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  obtain ⟨zM, -, hzM⟩ := (isCompact_closedBall x₂ r).exists_isMaxOn ⟨x₂, mem_closedBall_self hr.le⟩
    ((hf.continuousOn hU_open).mono hcb_sub)
  let M : ℝ := f zM + 1; let D : Set H := ball (0 : H) r
  let D₁ : Set H := {u ∈ D | ∀ k : ℕ, x₂ + (u : EuclideanSpace ℝ (Fin n)) + (k : ℝ) • v ∈ U}
  let D₂ : Set H := D \ D₁
  have hD₁_meas : MeasurableSet D₁ := by
    rw [show D₁ = D ∩ ⋂ k : ℕ, {u : H | x₂ + (u : EuclideanSpace ℝ (Fin n)) + (k : ℝ) • v ∈ U}
      by ext u; simp [D₁]]
    exact measurableSet_ball.inter (MeasurableSet.iInter fun k ↦
      (hU_open.preimage ((continuous_const.add continuous_subtype_val).add
        continuous_const)).measurableSet)
  have hD₂_meas : MeasurableSet D₂ := measurableSet_ball.diff hD₁_meas
  have hpos_cases : 0 < volume D₁ ∨ 0 < volume D₂ := by
    by_contra hnone; push Not at hnone
    have hD_union : D = D₁ ∪ D₂ := by
      ext u; by_cases hu : u ∈ D₁
      · exact ⟨fun _ ↦ Or.inl hu, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
      · exact ⟨fun h ↦ Or.inr ⟨h, hu⟩, fun h ↦ h.elim (fun h1 ↦ False.elim (hu h1)) (fun h2 ↦ h2.1)⟩
    have hle : volume D ≤ volume D₁ + volume D₂ := hD_union ▸ measure_union_le D₁ D₂
    rw [nonpos_iff_eq_zero.mp hnone.1, nonpos_iff_eq_zero.mp hnone.2, add_zero] at hle
    exact not_lt_of_ge hle (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩)
  set F : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    frontier V_f ∩ {p | c < ⟪p.fst, v⟫_ℝ}
  have hfinrank_Hℝ : finrank ℝ (WithLp 2 (H × ℝ)) = n := by
    rw [(WithLp.linearEquiv 2 ℝ (H × ℝ)).finrank_eq, Module.finrank_prod, hfinH,
      Module.finrank_self]; omega
  rcases hpos_cases with hD₁_pos | hD₂_pos
  · let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → WithLp 2 (H × ℝ) := fun p ↦
      WithLp.toLp 2 (unitOrthProj hv (p.fst - x₂), ⟪p.fst - x₂, v⟫_ℝ)
    have hπ₁_lip : LipschitzWith 1 π₁ := LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq1 : ‖π₁ p₁ - π₁ p₂‖ ^ 2 =
          ‖unitOrthProj hv (p₁.fst - p₂.fst)‖ ^ 2 + ⟪p₁.fst - p₂.fst, v⟫_ℝ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖unitOrthProj hv (p₁.fst - x₂) - unitOrthProj hv (p₂.fst - x₂)‖ ^ 2 +
          ‖⟪p₁.fst - x₂, v⟫_ℝ - ⟪p₂.fst - x₂, v⟫_ℝ‖ ^ 2 = _
        rw [← unitOrthProj_sub, sub_sub_sub_cancel_right, ← inner_sub_left,
          sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs]
      have hsq_fst := norm_sq_unitOrthProj_add_inner hv (p₁.fst - p₂.fst)
      have hsq_p : ‖p₁.fst - p₂.fst‖ ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := by
        have h := WithLp.prod_norm_sq_eq_of_L2 (p₁ - p₂)
        change ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 at h
        linarith [sq_nonneg ‖p₁.snd - p₂.snd‖]
      nlinarith [norm_nonneg (π₁ p₁ - π₁ p₂), norm_nonneg (p₁ - p₂)]
    let S₁ : Set (WithLp 2 (H × ℝ)) := (WithLp.equiv 2 _) ⁻¹' (D₁ ×ˢ Set.Ici 0)
    have hS₁_sub : S₁ ⊆ π₁ '' F := by
      rintro q ⟨hqD₁, hqt⟩
      let u : H := q.fst; let t : ℝ := q.snd; have ht0 : 0 ≤ t := hqt
      let x := x₂ + (u : EuclideanSpace ℝ (Fin n)) + t • v
      have hx_U : x ∈ U := by
        let k : ℕ := Nat.ceil t + 1
        have htk : t < (k : ℝ) := by
          have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
          have h2 : (k : ℝ) = (Nat.ceil t : ℝ) + 1 := by simp [k]
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt ht0 htk
        have hcomb : (1 - t / (k : ℝ)) • (x₂ + (u : EuclideanSpace ℝ (Fin n))) +
            (t / (k : ℝ)) • ((x₂ + (u : EuclideanSpace ℝ (Fin n))) + (k : ℝ) • v) = x := by
          rw [smul_add (t / (k : ℝ)), smul_smul, div_mul_cancel₀ _ hk_pos.ne', sub_smul, one_smul]
          dsimp [x]; abel
        exact hcomb ▸ hU_conv (by simpa using hqD₁.2 0) (hqD₁.2 k)
          (sub_nonneg.mpr ((div_le_one hk_pos).mpr htk.le))
          (div_nonneg ht0 hk_pos.le) (sub_add_cancel 1 _)
      have hp_fr := mem_frontier_epigraphOn_at
        (fun _ hpU ↦ (closure_epigraphOn_inter_eq hU_open hf hpU).mp) hx_U
      have hx_inner : ⟪x, v⟫_ℝ = ⟪x₂, v⟫_ℝ + t := by
        dsimp [x]; rw [inner_add_left, inner_add_left,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2, add_zero,
          inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
      refine ⟨WithLp.toLp 2 (x, f x), ⟨hp_fr, by change c < ⟪x, v⟫_ℝ; linarith⟩, ?_⟩
      have hdiff : x - x₂ = (u : EuclideanSpace ℝ (Fin n)) + t • v := by dsimp [x]; abel
      have hinner_diff : ⟪x - x₂, v⟫_ℝ = t := by
        rw [hdiff, inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2,
          zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
      apply WithLp.ofLp_injective 2; refine Prod.ext ?_ hinner_diff
      change unitOrthProj hv (x - x₂) = u; rw [hdiff]; exact unitOrthProj_add_smul hv u t
    have hS₁_top : volume S₁ = ⊤ := by
      have hpre_eq := (WithLp.volume_preserving_toLp H ℝ).measure_preimage
        ((hD₁_meas.prod (measurableSet_Ici (a := (0 : ℝ)))).preimage
          (WithLp.prod_continuous_ofLp 2 H ℝ).measurable).nullMeasurableSet
      change volume (D₁ ×ˢ Set.Ici 0) = volume S₁ at hpre_eq
      rw [← hpre_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ici,
        ENNReal.mul_top hD₁_pos.ne']
    exact top_unique <| calc (⊤ : ENNReal) = volume S₁ := hS₁_top.symm
      _ = μHE[n] S₁ := by rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfinrank_Hℝ]
      _ ≤ μHE[n] (π₁ '' F) := measure_mono hS₁_sub
      _ ≤ μHE[n] F := by simpa using hπ₁_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n
  · let π₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → WithLp 2 (H × ℝ) := fun p ↦
      WithLp.toLp 2 (unitOrthProj hv (p.fst - x₂), p.snd)
    have hπ₂_lip : LipschitzWith 1 π₂ := LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      have hsq2 : ‖π₂ p₁ - π₂ p₂‖ ^ 2 =
          ‖unitOrthProj hv (p₁.fst - p₂.fst)‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖unitOrthProj hv (p₁.fst - x₂) - unitOrthProj hv (p₂.fst - x₂)‖ ^ 2 +
          ‖p₁.snd - p₂.snd‖ ^ 2 = _
        rw [← unitOrthProj_sub, sub_sub_sub_cancel_right]
      have hPH_le := pow_le_pow_left₀ (norm_nonneg _) (norm_unitOrthProj_le hv (p₁.fst - p₂.fst)) 2
      have hsq_p : ‖p₁ - p₂‖ ^ 2 = ‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 _
      nlinarith [norm_nonneg (π₂ p₁ - π₂ p₂), norm_nonneg (p₁ - p₂)]
    let S₂ : Set (WithLp 2 (H × ℝ)) := (WithLp.equiv 2 _) ⁻¹' (D₂ ×ˢ Set.Ioi M)
    have hS₂_sub : S₂ ⊆ π₂ '' F := by
      rintro q ⟨⟨hqD, hq_not_D₁⟩, hqy⟩
      let u : H := q.fst; let y : ℝ := q.snd
      have hxu_cb : x₂ + (u : EuclideanSpace ℝ (Fin n)) ∈ closedBall x₂ r := by
        rw [mem_closedBall, dist_self_add_left]; exact (mem_ball_zero_iff.mp hqD).le
      have hxu_U : x₂ + (u : EuclideanSpace ℝ (Fin n)) ∈ U := hcb_sub hxu_cb
      have hfy : f (x₂ + (u : EuclideanSpace ℝ (Fin n))) < y := by
        have h1 : f (x₂ + (u : EuclideanSpace ℝ (Fin n))) ≤ f zM := hzM hxu_cb
        change M < y at hqy; dsimp [M] at hqy; linarith
      obtain ⟨k, hk_out⟩ : ∃ k : ℕ, x₂ + (u : EuclideanSpace ℝ (Fin n)) + (k : ℝ) • v ∉ U := by
        by_contra hall; push Not at hall; exact hq_not_D₁ ⟨hqD, hall⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
        subst hk0; exact hk_out (by simpa using hxu_U)
      have hk1_out_cl : x₂ + (u : EuclideanSpace ℝ (Fin n)) + ((k : ℝ) + 1) • v ∉ closure U := by
        intro hcl; have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : 1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by field_simp [hden.ne']; ring
        have hcomb : (1 / ((k : ℝ) + 1)) • (x₂ + (u : EuclideanSpace ℝ (Fin n))) +
            ((k : ℝ) / ((k : ℝ) + 1)) •
              ((x₂ + (u : EuclideanSpace ℝ (Fin n))) + ((k : ℝ) + 1) • v) =
              x₂ + (u : EuclideanSpace ℝ (Fin n)) + (k : ℝ) • v := by
          rw [smul_add ((k : ℝ) / ((k : ℝ) + 1)), smul_smul, div_mul_cancel₀ _ hden.ne']
          calc _ = (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1)) •
                (x₂ + (u : EuclideanSpace ℝ (Fin n))) + (k : ℝ) • v := by rw [add_smul]; abel
            _ = _ := by rw [h1, one_smul]
        exact hk_out <| interior_subset <| hU_conv.openSegment_interior_closure_subset_interior
          (by rwa [hU_open.interior_eq] : x₂ + (u : EuclideanSpace ℝ (Fin n)) ∈ interior U) hcl
          ⟨1 / ((k : ℝ) + 1), (k : ℝ) / ((k : ℝ) + 1), div_pos zero_lt_one hden,
            div_pos (Nat.cast_pos.mpr hk_pos) hden, h1, hcomb⟩
      let T : Set ℝ := {s : ℝ | 0 ≤ s ∧
        WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s • v, y) ∈ V_f}
      have h0_int : WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)), y) ∈ interior V_f := by
        let W₀ : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := {p | p.fst ∈ U ∧ f p.fst < p.snd}
        have hW₀_sub : W₀ ⊆ V_f := fun _ hp ↦ subset_closure ⟨hp.1, hp.2.le⟩
        exact interior_maximal hW₀_sub
          (isOpen_fst_lt_snd_of_continuousOn hU_open
            ((hf.continuousOn hU_open).comp (WithLp.continuous_fst 2 _ ℝ).continuousOn
              fun _ h ↦ h) (WithLp.continuous_snd 2 _ ℝ).continuousOn)
          (show x₂ + (u : EuclideanSpace ℝ (Fin n)) ∈ U ∧
            f (x₂ + (u : EuclideanSpace ℝ (Fin n))) < y from ⟨hxu_U, hfy⟩)
      have hcl_sub : V_f ⊆ {p | p.fst ∈ closure U} := closure_minimal
        (fun (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) hp ↦ subset_closure hp.1)
        (isClosed_closure.preimage (WithLp.continuous_fst 2 _ ℝ))
      have hT_bdd : BddAbove T := ⟨(k : ℝ) + 1, fun s ⟨_, hsVf⟩ ↦ by
        by_contra hlt; push Not at hlt; have hs_pos : 0 < s := by linarith
        have hcomb :
            (1 - ((k : ℝ) + 1) / s) • WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)), y) +
            (((k : ℝ) + 1) / s) • WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s • v, y) =
              WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) + ((k : ℝ) + 1) • v, y) := by
          apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
          · change (1 - ((k : ℝ) + 1) / s) • (x₂ + (u : EuclideanSpace ℝ (Fin n))) +
              (((k : ℝ) + 1) / s) • ((x₂ + (u : EuclideanSpace ℝ (Fin n))) + s • v) =
              x₂ + (u : EuclideanSpace ℝ (Fin n)) + ((k : ℝ) + 1) • v
            rw [smul_add (((k : ℝ) + 1) / s), smul_smul, div_mul_cancel₀ _ hs_pos.ne',
              sub_smul, one_smul]; abel
          · change (1 - ((k : ℝ) + 1) / s) * y + (((k : ℝ) + 1) / s) * y = y; ring
        exact hk1_out_cl (hcl_sub (hcomb ▸ hVf_body.convex (interior_subset h0_int) hsVf
          (sub_nonneg.mpr ((div_le_one hs_pos).mpr hlt.le))
          (div_nonneg (by positivity) hs_pos.le) (sub_add_cancel 1 _)))⟩
      let s0 : ℝ := sSup T
      have hsT : s0 ∈ T :=
        (isClosed_Ici.inter (hVf_body.isClosed.preimage (by fun_prop))).csSup_mem
          ⟨0, le_rfl, by simpa using interior_subset h0_int⟩ hT_bdd
      let p0 := WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v, y)
      have hp0_fr : p0 ∈ frontier V_f := ⟨subset_closure hsT.2, fun hp0_int ↦ by
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp0_int)
        have hmem' : s0 + ρ / 2 ∈ T := ⟨by linarith [hsT.1], hball <| by
          rw [mem_ball, dist_eq_norm]
          have hsq : ‖WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) + (s0 + ρ / 2) • v, y) -
              p0‖ ^ 2 = (ρ / 2) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖(x₂ + (u : EuclideanSpace ℝ (Fin n)) + (s0 + ρ / 2) • v) -
                (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v)‖ ^ 2 + ‖y - y‖ ^ 2 = _
            rw [show (x₂ + (u : EuclideanSpace ℝ (Fin n)) + (s0 + ρ / 2) • v) -
                (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v) = (ρ / 2) • v by
                  rw [add_smul]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ), hv, mul_one,
              sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
          nlinarith [norm_nonneg (WithLp.toLp 2 (x₂ + (u : EuclideanSpace ℝ (Fin n)) +
            (s0 + ρ / 2) • v, y) - p0)]⟩
        linarith [le_csSup hT_bdd hmem']⟩
      have hp0_inner : ⟪p0.fst, v⟫_ℝ = ⟪x₂, v⟫_ℝ + s0 := by
        change ⟪x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v, v⟫_ℝ = _
        rw [inner_add_left, inner_add_left,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2, add_zero,
          inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
      refine ⟨p0, ⟨hp0_fr, by change c < ⟪p0.fst, v⟫_ℝ; rw [hp0_inner]; linarith [hsT.1]⟩, ?_⟩
      apply WithLp.ofLp_injective 2; refine Prod.ext ?_ rfl
      change unitOrthProj hv (x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v - x₂) = u
      rw [show x₂ + (u : EuclideanSpace ℝ (Fin n)) + s0 • v - x₂ =
        (u : EuclideanSpace ℝ (Fin n)) + s0 • v by abel]
      exact unitOrthProj_add_smul hv u s0
    have hS₂_top : volume S₂ = ⊤ := by
      have hpre_eq := (WithLp.volume_preserving_toLp H ℝ).measure_preimage
        ((hD₂_meas.prod (measurableSet_Ioi (a := M))).preimage
          (WithLp.prod_continuous_ofLp 2 H ℝ).measurable).nullMeasurableSet
      change volume (D₂ ×ˢ Set.Ioi M) = volume S₂ at hpre_eq
      rw [← hpre_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi,
        ENNReal.mul_top hD₂_pos.ne']
    exact top_unique <| calc (⊤ : ENNReal) = volume S₂ := hS₂_top.symm
      _ = μHE[n] S₂ := by rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hfinrank_Hℝ]
      _ ≤ μHE[n] (π₂ '' F) := measure_mono hS₂_sub
      _ ≤ μHE[n] F := by simpa using hπ₂_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n

/-- If `U ⊆ ℝⁿ` is open and convex, `f : ℝⁿ → ℝ` is convex on `U`, and the graph of `f` over `U`
contains no line in `ℝ^{n+1}`, then for every `ε > 0` there exists `g` convex on `U` with
`IsC11LocOn U g`, `∀ x ∈ U, f x ≤ g x`, and `volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε`. -/
theorem exists_convex_isC11LocOn_ge_and_volume_lt_of_not_containsLine_graphOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    (hno : ¬ ContainsLine (graphOn U f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ U g ∧ IsC11LocOn U g ∧ (∀ x ∈ U, f x ≤ g x) ∧
      volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · refine ⟨f, hf, ⟨isOpen_empty, contDiffOn_empty, fun _ h ↦ False.elim h⟩,
      fun _ h ↦ False.elim h, ?_⟩
    simp [ENNReal.ofReal_pos.mpr hε]
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ ↦ f 0, convexOn_const (f 0) hU_conv,
      ⟨hU_open, contDiffOn_const, fun x hx ↦ ?_⟩,
      fun x _ ↦ by rw [Subsingleton.elim x 0], ?_⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open x hx
      exact ⟨r, hr, hsub, 0, LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        rw [Subsingleton.elim u v]; simp⟩
    · have hempty : {x ∈ U | f x ≠ f 0} = ∅ := by ext x; simp [Subsingleton.elim x 0]
      rw [hempty, measure_empty]; exact ENNReal.ofReal_pos.mpr hε
  have hn1 : 1 ≤ n := by omega
  set V_f : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := closure (epigraphOn U f)
  have hVf_body := isClosedConvexBody_closure_epigraphOn hU_open hU_ne hf
  have hVf_no := not_containsLine_closure_epigraphOn hU_open hU_conv hU_ne hf hno
  let e := prodRealEquivEuclidean n
  obtain ⟨W', hW'_body, hW'_sub, hW'_c11, hW'_meas⟩ :=
    exists_closedConvexBody_c11_subset_symmDiff_lt (Nat.succ_pos n)
      (isClosedConvexBody_linearIsometryEquiv e hVf_body)
      (fun h ↦ hVf_no ((containsLine_linearIsometryEquiv_iff e).mp h)) hε
  let W : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := e.symm '' W'
  have hW_body : IsClosedConvexBody W := isClosedConvexBody_linearIsometryEquiv e.symm hW'_body
  have hW_sub : W ⊆ V_f := fun p ⟨q, hqW', hqp⟩ ↦ by
    rcases hW'_sub hqW' with ⟨r, hrVf, hreq⟩; simpa [← hqp, ← hreq] using hrVf
  have hW_fr_eq : frontier W = e.symm '' frontier W' :=
    (e.symm.toHomeomorph.image_frontier W').symm
  have hW_c11 : HasC11LocGraph (frontier W) :=
    hW_fr_eq ▸ hasC11LocGraph_linearIsometryEquiv e.symm hW'_c11
  have hfr_sdiff_lt : μHE[n] (frontier V_f \ frontier W) < ENNReal.ofReal ε := by
    have hVf_fr_eq : frontier (e '' V_f) = e '' frontier V_f :=
      (e.toHomeomorph.image_frontier V_f).symm
    have himg : e '' (frontier V_f \ frontier W) ⊆
        symmDiff (frontier (e '' V_f)) (frontier W') := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      left; refine ⟨hVf_fr_eq ▸ ⟨p, hp1, rfl⟩, fun hpW' ↦ hp2 ?_⟩
      rw [hW_fr_eq]; exact ⟨e p, hpW', e.symm_apply_apply p⟩
    calc μHE[n] (frontier V_f \ frontier W)
        = μHE[n] (e '' (frontier V_f \ frontier W)) :=
            (e.isometry.euclideanHausdorffMeasure_image _).symm
      _ ≤ μHE[n] (symmDiff (frontier (e '' V_f)) (frontier W')) := measure_mono himg
      _ < ENNReal.ofReal ε := hW'_meas
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | ∃ y : ℝ, WithLp.toLp 2 (x, y) ∈ W}
  have hA_conv : Convex ℝ A := by
    rintro x₁ ⟨hx₁U, y₁, hy₁⟩ x₂ ⟨hx₂U, y₂, hy₂⟩ a b ha hb hab
    refine ⟨hU_conv hx₁U hx₂U ha hb hab, a * y₁ + b * y₂, ?_⟩
    have heq : WithLp.toLp 2 (a • x₁ + b • x₂, a * y₁ + b * y₂) =
        a • WithLp.toLp 2 (x₁, y₁) + b • WithLp.toLp 2 (x₂, y₂) :=
      (WithLp.ext_iff 2).mpr (Prod.ext rfl rfl)
    exact heq ▸ hW_body.convex hy₁ hy₂ ha hb hab
  have hcl_sub : V_f ⊆ {p | p.fst ∈ closure U} := closure_minimal
    (fun (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) hp ↦ subset_closure hp.1)
    (isClosed_closure.preimage (WithLp.continuous_fst 2 _ ℝ))
  have hball_fst_U : ∀ {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} {ρ : ℝ},
      0 < ρ → ball p ρ ⊆ W → ball p.fst ρ ⊆ U := fun {p ρ} _ hball ↦ by
    have hsub_cl : ball p.fst ρ ⊆ closure U := fun x hx ↦ hcl_sub <| hW_sub <| hball <| by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hsq : ‖WithLp.toLp 2 (x, p.snd) - p‖ ^ 2 = ‖x - p.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (x, p.snd) - p), norm_nonneg (x - p.fst)]
    have hsub_int : ball p.fst ρ ⊆ interior (closure U) := interior_maximal hsub_cl isOpen_ball
    rwa [hU_conv.interior_closure_eq_interior_of_nonempty_interior
      (by rwa [hU_open.interior_eq]), hU_open.interior_eq] at hsub_int
  have hA_int_ne : (interior A).Nonempty := by
    obtain ⟨p₁, hp₁⟩ := hW_body.nonempty_interior
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₁)
    have hsub_A : ball p₁.fst ρ ⊆ A := fun x hx ↦ ⟨hball_fst_U hρ hball hx, p₁.snd, hball <| by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hsq : ‖WithLp.toLp 2 (x, p₁.snd) - p₁‖ ^ 2 = ‖x - p₁.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (x, p₁.snd) - p₁), norm_nonneg (x - p₁.fst)]⟩
    exact ⟨p₁.fst, interior_maximal hsub_A isOpen_ball (mem_ball_self hρ)⟩
  have hA_eq_U : ∀ x ∈ U, ∃ y : ℝ, WithLp.toLp 2 (x, y) ∈ W := by
    intro x₀ hx₀U; by_contra hx₀A
    obtain ⟨ℓ, hℓ_lt⟩ := geometric_hahn_banach_open_point hA_conv.interior isOpen_interior
      (fun h ↦ hx₀A (interior_subset h).2)
    let v₀ : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm ℓ
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      obtain ⟨z₀, hz₀⟩ := hA_int_ne
      have hℓ0 : ℓ = 0 := by
        simpa [v₀] using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) h0
      have := hℓ_lt z₀ hz₀; simp [hℓ0] at this
    let v : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
    let c : ℝ := ⟪x₀, v⟫_ℝ
    have hA_le_c : ∀ x ∈ A, ⟪x, v⟫_ℝ ≤ c := fun x hxA ↦ by
      have hℓ_le := closure_minimal (fun z hz ↦ (hℓ_lt z hz).le)
        (isClosed_le ℓ.continuous continuous_const)
        (hA_conv.closure_interior_eq_closure_of_nonempty_interior hA_int_ne ▸ subset_closure hxA)
      have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, v⟫_ℝ = ‖v₀‖⁻¹ * ℓ z := fun z ↦ by
        rw [show v = ‖v₀‖⁻¹ • v₀ from rfl, inner_smul_right, real_inner_comm]; simp [v₀]
      rw [hinner_eq x, show c = ⟪x₀, v⟫_ℝ from rfl, hinner_eq x₀]
      exact mul_le_mul_of_nonneg_left hℓ_le (inv_nonneg.mpr (norm_nonneg v₀))
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀U)
    let x₂ : EuclideanSpace ℝ (Fin n) := x₀ + (r' / 2) • v
    have hx₂U : x₂ ∈ U := hball' <| by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr'), hv_norm, mul_one]; exact half_lt_self hr'
    have hx₂c : c < ⟪x₂, v⟫_ℝ := by
      have h1 : ⟪x₂, v⟫_ℝ = c + r' / 2 := by
        dsimp [x₂, c]; rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]
        simp
      linarith [half_pos hr']
    have htop := euclideanHausdorffMeasure_frontier_closure_epigraphOn_halfSpace_eq_top hn1
      hU_open hU_conv hf hv_norm hx₂U hx₂c
    obtain ⟨p, hp_frVf, hp_c, hp_frW⟩ :
        ∃ p, p ∈ frontier V_f ∧ c < ⟪p.fst, v⟫_ℝ ∧ p ∈ frontier W := by
      by_contra hnone; push Not at hnone
      have hle := (measure_mono (show frontier V_f ∩ {p | c < ⟪p.fst, v⟫_ℝ} ⊆
        frontier V_f \ frontier W from fun p ⟨hp1, hp2⟩ ↦ ⟨hp1, hnone p hp1 hp2⟩)).trans_lt
        (hfr_sdiff_lt.trans ENNReal.ofReal_lt_top)
      rw [htop] at hle; exact lt_irrefl ⊤ hle
    obtain ⟨p₁, hp₁_int⟩ := hW_body.nonempty_interior
    obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₁_int)
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) * ⟪p₁.fst, v⟫_ℝ + t * ⟪p.fst, v⟫_ℝ) (𝓝[<] (1 : ℝ))
        (𝓝 ⟪p.fst, v⟫_ℝ) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) * ⟪p₁.fst, v⟫_ℝ + t * ⟪p.fst, v⟫_ℝ) := by
        fun_prop
      have h1 : Tendsto (fun t : ℝ ↦ (1 - t) * ⟪p₁.fst, v⟫_ℝ + t * ⟪p.fst, v⟫_ℝ) (𝓝 (1 : ℝ))
          (𝓝 ((1 - 1) * ⟪p₁.fst, v⟫_ℝ + 1 * ⟪p.fst, v⟫_ℝ)) := hcont.continuousAt.tendsto
      simpa using h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    obtain ⟨t_, ht_gt, ht_Ioo⟩ := ((htend.eventually (Ioi_mem_nhds hp_c)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    let q_comb : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := (1 - t_) • p₁ + t_ • p
    have hq_W : q_comb ∈ W := hW_body.convex (interior_subset hp₁_int)
      (hW_body.frontier_eq_diff_interior ▸ hp_frW).1
      (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (sub_add_cancel 1 t_)
    have hq_U : q_comb.fst ∈ U := interior_subset <|
      hU_conv.openSegment_interior_closure_subset_interior
        (by rw [hU_open.interior_eq]; exact hball_fst_U hρ₁ hball₁ (mem_ball_self hρ₁))
        (hcl_sub (hVf_body.frontier_eq_diff_interior ▸ hp_frVf).1)
        ⟨1 - t_, t_, sub_pos.mpr ht_Ioo.2, ht_Ioo.1, sub_add_cancel 1 t_, rfl⟩
    have hq_inner : ⟪q_comb.fst, v⟫_ℝ = (1 - t_) * ⟪p₁.fst, v⟫_ℝ + t_ * ⟪p.fst, v⟫_ℝ := by
      change ⟪(1 - t_) • p₁.fst + t_ • p.fst, v⟫_ℝ = _
      rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
    have hle := hA_le_c q_comb.fst ⟨hq_U, q_comb.snd, hq_W⟩
    have hgt : c < (1 - t_) * ⟪p₁.fst, v⟫_ℝ + t_ * ⟪p.fst, v⟫_ℝ := ht_gt
    linarith
  have hbdd : ∀ x ∈ U, BddBelow {y : ℝ | WithLp.toLp 2 (x, y) ∈ W} := fun x hxU ↦
    ⟨f x, fun y hy ↦ (closure_epigraphOn_inter_eq hU_open hf
      (p := WithLp.toLp 2 (x, y)) hxU).mp (hW_sub hy)⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sInf {y : ℝ | WithLp.toLp 2 (x, y) ∈ W}
  have ⟨hg_conv, hg_c11⟩ :=
    isC11LocOn_inf_epigraph_of_hasC11LocGraph hW_body hW_c11 hU_open hU_conv hA_eq_U hbdd
      (fun _ _ ↦ rfl)
  have hfg_le : ∀ x ∈ U, f x ≤ g x := fun x hxU ↦
    le_csInf (hA_eq_U x hxU) fun y hy ↦ (closure_epigraphOn_inter_eq hU_open hf
      (p := WithLp.toLp 2 (x, y)) hxU).mp (hW_sub hy)
  let π : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.fst
  have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hle : ‖(p - q).fst‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(p - q).snd‖]
    change ‖(p - q).fst‖ ≤ ‖p - q‖; nlinarith [norm_nonneg (p - q).fst, norm_nonneg (p - q)]
  have hsub_img : {x ∈ U | f x ≠ g x} ⊆ π '' (frontier V_f \ frontier W) := by
    intro x ⟨hxU, hxne⟩
    have hx_lt := lt_of_le_of_ne (hfg_le x hxU) hxne
    have hp_frVf := mem_frontier_epigraphOn_at
      (fun _ hpU ↦ (closure_epigraphOn_inter_eq hU_open hf hpU).mp) hxU
    have hp_not_frW : WithLp.toLp 2 (x, f x) ∉ frontier W := fun hp_fr ↦ by
      have hg_le : g x ≤ f x := csInf_le (hbdd x hxU) (hW_body.frontier_eq_diff_interior ▸ hp_fr).1
      linarith
    exact ⟨WithLp.toLp 2 (x, f x), ⟨hp_frVf, hp_not_frW⟩, rfl⟩
  have hvol_lt : volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε := calc
    volume {x ∈ U | f x ≠ g x}
        = μHE[n] {x ∈ U | f x ≠ g x} := by rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      _ ≤ μHE[n] (π '' (frontier V_f \ frontier W)) := measure_mono hsub_img
      _ ≤ μHE[n] (frontier V_f \ frontier W) := by
          simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n
      _ < ENNReal.ofReal ε := hfr_sdiff_lt
  exact ⟨g, hg_conv, hg_c11, hfg_le, hvol_lt⟩

/-- Let `U ⊆ ℝⁿ` be open and convex and `f : ℝⁿ → ℝ` be convex on `U` with `¬ IsC11LocOn U f`.
Then `f` admits global $C^{1,1}_{\mathrm{loc}}(U)$ Lusin approximations by convex functions if and
only if the graph of `f` over `U` contains no line in `ℝ^{n+1}`. -/
theorem forall_exists_isC11LocOn_volume_inter_lt_iff_not_containsLine_graphOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    (hf_not_c11 : ¬ IsC11LocOn U f) :
    (∀ ε > 0, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ U g ∧ IsC11LocOn U g ∧
      volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε) ↔
    ¬ ContainsLine (graphOn U f) := by
  constructor
  · intro happrox hline
    obtain ⟨g, hg_conv, hg_c11, hg_vol⟩ := happrox 1 zero_lt_one
    exact hf_not_c11 (hg_c11.congr (eqOn_of_containsLine_graphOn_of_volume_lt_top hU_open hU_conv
      hf hg_conv hline (hg_vol.trans ENNReal.ofReal_lt_top)).symm)
  · intro hno ε hε
    obtain ⟨g, hg_conv, hg_c11, -, hg_vol⟩ :=
      exists_convex_isC11LocOn_ge_and_volume_lt_of_not_containsLine_graphOn
        hU_open hU_conv hf hno hε
    exact ⟨g, hg_conv, hg_c11, hg_vol⟩

end ArbitraryOpenConvexDomain

end Papers.arxiv_2303_06265
