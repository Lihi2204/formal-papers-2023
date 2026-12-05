module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v1 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2303_06265.Defs

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Inner Parallel Bodies, McMullen's Lemma, and Quadratic Upper Support (`arXiv:2303.06265v1`)

This module formalizes the first part of Section 3 of Daniel Azagra, Anthony Cappello, and
Piotr Hajłasz, *A geometric approach to second-order differentiability of convex functions*
(`arXiv:2303.06265v1`): convexity and compactness of inner parallel bodies `K_r` and rolling-ball
unions `K(r)`, boundary metric-projection surjectivity and Hausdorff-measure bounds, McMullen's
boundary approximation lemma `μHE[n - 1] (∂K \ ∂K(r)) → 0`, quadratic first-order differentiability
from a $C^{1,1}$ upper touching function, and the Rademacher-free proof of almost-everywhere
differentiability with $O(\|y - x\|^2)$ first-order remainder for convex functions on
$\mathbb{R}^n$.

## Main declarations

- **Inner parallel bodies and rolling-ball unions**:
  `Papers.arxiv_2303_06265.convex_innerParallelBody`,
  `Papers.arxiv_2303_06265.ballUnionBody_eq_innerParallelBody_add_closedBall`,
  `Papers.arxiv_2303_06265.convex_ballUnionBody`,
  `Papers.arxiv_2303_06265.isCompact_ballUnionBody`,
  `Papers.arxiv_2303_06265.isConvexBody_ballUnionBody_of_closedBall_subset`,
  `Papers.arxiv_2303_06265.isConvexBody_innerParallelBody_of_closedBall_subset`,
  `Papers.arxiv_2303_06265.ballUnionBody_idempotent`,
  `Papers.arxiv_2303_06265.ballUnionBody_vadd`.
- **Boundary projection and Hausdorff-measure bounds**:
  `Papers.arxiv_2303_06265.metricProj_frontier_inter_frontier_ballUnionBody`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_innerParallelBody_le_of_finrank`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_innerParallelBody_le`,
  `Papers.arxiv_2303_06265.metricProj_frontier_eq_frontier`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_lt_top_of_isConvexBody`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_lt_top`.
- **McMullen's lemma**:
  `Papers.arxiv_2303_06265.tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody_finrank`
  and `Papers.arxiv_2303_06265.tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody`.
- **Quadratic touching regularity and a.e. differentiability**:
  `Papers.arxiv_2303_06265.differentiableAt_and_isBigO_of_le_isC11LocOn`,
  `Papers.arxiv_2303_06265.differentiableAt_and_isBigO_of_le_isC11On`,
  `Papers.arxiv_2303_06265.ae_differentiableAt_and_isBigO_of_convexOn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v1`), Section 3
(`\label{S3}`, lines 372–501):
- Lemma `\label{T18}`: `Papers.arxiv_2303_06265.convex_innerParallelBody`, plus rolling-ball
  union properties (`Papers.arxiv_2303_06265.convex_ballUnionBody`,
  `Papers.arxiv_2303_06265.isCompact_ballUnionBody`,
  `Papers.arxiv_2303_06265.isConvexBody_ballUnionBody_of_closedBall_subset`,
  `Papers.arxiv_2303_06265.isConvexBody_innerParallelBody_of_closedBall_subset`,
  `Papers.arxiv_2303_06265.ballUnionBody_idempotent`).
- Lemma `\label{T5}` and equations `\eqref{eq7}`, `\eqref{eq2}`:
  `Papers.arxiv_2303_06265.metricProj_frontier_inter_frontier_ballUnionBody`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_innerParallelBody_le_of_finrank`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_innerParallelBody_le`.
- Lemma `\label{T6}` (McMullen's lemma):
  `Papers.arxiv_2303_06265.metricProj_frontier_eq_frontier`,
  `Papers.arxiv_2303_06265.euclideanHausdorffMeasure_frontier_lt_top`,
  `Papers.arxiv_2303_06265.tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody_finrank`
  and `Papers.arxiv_2303_06265.tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody`,
  plus the geometric touching-ball remark
  (`Papers.arxiv_2303_06265.ae_frontier_exists_closedBall_subset`).
- Lemma `\label{T19}` and equation `\eqref{eq10}`:
  `Papers.arxiv_2303_06265.differentiableAt_and_isBigO_of_le_isC11LocOn`,
  `Papers.arxiv_2303_06265.differentiableAt_and_isBigO_of_le_isC11On`.
- Corollary `\label{T4}` and equation `\eqref{eq4}`:
  `Papers.arxiv_2303_06265.ae_differentiableAt_and_isBigO_of_convexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter MeasureTheory Metric Module Set Topology
open Optimization (metricProj)
open scoped Asymptotics ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Inner Parallel Bodies and Rolling-Ball Unions (Lemma `T18`) -/

section InnerParallelBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Translating a set `K` commutes with taking the rolling-ball union `ballUnionBody K r`. -/
theorem ballUnionBody_vadd (K : Set E) (v : E) (r : ℝ) :
    ballUnionBody (v +ᵥ K) r = v +ᵥ ballUnionBody K r := by
  ext y
  simp only [mem_ballUnionBody_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨x, hsub, hyx⟩
    refine ⟨-v + x, ?_, ?_⟩
    · intro w hw
      have hvw : v + w ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, show v + w - x = w - (-v + x) by abel]
        simpa only [mem_closedBall, dist_eq_norm] using hw
      simpa only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] using hsub hvw
    · rw [mem_closedBall, dist_eq_norm, show -v + y - (-v + x) = y - x by abel]
      simpa only [mem_closedBall, dist_eq_norm] using hyx
  · rintro ⟨x, hsub, hyx⟩
    refine ⟨v + x, ?_, ?_⟩
    · intro w hw
      have hvw : -v + w ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, show -v + w - x = w - (v + x) by abel]
        simpa only [mem_closedBall, dist_eq_norm] using hw
      exact ⟨-v + w, hsub hvw, by simp⟩
    · rw [mem_closedBall, dist_eq_norm, show y - (v + x) = -v + y - x by abel]
      simpa only [mem_closedBall, dist_eq_norm] using hyx

/-- The rolling-ball union operator `K ↦ ballUnionBody K r` is idempotent. -/
theorem ballUnionBody_idempotent (K : Set E) (r : ℝ) :
    ballUnionBody (ballUnionBody K r) r = ballUnionBody K r := by
  refine Subset.antisymm (ballUnionBody_subset (ballUnionBody K r) r) fun y hy ↦ ?_
  rcases mem_ballUnionBody_iff.mp hy with ⟨x, hsub, hyx⟩
  exact mem_ballUnionBody_iff.mpr ⟨x, closedBall_subset_ballUnionBody hsub, hyx⟩

private lemma frontier_vadd_eq {K : Set E} (v : E) :
    frontier (v +ᵥ K) = v +ᵥ frontier K := by
  have hcoe : (⇑(Homeomorph.addLeft v) : E → E) = (v +ᵥ ·) := funext fun _ ↦ rfl
  rw [← image_vadd, ← image_vadd, ← hcoe]
  exact ((Homeomorph.addLeft v).image_frontier K).symm

variable [NormedSpace ℝ E]

private lemma closedBall_combo_subset {K : Set E} (hK : Convex ℝ K) {x y : E} {r a b : ℝ}
    (hx : closedBall x r ⊆ K) (hy : closedBall y r ⊆ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : closedBall (a • x + b • y) r ⊆ K := by
  intro w hw
  let u : E := w - (a • x + b • y)
  have hu : ‖u‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have hxu : x + u ∈ K := hx (by simpa [mem_closedBall, dist_eq_norm] using hu)
  have hyu : y + u ∈ K := hy (by simpa [mem_closedBall, dist_eq_norm] using hu)
  have hcomb : a • (x + u) + b • (y + u) = w := by
    calc
      a • (x + u) + b • (y + u) = (a • x + b • y) + (a + b) • u := by
        rw [smul_add, smul_add, add_smul]; abel
      _ = (a • x + b • y) + u := by rw [hab, one_smul]
      _ = w := add_sub_cancel _ _
  exact hcomb ▸ hK hxu hyu ha hb hab

/-- For a closed convex body `K` in a real normed space and `r > 0`, the inner parallel body
`innerParallelBody K r` is convex. -/
theorem convex_innerParallelBody {K : Set E} (hK : IsClosedConvexBody K) {r : ℝ} (hr : 0 < r) :
    Convex ℝ (innerParallelBody K r) := by
  rcases (frontier K).eq_empty_or_nonempty with hfr | hfr
  · have hemp : innerParallelBody K r = ∅ := by
      ext x; simp [mem_innerParallelBody_iff, hfr, not_le.mpr hr]
    exact hemp ▸ convex_empty
  · intro x hx y hy a b ha hb hab
    rw [mem_innerParallelBody_iff_closedBall_subset hK hfr hr] at hx hy ⊢
    exact closedBall_combo_subset hK.convex hx hy ha hb hab

/-- For a closed convex body `K` with nonempty frontier and `r > 0`, the rolling-ball union
`ballUnionBody K r` equals the Minkowski sum `innerParallelBody K r + closedBall 0 r`. -/
theorem ballUnionBody_eq_innerParallelBody_add_closedBall {K : Set E} (hK : IsClosedConvexBody K)
    (hfr : (frontier K).Nonempty) {r : ℝ} (hr : 0 < r) :
    ballUnionBody K r = innerParallelBody K r + closedBall (0 : E) r := by
  rw [ballUnionBody_eq_biUnion_innerParallelBody hK hfr hr]
  ext y
  simp only [mem_iUnion, Set.mem_add, mem_closedBall, dist_eq_norm, exists_prop, sub_zero]
  exact ⟨fun ⟨x, hx, hyx⟩ ↦ ⟨x, hx, y - x, hyx, add_sub_cancel x y⟩,
    fun ⟨x, hx, u, hu, h⟩ ↦ ⟨x, hx, by simpa [← h] using hu⟩⟩

/-- The rolling-ball union `ballUnionBody K r` of a convex set `K` in a real normed space is
convex for every radius `r`. -/
theorem convex_ballUnionBody {K : Set E} (hK : Convex ℝ K) (r : ℝ) :
    Convex ℝ (ballUnionBody K r) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases mem_ballUnionBody_iff.mp hy₁ with ⟨x₁, hsub₁, hy₁x⟩
  rcases mem_ballUnionBody_iff.mp hy₂ with ⟨x₂, hsub₂, hy₂x⟩
  refine mem_ballUnionBody_iff.mpr
    ⟨a • x₁ + b • x₂, closedBall_combo_subset hK hsub₁ hsub₂ ha hb hab, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy₁x hy₂x ⊢
  have hsub : a • y₁ + b • y₂ - (a • x₁ + b • x₂) = a • (y₁ - x₁) + b • (y₂ - x₂) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc
    ‖a • (y₁ - x₁) + b • (y₂ - x₂)‖ ≤ ‖a • (y₁ - x₁)‖ + ‖b • (y₂ - x₂)‖ := norm_add_le _ _
    _ = a * ‖y₁ - x₁‖ + b * ‖y₂ - x₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hy₁x ha)
      (mul_le_mul_of_nonneg_left hy₂x hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The rolling-ball union `ballUnionBody K r` of a compact convex body `K` is compact for every
`r > 0`. -/
theorem isCompact_ballUnionBody {K : Set E} (hK : IsConvexBody K) {r : ℝ} (hr : 0 < r) :
    IsCompact (ballUnionBody K r) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact (Set.subsingleton_of_subsingleton (s := ballUnionBody K r)).isCompact
  · have hfr : (frontier K).Nonempty := IsConvexBody.frontier_nonempty hK
    rw [ballUnionBody_eq_innerParallelBody_add_closedBall
      (IsConvexBody.isClosedConvexBody hK) hfr hr]
    rcases (innerParallelBody K r).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Set.empty_add]
      exact isCompact_empty
    · have hKr_comp : IsCompact (innerParallelBody K r) :=
        hK.isCompact.of_isClosed_subset (isClosed_innerParallelBody hK.isClosed r)
          (innerParallelBody_subset K r)
      have hball_x₀ : closedBall x₀ r ⊆ K :=
        (mem_innerParallelBody_iff_closedBall_subset
          (IsConvexBody.isClosedConvexBody hK) hfr hr).mp hx₀
      have hball_x₀_comp : IsCompact (closedBall x₀ r) :=
        hK.isCompact.of_isClosed_subset isClosed_closedBall hball_x₀
      have hball0_eq : closedBall (0 : E) r = (fun z ↦ z - x₀) '' closedBall x₀ r := by
        ext z
        simp only [mem_closedBall, dist_eq_norm, sub_zero, mem_image]
        exact ⟨fun hz ↦ ⟨z + x₀, by simpa using hz, add_sub_cancel_right z x₀⟩,
          fun ⟨w, hw, hzw⟩ ↦ by simpa [← hzw] using hw⟩
      have hball0_comp : IsCompact (closedBall (0 : E) r) :=
        hball0_eq ▸ hball_x₀_comp.image (continuous_id.sub continuous_const)
      exact hKr_comp.add hball0_comp

/-- If a convex body `K` contains a closed ball of radius `r₀` and `0 < r ≤ r₀`, then the
rolling-ball union `ballUnionBody K r` is a convex body. -/
theorem isConvexBody_ballUnionBody_of_closedBall_subset {K : Set E} (hK : IsConvexBody K)
    {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀) (hc : ∃ c : E, closedBall c r₀ ⊆ K) :
    IsConvexBody (ballUnionBody K r) := by
  refine ⟨convex_ballUnionBody hK.convex r, isCompact_ballUnionBody hK hr, ?_⟩
  rcases hc with ⟨c, hc⟩
  have hsub : closedBall c r ⊆ ballUnionBody K r :=
    closedBall_subset_ballUnionBody ((closedBall_subset_closedBall hrr₀).trans hc)
  exact ⟨c, interior_maximal (ball_subset_closedBall.trans hsub) isOpen_ball (mem_ball_self hr)⟩

/-- If a convex body `K` in a nontrivial real normed space contains a closed ball of radius `r₀`
and `0 < r < r₀`, then the inner parallel body `innerParallelBody K r` is a convex body. -/
theorem isConvexBody_innerParallelBody_of_closedBall_subset [Nontrivial E] {K : Set E}
    (hK : IsConvexBody K) {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hc : ∃ c : E, closedBall c r₀ ⊆ K) :
    IsConvexBody (innerParallelBody K r) := by
  have hfr : (frontier K).Nonempty := IsConvexBody.frontier_nonempty hK
  refine ⟨convex_innerParallelBody (IsConvexBody.isClosedConvexBody hK) hr,
    hK.isCompact.of_isClosed_subset (isClosed_innerParallelBody hK.isClosed r)
      (innerParallelBody_subset K r), ?_⟩
  rcases hc with ⟨c, hc⟩
  have hball_sub : ball c (r₀ - r) ⊆ innerParallelBody K r := by
    intro z hz
    rw [mem_innerParallelBody_iff_closedBall_subset (IsConvexBody.isClosedConvexBody hK) hfr hr]
    intro w hw
    apply hc
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hz
    linarith [dist_triangle w z c]
  exact ⟨c, interior_maximal hball_sub isOpen_ball (mem_ball_self (sub_pos.mpr hrr₀))⟩

private lemma frontier_smul_eq {K : Set E} {c : ℝ} (hc : c ≠ 0) :
    frontier (c • K) = c • frontier K := by
  have hcoe : (⇑(Homeomorph.smulOfNeZero c hc) : E → E) = (c • ·) := funext fun _ ↦ rfl
  rw [← image_smul, ← image_smul, ← hcoe]
  exact ((Homeomorph.smulOfNeZero c hc).image_frontier K).symm

end InnerParallelBasic

/-! ### 2. Boundary Metric Projection and Lemma `T5` -/

section LemmaT5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a compact convex body `K` in a nontrivial real Hilbert space containing a closed ball of
radius `r₀` and `0 < r < r₀`, the metric projection onto `innerParallelBody K r` maps
`frontier K ∩ frontier (ballUnionBody K r)` onto `frontier (innerParallelBody K r)`. -/
theorem metricProj_frontier_inter_frontier_ballUnionBody [CompleteSpace E] [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hc : ∃ c : E, closedBall c r₀ ⊆ K) :
    metricProj (innerParallelBody K r) '' (frontier K ∩ frontier (ballUnionBody K r)) =
      frontier (innerParallelBody K r) := by
  have hfr : (frontier K).Nonempty := IsConvexBody.frontier_nonempty hK
  have hKr : IsConvexBody (innerParallelBody K r) :=
    isConvexBody_innerParallelBody_of_closedBall_subset hK hr hrr₀ hc
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hxK, _⟩, rfl⟩
    have hx_not : x ∉ innerParallelBody K r := by
      intro hxKr
      have hdist0 : Metric.infDist x (frontier K) = 0 := Metric.infDist_zero_of_mem hxK
      linarith [hxKr.2]
    exact metricProj_mem_frontier_of_notMem hKr.nonempty hKr.isClosed hKr.convex hx_not
  · intro z hz
    have hzKr : z ∈ innerParallelBody K r := hKr.isClosed.closure_eq ▸ hz.1
    have hinf_eq : Metric.infDist z (frontier K) = r := by
      refine le_antisymm ?_ hzKr.2
      by_contra hlt
      push Not at hlt
      let d : ℝ := Metric.infDist z (frontier K)
      have hd_pos : 0 < d := hr.trans hlt
      have hz_ball : closedBall z d ⊆ K :=
        (mem_innerParallelBody_iff_closedBall_subset
          (IsConvexBody.isClosedConvexBody hK) hfr hd_pos).mp ⟨hzKr.1, le_rfl⟩
      have hsub : ball z (d - r) ⊆ innerParallelBody K r := by
        intro y hy
        rw [mem_innerParallelBody_iff_closedBall_subset (IsConvexBody.isClosedConvexBody hK) hfr hr]
        intro w hw
        apply hz_ball
        rw [mem_closedBall] at hw ⊢
        rw [mem_ball] at hy
        linarith [dist_triangle w y z]
      exact hz.2 (interior_maximal hsub isOpen_ball (mem_ball_self (sub_pos.mpr hlt)))
    have hfr_comp : IsCompact (frontier K) :=
      hK.isCompact.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans_eq hK.isClosed.closure_eq)
    obtain ⟨x, hxfr, hzx⟩ := hfr_comp.exists_infDist_eq_dist hfr z
    have hdist_xz : dist x z = r := by rw [dist_comm, ← hzx, hinf_eq]
    have hx_ball : x ∈ closedBall z r := by rw [mem_closedBall]; exact hdist_xz.le
    have hz_ball_K : closedBall z r ⊆ K :=
      (mem_innerParallelBody_iff_closedBall_subset
        (IsConvexBody.isClosedConvexBody hK) hfr hr).mp hzKr
    have hxKr_mem : x ∈ ballUnionBody K r :=
      mem_ballUnionBody_iff.mpr ⟨z, hz_ball_K, hx_ball⟩
    have hxfrKr : x ∈ frontier (ballUnionBody K r) :=
      ⟨subset_closure hxKr_mem, fun hxint ↦
        hxfr.2 (interior_mono (ballUnionBody_subset K r) hxint)⟩
    have hle_inf : dist x z ≤ Metric.infDist x (innerParallelBody K r) := by
      rw [hdist_xz]
      refine (Metric.le_infDist hKr.nonempty).mpr fun w hw ↦ ?_
      rw [dist_comm]
      exact hw.2.trans (Metric.infDist_le_dist_of_mem hxfr)
    exact ⟨x, ⟨hxfr, hxfrKr⟩,
      metricProj_eq_of_le_infDist hKr.nonempty hKr.isClosed hKr.convex hzKr hle_inf⟩

/-- For a compact convex body `K` in a nontrivial finite-dimensional real inner product space `E`
containing a closed ball of radius `r₀` and `0 < r < r₀`, `innerParallelBody K r` is a convex body
and `μHE[dim E - 1] (frontier (innerParallelBody K r))` is bounded above by
`μHE[dim E - 1] (frontier K ∩ frontier (ballUnionBody K r))`. -/
theorem euclideanHausdorffMeasure_frontier_innerParallelBody_le_of_finrank
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {r r₀ : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hc : ∃ c : E, closedBall c r₀ ⊆ K) :
    IsConvexBody (innerParallelBody K r) ∧
      μHE[finrank ℝ E - 1] (frontier (innerParallelBody K r)) ≤
        μHE[finrank ℝ E - 1] (frontier K ∩ frontier (ballUnionBody K r)) := by
  have hKr := isConvexBody_innerParallelBody_of_closedBall_subset hK hr hrr₀ hc
  refine ⟨hKr, ?_⟩
  rw [← metricProj_frontier_inter_frontier_ballUnionBody hK hr hrr₀ hc]
  have hlip := (lipschitzWith_one_metricProj (innerParallelBody K r)).lipschitzOnWith
    (s := frontier K ∩ frontier (ballUnionBody K r))
  simpa using hlip.euclideanHausdorffMeasure_image_le (finrank ℝ E - 1)

/-- In `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), if a compact convex body `K` contains a closed ball of
radius `r₀` and `0 < r < r₀`, then `innerParallelBody K r` is a convex body and
`μHE[n - 1] (frontier (innerParallelBody K r))` is bounded above by
`μHE[n - 1] (frontier K ∩ frontier (ballUnionBody K r))`. -/
theorem euclideanHausdorffMeasure_frontier_innerParallelBody_le {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) {r r₀ : ℝ}
    (hr : 0 < r) (hrr₀ : r < r₀) (hc : ∃ c : EuclideanSpace ℝ (Fin n), closedBall c r₀ ⊆ K) :
    IsConvexBody (innerParallelBody K r) ∧
      μHE[n - 1] (frontier (innerParallelBody K r)) ≤
        μHE[n - 1] (frontier K ∩ frontier (ballUnionBody K r)) := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_frontier_innerParallelBody_le_of_finrank hK hr hrr₀ hc

end LemmaT5

/-! ### 3. Boundary Projection Surjectivity, Finiteness, and McMullen's Lemma (`T6`) -/

section McMullen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `K ⊆ L` are compact convex bodies in a real Hilbert space, then the metric projection onto
`K` maps `frontier L` surjectively onto `frontier K`. -/
theorem metricProj_frontier_eq_frontier [CompleteSpace E] {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hKL : K ⊆ L) :
    metricProj K '' frontier L = frontier K := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hzL, rfl⟩
    by_cases hzK : z ∈ K
    · rw [Optimization.metricProj_eq_self hzK]
      exact ⟨subset_closure hzK, fun hzint ↦ hzL.2 (interior_mono hKL hzint)⟩
    · exact metricProj_mem_frontier_of_notMem hK.nonempty hK.isClosed hK.convex hzK
  · intro x hx
    have hxK : x ∈ K := hK.isClosed.closure_eq ▸ hx.1
    obtain ⟨f, hfx⟩ := geometric_hahn_banach_open_point hK.convex.interior isOpen_interior hx.2
    set ν : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf_eq : ∀ y : E, f y = ⟪ν, y⟫_ℝ := fun y ↦ (InnerProductSpace.toDual_symm_apply).symm
    have hν0 : ν ≠ 0 := by
      intro h0
      obtain ⟨y₀, hy₀⟩ := hK.nonempty_interior
      have := hfx y₀ hy₀
      simp [hf_eq, h0] at this
    have hsupp : ∀ w ∈ K, ⟪ν, w - x⟫_ℝ ≤ 0 := by
      intro w hw
      have hw_cl : w ∈ closure (interior K) :=
        (IsConvexBody.isClosedConvexBody hK).closure_interior_eq.symm ▸ hw
      have hcl : closure (interior K) ⊆ {z : E | f z ≤ f x} :=
        closure_minimal (fun z hz ↦ (hfx z hz).le) (isClosed_le f.continuous continuous_const)
      have hle : f w ≤ f x := hcl hw_cl
      rw [inner_sub_right, sub_nonpos, ← hf_eq w, ← hf_eq x]
      exact hle
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • ν ∈ L}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hKL hxK⟩
    have hS_cl : IsClosed S :=
      isClosed_Ici.inter
        (hL.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    have hS_bdd : BddAbove S := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hL.isCompact.isBounded
      refine ⟨(C + ‖x‖) / ‖ν‖, fun t ht ↦ ?_⟩
      have hnorm : ‖x + t • ν‖ ≤ C := hC _ ht.2
      have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
      have htν : t * ‖ν‖ ≤ C + ‖x‖ := by
        have htri : ‖t • ν‖ ≤ ‖x + t • ν‖ + ‖x‖ := by
          simpa using norm_sub_le (x + t • ν) x
        rw [norm_smul, Real.norm_of_nonneg ht.1] at htri
        linarith
      exact (le_div_iff₀ hν_pos).mpr htν
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    let z : E := x + t₀ • ν
    have hz_fr : z ∈ frontier L := by
      refine ⟨subset_closure ht₀_mem.2, fun hz_int ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
      let δ : ℝ := ε / (2 * ‖ν‖)
      have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
      have hδ_pos : 0 < δ := by positivity
      have hmem : t₀ + δ ∈ S := by
        refine ⟨by linarith [ht₀_mem.1], hball ?_⟩
        rw [mem_ball, dist_eq_norm, show x + (t₀ + δ) • ν - z = δ • ν by
          dsimp only [z]; rw [add_smul]; abel, norm_smul, Real.norm_of_nonneg hδ_pos.le]
        calc
          δ * ‖ν‖ = ε / 2 := by dsimp only [δ]; field_simp [hν_pos.ne']
          _ < ε := half_lt_self hε
      linarith [le_csSup hS_bdd hmem]
    exact ⟨z, hz_fr, metricProj_add_smul_eq hK.nonempty hK.isClosed hK.convex hxK hsupp ht₀_mem.1⟩

/-- Every compact convex body in a finite-dimensional real inner product space has finite
`(dim E - 1)`-dimensional Euclidean Hausdorff boundary measure. -/
theorem euclideanHausdorffMeasure_frontier_lt_top_of_isConvexBody
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) :
    μHE[finrank ℝ E - 1] (frontier K) < ⊤ := by
  have hfr_eq : frontier (interior K) = frontier K := by
    rw [frontier, frontier, interior_interior,
      (IsConvexBody.isClosedConvexBody hK).closure_interior_eq, hK.isClosed.closure_eq]
  rw [← hfr_eq]
  exact hK.convex.interior.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen isOpen_interior
    (hK.isCompact.isBounded.subset interior_subset)

/-- Every compact convex body in `EuclideanSpace ℝ (Fin n)` has finite `(n - 1)`-dimensional
Euclidean Hausdorff boundary measure. -/
theorem euclideanHausdorffMeasure_frontier_lt_top {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    μHE[n - 1] (frontier K) < ⊤ := by
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_frontier_lt_top_of_isConvexBody hK

/-- McMullen's boundary approximation lemma in any nontrivial finite-dimensional real inner product
space `E`: for any compact convex body `K`,
`μHE[dim E - 1] (frontier K \ frontier (ballUnionBody K r)) → 0` as `r → 0⁺`. -/
theorem tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody_finrank
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) :
    Tendsto (fun r ↦ μHE[finrank ℝ E - 1] (frontier K \ frontier (ballUnionBody K r)))
      (𝓝[>] 0) (𝓝 0) := by
  -- Translate so that `0 ∈ interior K`, without changing the boundary Hausdorff measure.
  obtain ⟨p₀, -, h0_int, hK'⟩ := hK.exists_mem_interior_zero_mem
  set K' : Set E := -p₀ +ᵥ K with hK'_def
  have hEq : (fun r ↦ μHE[finrank ℝ E - 1] (frontier K \ frontier (ballUnionBody K r))) =
      (fun r ↦ μHE[finrank ℝ E - 1] (frontier K' \ frontier (ballUnionBody K' r))) := by
    funext r
    have hset : frontier K' \ frontier (ballUnionBody K' r) =
        -p₀ +ᵥ (frontier K \ frontier (ballUnionBody K r)) := by
      rw [hK'_def, ballUnionBody_vadd, frontier_vadd_eq, frontier_vadd_eq]
      simp only [← image_vadd]
      exact (Set.image_sdiff (add_right_injective (-p₀)) (frontier K)
        (frontier (ballUnionBody K r))).symm
    rw [hset, measure_vadd]
  rw [hEq]
  -- Now `0 ∈ interior K'`, so `closedBall 0 r₀ ⊆ K'` for some `r₀ > 0`.
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  let d : ℕ := finrank ℝ E - 1
  let M : ℝ≥0∞ := μHE[d] (frontier K')
  have hM_ne_top : M ≠ ⊤ := (euclideanHausdorffMeasure_frontier_lt_top_of_isConvexBody hK').ne
  -- Key estimate: for every `ε > 0`, eventually as `r → 0⁺`,
  -- `μHE[d] (∂K' \ ∂K'(r)) ≤ ofReal ((1 + ε)^d - 1) * M`.
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] 0,
      μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) ≤
        ENNReal.ofReal ((1 + ε) ^ d - 1) * M := by
    intro ε hε
    have hc_pos : 0 < 1 + ε := by linarith
    have hinv_sub : (1 + ε)⁻¹ • K' ⊆ interior K' := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hcomb : (1 - (1 + ε)⁻¹) • (0 : E) + (1 + ε)⁻¹ • x = (1 + ε)⁻¹ • x := by simp
      rw [← hcomb]
      have h1 : 0 < 1 - (1 + ε)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
      exact hK'.convex.combo_interior_closure_mem_interior h0_int (subset_closure hx)
        h1 (inv_nonneg.mpr hc_pos.le) (sub_add_cancel 1 (1 + ε)⁻¹)
    have hcomp_s : IsCompact ((1 + ε)⁻¹ • K') := hK'.isCompact.smul (1 + ε)⁻¹
    have hne_s : ((1 + ε)⁻¹ • K').Nonempty := hK'.nonempty.smul_set
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      hcomp_s.exists_isMinOn hne_s (Metric.continuous_infDist_pt (frontier K')).continuousOn
    have hfr_ne : (frontier K').Nonempty := IsConvexBody.frontier_nonempty hK'
    have hz₀_pos : 0 < Metric.infDist z₀ (frontier K') :=
      (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun hfr_z ↦ hfr_z.2 (hinv_sub hz₀_mem)
    let δ : ℝ := min (Metric.infDist z₀ (frontier K')) r₀
    have hδ_pos : 0 < δ := lt_min hz₀_pos hr₀
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_lt⟩
    have hrr₀ : r < r₀ := hr_lt.trans_le (min_le_right _ _)
    have hsub_Kr : (1 + ε)⁻¹ • K' ⊆ innerParallelBody K' r := fun z hz ↦
      ⟨interior_subset (hinv_sub hz),
        (hr_lt.le.trans (min_le_left _ _)).trans (hz₀_min hz)⟩
    have hK'_sub : K' ⊆ (1 + ε) • innerParallelBody K' r := fun x hx ↦
      ⟨(1 + ε)⁻¹ • x, hsub_Kr (Set.smul_mem_smul_set hx), by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
    have hT5 := euclideanHausdorffMeasure_frontier_innerParallelBody_le_of_finrank
      hK' hr_pos hrr₀ ⟨0, hball₀⟩
    have hKr_body : IsConvexBody (innerParallelBody K' r) := hT5.1
    have hL_body : IsConvexBody ((1 + ε) • innerParallelBody K' r) := hKr_body.smul hc_pos.ne'
    have hproj : metricProj K' '' frontier ((1 + ε) • innerParallelBody K' r) = frontier K' :=
      metricProj_frontier_eq_frontier hK' hL_body hK'_sub
    have hlip := (lipschitzWith_one_metricProj K').lipschitzOnWith
      (s := frontier ((1 + ε) • innerParallelBody K' r))
    have hM_le_L : M ≤ μHE[d] (frontier ((1 + ε) • innerParallelBody K' r)) := by
      simpa only [M, hproj, ENNReal.coe_one, one_pow, one_mul] using
        hlip.euclideanHausdorffMeasure_image_le d
    have hL_smul : μHE[d] (frontier ((1 + ε) • innerParallelBody K' r)) =
        ENNReal.ofReal ((1 + ε) ^ d) * μHE[d] (frontier (innerParallelBody K' r)) := by
      rw [frontier_smul_eq hc_pos.ne',
        MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ d hc_pos.ne',
        ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow,
        ENNReal.ofReal_pow hc_pos.le, Real.nnNorm_of_nonneg hc_pos.le,
        ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
    have hM_le : M ≤ ENNReal.ofReal ((1 + ε) ^ d) *
        μHE[d] (frontier K' ∩ frontier (ballUnionBody K' r)) :=
      hM_le_L.trans (hL_smul ▸ mul_le_mul' le_rfl hT5.2)
    have hsplit : μHE[d] (frontier K' ∩ frontier (ballUnionBody K' r)) +
        μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) = M :=
      measure_inter_add_sdiff (frontier K') isClosed_frontier.measurableSet
    have hC_ge : (1 : ℝ) ≤ (1 + ε) ^ d := one_le_pow₀ (by linarith)
    have hC_ge_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + ε) ^ d) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hC_ge
    have hC_split : ENNReal.ofReal ((1 + ε) ^ d) = 1 + ENNReal.ofReal ((1 + ε) ^ d - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hC_ge),
        add_sub_cancel]
    have hadd_le : M + μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) ≤
        M + ENNReal.ofReal ((1 + ε) ^ d - 1) * M := by
      calc
        M + μHE[d] (frontier K' \ frontier (ballUnionBody K' r))
          ≤ ENNReal.ofReal ((1 + ε) ^ d) *
              μHE[d] (frontier K' ∩ frontier (ballUnionBody K' r)) +
            ENNReal.ofReal ((1 + ε) ^ d) *
              μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) := by
            refine add_le_add hM_le ?_
            calc
              μHE[d] (frontier K' \ frontier (ballUnionBody K' r))
                = 1 * μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) := (one_mul _).symm
              _ ≤ ENNReal.ofReal ((1 + ε) ^ d) *
                    μHE[d] (frontier K' \ frontier (ballUnionBody K' r)) := by gcongr
        _ = ENNReal.ofReal ((1 + ε) ^ d) *
              (μHE[d] (frontier K' ∩ frontier (ballUnionBody K' r)) +
                μHE[d] (frontier K' \ frontier (ballUnionBody K' r))) := (mul_add _ _ _).symm
        _ = ENNReal.ofReal ((1 + ε) ^ d) * M := by rw [hsplit]
        _ = (1 + ENNReal.ofReal ((1 + ε) ^ d - 1)) * M := by rw [hC_split]
        _ = M + ENNReal.ofReal ((1 + ε) ^ d - 1) * M := by rw [add_mul, one_mul]
    exact (ENNReal.add_le_add_iff_left hM_ne_top).mp hadd_le
  -- Conclude `Tendsto ... (𝓝[>] 0) (𝓝 0)` by letting `ε → 0⁺`.
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  let φ : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal ((1 + ε) ^ d - 1) * M
  have hφ_cont : Continuous φ :=
    (ENNReal.continuous_mul_const hM_ne_top).comp <|
      ENNReal.continuous_ofReal.comp <|
        ((continuous_const.add continuous_id).pow d).sub continuous_const
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), φ ε < η :=
    (hφ_cont.tendsto 0).eventually (by rw [hφ0]; exact Iio_mem_nhds hη)
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff.mp hev
  have hε_pos : 0 < ρ / 2 := half_pos hρ
  have hφε_le : φ (ρ / 2) ≤ η := (hball_ρ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hρ)).le
  exact (hbound (ρ / 2) hε_pos).mono fun r hr ↦ hr.trans hφε_le

/-- McMullen's boundary approximation lemma in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`): for any
compact convex body `K`,
`μHE[n - 1] (frontier K \ frontier (ballUnionBody K r)) → 0` as `r → 0⁺`. -/
theorem tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    Tendsto (fun r ↦ μHE[n - 1] (frontier K \ frontier (ballUnionBody K r))) (𝓝[>] 0) (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  simpa only [finrank_euclideanSpace_fin] using
    tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody_finrank hK

/-- Geometric interpretation of McMullen's lemma (Remark following Lemma `\label{T6}`): for
`(n - 1)`-dimensional Euclidean Hausdorff almost every `x ∈ frontier K` of a compact convex body
`K ⊆ ℝⁿ` (`1 ≤ n`), there exists a closed ball `closedBall c r ⊆ K` (`r > 0`) touching `frontier K`
at `x` (`x ∈ closedBall c r`). -/
theorem ae_frontier_exists_closedBall_subset {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) :
    ∀ᵐ x ∂((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier K)),
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        0 < r ∧ closedBall c r ⊆ K ∧ x ∈ closedBall c r := by
  have htend := tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody hn hK
  have hrad : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧
      μHE[n - 1] (frontier K \ frontier (ballUnionBody K r)) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro m
    have hpos : (0 : ℝ≥0∞) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by simp
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μHE[n - 1] (frontier K \ frontier (ballUnionBody K r)) < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      htend (Iio_mem_nhds hpos)
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
    exact ⟨δ / 2, half_pos hδ_pos, hδ ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩⟩
  choose r hr_pos hr_lt using hrad
  let N : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ m : ℕ, frontier K \ frontier (ballUnionBody K (r m))
  have hN_null : μHE[n - 1] N = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
    have hm_le : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    exact ((measure_mono (iInter_subset _ m)).trans (hr_lt m).le).trans (hm_le.trans hm.le)
  have hsub :
      {x | ¬ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        0 < r ∧ closedBall c r ⊆ K ∧ x ∈ closedBall c r} ∩ frontier K ⊆ N := by
    rintro x ⟨hx_not, hx_fr⟩
    refine mem_iInter.mpr fun m ↦ ⟨hx_fr, fun hx_ball ↦ hx_not ?_⟩
    have hmem : x ∈ ballUnionBody K (r m) :=
      (isCompact_ballUnionBody hK (hr_pos m)).isClosed.frontier_subset hx_ball
    obtain ⟨c, hc_sub, hxc⟩ := mem_ballUnionBody_iff.mp hmem
    exact ⟨c, r m, hr_pos m, hc_sub, hxc⟩
  rw [ae_iff, Measure.restrict_apply' isClosed_frontier.measurableSet]
  exact measure_mono_null hsub hN_null

end McMullen

/-! ### 4. Quadratic Touching Regularity (Lemma `T19`) and Corollary `T4` -/

section TouchingAndCorollaryT4

/-- Purely Hahn–Banach existence of a continuous supporting linear functional at an interior point
of the domain of a convex function on a finite-dimensional real normed space (without Rademacher's
theorem). -/
private lemma exists_continuousLinearMap_add_le_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} {f : E → ℝ} (hU : IsOpen U)
    (hf : ConvexOn ℝ U f) {x : E} (hx : x ∈ U) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ y ∈ U, f x + ℓ (y - x) ≤ f y := by
  let epi : Set (E × ℝ) := {p | p.1 ∈ U ∧ f p.1 < p.2}
  have hf_cont : ContinuousOn f U := by
    simpa only [hU.interior_eq] using hf.continuousOn_interior
  have hepi_open : IsOpen epi := by
    have h1 : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
    have hcont_sub : ContinuousOn (fun p : E × ℝ ↦ p.2 - f p.1) (U ×ˢ Set.univ) :=
      continuousOn_snd.sub (hf_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
    have hpre := hcont_sub.isOpen_inter_preimage h1 (isOpen_Ioi (a := (0 : ℝ)))
    convert hpre using 1
    ext ⟨z, t⟩
    simp [epi, sub_pos]
  have hepi_conv : Convex ℝ epi := by
    rintro ⟨y₁, t₁⟩ ⟨hy₁, ht₁⟩ ⟨y₂, t₂⟩ ⟨hy₂, ht₂⟩ a b ha hb hab
    refine ⟨hf.1 hy₁ hy₂ ha hb hab, ?_⟩
    have hstep := hf.2 hy₁ hy₂ ha hb hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hstep ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using ht₂
    · have h1 : a * f y₁ < a * t₁ := mul_lt_mul_of_pos_left ht₁ ha'
      have h2 : b * f y₂ ≤ b * t₂ := mul_le_mul_of_nonneg_left ht₂.le hb
      linarith
  have hx_not : (x, f x) ∉ epi := fun h ↦ lt_irrefl _ h.2
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hepi_conv hepi_open hx_not
  let t : ℝ := L (0, 1)
  have ht_neg : t < 0 := by
    have h1 : (x, f x + 1) ∈ epi := ⟨hx, lt_add_one _⟩
    have hlt := hL (x, f x + 1) h1
    have hsplit : L (x, f x + 1) = L (x, f x) + t := by
      rw [← map_add]; congr 1; ext <;> simp
    linarith
  let ℓ : E →L[ℝ] ℝ := (-t⁻¹) • (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  refine ⟨ℓ, fun y hy ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : (y, f y + ε) ∈ epi := ⟨hy, lt_add_of_pos_right _ hε⟩
  have hlt := hL (y, f y + ε) hmem
  have hdiff : L (y - x, f y + ε - f x) < 0 := by
    have hsub : (y - x, f y + ε - f x) = (y, f y + ε) - (x, f x) := by ext <;> simp
    rw [hsub, map_sub]
    linarith
  have hdecomp : (y - x, f y + ε - f x) =
      ContinuousLinearMap.inl ℝ E ℝ (y - x) + (f y + ε - f x) • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul] at hdiff
  have hmt_pos : 0 < -t := neg_pos.mpr ht_neg
  have hℓ_eq : ℓ (y - x) = (-t)⁻¹ * L (ContinuousLinearMap.inl ℝ E ℝ (y - x)) := by
    simp [ℓ, smul_eq_mul, inv_neg]
  have hmul : L (ContinuousLinearMap.inl ℝ E ℝ (y - x)) < (-t) * (f y + ε - f x) := by
    dsimp only [t] at hmt_pos ⊢
    linarith
  have hdiv : (-t)⁻¹ * L (ContinuousLinearMap.inl ℝ E ℝ (y - x)) < f y + ε - f x := by
    calc
      (-t)⁻¹ * L (ContinuousLinearMap.inl ℝ E ℝ (y - x))
        < (-t)⁻¹ * ((-t) * (f y + ε - f x)) :=
          mul_lt_mul_of_pos_left hmul (inv_pos.mpr hmt_pos)
      _ = f y + ε - f x := inv_mul_cancel_left₀ hmt_pos.ne' _
  linarith

/-- If `f` is convex on an open set `U` in a finite-dimensional real normed space, `g` is
$C^{1,1}_{\mathrm{loc}}$ on `U`, `f ≤ g` on `U`, and `f x = g x` at `x ∈ U`, then `f` is
differentiable at `x`, `fderiv ℝ f x = fderiv ℝ g x`, and
`f y - f x - fderiv ℝ f x (y - x) = O(‖y - x‖ ^ 2)` as `y → x`. -/
theorem differentiableAt_and_isBigO_of_le_isC11LocOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ U f) (hg : IsC11LocOn U g) (hle : ∀ y ∈ U, f y ≤ g y)
    {x : E} (hx : x ∈ U) (hfx : f x = g x) :
    DifferentiableAt ℝ f x ∧ fderiv ℝ f x = fderiv ℝ g x ∧
      (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
  obtain ⟨ℓ, hℓ⟩ := exists_continuousLinearMap_add_le_of_convexOn hg.isOpen hf hx
  -- Since `g x + ℓ (y - x) ≤ f y ≤ g y` on `U`, `g y - g x - ℓ (y - x)` has a local minimum at `x`,
  -- forcing `ℓ = fderiv ℝ g x`.
  have hmin : IsLocalMin (fun y ↦ g y - g x - ℓ (y - x)) x := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy
    have h1 := hℓ y hy
    have h2 := hle y hy
    simp only [sub_self, map_zero]
    linarith
  have hderiv_sub : HasFDerivAt (fun y ↦ g y - g x - ℓ (y - x)) (fderiv ℝ g x - ℓ) x := by
    have h1 : HasFDerivAt (fun y ↦ g y - g x) (fderiv ℝ g x) x :=
      (hg.differentiableAt hx).hasFDerivAt.sub_const (g x)
    have h2 : HasFDerivAt (fun y ↦ ℓ (y - x)) ℓ x := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        ℓ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    exact h1.sub h2
  have hℓ_eq : ℓ = fderiv ℝ g x := (sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero hderiv_sub)).symm
  -- Squeeze `0 ≤ f y - f x - fderiv ℝ g x (y - x) ≤ g y - g x - fderiv ℝ g x (y - x)` on `U`.
  have hg_bigO := isBigO_taylorRemainder_of_isC11LocOn hg hx
  have hf_bigO_g : (fun y ↦ f y - f x - fderiv ℝ g x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
    rcases hg_bigO.bound with ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hg.isOpen.mem_nhds hx, hC] with y hy hCy
    have hlow : 0 ≤ f y - f x - fderiv ℝ g x (y - x) := by
      have := hℓ y hy; rw [hℓ_eq] at this; linarith
    have hup : f y - f x - fderiv ℝ g x (y - x) ≤ g y - g x - fderiv ℝ g x (y - x) := by
      linarith [hle y hy]
    rw [Real.norm_eq_abs, abs_of_nonneg hlow]
    exact hup.trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCy))
  -- From `O(‖y - x‖ ^ 2)`, deduce `o(y - x)` and hence `HasFDerivAt f (fderiv ℝ g x) x`.
  have hsq_littleO : (fun y : E ↦ ‖y - x‖ ^ 2) =o[𝓝 x] (fun y : E ↦ y - x) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [ball_mem_nhds x hc] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
  have hf_hasFDeriv : HasFDerivAt f (fderiv ℝ g x) x :=
    hasFDerivAt_iff_isLittleO.mpr (hf_bigO_g.trans_isLittleO hsq_littleO)
  have hf_diff : DifferentiableAt ℝ f x := hf_hasFDeriv.differentiableAt
  have hf_eq : fderiv ℝ f x = fderiv ℝ g x := hf_hasFDeriv.fderiv
  exact ⟨hf_diff, hf_eq, by simpa only [hf_eq] using hf_bigO_g⟩

/-- If `f` is convex on an open set `U` in a finite-dimensional real normed space, `g` is
$C^{1,1}$ on `U`, `f ≤ g` on `U`, and `f x = g x` at `x ∈ U`, then `f` is differentiable at `x`,
`fderiv ℝ f x = fderiv ℝ g x`, and `f y - f x - fderiv ℝ f x (y - x) = O(‖y - x‖ ^ 2)` as
`y → x`. -/
theorem differentiableAt_and_isBigO_of_le_isC11On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ U f) (hg : IsC11On U g) (hle : ∀ y ∈ U, f y ≤ g y)
    {x : E} (hx : x ∈ U) (hfx : f x = g x) :
    DifferentiableAt ℝ f x ∧ fderiv ℝ f x = fderiv ℝ g x ∧
      (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) :=
  differentiableAt_and_isBigO_of_le_isC11LocOn hf hg.isC11LocOn hle hx hfx

/-- The lower-hemisphere function `z ↦ c_y - √(δ² - ‖z - c‖²)` is $C^{1,1}_{\mathrm{loc}}$ on
`ball c δ`. -/
private lemma isC11LocOn_lowerHemisphere {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (c_y δ : ℝ) :
    IsC11LocOn (ball c δ) (fun z ↦ c_y - Real.sqrt (δ ^ 2 - ‖z - c‖ ^ 2)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c_y - Real.sqrt (δ ^ 2 - ‖z - c‖ ^ 2)
  have hg2 : ContDiffOn ℝ 2 g (ball c δ) := by
    intro z hz
    have hpos : 0 < δ ^ 2 - ‖z - c‖ ^ 2 := by
      rw [mem_ball, dist_eq_norm] at hz
      have hδ_pos : 0 < δ := (norm_nonneg _).trans_lt hz
      nlinarith [norm_nonneg (z - c)]
    have hsub_cd : ContDiffAt ℝ 2 (fun w ↦ δ ^ 2 - ‖w - c‖ ^ 2) z :=
      contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
    exact (contDiffAt_const.sub (hsub_cd.sqrt hpos.ne')).contDiffWithinAt
  have hg1 : ContDiffOn ℝ 1 g (ball c δ) := hg2.of_le (by norm_num)
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ g) (ball c δ) :=
    hg2.fderiv_of_isOpen isOpen_ball (by norm_num)
  exact isC11LocOn_iff_locallyLipschitzOn.mpr
    ⟨isOpen_ball, hg1, hfd1.locallyLipschitzOn (convex_ball c δ)⟩

/-- If a closed ball of radius `δ > 0` contained in the epigraph of a convex function `f` touches
the graph at `(x, f x)`, then `f` is differentiable at `x` with an `O(‖y - x‖ ^ 2)` first-order
Taylor remainder. -/
private lemma differentiableAt_and_isBigO_of_touching_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ p ∈ closedBall q δ, f p.fst ≤ p.snd)
    {x : EuclideanSpace ℝ (Fin n)} (htouch : WithLp.toLp 2 (x, f x) ∈ closedBall q δ) :
    DifferentiableAt ℝ f x ∧
      (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
  let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x)
  obtain ⟨ℓ, hℓ⟩ := exists_continuousLinearMap_add_le_of_convexOn isOpen_univ hf (mem_univ x)
  let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm ℓ
  have hℓ_eq : ∀ w : EuclideanSpace ℝ (Fin n), ℓ w = ⟪v, w⟫_ℝ :=
    fun w ↦ (InnerProductSpace.toDual_symm_apply).symm
  let u : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (v, (-1 : ℝ))
  have hu_ne : u ≠ 0 := by
    intro h0
    have h2 : u.snd = (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)).snd :=
      congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ z.snd) h0
    simp [u] at h2
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  -- Every point `q'` in `closedBall q δ` lies in the supporting half-space `⟪u, q' - p⟫ ≤ 0`.
  have hsupp_ball : ∀ q' ∈ closedBall q δ, ⟪u, q' - p⟫_ℝ ≤ 0 := by
    intro q' hq'
    rw [WithLp.prod_inner_apply]
    have h1 := hℓ q'.fst (mem_univ _)
    have h2 := hsub q' hq'
    rw [hℓ_eq] at h1
    simp only [u, p, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
    change ⟪v, q'.fst - x⟫_ℝ + (q'.snd - f x) * (-1 : ℝ) ≤ 0
    linarith
  -- Testing `q' = q + (δ / ‖u‖) • u ∈ closedBall q δ` forces `q - p = -(δ / ‖u‖) • u`.
  let q' : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := q + (δ / ‖u‖) • u
  have hq'_mem : q' ∈ closedBall q δ := by
    rw [mem_closedBall, dist_eq_norm, show q' - q = (δ / ‖u‖) • u by simp [q'],
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_pos.ne']
  have hinner_le : ⟪u, q - p⟫_ℝ + δ * ‖u‖ ≤ 0 := by
    have h := hsupp_ball q' hq'_mem
    have hq'p : q' - p = (q - p) + (δ / ‖u‖) • u := by dsimp only [q']; abel
    rw [hq'p, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hsimp : δ / ‖u‖ * ‖u‖ ^ 2 = δ * ‖u‖ := by field_simp [hu_pos.ne']
    linarith
  have hqp_norm : ‖q - p‖ ≤ δ := by
    simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using htouch
  have hvec_sq : ‖(q - p) + (δ / ‖u‖) • u‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hu_pos.ne', real_inner_comm u (q - p)]
    have h1 : ‖q - p‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (q - p)]
    have h2 : 2 * (δ / ‖u‖) * ⟪u, q - p⟫_ℝ ≤ -(2 * δ ^ 2) := by
      have hdiv : ⟪u, q - p⟫_ℝ ≤ -(δ * ‖u‖) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * (δ / ‖u‖) by positivity)
      have hsimp : 2 * (δ / ‖u‖) * -(δ * ‖u‖) = -(2 * δ ^ 2) := by field_simp [hu_pos.ne']
      linarith
    linarith
  have hvec_zero : (q - p) + (δ / ‖u‖) • u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hvec_sq (sq_nonneg _)))
  have hqp_eq : q - p = -((δ / ‖u‖) • u) := eq_neg_of_add_eq_zero_left hvec_zero
  -- Extract `f x < q.snd`, `‖x - q.fst‖ < δ`, and `f x = q.snd - √(δ² - ‖x - q.fst‖²)`.
  have hcy_sub : q.snd - f x = δ / ‖u‖ := by
    have h2 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ z.snd) hqp_eq
    simpa [p, u] using h2
  have hnorm_qp_eq : ‖q - p‖ = δ := by
    rw [hqp_eq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hu_pos.ne']
  have hpythag : ‖q.fst - x‖ ^ 2 + (q.snd - f x) ^ 2 = δ ^ 2 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (q - p)
    rw [hnorm_qp_eq] at hsq
    simpa [p, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hx_in_ball : x ∈ ball q.fst δ := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have hpos : 0 < (q.snd - f x) ^ 2 := by rw [hcy_sub]; positivity
    nlinarith [norm_nonneg (q.fst - x)]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ q.snd - Real.sqrt (δ ^ 2 - ‖z - q.fst‖ ^ 2)
  have hg_le : ∀ z ∈ ball q.fst δ, f z ≤ g z := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hrad : 0 ≤ δ ^ 2 - ‖z - q.fst‖ ^ 2 := by nlinarith [norm_nonneg (z - q.fst)]
    have hz_mem : WithLp.toLp 2 (z, g z) ∈ closedBall q δ := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 (z, g z) - q‖ ^ 2 = δ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h2 : ‖(WithLp.toLp 2 (z, g z) - q).snd‖ ^ 2 = δ ^ 2 - ‖z - q.fst‖ ^ 2 := by
          change ‖g z - q.snd‖ ^ 2 = δ ^ 2 - ‖z - q.fst‖ ^ 2
          rw [show g z - q.snd = -Real.sqrt (δ ^ 2 - ‖z - q.fst‖ ^ 2) by simp [g],
            norm_neg, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrad]
        change ‖z - q.fst‖ ^ 2 + ‖(WithLp.toLp 2 (z, g z) - q).snd‖ ^ 2 = δ ^ 2
        rw [h2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 (z, g z) - q)]
    exact hsub _ hz_mem
  have hfx_eq : f x = g x := by
    dsimp only [g]
    rw [norm_sub_rev x q.fst,
      show δ ^ 2 - ‖q.fst - x‖ ^ 2 = (q.snd - f x) ^ 2 by linarith,
      Real.sqrt_sq (by rw [hcy_sub]; positivity)]
    ring
  have hT19 := differentiableAt_and_isBigO_of_le_isC11LocOn
    (hf.subset (Set.subset_univ _) (convex_ball q.fst δ))
    (isC11LocOn_lowerHemisphere q.fst q.snd δ) hg_le hx_in_ball hfx_eq
  exact ⟨hT19.1, hT19.2.2⟩

/-- Every globally convex function `f : EuclideanSpace ℝ (Fin n) → ℝ` is differentiable almost
everywhere and satisfies the quadratic first-order Taylor estimate
`f y - f x - fderiv ℝ f x (y - x) = O(‖y - x‖ ^ 2)` as `y → x` at almost every `x`. -/
theorem ae_differentiableAt_and_isBigO_of_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x ∧
      (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
  let Bad : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ¬ (DifferentiableAt ℝ f x ∧
      (fun y ↦ f y - f x - fderiv ℝ f x (y - x)) =O[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2))}
  rw [ae_iff]
  change volume Bad = 0
  have hcover : Bad = ⋃ k : ℕ, Bad ∩ ball (0 : EuclideanSpace ℝ (Fin n)) (k + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_gt ‖x‖; ⟨k, hx, hk.trans (lt_add_one _)⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcover]
  refine measure_iUnion_null fun k ↦ ?_
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by positivity
  -- Build the compact `(n + 1)`-dimensional convex body `W` over `closedBall 0 (2 * R)`.
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ]
    simpa only [interior_univ] using hf.continuousOn_interior
  obtain ⟨xM, -, hxM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hf_cont.continuousOn
  obtain ⟨xm, -, hxm⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).exists_isMinOn
      ⟨0, mem_closedBall_self (by positivity)⟩ hf_cont.continuousOn
  let M : ℝ := f xM
  let m : ℝ := f xm
  let W : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    {p | p.fst ∈ closedBall 0 (2 * R) ∧ f p.fst ≤ p.snd ∧ p.snd ≤ M + 2 * R}
  have hW_conv : Convex ℝ W := by
    rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ a b ha hb hab
    refine ⟨convex_closedBall 0 (2 * R) hp1 hq1 ha hb hab, ?_, ?_⟩
    · calc
        f (a • p.fst + b • q.fst) ≤ a * f p.fst + b * f q.fst :=
          hf.2 (mem_univ _) (mem_univ _) ha hb hab
        _ ≤ a * p.snd + b * q.snd :=
          add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
    · calc
        a * p.snd + b * q.snd ≤ a * (M + 2 * R) + b * (M + 2 * R) :=
          add_le_add (mul_le_mul_of_nonneg_left hp3 ha) (mul_le_mul_of_nonneg_left hq3 hb)
        _ = M + 2 * R := by rw [← add_mul, hab, one_mul]
  have hW_closed : IsClosed W :=
    (isClosed_closedBall.preimage (WithLp.continuous_fst 2 _ _)).inter <|
      (isClosed_le (hf_cont.comp (WithLp.continuous_fst 2 _ _)) (WithLp.continuous_snd 2 _ _)).inter
        (isClosed_le (WithLp.continuous_snd 2 _ _) continuous_const)
  have hW_comp : IsCompact W := by
    let box : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
      (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × ℝ)).symm ''
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) ×ˢ Icc m (M + 2 * R))
    have hbox_comp : IsCompact box :=
      ((isCompact_closedBall 0 (2 * R)).prod isCompact_Icc).image
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).symm.continuous
    refine hbox_comp.of_isClosed_subset hW_closed fun p ⟨hp1, hp2, hp3⟩ ↦ ?_
    exact ⟨(p.fst, p.snd), ⟨hp1, (hxm hp1).trans hp2, hp3⟩, rfl⟩
  have hW_int : (interior W).Nonempty := by
    let U₀ : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
      {p | p.fst ∈ ball 0 (2 * R) ∧ f p.fst < p.snd ∧ p.snd < M + 2 * R}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_ball.preimage (WithLp.continuous_fst 2 _ _)).inter <|
        (isOpen_lt (hf_cont.comp (WithLp.continuous_fst 2 _ _)) (WithLp.continuous_snd 2 _ _)).inter
          (isOpen_lt (WithLp.continuous_snd 2 _ _) continuous_const)
    have hU₀_sub : U₀ ⊆ W := fun _ ⟨h1, h2, h3⟩ ↦ ⟨ball_subset_closedBall h1, h2.le, h3.le⟩
    have hp₀_mem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), M + R) ∈ U₀ := by
      refine ⟨mem_ball_self (by positivity), ?_, ?_⟩
      · change f 0 < M + R
        exact (hxM (mem_closedBall_self (by positivity))).trans_lt (lt_add_of_pos_right M hR)
      · change M + R < M + 2 * R; linarith
    exact ⟨_, interior_maximal hU₀_sub hU₀_open hp₀_mem⟩
  have hW_body : IsConvexBody W := ⟨hW_conv, hW_comp, hW_int⟩
  have : Nontrivial (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), fun h ↦ by
      have := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ z.snd) h
      norm_num at this⟩⟩
  have hfinrank : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) - 1 = n := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, Nat.add_sub_cancel]
  have htend : Tendsto
      (fun δ ↦ μHE[n] (frontier W \ frontier (ballUnionBody W δ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hfinrank] using
      tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody_finrank hW_body
  let π : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.fst
  have hπ_lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hle : ‖(p - q).fst‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(p - q).snd‖]
    change ‖(p - q).fst‖ ≤ ‖p - q‖
    nlinarith [norm_nonneg (p - q).fst, norm_nonneg (p - q)]
  have hmeas_le : ∀ δ > 0, volume (Bad ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      μHE[n] (frontier W \ frontier (ballUnionBody W δ)) := by
    intro δ hδ
    have hsub_img : Bad ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
        π '' (frontier W \ frontier (ballUnionBody W δ)) := by
      intro x ⟨hxBad, hxR⟩
      let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x)
      have hx2R : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
        rw [mem_ball_zero_iff] at hxR; rw [mem_closedBall_zero_iff]; linarith
      have hpW : p ∈ W := ⟨hx2R, le_rfl, (hxM hx2R).trans (by linarith)⟩
      have hp_frW : p ∈ frontier W := by
        refine ⟨subset_closure hpW, fun hp_int ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
        let p' : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x - ε / 2)
        have hp'_ball : p' ∈ ball p ε := by
          rw [mem_ball, dist_eq_norm]
          have hsq : ‖p' - p‖ ^ 2 = (ε / 2) ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖x - x‖ ^ 2 + ‖(f x - ε / 2) - f x‖ ^ 2 = (ε / 2) ^ 2
            rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, sub_sub_cancel_left,
              norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
          have hnorm : ‖p' - p‖ = ε / 2 := by nlinarith [norm_nonneg (p' - p)]
          exact hnorm.symm ▸ half_lt_self hε
        have hfx_le : f x ≤ f x - ε / 2 := (hball hp'_ball).2.1
        linarith
      have hp_not_fr : p ∉ frontier (ballUnionBody W δ) := by
        intro hp_fr
        have hp_mem : p ∈ ballUnionBody W δ :=
          (isCompact_ballUnionBody hW_body hδ).isClosed.closure_eq ▸ hp_fr.1
        rcases mem_ballUnionBody_iff.mp hp_mem with ⟨q, hq_sub, hpq⟩
        exact hxBad (differentiableAt_and_isBigO_of_touching_ball hf hδ
          (fun r hr ↦ (hq_sub hr).2.1) hpq)
      exact ⟨p, ⟨hp_frW, hp_not_fr⟩, rfl⟩
    calc
      volume (Bad ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R)
        = μHE[n] (Bad ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      _ ≤ μHE[n] (π '' (frontier W \ frontier (ballUnionBody W δ))) := measure_mono hsub_img
      _ ≤ μHE[n] (frontier W \ frontier (ballUnionBody W δ)) := by
          simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n
  exact nonpos_iff_eq_zero.mp <|
    ge_of_tendsto htend (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ hmeas_le δ hδ)

end TouchingAndCorollaryT4

end Papers.arxiv_2303_06265
