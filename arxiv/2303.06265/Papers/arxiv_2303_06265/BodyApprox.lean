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

import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2303_06265.C11Boundary
import Papers.arxiv_2303_06265.C11BoundaryBridge
import Papers.arxiv_2303_06265.InnerParallel
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# $C^{1,1}$ Approximation of Convex Bodies and Local Convex Functions (`arXiv:2303.06265v2`)

This module formalizes the finale of Section 3 of Daniel Azagra, Anthony Cappello, and
Piotr Hajłasz, *A geometric approach to second-order differentiability of convex functions*
(`arXiv:2303.06265v2`): Theorem `\label{T1}` (inner approximation of a compact convex body by a
convex body with $C^{1,1}$ boundary whose symmetric boundary difference has arbitrarily small
$(n - 1)$-dimensional Hausdorff measure, realized by the rolling-ball union `ballUnionBody K δ`
for all sufficiently small `δ > 0`) and Corollary `\label{T14}` (local approximation of a convex
function `f : ℝⁿ → ℝ` from above on `ball 0 R` by a convex $C^{1,1}$ function `g` coinciding with
`f` outside a set of arbitrarily small Lebesgue measure).

## Main declarations

- `Papers.arxiv_2303_06265.exists_ballUnionBody_c11_symmDiff_lt`
- `Papers.arxiv_2303_06265.exists_convexBody_c11_symmDiff_lt`
- `Papers.arxiv_2303_06265.exists_convex_isC11On_ball_ge_and_volume_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v2`):
- Theorem `\label{T1}` (Section 1, lines 233–241; proof in Section 3, lines 555–562):
  `Papers.arxiv_2303_06265.exists_ballUnionBody_c11_symmDiff_lt` (rolling-ball form for all
  small `δ > 0`),
  `Papers.arxiv_2303_06265.exists_convexBody_c11_symmDiff_lt` (existential statement).
- Corollary `\label{T14}` and equation `\eqref{eq11}` (Section 3, lines 565–604):
  `Papers.arxiv_2303_06265.exists_convex_isC11On_ball_ge_and_volume_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Convex Filter MeasureTheory Metric Module Set Topology
open Optimization (metricProj)
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Inner $C^{1,1}$ Approximation of Convex Bodies -/

/-- For any compact convex body `K ⊆ ℝⁿ` (`1 ≤ n`) and `ε > 0`, there exists `δ₀ > 0` such that
for every `δ ∈ (0, δ₀)`, the rolling-ball body `W = ballUnionBody K δ` is a convex body contained
in `K` with locally $C^{1,1}$ boundary satisfying
`μHE[n - 1] (symmDiff (frontier K) (frontier W)) < ENNReal.ofReal ε`. -/
theorem exists_ballUnionBody_c11_symmDiff_lt {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      IsConvexBody (ballUnionBody K δ) ∧
      ballUnionBody K δ ⊆ K ∧
      HasC11LocGraph (frontier (ballUnionBody K δ)) ∧
      μHE[n - 1] (symmDiff (frontier K) (frontier (ballUnionBody K δ))) < ENNReal.ofReal ε := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc_int⟩ := hK.nonempty_interior
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc_int)
  have htend := tendsto_euclideanHausdorffMeasure_frontier_sdiff_ballUnionBody hn hK
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      μHE[n - 1] (frontier K \ frontier (ballUnionBody K δ)) < ENNReal.ofReal (ε / 2) :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun δ hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_r₀ : δ ≤ r₀ := (hδ.2.trans_le (min_le_left _ _)).le
  have hδ_lt₁ : δ < δ₁ := hδ.2.trans_le (min_le_right _ _)
  let W : Set (EuclideanSpace ℝ (Fin n)) := ballUnionBody K δ
  have hW_body : IsConvexBody W :=
    isConvexBody_ballUnionBody_of_closedBall_subset hK hδ_pos hδ_r₀ ⟨c, hball₀⟩
  have hWK : W ⊆ K := ballUnionBody_subset K δ
  have hW_c11 : HasC11LocGraph (frontier W) :=
    hasC11LocGraph_frontier_of_ballUnionBody_eq hW_body hδ_pos (ballUnionBody_idempotent K δ).symm
  have hproj : metricProj W '' frontier K = frontier W :=
    metricProj_frontier_eq_frontier hW_body hK hWK
  have hsub_img : frontier W \ frontier K ⊆ metricProj W '' (frontier K \ frontier W) := by
    intro y ⟨hyW, hyK⟩
    have hy_img : y ∈ metricProj W '' frontier K := hproj.symm ▸ hyW
    rcases hy_img with ⟨x, hxK, rfl⟩
    refine ⟨x, ⟨hxK, fun hxW ↦ ?_⟩, rfl⟩
    have hx_mem : x ∈ W :=
      ((IsConvexBody.isClosedConvexBody hW_body).frontier_eq_diff_interior ▸ hxW).1
    have hfix : metricProj W x = x := Optimization.metricProj_eq_self hx_mem
    exact hyK (hfix.symm ▸ hxK)
  have hmeas_W_sdiff :
      μHE[n - 1] (frontier W \ frontier K) ≤ μHE[n - 1] (frontier K \ frontier W) :=
    (measure_mono hsub_img).trans <| by
      simpa using
        (lipschitzWith_one_metricProj W).lipschitzOnWith.euclideanHausdorffMeasure_image_le
          (n - 1)
  have hmeas_K_sdiff : μHE[n - 1] (frontier K \ frontier W) < ENNReal.ofReal (ε / 2) :=
    hδ₁_spec ⟨hδ_pos, hδ_lt₁⟩
  have hmeas_symm : μHE[n - 1] (symmDiff (frontier K) (frontier W)) < ENNReal.ofReal ε := by
    rw [Set.symmDiff_def]
    calc
      μHE[n - 1] ((frontier K \ frontier W) ∪ (frontier W \ frontier K))
        ≤ μHE[n - 1] (frontier K \ frontier W) + μHE[n - 1] (frontier W \ frontier K) :=
          measure_union_le _ _
      _ ≤ μHE[n - 1] (frontier K \ frontier W) + μHE[n - 1] (frontier K \ frontier W) :=
          add_le_add le_rfl hmeas_W_sdiff
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hmeas_K_sdiff hmeas_K_sdiff
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ⟨hW_body, hWK, hW_c11, hmeas_symm⟩

/-- For any compact convex body `K ⊆ ℝⁿ` (`1 ≤ n`) and `ε > 0`, there exists a convex body
`W ⊆ K` with locally $C^{1,1}$ boundary satisfying
`μHE[n - 1] (symmDiff (frontier K) (frontier W)) < ENNReal.ofReal ε`. -/
theorem exists_convexBody_c11_symmDiff_lt {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsConvexBody W ∧ W ⊆ K ∧ HasC11LocGraph (frontier W) ∧
      μHE[n - 1] (symmDiff (frontier K) (frontier W)) < ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, hspec⟩ := exists_ballUnionBody_c11_symmDiff_lt hn hK hε
  exact ⟨ballUnionBody K (δ₀ / 2), hspec (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩⟩

/-! ### 2. Local $C^{1,1}$ Approximation of Convex Functions from Above -/

/-- For any convex function `f : ℝⁿ → ℝ`, `R > 0`, and `ε > 0`, there exists a convex function `g`
that is $C^{1,1}$ on `ball 0 R`, satisfies `f x ≤ g x` for all `x ∈ ball 0 R`, and agrees with `f`
on `ball 0 R` outside a set of Lebesgue measure strictly less than `ENNReal.ofReal ε`. -/
theorem exists_convex_isC11On_ball_ge_and_volume_lt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (Metric.ball 0 R) g ∧
      IsC11On (Metric.ball 0 R) g ∧
      (∀ x ∈ Metric.ball 0 R, f x ≤ g x) ∧
      volume {x ∈ Metric.ball 0 R | f x ≠ g x} < ENNReal.ofReal ε := by
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (by simpa only [interior_univ] using hf.continuousOn_interior)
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
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      μHE[n] (frontier W \ frontier (ballUnionBody W δ)) < ENNReal.ofReal ε :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  let δ : ℝ := min (R / 4) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hδ₁)
  have hδ_le_R : δ ≤ R / 4 := min_le_left _ _
  have hδ_lt₁ : δ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  let Wδ : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := ballUnionBody W δ
  have hmeas_W : μHE[n] (frontier W \ frontier Wδ) < ENNReal.ofReal ε :=
    hδ₁_spec ⟨hδ_pos, hδ_lt₁⟩
  -- Every point `(x, M + R)` with `‖x‖ ≤ 3 * R / 2` has its closed `δ`-ball contained in `W`.
  have hball_slice : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * R / 2),
      closedBall (WithLp.toLp 2 (x, M + R)) δ ⊆ W := by
    intro x hx p hp
    have hdist : ‖p - WithLp.toLp 2 (x, M + R)‖ ≤ δ := by
      simpa only [mem_closedBall, dist_eq_norm] using hp
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (p - WithLp.toLp 2 (x, M + R))
    have hfst : ‖p.fst - x‖ ≤ δ := by
      have h1 : ‖p.fst - x‖ ^ 2 ≤ δ ^ 2 := by
        have h2 : ‖p - WithLp.toLp 2 (x, M + R)‖ ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        change ‖p - WithLp.toLp 2 (x, M + R)‖ ^ 2 =
          ‖p.fst - x‖ ^ 2 + ‖p.snd - (M + R)‖ ^ 2 at hsq
        nlinarith [sq_nonneg ‖p.snd - (M + R)‖]
      nlinarith [norm_nonneg (p.fst - x)]
    have hsnd : |p.snd - (M + R)| ≤ δ := by
      have h1 : |p.snd - (M + R)| ^ 2 ≤ δ ^ 2 := by
        have h2 : ‖p - WithLp.toLp 2 (x, M + R)‖ ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
        change ‖p - WithLp.toLp 2 (x, M + R)‖ ^ 2 =
          ‖p.fst - x‖ ^ 2 + |p.snd - (M + R)| ^ 2 at hsq
        nlinarith [sq_nonneg ‖p.fst - x‖]
      nlinarith [abs_nonneg (p.snd - (M + R))]
    have hp_fst : p.fst ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      have htri : ‖p.fst‖ ≤ ‖p.fst - x‖ + ‖x‖ := by simpa using norm_add_le (p.fst - x) x
      linarith
    have hsnd_bounds := abs_le.mp hsnd
    exact ⟨hp_fst, (hxM hp_fst).trans (by linarith), by linarith⟩
  have hWδ_body : IsConvexBody Wδ :=
    isConvexBody_ballUnionBody_of_closedBall_subset hW_body hδ_pos le_rfl
      ⟨WithLp.toLp 2 (0, M + R), hball_slice 0 (mem_closedBall_self (by positivity))⟩
  have hWδ_c11 : HasC11LocGraph (frontier Wδ) :=
    hasC11LocGraph_frontier_of_ballUnionBody_eq hWδ_body hδ_pos (ballUnionBody_idempotent W δ).symm
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (3 * R / 2)
  have hne : ∀ x ∈ U, ∃ y : ℝ, WithLp.toLp 2 (x, y) ∈ Wδ := fun x hx ↦
    ⟨M + R, mem_ballUnionBody_iff.mpr
      ⟨WithLp.toLp 2 (x, M + R), hball_slice x (ball_subset_closedBall hx),
        mem_closedBall_self hδ_pos.le⟩⟩
  have hbdd : ∀ x ∈ U, BddBelow {y : ℝ | WithLp.toLp 2 (x, y) ∈ Wδ} := fun x _ ↦
    ⟨f x, fun _ hy ↦ (ballUnionBody_subset W δ hy).2.1⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ sInf {y : ℝ | WithLp.toLp 2 (x, y) ∈ Wδ}
  have ⟨hg_convU, hg_c11loc⟩ :=
    isC11LocOn_inf_epigraph_of_hasC11LocGraph
      (IsConvexBody.isClosedConvexBody hWδ_body) hWδ_c11
      isOpen_ball (convex_ball 0 (3 * R / 2)) hne hbdd (fun _ _ ↦ rfl)
  have hRU : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ U := ball_subset_ball (by linarith)
  have hg_conv : ConvexOn ℝ (ball 0 R) g := hg_convU.subset hRU (convex_ball 0 R)
  have hg_c11 : IsC11On (ball 0 R) g := hg_c11loc.isC11On_ball (by linarith)
  have hfg_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, f x ≤ g x := fun x hx ↦
    le_csInf (hne x (hRU hx)) fun _ hy ↦ (ballUnionBody_subset W δ hy).2.1
  -- Points in `ball 0 R` where `f x ≠ g x` project from `frontier W \ frontier Wδ`.
  let π : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.fst
  have hπ_lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hle : ‖(p - q).fst‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(p - q).snd‖]
    change ‖(p - q).fst‖ ≤ ‖p - q‖
    nlinarith [norm_nonneg (p - q).fst, norm_nonneg (p - q)]
  have hsub_img : {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | f x ≠ g x} ⊆
      π '' (frontier W \ frontier Wδ) := by
    intro x ⟨hxR, hxne⟩
    have hx_lt : f x < g x := lt_of_le_of_ne (hfg_le x hxR) hxne
    let p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x)
    have hx2R : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
      rw [mem_ball_zero_iff] at hxR; rw [mem_closedBall_zero_iff]; linarith
    have hpW : p ∈ W := ⟨hx2R, le_rfl, (hxM hx2R).trans (by linarith)⟩
    have hp_frW : p ∈ frontier W := by
      refine ⟨subset_closure hpW, fun hp_int ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      let p' : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x - r / 2)
      have hp'_ball : p' ∈ ball p r := by
        rw [mem_ball, dist_eq_norm]
        have hsq : ‖p' - p‖ ^ 2 = (r / 2) ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖x - x‖ ^ 2 + ‖(f x - r / 2) - f x‖ ^ 2 = (r / 2) ^ 2
          rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, sub_sub_cancel_left,
            norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        have hnorm : ‖p' - p‖ = r / 2 := by nlinarith [norm_nonneg (p' - p)]
        exact hnorm.symm ▸ half_lt_self hr
      have hfx_le : f x ≤ f x - r / 2 := (hball hp'_ball).2.1
      linarith
    have hp_not_frWδ : p ∉ frontier Wδ := by
      intro hp_fr
      have hp_mem : p ∈ Wδ :=
        ((IsConvexBody.isClosedConvexBody hWδ_body).frontier_eq_diff_interior ▸ hp_fr).1
      have hg_le : g x ≤ f x := csInf_le (hbdd x (hRU hxR)) hp_mem
      linarith
    exact ⟨p, ⟨hp_frW, hp_not_frWδ⟩, rfl⟩
  have hvol_lt : volume {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | f x ≠ g x} <
      ENNReal.ofReal ε := by
    calc
      volume {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | f x ≠ g x}
        = μHE[n] {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | f x ≠ g x} := by
          rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      _ ≤ μHE[n] (π '' (frontier W \ frontier Wδ)) := measure_mono hsub_img
      _ ≤ μHE[n] (frontier W \ frontier Wδ) := by
          simpa using hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n
      _ < ENNReal.ofReal ε := hmeas_W
  exact ⟨g, hg_conv, hg_c11, hfg_le, hvol_lt⟩

end Papers.arxiv_2303_06265
