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

public import Papers.arxiv_2303_06265.Defs

import PaperLib.Analysis.Convex.BoundaryC1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2303_06265.C11Boundary

/-!
# Epigraph and Sublevel $C^{1,1}_{\mathrm{loc}}$ Bridges (`arXiv:2303.06265v1`)

This file proves the boundary-to-function and function-to-boundary $C^{1,1}_{\mathrm{loc}}$
regularity bridges for convex bodies and convex functions in Azagra–Cappello–Hajłasz
(`arXiv:2303.06265v1`), used in Corollary `\label{T14}` and Section 7.

## Main declarations

- `Papers.arxiv_2303_06265.isC11LocOn_inf_epigraph_of_hasC11LocGraph`: if
  `W ⊆ WithLp 2 (E × ℝ)` is a closed convex body with locally $C^{1,1}$ boundary, then its
  lower-boundary vertical infimum `g x = sInf {y | (x, y) ∈ W}` is convex and
  $C^{1,1}_{\mathrm{loc}}$ on any open convex set `U` where it is finite.
- `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_sublevel_of_isC11LocOn`: every non-minimal
  sublevel set `{x | g x ≤ t}` of a globally convex $C^{1,1}_{\mathrm{loc}}$ function `g` is a
  closed convex body whose boundary `{x | g x = t}` has locally $C^{1,1}$ graph representation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.06265v1`):
- Corollary `\label{T14}` / Theorem `\label{global theorem for arbitrary U}` lower-boundary
  regularity step (Section 3, line 590; Section 7, line 994):
  `Papers.arxiv_2303_06265.isC11LocOn_inf_epigraph_of_hasC11LocGraph`.
- Theorem `\label{corollary for convex hypersurfaces}` sublevel-boundary regularity step
  (Section 7, line 938):
  `Papers.arxiv_2303_06265.hasC11LocGraph_frontier_sublevel_of_isC11LocOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Lower-Boundary Epigraph Regularity and $C^{1,1}_{\mathrm{loc}}$ Sublevel Boundaries -/

section EpigraphAndSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `W ⊆ WithLp 2 (E × ℝ)` is a closed convex body with locally $C^{1,1}$ boundary and `g` is
the vertical infimum `g x = sInf {y | (x, y) ∈ W}` on an open convex set `U`, then `g` is convex
and $C^{1,1}_{\mathrm{loc}}$ on `U`. -/
theorem isC11LocOn_inf_epigraph_of_hasC11LocGraph
    {W : Set (WithLp 2 (E × ℝ))} (hW : IsClosedConvexBody W)
    (hC11 : HasC11LocGraph (frontier W))
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g : E → ℝ}
    (hne : ∀ x ∈ U, ∃ y : ℝ, WithLp.toLp 2 (x, y) ∈ W)
    (hbdd : ∀ x ∈ U, BddBelow {y : ℝ | WithLp.toLp 2 (x, y) ∈ W})
    (hg : ∀ x ∈ U, g x = sInf {y : ℝ | WithLp.toLp 2 (x, y) ∈ W}) :
    ConvexOn ℝ U g ∧ IsC11LocOn U g := by
  let p : E → WithLp 2 (E × ℝ) := fun x ↦ WithLp.toLp 2 (x, g x)
  have hp_mem : ∀ x ∈ U, p x ∈ W := fun x hx ↦ by
    have hScl : IsClosed {y : ℝ | WithLp.toLp 2 (x, y) ∈ W} :=
      hW.isClosed.preimage ((WithLp.prod_continuous_toLp 2 E ℝ).comp
        (continuous_const.prodMk continuous_id))
    have hmem := hScl.csInf_mem (hne x hx) (hbdd x hx)
    rwa [← hg x hx] at hmem
  have hg_conv : ConvexOn ℝ U g := by
    refine ⟨hU_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hcomb : WithLp.toLp 2 (a • x₁ + b • x₂, a * g x₁ + b * g x₂) ∈ W := by
      have heq : a • p x₁ + b • p x₂ = WithLp.toLp 2 (a • x₁ + b • x₂, a * g x₁ + b * g x₂) :=
        (WithLp.ext_iff 2).mpr (Prod.ext rfl rfl)
      exact heq ▸ hW.convex (hp_mem x₁ hx₁) (hp_mem x₂ hx₂) ha hb hab
    have hxU := hU_conv hx₁ hx₂ ha hb hab
    rw [hg _ hxU]; exact csInf_le (hbdd _ hxU) hcomb
  have hp_fr : ∀ x ∈ U, p x ∈ frontier W := fun x hx ↦ by
    refine ⟨subset_closure (hp_mem x hx), fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : g x - δ / 2 ∈ {y : ℝ | WithLp.toLp 2 (x, y) ∈ W} := hball <| by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 (x, g x - δ / 2) - p x‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, Real.norm_eq_abs, abs_of_pos hδ]
      nlinarith [norm_nonneg (WithLp.toLp 2 (x, g x - δ / 2) - p x)]
    have hle : g x ≤ g x - δ / 2 :=
      (hg x hx).trans_le (csInf_le (hbdd x hx) hmem)
    linarith
  let n : E → WithLp 2 (E × ℝ) := fun x ↦ (interior W).inwardUnitNormal (p x)
  have hn_sup : ∀ x ∈ U, (interior W).IsInwardSupportingNormal (p x) (n x) := fun x hx ↦
    Set.isInwardSupportingNormal_inwardUnitNormal
      (hasUniqueInwardNormal_of_hasC11LocGraph hW hC11 (hp_fr x hx))
  have hn_snd_pos : ∀ x ∈ U, 0 < (n x).snd := fun x hx ↦ by
    obtain ⟨w₀, hw₀⟩ := hW.nonempty_interior
    have hcont : ContinuousAt (fun ε : ℝ ↦ x - ε • (w₀.fst - x)) 0 := by fun_prop
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x - ε • (w₀.fst - x) ∈ U :=
      nhdsWithin_le_nhds (hcont (hU_open.mem_nhds (by simpa using hx)))
    obtain ⟨ε, hx'U, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    let x' : E := x - ε • (w₀.fst - x)
    have hden : 0 < 1 + ε := by linarith
    let w : WithLp 2 (E × ℝ) := (1 / (1 + ε)) • p x' + (ε / (1 + ε)) • w₀
    have hw_int : w ∈ interior W :=
      hW.convex.openSegment_interior_closure_subset_interior hw₀ (subset_closure (hp_mem x' hx'U))
        ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity,
          by field_simp [hden.ne']; ring, by rw [add_comm]⟩
    have hw_fst : w.fst = x := by
      have h1 : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp [hden.ne']
      have h2 : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
      change (1 / (1 + ε)) • (x - ε • (w₀.fst - x)) + (ε / (1 + ε)) • w₀.fst = x
      calc _ = (1 / (1 + ε) + ε / (1 + ε)) • x := by
            rw [smul_sub, smul_smul, h2, smul_sub, add_smul]; abel
        _ = x := by rw [h1, one_smul]
    have hw_gt : g x < w.snd := by
      have hwW : w.snd ∈ {y : ℝ | WithLp.toLp 2 (x, y) ∈ W} := by
        change WithLp.toLp 2 (x, w.snd) ∈ W
        have heq : WithLp.toLp 2 (x, w.snd) = w := (WithLp.ext_iff 2).mpr (Prod.ext hw_fst.symm rfl)
        rw [heq]; exact interior_subset hw_int
      have hle : g x ≤ w.snd := (hg x hx).trans_le (csInf_le (hbdd x hx) hwW)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hwp : w = p x := (WithLp.ext_iff 2).mpr (Prod.ext hw_fst heq.symm)
      exact (hp_fr x hx).2 (hwp ▸ hw_int)
    have hpos := (hn_sup x hx).2 w hw_int
    rw [WithLp.prod_inner_apply] at hpos
    change 0 < ⟪(n x).fst, w.fst - x⟫_ℝ + ⟪(n x).snd, w.snd - g x⟫_ℝ at hpos
    rw [hw_fst, sub_self, inner_zero_right, zero_add] at hpos
    simp only [RCLike.inner_apply, conj_trivial] at hpos
    exact pos_of_mul_pos_right (by linarith) (sub_pos.mpr hw_gt).le
  refine ⟨hg_conv, isC11LocOn_of_forall_exists_isC11On hU_open fun x₀ hx₀ ↦ ?_⟩
  have hg_locLip : LocallyLipschitzOn U g := by
    rw [← hU_open.interior_eq]; exact hg_conv.locallyLipschitzOn_interior
  obtain ⟨Lg, t₁, ht₁, hLg⟩ := hg_locLip hx₀
  obtain ⟨Vn, Ln, hVn_open, hp₀Vn, hLn⟩ :=
    (exists_oriented_chart_props hW hC11 (hp_fr x₀ hx₀)).2.1
  have hp_cont : ContinuousAt p x₀ :=
    (WithLp.prod_continuous_toLp 2 E ℝ).continuousAt.comp
      (continuousAt_id.prodMk (hg_locLip.continuousOn.continuousAt (hU_open.mem_nhds hx₀)))
  have hmem_nhds : U ∩ t₁ ∩ p ⁻¹' Vn ∈ 𝓝 x₀ := by
    rw [hU_open.nhdsWithin_eq hx₀] at ht₁
    exact Filter.inter_mem (Filter.inter_mem (hU_open.mem_nhds hx₀) ht₁)
      (hp_cont (hVn_open.mem_nhds hp₀Vn))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  let c : ℝ := (n x₀).snd / 2
  have hc : 0 < c := half_pos (hn_snd_pos x₀ hx₀)
  have hn_cont : ContinuousAt (fun x ↦ (n x).snd) x₀ := by
    have hmap : Tendsto p (𝓝 x₀) (𝓝[frontier W ∩ Vn] (p x₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_cont.tendsto <| by
        filter_upwards [hU_open.mem_nhds hx₀, hp_cont (hVn_open.mem_nhds hp₀Vn)] with x hx hxV
        exact ⟨hp_fr x hx, hxV⟩
    exact ((WithLp.continuous_snd 2 E ℝ).continuousAt.comp_continuousWithinAt
      (hLn.continuousOn (p x₀) ⟨hp_fr x₀ hx₀, hp₀Vn⟩)).tendsto.comp hmap
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hn_cont (Ioi_mem_nhds (show c < (n x₀).snd by dsimp only [c]; linarith [hn_snd_pos x₀ hx₀])))
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsubU : ball x₀ δ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans <|
    hball₁.trans (Set.inter_subset_left.trans Set.inter_subset_left)
  have hsubt₁ : ball x₀ δ ⊆ t₁ := (ball_subset_ball (min_le_left _ _)).trans <|
    hball₁.trans (Set.inter_subset_left.trans Set.inter_subset_right)
  have hsubVn : ball x₀ δ ⊆ p ⁻¹' Vn :=
    (ball_subset_ball (min_le_left _ _)).trans (hball₁.trans Set.inter_subset_right)
  have hc_le : ∀ x ∈ ball x₀ δ, c ≤ (n x).snd := fun x hx ↦
    (hball₂ (ball_subset_ball (min_le_right _ _) hx)).le
  let G : E → E := fun x ↦ -(((n x).snd)⁻¹ • (n x).fst)
  have hsubG : ∀ x₁ ∈ ball x₀ δ, ∀ x₂ ∈ ball x₀ δ, ⟪G x₁, x₂ - x₁⟫_ℝ ≤ g x₂ - g x₁ := by
    intro x₁ hx₁ x₂ hx₂
    have hle := ((isInwardSupportingNormal_interior_iff hW).mp (hn_sup x₁ (hsubU hx₁))).2
      (p x₂) (hp_mem x₂ (hsubU hx₂))
    rw [WithLp.prod_inner_apply] at hle
    change 0 ≤ ⟪(n x₁).fst, x₂ - x₁⟫_ℝ + ⟪(n x₁).snd, g x₂ - g x₁⟫_ℝ at hle
    have hαpos : 0 < (n x₁).snd := lt_of_lt_of_le hc (hc_le x₁ hx₁)
    simp only [RCLike.inner_apply, conj_trivial] at hle
    rw [show ⟪G x₁, x₂ - x₁⟫_ℝ = -(((n x₁).snd)⁻¹ * ⟪(n x₁).fst, x₂ - x₁⟫_ℝ) by
      simp only [G, inner_neg_left, inner_smul_left, conj_trivial]]
    have h1 := mul_nonneg (inv_nonneg.mpr hαpos.le) hle
    have h2 : ((n x₁).snd)⁻¹ * (⟪(n x₁).fst, x₂ - x₁⟫_ℝ + (g x₂ - g x₁) * (n x₁).snd) =
        ((n x₁).snd)⁻¹ * ⟪(n x₁).fst, x₂ - x₁⟫_ℝ + (g x₂ - g x₁) := by field_simp [hαpos.ne']
    linarith
  let LG : ℝ≥0 := ⟨(c⁻¹ + 1 / c ^ 2) * (Ln : ℝ) * (1 + (Lg : ℝ)), by positivity⟩
  have hG_lip : LipschitzOnWith LG G (ball x₀ δ) := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hp_dist : ‖p x₁ - p x₂‖ ≤ (1 + (Lg : ℝ)) * ‖x₁ - x₂‖ := by
      have hg_d : |g x₁ - g x₂| ≤ (Lg : ℝ) * ‖x₁ - x₂‖ := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using
          hLg.dist_le_mul x₁ (hsubt₁ hx₁) x₂ (hsubt₁ hx₂)
      have hsq : ‖p x₁ - p x₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + (g x₁ - g x₂) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, Real.norm_eq_abs]
      have h1 : (g x₁ - g x₂) ^ 2 ≤ ((Lg : ℝ) * ‖x₁ - x₂‖) ^ 2 :=
        (sq_abs (g x₁ - g x₂)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hg_d 2
      have hbound : ‖p x₁ - p x₂‖ ^ 2 ≤ ((1 + (Lg : ℝ)) * ‖x₁ - x₂‖) ^ 2 := by
        nlinarith [norm_nonneg (x₁ - x₂), Lg.coe_nonneg]
      nlinarith [norm_nonneg (p x₁ - p x₂), show 0 ≤ (1 + (Lg : ℝ)) * ‖x₁ - x₂‖ by positivity]
    have hn_dist : ‖n x₁ - n x₂‖ ≤ (Ln : ℝ) * ((1 + (Lg : ℝ)) * ‖x₁ - x₂‖) :=
      (show ‖n x₁ - n x₂‖ ≤ (Ln : ℝ) * ‖p x₁ - p x₂‖ by
        simpa only [dist_eq_norm] using hLn.dist_le_mul (p x₁) ⟨hp_fr x₁ (hsubU hx₁), hsubVn hx₁⟩
          (p x₂) ⟨hp_fr x₂ (hsubU hx₂), hsubVn hx₂⟩).trans
        (mul_le_mul_of_nonneg_left hp_dist Ln.coe_nonneg)
    have hnsq := WithLp.prod_norm_sq_eq_of_L2 (n x₁ - n x₂)
    change ‖n x₁ - n x₂‖ ^ 2 = ‖(n x₁).fst - (n x₂).fst‖ ^ 2 + ‖(n x₁).snd - (n x₂).snd‖ ^ 2 at hnsq
    have hfst_d : ‖(n x₁).fst - (n x₂).fst‖ ≤ ‖n x₁ - n x₂‖ := by
      nlinarith [norm_nonneg (n x₁ - n x₂), norm_nonneg ((n x₁).fst - (n x₂).fst),
        sq_nonneg ‖(n x₁).snd - (n x₂).snd‖]
    have hsnd_d : |(n x₁).snd - (n x₂).snd| ≤ ‖n x₁ - n x₂‖ := by
      rw [Real.norm_eq_abs] at hnsq
      nlinarith [norm_nonneg (n x₁ - n x₂), abs_nonneg ((n x₁).snd - (n x₂).snd),
        sq_nonneg ‖(n x₁).fst - (n x₂).fst‖]
    have hfst₂ : ‖(n x₂).fst‖ ≤ 1 := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 (n x₂)
      rw [(hn_sup x₂ (hsubU hx₂)).1, one_pow] at hsq
      nlinarith [norm_nonneg (n x₂).fst, sq_nonneg ‖(n x₂).snd‖]
    have hLG : (LG : ℝ) = (c⁻¹ + 1 / c ^ 2) * (Ln : ℝ) * (1 + (Lg : ℝ)) := rfl
    calc ‖G x₁ - G x₂‖
        ≤ c⁻¹ * ‖(n x₁).fst - (n x₂).fst‖ + (1 / c ^ 2) * |(n x₁).snd - (n x₂).snd| :=
          norm_neg_inv_smul_sub_le hc (hc_le x₁ hx₁) (hc_le x₂ hx₂) hfst₂
      _ ≤ c⁻¹ * ‖n x₁ - n x₂‖ + (1 / c ^ 2) * ‖n x₁ - n x₂‖ := by gcongr
      _ = (c⁻¹ + 1 / c ^ 2) * ‖n x₁ - n x₂‖ := by ring
      _ ≤ (c⁻¹ + 1 / c ^ 2) * ((Ln : ℝ) * ((1 + (Lg : ℝ)) * ‖x₁ - x₂‖)) := by gcongr
      _ = (LG : ℝ) * ‖x₁ - x₂‖ := by rw [hLG]; ring
  exact ⟨ball x₀ δ, mem_ball_self hδ, hsubU,
    (isC11On_of_subgradient_lipschitzOnWith isOpen_ball hsubG hG_lip).2⟩

/-- If `g : E → ℝ` is globally convex and $C^{1,1}_{\mathrm{loc}}$, and `∃ x₀, g x₀ < t`, then the
sublevel set `W = {x | g x ≤ t}` is a closed convex body with `frontier W = {x | g x = t}` and
`HasC11LocGraph (frontier W)`. -/
theorem hasC11LocGraph_frontier_sublevel_of_isC11LocOn
    {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) (hg_c11 : IsC11LocOn Set.univ g)
    {t : ℝ} (hlt : ∃ x₀ : E, g x₀ < t) :
    IsClosedConvexBody {x : E | g x ≤ t} ∧
      frontier {x : E | g x ≤ t} = {x : E | g x = t} ∧
      HasC11LocGraph (frontier {x : E | g x ≤ t}) := by
  classical
  let W : Set E := {x : E | g x ≤ t}
  rcases hlt with ⟨x₀, hx₀⟩
  have hg_cont : Continuous g := continuousOn_univ.mp hg_c11.continuousOn
  have hint_eq : interior W = {x : E | g x < t} := by
    apply subset_antisymm
    · intro x hx
      refine lt_of_le_of_ne (show g x ≤ t from interior_subset hx) fun hgx ↦ ?_
      have hcont : ContinuousAt (fun ε : ℝ ↦ x + ε • (x - x₀)) 0 := by fun_prop
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x + ε • (x - x₀) ∈ interior W :=
        nhdsWithin_le_nhds (hcont (isOpen_interior.mem_nhds (by simpa using hx)))
      obtain ⟨ε, hx'W, hε⟩ := (hev.and self_mem_nhdsWithin).exists
      have hden : 0 < 1 + ε := by linarith
      have hsum : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp [hden.ne']
      have hcomb : (1 / (1 + ε)) • (x + ε • (x - x₀)) + (ε / (1 + ε)) • x₀ = x := by
        have h2 : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
        calc _ = (1 / (1 + ε) + ε / (1 + ε)) • x := by
              rw [smul_add, smul_smul, h2, smul_sub, add_smul]; abel
          _ = x := by rw [hsum, one_smul]
      have hle := hg_conv.2 (mem_univ (x + ε • (x - x₀))) (mem_univ x₀)
        (show 0 ≤ 1 / (1 + ε) by positivity) (show 0 ≤ ε / (1 + ε) by positivity) hsum
      rw [hcomb, hgx] at hle
      have hx'le : g (x + ε • (x - x₀)) ≤ t := interior_subset hx'W
      have h1 : (1 / (1 + ε)) * g (x + ε • (x - x₀)) ≤ (1 / (1 + ε)) * t :=
        mul_le_mul_of_nonneg_left hx'le (by positivity)
      have h2 : (ε / (1 + ε)) * g x₀ < (ε / (1 + ε)) * t :=
        mul_lt_mul_of_pos_left hx₀ (by positivity)
      have h3 : (1 / (1 + ε)) * t + (ε / (1 + ε)) * t = t := by rw [← add_mul, hsum, one_mul]
      simp only [smul_eq_mul] at hle; linarith
    · exact interior_maximal (fun _ hx ↦ show g _ ≤ t from hx.le)
        (isOpen_lt hg_cont continuous_const)
  have hW_body : IsClosedConvexBody W :=
    ⟨isClosed_le hg_cont continuous_const, by simpa [W] using hg_conv.convex_le t,
      ⟨x₀, hint_eq.symm ▸ hx₀⟩⟩
  have hfr_eq : frontier W = {x : E | g x = t} := by
    rw [hW_body.frontier_eq_diff_interior, hint_eq]
    ext x; simp only [W, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  refine ⟨hW_body, hfr_eq, ?_⟩
  rw [hasC11LocGraph_iff]
  intro p hp
  have hgp : g p = t := show p ∈ {x : E | g x = t} from hfr_eq ▸ hp
  have hsub_g : ∀ q z : E, g q + ⟪gradient g q, z - q⟫_ℝ ≤ g z := fun q z ↦
    subgradient_le_of_convexOn_hasFDerivAt hg_conv (mem_univ q)
      (hg_c11.differentiableAt (mem_univ q)).hasGradientAt z (mem_univ z)
  have hm : 0 < ‖gradient g p‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := hsub_g p x₀; rw [h0, inner_zero_left, add_zero, hgp] at h1; linarith
  let m : ℝ := ‖gradient g p‖; let ν : E := -(m⁻¹ • gradient g p)
  have hν : ‖ν‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne']
  have hinner_p : ⟪gradient g p, ν⟫_ℝ = -m := by
    rw [show ν = -(m⁻¹ • gradient g p) from rfl, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; dsimp only [m]; field_simp [hm.ne']
  let V := (Submodule.span ℝ {ν})ᗮ
  rcases (isC11LocOn_iff.mp hg_c11).2.2 p (mem_univ p) with ⟨R, hR, _, Lg, hLg⟩
  have hgrad_lip : LipschitzOnWith Lg (gradient g) (ball p R) :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [← (InnerProductSpace.toDual ℝ E).isometry.dist_eq, toDual_gradient, toDual_gradient]
      exact hLg.dist_le_mul z₁ hz₁ z₂ hz₂
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp
    (hgrad_lip.continuousOn.continuousAt (ball_mem_nhds p hR)) (m / 2) (half_pos hm)
  let δ : ℝ := min (R / 2) (δ₀ / 2); have hδ : 0 < δ := lt_min (half_pos hR) (half_pos hδ₀)
  have hδ_sub : closedBall p δ ⊆ ball p R :=
    closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR))
  have hgrad_close : ∀ z ∈ closedBall p δ, ‖gradient g z - gradient g p‖ < m / 2 := fun z hz ↦ by
    simpa only [dist_eq_norm] using hball₀ <|
      lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀))
  have hgrad_dir : ∀ z ∈ closedBall p δ, ⟪gradient g z, ν⟫_ℝ < -(m / 2) := fun z hz ↦ by
    have h1 : ⟪gradient g z - gradient g p, ν⟫_ℝ ≤ ‖gradient g z - gradient g p‖ := by
      simpa [hν] using real_inner_le_norm (gradient g z - gradient g p) ν
    rw [inner_sub_left, hinner_p] at h1; linarith [hgrad_close z hz]
  have hgrad_norm : ∀ z ∈ closedBall p δ, ‖gradient g z‖ ≤ (3 / 2) * m := fun z hz ↦ by
    have h1 : ‖gradient g z‖ ≤ ‖gradient g z - gradient g p‖ + ‖gradient g p‖ := by
      simpa using norm_add_le (gradient g z - gradient g p) (gradient g p)
    linarith [hgrad_close z hz]
  let a : ℝ := δ / 2; have ha : 0 < a := half_pos hδ
  have hmem_cb : ∀ u : V, ‖u‖ < a → ∀ s : ℝ, |s| ≤ a → p + (u : E) + s • ν ∈ closedBall p δ := by
    intro u hu s hs
    rw [mem_closedBall, dist_eq_norm, show p + (u : E) + s • ν - p = (u : E) + s • ν by abel]
    have hsq : ‖(u : E) + s • ν‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sq_add_smul_unit hν u s]
      have hs_sq : s ^ 2 ≤ a ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
      have hu_sq : ‖u‖ ^ 2 ≤ a ^ 2 := by nlinarith [norm_nonneg u]
      dsimp only [a] at hs_sq hu_sq ⊢; nlinarith
    nlinarith [norm_nonneg ((u : E) + s • ν)]
  have hstrict_anti : ∀ u : V, ‖u‖ < a →
      StrictAntiOn (fun s : ℝ ↦ g (p + (u : E) + s • ν)) (Icc (-a) a) := fun u hu ↦ by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-a) a) (hg_cont.comp (by fun_prop)).continuousOn
      fun s hs ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ p + (u : E) + s • ν) ν s := by
      simpa using ((hasDerivAt_id s).smul_const ν).const_add (p + (u : E))
    have hd : HasDerivAt (fun s : ℝ ↦ g (p + (u : E) + s • ν))
        ⟪gradient g (p + (u : E) + s • ν), ν⟫_ℝ s := by
      have hd' := (hg_c11.differentiableAt (mem_univ (p + (u : E) + s • ν))).hasFDerivAt
        |>.comp_hasDerivAt s h1
      rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hd'
    rw [hd.deriv]
    exact lt_trans (hgrad_dir _ (hmem_cb u hu s
      (abs_le.mpr ⟨(interior_subset hs).1, (interior_subset hs).2⟩))) (by linarith)
  have htop0 : g (p + a • ν) < t := by
    simpa [hgp] using hstrict_anti 0 (by simpa using ha) ⟨by linarith, ha.le⟩
      ⟨by linarith, le_rfl⟩ ha
  have hbot0 : t < g (p + (-a) • ν) := by
    simpa [hgp] using hstrict_anti 0 (by simpa using ha) ⟨le_rfl, by linarith⟩ ⟨by linarith, ha.le⟩
      (neg_lt_zero.mpr ha)
  obtain ⟨b₁, hb₁, hball_top⟩ := Metric.mem_nhds_iff.mp <|
    (hg_cont.continuousAt.comp (show ContinuousAt (fun u : V ↦ p + (u : E) + a • ν) 0 by
      fun_prop)) (Iio_mem_nhds (by simpa using htop0))
  obtain ⟨b₂, hb₂, hball_bot⟩ := Metric.mem_nhds_iff.mp <|
    (hg_cont.continuousAt.comp (show ContinuousAt (fun u : V ↦ p + (u : E) + (-a) • ν) 0 by
      fun_prop)) (Ioi_mem_nhds (by simpa using hbot0))
  let b : ℝ := min a (min b₁ b₂); have hb : 0 < b := lt_min ha (lt_min hb₁ hb₂)
  have htop_lt : ∀ u ∈ ball (0 : V) b, g (p + (u : E) + a • ν) < t := fun u hu ↦
    hball_top (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu)
  have hbot_gt : ∀ u ∈ ball (0 : V) b, t < g (p + (u : E) + (-a) • ν) := fun u hu ↦
    hball_bot (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu)
  have hex_root : ∀ u ∈ ball (0 : V) b, ∃! s ∈ Ioo (-a) a, g (p + (u : E) + s • ν) = t := by
    intro u hu
    obtain ⟨s, hsIcc, hgs⟩ := intermediate_value_Icc' (by linarith : -a ≤ a)
      (hg_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ p + (u : E) + s • ν)).continuousOn
      ⟨(htop_lt u hu).le, (hbot_gt u hu).le⟩
    dsimp only [Function.comp_apply] at hgs
    have hsIoo : s ∈ Ioo (-a) a :=
      ⟨lt_of_le_of_ne hsIcc.1 fun h ↦ by subst h; linarith [hbot_gt u hu],
       lt_of_le_of_ne hsIcc.2 fun h ↦ by subst h; linarith [htop_lt u hu]⟩
    refine ⟨s, ⟨hsIoo, hgs⟩, fun s' ⟨hs'Ioo, hgs'⟩ ↦ ?_⟩
    by_contra hne
    have hanti := hstrict_anti u ((mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _))
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · linarith [hanti (Ioo_subset_Icc_self hs'Ioo) (Ioo_subset_Icc_self hsIoo) hlt']
    · linarith [hanti (Ioo_subset_Icc_self hsIoo) (Ioo_subset_Icc_self hs'Ioo) hgt']
  let φ : V → ℝ := fun u ↦ if hu : u ∈ ball (0 : V) b then (hex_root u hu).choose else 0
  have hφ_spec : ∀ u ∈ ball (0 : V) b, φ u ∈ Ioo (-a) a ∧ g (p + (u : E) + φ u • ν) = t :=
    fun u hu ↦ by simp only [φ, dite_eq_left hu]; exact (hex_root u hu).choose_spec.1
  have hφ_uniq : ∀ u ∈ ball (0 : V) b, ∀ s ∈ Ioo (-a) a,
      g (p + (u : E) + s • ν) = t → s = φ u := fun u hu s hs hgs ↦ by
    simp only [φ, dite_eq_left hu]; exact (hex_root u hu).choose_spec.2 s ⟨hs, hgs⟩
  have hφ0 : φ 0 = 0 :=
    (hφ_uniq 0 (mem_ball_self hb) 0 ⟨neg_lt_zero.mpr ha, ha⟩ (by simpa using hgp)).symm
  have hgraph : ∀ u : V, ‖u‖ < b → ∀ s ∈ Ioo (-a) a,
      p + (u : E) + s • ν ∈ frontier W ↔ s = φ u := fun u hu s hs ↦ by
    rw [hfr_eq, Set.mem_ofPred_eq]
    exact ⟨hφ_uniq u (mem_ball_zero_iff.mpr hu) s hs,
      fun h ↦ h ▸ (hφ_spec u (mem_ball_zero_iff.mpr hu)).2⟩
  have hq_cb : ∀ u ∈ ball (0 : V) b, p + (u : E) + φ u • ν ∈ closedBall p δ := fun u hu ↦
    hmem_cb u ((mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _)) (φ u)
      (abs_lt.mpr (hφ_spec u hu).1).le
  have hφ_c11 : IsC11On (ball (0 : V) b) φ :=
    isC11On_graph_of_supporting_field hν p isOpen_ball (n := fun z ↦ -gradient g z)
      (c := m / 2) (M := (3 / 2) * m) (Ln := (Lg : ℝ)) (half_pos hm) Lg.coe_nonneg
      (fun u hu ↦ by rw [inner_neg_left]; linarith [hgrad_dir _ (hq_cb u hu)])
      (fun u hu ↦ by rw [norm_neg]; exact hgrad_norm _ (hq_cb u hu))
      (fun u₁ hu₁ u₂ hu₂ ↦ by
        have h1 := hsub_g (p + (u₁ : E) + φ u₁ • ν) (p + (u₂ : E) + φ u₂ • ν)
        rw [(hφ_spec u₁ hu₁).2, (hφ_spec u₂ hu₂).2] at h1; rw [inner_neg_left]; linarith)
      (fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [show -gradient g (p + (u₁ : E) + φ u₁ • ν) - -gradient g (p + (u₂ : E) + φ u₂ • ν) =
          -(gradient g (p + (u₁ : E) + φ u₁ • ν) - gradient g (p + (u₂ : E) + φ u₂ • ν)) by abel,
          norm_neg]
        simpa only [dist_eq_norm] using
          hgrad_lip.dist_le_mul _ (hδ_sub (hq_cb u₁ hu₁)) _ (hδ_sub (hq_cb u₂ hu₂)))
  exact ⟨ν, hν, a, b, ha, hb, φ, hφ_c11, hφ0, fun u hu ↦ abs_lt.mpr (hφ_spec u hu).1, hgraph⟩

end EpigraphAndSublevel

end Papers.arxiv_2303_06265
