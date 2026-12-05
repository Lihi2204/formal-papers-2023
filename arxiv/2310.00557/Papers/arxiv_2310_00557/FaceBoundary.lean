module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents

/-!
# Face Boundaries and Two-Sided Cycle Edges

This module provides topological and cycle-extraction theorems showing that every innerface of a
finite planar drawing has its frontier contained in its incident edges (hence contains a simple
cycle), together with two-sided face incidence for edges on a Jordan cycle curve.

## Main declarations

- `Papers.arxiv_2310_00557.innerFace_subgraph_cycle_aux`
- `Papers.arxiv_2310_00557.walk_cycle_to_simpleCycle_list`
- `Papers.arxiv_2310_00557.isPreconnected_ball_inter_compl_closedBall`
- `Papers.arxiv_2310_00557.edge_on_cycleCurve_two_side_faces`

## Source correspondence

- `outerplanarck.tex`, lines 66–76.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 5. Bounding induced cycles of innerfaces in outerplanar plane drawings -/

section InnerFaceBoundingCycle

variable {V : Type*}

/-- Every innerface's frontier is contained in the drawing of its incident edges, which therefore
contains a simple cycle. -/
theorem innerFace_subgraph_cycle_aux [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) (f : InnerFace G ν γ) :
    let H := G.deleteEdges (G.edgeSet \ innerFaceEdges f)
    frontier (innerFaceSet f) ⊆ planarDrawingSet H ν (fun _ _ h ↦ γ (deleteEdges_le _ h)) ∧
      ∃ (v : V) (c : H.Walk v v), c.IsCycle := by
  classical
  let H := G.deleteEdges (G.edgeSet \ innerFaceEdges f)
  have hH_le : H ≤ G := deleteEdges_le _
  have hH_edges : H.edgeSet = innerFaceEdges f := by
    rw [edgeSet_deleteEdges]
    exact sdiff_sdiff_eq_self (innerFaceEdges_subset_edgeSet f)
  let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h ↦ γ (hH_le h)
  have hDH : H.IsPlanarDrawing ν γH := hD.mono hH_le
  have hD_closed : IsClosed (planarDrawingSet G ν γ) := isCompact_planarDrawingSet.isClosed
  have hfr_sub : frontier (innerFaceSet f) ⊆ planarDrawingSet H ν γH := by
    intro z hz
    have hzD : z ∈ planarDrawingSet G ν γ := frontier_faceSet_subset hD_closed f.1 hz
    rw [mem_planarDrawingSet_iff] at hzD ⊢
    rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
    · exact Or.inl hv
    · by_cases hza : z = ν a
      · exact Or.inl ⟨a, hza.symm⟩
      · by_cases hzb : z = ν b
        · exact Or.inl ⟨b, hzb.symm⟩
        · have hzioo : z ∈ γ hab '' Ioo (0 : unitInterval) 1 := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc hab)]
            exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
          have hinc_ab : s(a, b) ∈ innerFaceEdges f :=
            ⟨hab, z, (hD.edgeInterior_mk hab).symm ▸ hzioo, hz⟩
          have hH_adj : H.Adj a b := by
            change s(a, b) ∈ H.edgeSet; rwa [hH_edges]
          exact Or.inr ⟨a, b, hH_adj, hz_ab⟩
  refine ⟨hfr_sub, ?_⟩
  by_contra hno_cyc
  have hacyc : H.IsAcyclic := fun v c hc ↦ hno_cyc ⟨v, c, hc⟩
  have hH_euler := hDH.euler_formula
  have hH_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hFH_one : Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) = 1 := by omega
  have hFH_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
    (Nat.card_eq_one_iff_unique.mp hFH_one).1
  obtain ⟨x, hx⟩ := nonempty_innerFaceSet f
  let fout := outerFaceComponent G ν γ
  have hf_ne_out : f.1 ≠ fout :=
    fun hEq ↦ f.2 (hEq ▸ faceSet_outerFaceComponent G ν γ)
  obtain ⟨y, hy⟩ := nonempty_faceSet fout
  have hcompl_sub : (planarDrawingSet G ν γ)ᶜ ⊆ (planarDrawingSet H ν γH)ᶜ :=
    compl_subset_compl.mpr (planarDrawingSet_mono hH_le)
  have hxH : x ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f.1 hx)
  have hyH : y ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl fout hy)
  have hcomp_eq : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x =
      connectedComponentIn (planarDrawingSet H ν γH)ᶜ y :=
    (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH hyH).mp
      (Subsingleton.elim _ _)
  have hy_in_comp : y ∈ connectedComponentIn (planarDrawingSet H ν γH)ᶜ x :=
    hcomp_eq ▸ mem_connectedComponentIn hyH
  have hcomp_sub_f : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x ⊆ innerFaceSet f := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_innerFaceSet f) ⟨x, mem_connectedComponentIn hxH, hx⟩ ?_
    intro z ⟨hzcl, hzcomp⟩
    rw [closure_eq_self_union_frontier] at hzcl
    rcases hzcl with hzf | hzfr
    · exact hzf
    · exact (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
  have hy_in_f : y ∈ innerFaceSet f := hcomp_sub_f hy_in_comp
  obtain ⟨xf, hxf, hf1, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
  obtain ⟨xf', hxf', hf2, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn fout
  rw [innerFaceSet_def, hfeq] at hy_in_f
  rw [hf'eq] at hy
  exact hf_ne_out (faceSet_injective (by
    rw [hfeq, hf'eq]
    exact (connectedComponentIn_eq hy_in_f).trans (connectedComponentIn_eq hy).symm))

/-- Converting a `SimpleGraph.Walk.IsCycle` into a `ChenYuPlanar.IsSimpleCycle` vertex list. -/
theorem walk_cycle_to_simpleCycle_list {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) :
    let L := c.support.dropLast
    ChenYuPlanar.IsSimpleCycle G L ∧
      L.length = c.length ∧
      (∀ x : V, x ∈ L ↔ x ∈ c.support) ∧
      ChenYuPlanar.cycleEdgeSet L = {e | e ∈ c.edges} := by
  let L := c.support.dropLast
  have hlen_pos : 0 < c.length := by have := hc.three_le_length; omega
  have hsupp_len : c.support.length = c.length + 1 := Walk.length_support c
  have hL_len : L.length = c.length := by
    dsimp [L]; rw [List.length_dropLast, hsupp_len]; omega
  have hL_get : ∀ (i : ℕ) (hi : i < L.length), L[i]'hi = c.getVert i := by
    intro i hi
    dsimp [L]
    rw [List.getElem_dropLast]
    exact (Walk.getVert_eq_support_getElem c (by omega)).symm
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp at heq
    rw [hL_get i hi, hL_get j hj] at heq
    exact Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) heq)
  have hadj_L : ∀ (i : ℕ) (hi : i < L.length),
      G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    rw [hL_get i hi, hL_get _ (Nat.mod_lt _ (by omega))]
    by_cases hi1 : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt hi1]
      exact Walk.adj_getVert_succ c (by omega)
    · have him : i + 1 = L.length := by omega
      rw [him, Nat.mod_self]
      have hlast : c.getVert i = c.penultimate := by
        dsimp [Walk.penultimate]; congr 1; omega
      rw [hlast, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
  have hmem_L : ∀ x : V, x ∈ L ↔ x ∈ c.support := by
    intro x
    constructor
    · intro hx; exact List.dropLast_subset _ hx
    · intro hx
      rw [Walk.mem_support_iff_exists_getVert] at hx
      obtain ⟨n, rfl, hn⟩ := hx
      by_cases hn_lt : n < c.length
      · rw [List.mem_iff_getElem]
        exact ⟨n, by omega, (hL_get n (by omega))⟩
      · have hne_eq : n = c.length := by omega
        rw [hne_eq, Walk.getVert_length, ← Walk.getVert_zero c, List.mem_iff_getElem]
        exact ⟨0, by omega, hL_get 0 (by omega)⟩
  have hedges_L : ChenYuPlanar.cycleEdgeSet L = {e | e ∈ c.edges} := by
    ext e
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hL_get i hi, hL_get _ (Nat.mod_lt _ (by omega))]
      by_cases hi1 : i + 1 < L.length
      · rw [Nat.mod_eq_of_lt hi1]
        rw [← Walk.getElem_edges (h := by rw [Walk.length_edges]; omega)]
        exact List.getElem_mem _
      · have him : i + 1 = L.length := by omega
        rw [him, Nat.mod_self, Walk.getVert_zero]
        have hlen_eq : c.length = i + 1 := by omega
        have heq_end : s(c.getVert i, v) = s(c.getVert i, c.getVert (i + 1)) := by
          rw [← hlen_eq, Walk.getVert_length]
        rw [heq_end, ← Walk.getElem_edges (h := by rw [Walk.length_edges]; omega)]
        exact List.getElem_mem _
    · intro he
      rw [List.mem_iff_getElem] at he
      obtain ⟨i, hi, rfl⟩ := he
      rw [Walk.length_edges] at hi
      rw [Walk.getElem_edges (by rw [Walk.length_edges]; omega)]
      refine ⟨i, by omega, ?_⟩
      rw [hL_get i (by omega), hL_get _ (Nat.mod_lt _ (by omega))]
      by_cases hi1 : i + 1 < L.length
      · rw [Nat.mod_eq_of_lt hi1]
      · have him : i + 1 = L.length := by omega
        rw [him, Nat.mod_self, Walk.getVert_zero]
        have hlen_eq : i + 1 = c.length := by omega
        have hL_eq_c : L.length = c.length := hL_len
        rw [hL_eq_c, Walk.getVert_length]
  exact ⟨⟨hnodup, by rw [hL_len]; exact hc.three_le_length, hadj_L⟩, hL_len, hmem_L, hedges_L⟩

private lemma norm_smul_sub_le_of_norm_eq_one {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {s ρ : ℝ} (hs1 : 1 ≤ s) (hsρ : s ≤ ρ) :
    ‖(s : ℂ) * u - w‖ ≤ ‖(ρ : ℂ) * u - w‖ := by
  have hre : (u * starRingEnd ℂ w).re ≤ 1 := by
    calc (u * starRingEnd ℂ w).re ≤ ‖u * starRingEnd ℂ w‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖starRingEnd ℂ w‖ := norm_mul _ _
      _ = 1 := by rw [RingHomIsometric.norm_map, hu, hw, mul_one]
  have hsq : ∀ t : ℝ, ‖(t : ℂ) * u - w‖ ^ 2 =
      t ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * t * (u * starRingEnd ℂ w).re := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hdiff : ‖(ρ : ℂ) * u - w‖ ^ 2 - ‖(s : ℂ) * u - w‖ ^ 2 =
      (ρ - s) * (ρ + s - 2 * (u * starRingEnd ℂ w).re) := by
    rw [hsq ρ, hsq s, hu, hw]
    ring
  have hnonneg : 0 ≤ ‖(ρ : ℂ) * u - w‖ ^ 2 - ‖(s : ℂ) * u - w‖ ^ 2 := by
    rw [hdiff]
    exact mul_nonneg (by linarith) (by linarith)
  have hle_sq : ‖(s : ℂ) * u - w‖ ^ 2 ≤ ‖(ρ : ℂ) * u - w‖ ^ 2 := by linarith
  nlinarith [norm_nonneg ((s : ℂ) * u - w), norm_nonneg ((ρ : ℂ) * u - w)]

/-- On the unit circle, a sufficiently small open ball intersected with the exterior of the closed
unit disk is nonempty and preconnected. -/
theorem isPreconnected_ball_inter_compl_closedBall {w : ℂ} {r : ℝ}
    (hw : ‖w‖ = 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (Metric.ball w r ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
      IsPreconnected (Metric.ball w r ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) := by
  let S := Metric.ball w r ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ
  let z₀ : ℂ := ((1 + r / 2 : ℝ) : ℂ) * w
  have hz₀S : z₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : z₀ - w = ((r / 2 : ℝ) : ℂ) * w := by dsimp [z₀]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0),
        hw, mul_one]
      linarith
    · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      dsimp [z₀]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hw, mul_one]
      linarith
  have hjoined : ∀ y ∈ S, JoinedIn S y z₀ := by
    intro y ⟨hyB, hyOut⟩
    have hy_gt1 : 1 < ‖y‖ := by
      simpa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hyOut
    have hy_ne0 : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_gt1; linarith
    let u : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ) * y
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hy_eq : ((‖y‖ : ℝ) : ℂ) * u = y := by
      dsimp [u]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith),
        Complex.ofReal_one, one_mul]
    have hyw_lt : ‖y - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
    have huw_lt : ‖u - w‖ < r := by
      have h1 := norm_smul_sub_le_of_norm_eq_one hu_norm hw le_rfl hy_gt1.le
      rw [Complex.ofReal_one, one_mul, hy_eq] at h1
      exact lt_of_le_of_lt h1 hyw_lt
    let δ : ℝ := min ((‖y‖ - 1) / 2) ((r - ‖u - w‖) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let y₁ : ℂ := ((1 + δ : ℝ) : ℂ) * u
    let w₁ : ℂ := ((1 + δ : ℝ) : ℂ) * w
    have hseg1 : JoinedIn S y y₁ := by
      let p₁ : _root_.Path y y₁ :=
        { toFun := fun t ↦ (((1 - (t : ℝ)) * ‖y‖ + (t : ℝ) * (1 + δ) : ℝ) : ℂ) * u
          continuous_toFun := by fun_prop
          source' := by simp [hy_eq]
          target' := by simp [y₁] }
      refine ⟨p₁, fun t ↦ ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hs_ge1 : 1 ≤ (1 - (t : ℝ)) * ‖y‖ + (t : ℝ) * (1 + δ) := by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
          have := mul_le_mul_of_nonneg_left hy_gt1.le ht1
          have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + δ by linarith) ht0
          linarith
        have hs_le : (1 - (t : ℝ)) * ‖y‖ + (t : ℝ) * (1 + δ) ≤ ‖y‖ := by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
          have hδ1 : 1 + δ ≤ ‖y‖ := by
            have : δ ≤ (‖y‖ - 1) / 2 := min_le_left _ _
            linarith
          have := mul_le_mul_of_nonneg_left hδ1 ht0
          nlinarith
        have hle := norm_smul_sub_le_of_norm_eq_one hu_norm hw hs_ge1 hs_le
        rw [hy_eq] at hle
        exact lt_of_le_of_lt hle hyw_lt
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        change 1 < ‖(((1 - (t : ℝ)) * ‖y‖ + (t : ℝ) * (1 + δ) : ℝ) : ℂ) * u‖
        have hs_gt1 : 1 < (1 - (t : ℝ)) * ‖y‖ + (t : ℝ) * (1 + δ) := by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
          have h1 : (1 - (t : ℝ)) * 1 ≤ (1 - (t : ℝ)) * ‖y‖ :=
            mul_le_mul_of_nonneg_left hy_gt1.le ht1
          have h2 : (t : ℝ) * 1 < (t : ℝ) * (1 + δ) ∨ (t : ℝ) = 0 := by
            rcases eq_or_lt_of_le ht0 with ht0' | ht0'
            · exact Or.inr ht0'.symm
            · exact Or.inl (mul_lt_mul_of_pos_left (by linarith) ht0')
          rcases h2 with h2 | ht0'
          · linarith
          · rw [ht0']; linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          hu_norm, mul_one]
        exact hs_gt1
    have hseg2 : JoinedIn S y₁ w₁ := by
      let c_re : ℝ := (u * starRingEnd ℂ w).re
      have hsq_uw : ‖u - w‖ ^ 2 = 2 - 2 * c_re := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hu1 : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu_norm
          rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
        have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hw
          rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
        dsimp [c_re]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linarith
      have hc_gt_half : 1 / 2 < c_re := by
        have : ‖u - w‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - w)]
        linarith
      have hc_le1 : c_re ≤ 1 := by nlinarith [sq_nonneg ‖u - w‖]
      let vt : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * w
      have hvt_sq : ∀ t : ℝ, ‖vt t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * c_re := by
        intro t
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hu1 : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu_norm
          rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
        have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hw
          rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
        dsimp [vt, c_re]
        simp only [Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
          zero_mul, add_zero]
        nlinarith
      have hvt_pos : ∀ t : unitInterval, 0 < ‖vt t‖ := by
        intro t
        have hsq := hvt_sq t
        have hpos_sq : 0 < ‖vt t‖ ^ 2 := by nlinarith [t.2.1, t.2.2]
        nlinarith [norm_nonneg (vt t)]
      let gt : unitInterval → ℂ := fun t ↦ ((‖vt t‖⁻¹ : ℝ) : ℂ) * vt t
      have hgt_cont : Continuous gt := by
        refine Continuous.mul (Complex.continuous_ofReal.comp ?_) ?_
        · exact Continuous.inv₀ (continuous_norm.comp (by dsimp [vt]; fun_prop))
            fun t ↦ (hvt_pos t).ne'
        · dsimp [vt]; fun_prop
      have hgt0 : gt 0 = u := by
        dsimp [gt, vt]; simp [hu_norm]
      have hgt1 : gt 1 = w := by
        dsimp [gt, vt]; simp [hw]
      let p₂ : _root_.Path y₁ w₁ :=
        { toFun := fun t ↦ ((1 + δ : ℝ) : ℂ) * gt t
          continuous_toFun := continuous_const.mul hgt_cont
          source' := by simp [y₁, hgt0]
          target' := by simp [w₁, hgt1] }
      refine ⟨p₂, fun t ↦ ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hgt_norm : ‖gt t‖ = 1 := by
          dsimp [gt]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hvt_pos t)), inv_mul_cancel₀ (hvt_pos t).ne']
        have hgt_re : c_re ≤ (gt t * starRingEnd ℂ w).re := by
          have hvt_re : (vt t * starRingEnd ℂ w).re = (1 - (t : ℝ)) * c_re + (t : ℝ) := by
            have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
              have := congrArg (· ^ 2) hw
              rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
            dsimp [vt, c_re]
            rw [add_mul]
            simp only [Complex.add_re, mul_assoc, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, Complex.conj_im]
            linear_combination (t : ℝ) * hw1
          have hgt_re_eq : (gt t * starRingEnd ℂ w).re =
              ‖vt t‖⁻¹ * ((1 - (t : ℝ)) * c_re + (t : ℝ)) := by
            dsimp [gt]
            rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, hvt_re]
          rw [hgt_re_eq]
          have hpoly : ((1 - (t : ℝ)) * c_re + (t : ℝ)) ^ 2 - c_re ^ 2 * ‖vt t‖ ^ 2 =
              (t : ℝ) * (1 - c_re ^ 2) * ((t : ℝ) + 2 * c_re * (1 - (t : ℝ))) := by
            rw [hvt_sq t]; ring
          have h1c2 : 0 ≤ 1 - c_re ^ 2 := by nlinarith
          have hlin_pos : 0 ≤ (t : ℝ) + 2 * c_re * (1 - (t : ℝ)) := by nlinarith [t.2.1, t.2.2]
          have hdiff_nn : 0 ≤ ((1 - (t : ℝ)) * c_re + (t : ℝ)) ^ 2 - c_re ^ 2 * ‖vt t‖ ^ 2 := by
            rw [hpoly]
            exact mul_nonneg (mul_nonneg t.2.1 h1c2) hlin_pos
          have hprod_le : c_re * ‖vt t‖ ≤ (1 - (t : ℝ)) * c_re + (t : ℝ) := by
            have hvt_nn := (hvt_pos t).le
            have hc_nn : 0 ≤ c_re := by linarith
            have hrhs_nn : 0 ≤ (1 - (t : ℝ)) * c_re + (t : ℝ) := by nlinarith [t.2.1, t.2.2]
            nlinarith [mul_nonneg hc_nn hvt_nn]
          rw [mul_comm ‖vt t‖⁻¹ _]
          exact (le_mul_inv_iff₀ (hvt_pos t)).mpr hprod_le
        have hgt_dist : ‖gt t - w‖ ≤ ‖u - w‖ := by
          have hsq_gt : ‖gt t - w‖ ^ 2 = 2 - 2 * (gt t * starRingEnd ℂ w).re := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have hg1 : (gt t).re ^ 2 + (gt t).im ^ 2 = 1 := by
              have := congrArg (· ^ 2) hgt_norm
              rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
            have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
              have := congrArg (· ^ 2) hw
              rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this; linarith
            simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
              Complex.conj_im]
            linarith
          nlinarith [norm_nonneg (gt t - w), norm_nonneg (u - w)]
        calc ‖p₂ t - w‖ = ‖((1 + δ : ℝ) : ℂ) * gt t - w‖ := rfl
          _ = ‖(gt t - w) + (δ : ℂ) * gt t‖ := by congr 1; push_cast; ring
          _ ≤ ‖gt t - w‖ + ‖(δ : ℂ) * gt t‖ := norm_add_le _ _
          _ = ‖gt t - w‖ + δ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos,
              hgt_norm, mul_one]
          _ ≤ ‖u - w‖ + (r - ‖u - w‖) / 2 := add_le_add hgt_dist (min_le_right _ _)
          _ < r := by linarith
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        have hgt_norm : ‖gt t‖ = 1 := by
          dsimp [gt]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hvt_pos t)), inv_mul_cancel₀ (hvt_pos t).ne']
        change 1 < ‖((1 + δ : ℝ) : ℂ) * gt t‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          hgt_norm, mul_one]
        linarith
    have hseg3 : JoinedIn S w₁ z₀ := by
      let p₃ : _root_.Path w₁ z₀ :=
        { toFun := fun t ↦ (((1 - (t : ℝ)) * (1 + δ) + (t : ℝ) * (1 + r / 2) : ℝ) : ℂ) * w
          continuous_toFun := by fun_prop
          source' := by simp [w₁]
          target' := by simp [z₀] }
      refine ⟨p₃, fun t ↦ ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hdiff_w : p₃ t - w =
            (((1 - (t : ℝ)) * δ + (t : ℝ) * (r / 2) : ℝ) : ℂ) * w := by
          dsimp [p₃]; push_cast; ring
        have hδ_lt : δ < r := by
          have : δ ≤ (r - ‖u - w‖) / 2 := min_le_right _ _
          linarith [norm_nonneg (u - w)]
        have hpos_c : 0 < (1 - (t : ℝ)) * δ + (t : ℝ) * (r / 2) := by
          rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
          · rw [← ht0]; simpa using hδ_pos
          · have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
            have := mul_nonneg ht1 hδ_pos.le
            have := mul_pos ht0 (half_pos hr0)
            linarith
        rw [hdiff_w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_c,
          hw, mul_one]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        have : (1 - (t : ℝ)) * δ ≤ (1 - (t : ℝ)) * r := mul_le_mul_of_nonneg_left hδ_lt.le ht1
        have : (t : ℝ) * (r / 2) ≤ (t : ℝ) * (r / 2) := le_rfl
        nlinarith
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        change 1 < ‖(((1 - (t : ℝ)) * (1 + δ) + (t : ℝ) * (1 + r / 2) : ℝ) : ℂ) * w‖
        have hgt1' : 1 < (1 - (t : ℝ)) * (1 + δ) + (t : ℝ) * (1 + r / 2) := by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
          have h1 : (1 - (t : ℝ)) * 1 ≤ (1 - (t : ℝ)) * (1 + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) ht1
          have h2 : (t : ℝ) * 1 ≤ (t : ℝ) * (1 + r / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) ht0
          rcases eq_or_lt_of_le ht0 with ht0' | ht0'
          · rw [← ht0']; linarith
          · have h2' : (t : ℝ) * 1 < (t : ℝ) * (1 + r / 2) :=
              mul_lt_mul_of_pos_left (by linarith) ht0'
            linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          hw, mul_one]
        exact hgt1'
    exact (hseg1.trans hseg2).trans hseg3
  have hpath : IsPathConnected S :=
    ⟨z₀, hz₀S, fun {y} hy ↦ (hjoined y hy).symm⟩
  exact ⟨⟨z₀, hz₀S⟩, hpath.isConnected.isPreconnected⟩

/-- Every edge on a Jordan cycle curve has at most two incident complementary faces, one inside
and one outside. -/
theorem edge_on_cycleCurve_two_side_faces [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C)
    {u v : V} (huv : G.Adj u v) (heC : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C) :
    ∃ f_in f_out : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ,
      faceSet (planarDrawingSet G ν γ) f_in ⊆
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C) ∧
      faceSet (planarDrawingSet G ν γ) f_out ⊆
        TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) ∧
      ∀ f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ,
        (edgeInterior γ s(u, v) ∩ frontier (faceSet (planarDrawingSet G ν γ) f)).Nonempty →
          f = f_in ∨ f = f_out := by
  classical
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC
  obtain ⟨Φ, hΦS, hΦB, hΦCB⟩ := hJC.exists_homeomorph_image_sphere
  let D_G := planarDrawingSet G ν γ
  let H := G.deleteEdges {s(u, v)}
  let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (deleteEdges_le _ h')
  let D_H := planarDrawingSet H ν γH
  let e_open := γ huv '' Ioo (0 : unitInterval) 1
  have hDG_eq : D_G = D_H ∪ e_open := by
    ext z
    simp only [D_G, D_H, e_open, mem_union, mem_planarDrawingSet_iff]
    constructor
    · rintro (hv | ⟨a, b, hab, hz⟩)
      · exact Or.inl (Or.inl hv)
      · by_cases heq : s(a, b) = s(u, v)
        · have hz_uv : z ∈ range (γ huv) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · rwa [← hD.range_symm huv]
          by_cases hzu : z = ν u
          · exact Or.inl (Or.inl ⟨u, hzu.symm⟩)
          · by_cases hzv : z = ν v
            · exact Or.inl (Or.inl ⟨v, hzv.symm⟩)
            · right
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc huv)]
              exact ⟨hz_uv, fun hm ↦ hm.elim hzu hzv⟩
        · exact Or.inl (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz⟩)
    · rintro ((hv | ⟨a, b, hab, hz⟩) | hz)
      · exact Or.inl hv
      · exact Or.inr ⟨a, b, deleteEdges_le _ hab, hz⟩
      · exact Or.inr ⟨u, v, huv, image_subset_range _ _ hz⟩
  have hdisj_HE : Disjoint D_H e_open := by
    refine Set.disjoint_left.mpr fun z hzH hzE ↦ ?_
    rw [mem_planarDrawingSet_iff] at hzH
    rcases hzH with ⟨w, rfl⟩ | ⟨a, b, hab, hz_ab⟩
    · exact hD.vertex_notMem_image_Ioo huv w hzE
    · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne huv (deleteEdges_le _ hab) hne)
        hzE hz_ab
  have hJ_sub_DG : J ⊆ D_G := by
    intro z hz
    rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    obtain ⟨a, b, hab, _, hzab⟩ := hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩)
  let D_G' := Φ.symm '' D_G
  let D_H' := Φ.symm '' D_H
  let e' := Φ.symm '' e_open
  have hDG'_eq : D_G' = D_H' ∪ e' := by
    dsimp [D_G', D_H', e']
    rw [← Set.image_union, hDG_eq]
  have hDG'_closed : IsClosed D_G' :=
    (isCompact_planarDrawingSet.image Φ.symm.continuous).isClosed
  have hDH'_closed : IsClosed D_H' :=
    (isCompact_planarDrawingSet.image Φ.symm.continuous).isClosed
  have hdisj' : Disjoint D_H' e' := Set.disjoint_image_of_injective Φ.symm.injective hdisj_HE
  have he'_sub_sph : e' ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzJ : z ∈ J :=
      ChenYuPlanar.edge_range_subset_cycleCurve huv heC (image_subset_range _ _ hz)
    rw [← hΦS] at hzJ
    obtain ⟨w, hw, rfl⟩ := hzJ
    rwa [Φ.symm_apply_apply]
  have hsph_sub : Metric.sphere (0 : ℂ) 1 ⊆ D_G' := by
    intro w hw
    exact ⟨Φ w, hJ_sub_DG (hΦS ▸ mem_image_of_mem Φ hw), Φ.symm_apply_apply w⟩
  have he'_conn : IsConnected e' := by
    have hIoo_ne : (Ioo (0 : unitInterval) 1).Nonempty :=
      ⟨⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩⟩
    exact ⟨(hIoo_ne.image (γ huv)).image Φ.symm,
      (isPreconnected_Ioo.image _ (γ huv).continuous.continuousOn).image _
        Φ.symm.continuous.continuousOn⟩
  have hr_ex : ∀ w ∈ e', ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Disjoint (Metric.ball w r) D_H' := by
    intro w hw
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hDH'_closed.isOpen_compl w
      (Set.disjoint_right.mp hdisj' hw)
    exact ⟨min (r / 2) (1 / 2), lt_min (half_pos hr_pos) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      Set.disjoint_left.mpr fun z hz hzH ↦
        hr_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr_pos.le)) hz) hzH⟩
  choose r hr_pos hr_lt1 hr_disj using hr_ex
  have hside_in : ∀ (w : ℂ) (hw : w ∈ e'),
      (Metric.ball w (r w hw) ∩ Metric.ball (0 : ℂ) 1).Nonempty ∧
        IsPreconnected (Metric.ball w (r w hw) ∩ Metric.ball (0 : ℂ) 1) ∧
        Metric.ball w (r w hw) ∩ Metric.ball (0 : ℂ) 1 ⊆ D_G'ᶜ := by
    intro w hw
    have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (he'_sub_sph hw)
    let z : ℂ := ((1 - r w hw / 2 : ℝ) : ℂ) * w
    have hz_mem : z ∈ Metric.ball w (r w hw) ∩ Metric.ball (0 : ℂ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : z - w = -((r w hw / 2 : ℝ) : ℂ) * w := by dsimp [z]; push_cast; ring
        rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos (hr_pos w hw)), hnorm, mul_one]
        linarith [hr_pos w hw]
      · rw [Metric.mem_ball, dist_zero_right]
        dsimp [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [hr_lt1 w hw]), hnorm, mul_one]
        linarith [hr_pos w hw]
    refine ⟨⟨z, hz_mem⟩, ((convex_ball w _).inter (convex_ball 0 1)).isPreconnected, ?_⟩
    intro y ⟨hy1, hy2⟩ hyG
    rw [hDG'_eq] at hyG
    rcases hyG with hyH | hyE
    · exact Set.disjoint_left.mp (hr_disj w hw) hy1 hyH
    · have h1 := mem_sphere_zero_iff_norm.mp (he'_sub_sph hyE)
      have h2 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy2
      linarith
  have hside_out : ∀ (w : ℂ) (hw : w ∈ e'),
      (Metric.ball w (r w hw) ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
        IsPreconnected (Metric.ball w (r w hw) ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) ∧
        Metric.ball w (r w hw) ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ D_G'ᶜ := by
    intro w hw
    obtain ⟨hne, hpre⟩ := isPreconnected_ball_inter_compl_closedBall
      (mem_sphere_zero_iff_norm.mp (he'_sub_sph hw)) (hr_pos w hw) (hr_lt1 w hw)
    refine ⟨hne, hpre, fun y ⟨hy1, hy2⟩ hyG ↦ ?_⟩
    rw [hDG'_eq] at hyG
    rcases hyG with hyH | hyE
    · exact Set.disjoint_left.mp (hr_disj w hw) hy1 hyH
    · exact hy2 (Metric.sphere_subset_closedBall (he'_sub_sph hyE))
  choose zin hzin using fun w hw ↦ (hside_in w hw).1
  choose zout hzout using fun w hw ↦ (hside_out w hw).1
  let Cin : ∀ (w : ℂ), w ∈ e' → Set ℂ := fun w hw ↦ connectedComponentIn D_G'ᶜ (zin w hw)
  let Cout : ∀ (w : ℂ), w ∈ e' → Set ℂ := fun w hw ↦ connectedComponentIn D_G'ᶜ (zout w hw)
  have hPin_sub_Cin : ∀ (w : ℂ) (hw : w ∈ e'),
      Metric.ball w (r w hw) ∩ Metric.ball (0 : ℂ) 1 ⊆ Cin w hw :=
    fun w hw ↦ (hside_in w hw).2.1.subset_connectedComponentIn (hzin w hw) (hside_in w hw).2.2
  have hPout_sub_Cout : ∀ (w : ℂ) (hw : w ∈ e'),
      Metric.ball w (r w hw) ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ Cout w hw :=
    fun w hw ↦ (hside_out w hw).2.1.subset_connectedComponentIn (hzout w hw) (hside_out w hw).2.2
  have hcl_ball : ∀ w ∈ Metric.sphere (0 : ℂ) 1, w ∈ closure (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact Metric.sphere_subset_closedBall hw
  have hcl_out : ∀ w ∈ Metric.sphere (0 : ℂ) 1, w ∈ closure (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    intro w hw
    have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let z : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * w
    refine ⟨z, ?_, ?_⟩
    · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hnorm, mul_one]
      linarith
    · rw [dist_eq_norm]
      have : w - z = -((ε / 2 : ℝ) : ℂ) * w := by dsimp [z]; push_cast; ring
      rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), hnorm, mul_one]
      linarith
  have hCin_step : ∀ (w₁ : ℂ) (hw₁ : w₁ ∈ e') (w₂ : ℂ) (hw₂ : w₂ ∈ e'),
      w₂ ∈ Metric.ball w₁ (r w₁ hw₁) → Cin w₁ hw₁ = Cin w₂ hw₂ := by
    intro w₁ hw₁ w₂ hw₂ hw₂_mem
    obtain ⟨y, hyB, hy01⟩ := _root_.mem_closure_iff.mp (hcl_ball w₂ (he'_sub_sph hw₂))
      (Metric.ball w₁ (r w₁ hw₁) ∩ Metric.ball w₂ (r w₂ hw₂))
      (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨hw₂_mem, Metric.mem_ball_self (hr_pos w₂ hw₂)⟩
    exact (connectedComponentIn_eq (hPin_sub_Cin w₁ hw₁ ⟨hyB.1, hy01⟩)).trans
      (connectedComponentIn_eq (hPin_sub_Cin w₂ hw₂ ⟨hyB.2, hy01⟩)).symm
  have hCout_step : ∀ (w₁ : ℂ) (hw₁ : w₁ ∈ e') (w₂ : ℂ) (hw₂ : w₂ ∈ e'),
      w₂ ∈ Metric.ball w₁ (r w₁ hw₁) → Cout w₁ hw₁ = Cout w₂ hw₂ := by
    intro w₁ hw₁ w₂ hw₂ hw₂_mem
    obtain ⟨y, hyB, hy01⟩ := _root_.mem_closure_iff.mp (hcl_out w₂ (he'_sub_sph hw₂))
      (Metric.ball w₁ (r w₁ hw₁) ∩ Metric.ball w₂ (r w₂ hw₂))
      (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨hw₂_mem, Metric.mem_ball_self (hr_pos w₂ hw₂)⟩
    exact (connectedComponentIn_eq (hPout_sub_Cout w₁ hw₁ ⟨hyB.1, hy01⟩)).trans
      (connectedComponentIn_eq (hPout_sub_Cout w₂ hw₂ ⟨hyB.2, hy01⟩)).symm
  obtain ⟨w₀, hw₀⟩ := he'_conn.nonempty
  let Uin' := Cin w₀ hw₀
  let Uout' := Cout w₀ hw₀
  have hCin_const : ∀ (w : ℂ) (hw : w ∈ e'), Cin w hw = Uin' := by
    let A := ⋃ (w : ℂ) (hw : w ∈ e') (_ : Cin w hw = Uin'), Metric.ball w (r w hw)
    let B := ⋃ (w : ℂ) (hw : w ∈ e') (_ : Cin w hw ≠ Uin'), Metric.ball w (r w hw)
    have hA_open : IsOpen A := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hB_open : IsOpen B := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hcov : e' ⊆ A ∪ B := fun w hw ↦ by
      by_cases hEq : Cin w hw = Uin'
      · exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
          mem_iUnion.mpr ⟨hEq, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
          mem_iUnion.mpr ⟨hEq, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩)
    have hA_ne : (e' ∩ A).Nonempty := ⟨w₀, hw₀, mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀,
      mem_iUnion.mpr ⟨rfl, Metric.mem_ball_self (hr_pos w₀ hw₀)⟩⟩⟩⟩
    intro w hw
    by_contra hne
    have hB_ne : (e' ∩ B).Nonempty := ⟨w, hw, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
      mem_iUnion.mpr ⟨hne, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩⟩
    obtain ⟨w', hw', hw'A, hw'B⟩ := he'_conn.isPreconnected A B hA_open hB_open hcov hA_ne hB_ne
    simp only [A, B, mem_iUnion] at hw'A hw'B
    obtain ⟨w₁, hw₁, h1eq, hw'1⟩ := hw'A
    obtain ⟨w₂, hw₂, h2ne, hw'2⟩ := hw'B
    exact h2ne
      ((hCin_step w₂ hw₂ w' hw' hw'2).trans ((hCin_step w₁ hw₁ w' hw' hw'1).symm.trans h1eq))
  have hCout_const : ∀ (w : ℂ) (hw : w ∈ e'), Cout w hw = Uout' := by
    let A := ⋃ (w : ℂ) (hw : w ∈ e') (_ : Cout w hw = Uout'), Metric.ball w (r w hw)
    let B := ⋃ (w : ℂ) (hw : w ∈ e') (_ : Cout w hw ≠ Uout'), Metric.ball w (r w hw)
    have hA_open : IsOpen A := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hB_open : IsOpen B := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hcov : e' ⊆ A ∪ B := fun w hw ↦ by
      by_cases hEq : Cout w hw = Uout'
      · exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
          mem_iUnion.mpr ⟨hEq, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
          mem_iUnion.mpr ⟨hEq, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩)
    have hA_ne : (e' ∩ A).Nonempty := ⟨w₀, hw₀, mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀,
      mem_iUnion.mpr ⟨rfl, Metric.mem_ball_self (hr_pos w₀ hw₀)⟩⟩⟩⟩
    intro w hw
    by_contra hne
    have hB_ne : (e' ∩ B).Nonempty := ⟨w, hw, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw,
      mem_iUnion.mpr ⟨hne, Metric.mem_ball_self (hr_pos w hw)⟩⟩⟩⟩
    obtain ⟨w', hw', hw'A, hw'B⟩ := he'_conn.isPreconnected A B hA_open hB_open hcov hA_ne hB_ne
    simp only [A, B, mem_iUnion] at hw'A hw'B
    obtain ⟨w₁, hw₁, h1eq, hw'1⟩ := hw'A
    obtain ⟨w₂, hw₂, h2ne, hw'2⟩ := hw'B
    exact h2ne
      ((hCout_step w₂ hw₂ w' hw' hw'2).trans ((hCout_step w₁ hw₁ w' hw' hw'1).symm.trans h1eq))
  have hzin₀_DG' : zin w₀ hw₀ ∈ D_G'ᶜ := (hside_in w₀ hw₀).2.2 (hzin w₀ hw₀)
  have hzout₀_DG' : zout w₀ hw₀ ∈ D_G'ᶜ := (hside_out w₀ hw₀).2.2 (hzout w₀ hw₀)
  have hΦ_zin : Φ (zin w₀ hw₀) ∈ D_Gᶜ := fun h ↦ hzin₀_DG' ⟨Φ (zin w₀ hw₀), h, Φ.symm_apply_apply _⟩
  have hΦ_zout : Φ (zout w₀ hw₀) ∈ D_Gᶜ :=
    fun h ↦ hzout₀_DG' ⟨Φ (zout w₀ hw₀), h, Φ.symm_apply_apply _⟩
  let f_in : ConnectedComponents ↥D_Gᶜ := ConnectedComponents.mk ⟨Φ (zin w₀ hw₀), hΦ_zin⟩
  let f_out : ConnectedComponents ↥D_Gᶜ := ConnectedComponents.mk ⟨Φ (zout w₀ hw₀), hΦ_zout⟩
  have hD_compl_img : Φ '' D_G'ᶜ = D_Gᶜ := by
    rw [Set.image_compl_eq Φ.bijective]
    congr 1
    dsimp [D_G']
    rw [Set.image_image]; simp
  have hf_in_eq : faceSet D_G f_in = Φ '' Uin' := by
    dsimp [f_in, Uin', Cin]
    rw [faceSet_mk hΦ_zin, ← hD_compl_img, Φ.image_connectedComponentIn hzin₀_DG']
  have hf_out_eq : faceSet D_G f_out = Φ '' Uout' := by
    dsimp [f_out, Uout', Cout]
    rw [faceSet_mk hΦ_zout, ← hD_compl_img, Φ.image_connectedComponentIn hzout₀_DG']
  have hUin'_sub : Uin' ⊆ Metric.ball (0 : ℂ) 1 := by
    have hdisj_sph : Uin' ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ :=
      (connectedComponentIn_subset D_G'ᶜ _).trans (compl_subset_compl.mpr hsph_sub)
    have hcov : Uin' ⊆ Metric.ball (0 : ℂ) 1 ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
      rcases lt_or_gt_of_ne (mem_sphere_zero_iff_norm.not.mp (hdisj_sph hz)) with hlt | hgt
      · exact Or.inl (by rwa [Metric.mem_ball, dist_zero_right])
      · exact Or.inr (by rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le])
    intro z hz
    by_contra hzB
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_connectedComponentIn (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1)ᶜ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      hcov ⟨zin w₀ hw₀, mem_connectedComponentIn hzin₀_DG', (hzin w₀ hw₀).2⟩
      ⟨z, hz, (hcov hz).resolve_left hzB⟩
    exact hy2 (Metric.ball_subset_closedBall hy1)
  have hUout'_sub : Uout' ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    have hdisj_sph : Uout' ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ :=
      (connectedComponentIn_subset D_G'ᶜ _).trans (compl_subset_compl.mpr hsph_sub)
    have hcov : Uout' ⊆ Metric.ball (0 : ℂ) 1 ∪ (Metric.closedBall (0 : ℂ) 1)ᶜ := fun z hz ↦ by
      rcases lt_or_gt_of_ne (mem_sphere_zero_iff_norm.not.mp (hdisj_sph hz)) with hlt | hgt
      · exact Or.inl (by rwa [Metric.mem_ball, dist_zero_right])
      · exact Or.inr (by rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le])
    intro z hz
    by_contra hzOut
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_connectedComponentIn (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1)ᶜ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      hcov ⟨z, hz, (hcov hz).resolve_right hzOut⟩
      ⟨zout w₀ hw₀, mem_connectedComponentIn hzout₀_DG', (hzout w₀ hw₀).2⟩
    exact hy2 (Metric.ball_subset_closedBall hy1)
  refine ⟨f_in, f_out, ?_, ?_, fun f hinc ↦ ?_⟩
  · rw [hf_in_eq, TauCeti.jordanInside_def, ← hΦB]
    exact Set.image_mono hUin'_sub
  · rw [hf_out_eq, TauCeti.jordanOutside_def, ← hΦCB, ← Set.image_compl_eq Φ.bijective]
    exact Set.image_mono hUout'_sub
  · rw [hD.edgeInterior_mk huv] at hinc
    obtain ⟨z, hz_e, hz_fr⟩ := hinc
    let w := Φ.symm z
    have hw_e' : w ∈ e' := ⟨z, hz_e, rfl⟩
    have hw_cl : w ∈ closure (Φ.symm '' faceSet D_G f) := by
      rw [← Φ.symm.image_closure]
      exact mem_image_of_mem Φ.symm hz_fr.1
    obtain ⟨y, hy_ball, hy_f'⟩ := _root_.mem_closure_iff.mp hw_cl (Metric.ball w (r w hw_e'))
      Metric.isOpen_ball (Metric.mem_ball_self (hr_pos w hw_e'))
    obtain ⟨yf, hyf_f, rfl⟩ := hy_f'
    have hyf_DG : yf ∈ D_Gᶜ := faceSet_subset_compl f hyf_f
    have hy_not_sph : Φ.symm yf ∉ Metric.sphere (0 : ℂ) 1 := by
      intro hsph
      have hJ_yf : yf ∈ J := by
        rw [← hΦS]
        exact ⟨Φ.symm yf, hsph, Φ.apply_symm_apply yf⟩
      exact hyf_DG (hJ_sub_DG hJ_yf)
    obtain ⟨xf, hxf_DG, hf_eq, hface_f⟩ := exists_faceSet_eq_connectedComponentIn f
    rw [hface_f] at hyf_f
    rcases lt_or_gt_of_ne (mem_sphere_zero_iff_norm.not.mp hy_not_sph) with hlt | hgt
    · have hy_in : Φ.symm yf ∈ Uin' := by
        rw [← hCin_const w hw_e']
        exact hPin_sub_Cin w hw_e' ⟨hy_ball, by rwa [Metric.mem_ball, dist_zero_right]⟩
      have hyf_fin : yf ∈ faceSet D_G f_in := by
        rw [hf_in_eq]
        exact ⟨Φ.symm yf, hy_in, Φ.apply_symm_apply yf⟩
      left
      apply faceSet_injective
      obtain ⟨xi, hxi, hfi_eq, hfi⟩ := exists_faceSet_eq_connectedComponentIn f_in
      rw [hfi] at hyf_fin
      rw [hface_f, hfi]
      have h1 := connectedComponentIn_eq hyf_f
      have h2 := connectedComponentIn_eq hyf_fin
      exact h1.trans (by dsimp [D_G]; exact h2.symm)
    · have hy_out : Φ.symm yf ∈ Uout' := by
        rw [← hCout_const w hw_e']
        exact hPout_sub_Cout w hw_e' ⟨hy_ball,
          by rwa [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]⟩
      have hyf_fout : yf ∈ faceSet D_G f_out := by
        rw [hf_out_eq]
        exact ⟨Φ.symm yf, hy_out, Φ.apply_symm_apply yf⟩
      right
      apply faceSet_injective
      obtain ⟨xo, hxo, hfo_eq, hfo⟩ := exists_faceSet_eq_connectedComponentIn f_out
      rw [hfo] at hyf_fout
      rw [hface_f, hfo]
      have h1 := connectedComponentIn_eq hyf_f
      have h2 := connectedComponentIn_eq hyf_fout
      exact h1.trans (by dsimp [D_G]; exact h2.symm)

end InnerFaceBoundingCycle

end Papers.arxiv_2310_00557
