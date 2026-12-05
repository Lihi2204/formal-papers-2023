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

public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import Papers.arxiv_2310_00557.FaceBoundary
import Papers.arxiv_2310_00557.FaceEnclosure
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents

/-!
# Bounding Induced Cycles of Innerfaces

This module proves `exists_bounding_cycle_of_innerFace`: every innerface `f` of a finite
outerplanar plane drawing `(ν, γ)` of `G` is bounded by an induced simple cycle `c` of `G` of
length `faceSize f ≥ 3`, with `innerFaceSet f` equal to the Jordan inside of `c` and
`frontier (innerFaceSet f)` equal to the curve of `c`.

## Main declarations

- `Papers.arxiv_2310_00557.exists_bounding_cycle_of_innerFace`

## Source correspondence

- `outerplanarck.tex`, lines 66–76.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Bounding induced cycles of innerfaces in outerplanar plane drawings -/

section InnerFaceBoundingCycle

variable {V : Type*}

/-- **Inner-face bounding cycle theorem**: in any finite outerplanar plane drawing `(ν, γ)` of `G`,
every innerface `f : InnerFace G ν γ` is bounded by a simple cycle `c` of `G` such that:
1. `c` is an **induced** simple cycle of `G` (every edge of `G` between two vertices of `c.support`
   belongs to `c.edges`),
2. `faceSize f = c.length` (so `3 ≤ faceSize f`),
3. `innerFaceEdges f = {e | e ∈ c.edges}`,
4. `innerFaceSet f = TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C)` is the planar Jordan
   inside of `c`'s Jordan curve trace, and `frontier (innerFaceSet f)` is that Jordan curve. -/
theorem exists_bounding_cycle_of_innerFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) :
    ∃ (v : V) (c : G.Walk v v) (C : List V),
      c.IsCycle ∧
      ChenYuPlanar.IsSimpleCycle G C ∧
      C = c.support.dropLast ∧
      faceSize f = c.length ∧
      3 ≤ faceSize f ∧
      innerFaceEdges f = {e | e ∈ c.edges} ∧
      (∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges) ∧
      innerFaceSet f = TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C) ∧
      frontier (innerFaceSet f) = ChenYuPlanar.cycleCurve ν γ C := by
  classical
  have hD := hO.isPlanarDrawing
  obtain ⟨hfr_H, ⟨v, c₀, hc₀⟩⟩ := innerFace_subgraph_cycle_aux hD f
  let H := G.deleteEdges (G.edgeSet \ innerFaceEdges f)
  have hH_le : H ≤ G := deleteEdges_le _
  have hH_edges : H.edgeSet = innerFaceEdges f := by
    rw [edgeSet_deleteEdges]
    exact sdiff_sdiff_eq_self (innerFaceEdges_subset_edgeSet f)
  let c : G.Walk v v := c₀.map (Hom.ofLE hH_le)
  have hc : c.IsCycle := hc₀.map (fun _ _ h ↦ h)
  have hc_edges_sub : {e | e ∈ c.edges} ⊆ innerFaceEdges f := by
    intro e he
    dsimp [c] at he
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have heH : e' ∈ H.edgeSet := Walk.edges_subset_edgeSet c₀ he'
    have hmap : Sym2.map (Hom.ofLE hH_le) e' = e' := by
      induction e' using Sym2.ind with | _ a b => rfl
    rw [hmap]
    rwa [hH_edges] at heH
  obtain ⟨hC_simp, hC_len, hC_mem, hC_edges⟩ := walk_cycle_to_simpleCycle_list hc
  let C := c.support.dropLast
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC_simp
  have hJ_sub_D : J ⊆ planarDrawingSet G ν γ := by
    intro z hz
    rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    obtain ⟨a, b, hab, _, hzab⟩ := hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩)
  have hf_disj_J : Disjoint (innerFaceSet f) J :=
    (disjoint_innerFaceSet_planarDrawingSet f).mono_right hJ_sub_D
  have hf_conn : IsConnected (innerFaceSet f) := by
    obtain ⟨x, hx, -, hEq⟩ := exists_faceSet_eq_connectedComponentIn f.1
    rw [innerFaceSet_def, hEq]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have hcl_Ioo : ∀ {a b : ℂ} (α : _root_.Path a b),
      a ∈ closure (α '' Ioo (0 : unitInterval) 1) ∧
        b ∈ closure (α '' Ioo (0 : unitInterval) 1) := by
    intro a b α
    have h0 : α 0 ∈ closure (α '' Ioo (0 : unitInterval) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp α.continuous 0 ε hε
      let t' : unitInterval := ⟨min (δ / 2) (1 / 2),
        ⟨le_min (half_pos hδ_pos).le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
      have ht'0 : (0 : unitInterval) < t' :=
        Subtype.mk_lt_mk.mpr (lt_min (half_pos hδ_pos) (by norm_num))
      have ht'1 : t' < (1 : unitInterval) :=
        Subtype.mk_lt_mk.mpr ((min_le_right _ _).trans_lt (by norm_num))
      refine ⟨α t', ⟨t', ⟨ht'0, ht'1⟩, rfl⟩, ?_⟩
      rw [_root_.dist_comm]
      apply hδ
      rw [Subtype.dist_eq, Real.dist_eq]
      change |min (δ / 2) (1 / 2) - 0| < δ
      rw [sub_zero, abs_of_pos (lt_min (half_pos hδ_pos) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have h1 : α 1 ∈ closure (α '' Ioo (0 : unitInterval) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp α.continuous 1 ε hε
      let s := min (δ / 2) (1 / 2)
      have hs0 : 0 < s := lt_min (half_pos hδ_pos) (by norm_num)
      have hs_half : s ≤ 1 / 2 := min_le_right _ _
      let t' : unitInterval := ⟨1 - s, ⟨by linarith, by linarith⟩⟩
      have ht'0 : (0 : unitInterval) < t' := Subtype.mk_lt_mk.mpr (by linarith)
      have ht'1 : t' < (1 : unitInterval) := Subtype.mk_lt_mk.mpr (by linarith)
      refine ⟨α t', ⟨t', ⟨ht'0, ht'1⟩, rfl⟩, ?_⟩
      rw [_root_.dist_comm]
      apply hδ
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(1 - s) - 1| < δ
      rw [show (1 - s) - 1 = -s by ring, abs_neg, abs_of_pos hs0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact ⟨by convert h0 using 1; exact α.source.symm, by convert h1 using 1; exact α.target.symm⟩
  have hwalkPath_range_sub : ∀ {a b : V} (p : G.Walk a b),
      range (walkPath γ p) ⊆ planarDrawingSet G ν γ := by
    intro a b p
    induction p with
    | nil =>
      rw [walkPath_nil, _root_.Path.refl_range]
      rintro z rfl
      exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩)
    | @cons u v w huv q ih =>
      cases q with
      | nil =>
        rw [walkPath_cons_nil]
        intro z hz
        exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz⟩)
      | cons h' q' =>
        rw [walkPath_cons_cons, _root_.Path.trans_range]
        exact union_subset (fun z hz ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz⟩)) ih
  have hf_sub_inside : innerFaceSet f ⊆ TauCeti.jordanInside J :=
    innerFaceSet_subset_jordanInside_of_cycle hO f hc_edges_sub hC_simp hC_len hC_edges
  have hno_vertex_inside : ∀ w : V, ν w ∉ TauCeti.jordanInside J := by
    intro w hw
    obtain ⟨z, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp
      (hO.vertex_mem_closure_outerFace w) (TauCeti.jordanInside J) hJC.isOpen_jordanInside hw
    exact mem_outerFace_iff.mp hz_out
      (TauCeti.filledHull_mono hJ_sub_D (TauCeti.mem_jordanInside_iff.mp hz_in).1)
  have hchord_disj : ∀ ⦃a b : V⦄ (hab : G.Adj a b), s(a, b) ∉ ChenYuPlanar.cycleEdgeSet C →
      Disjoint (γ hab '' Ioo (0 : unitInterval) 1) (TauCeti.jordanInside J) := by
    intro a b hab he_notC
    have hdisj_eJ := ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD hab he_notC
    have he_conn : IsPreconnected (γ hab '' Ioo (0 : unitInterval) 1) :=
      (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).isPreconnected.image _
        (γ hab).continuous.continuousOn
    rcases hJC.subset_jordanInside_or_jordanOutside he_conn hdisj_eJ with hin | hout
    · exfalso
      have ha_fh : ν a ∈ TauCeti.filledHull J := by
        rw [← hJC.closure_jordanInside]
        exact closure_mono hin (hcl_Ioo (γ hab)).1
      have hb_fh : ν b ∈ TauCeti.filledHull J := by
        rw [← hJC.closure_jordanInside]
        exact closure_mono hin (hcl_Ioo (γ hab)).2
      have haC : a ∈ C := (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC_simp).mp
        (by
          by_contra ha_not
          exact hno_vertex_inside a (TauCeti.mem_jordanInside_iff.mpr ⟨ha_fh, ha_not⟩))
      have hbC : b ∈ C := (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC_simp).mp
        (by
          by_contra hb_not
          exact hno_vertex_inside b (TauCeti.mem_jordanInside_iff.mpr ⟨hb_fh, hb_not⟩))
      obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ_disjV, hQ_covV, hQ_covE, hQ_disjE⟩ :=
        hC_simp.split_at haC hbC hab.ne
      have hV₁R : ∀ x ∈ Q₁.support, x ∈ (Walk.cons hab .nil).support → x = a ∨ x = b := by
        intro x _ hx
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        exact hx
      have hVR₂ : ∀ x ∈ (Walk.cons hab .nil).support, x ∈ Q₂.support → x = a ∨ x = b := by
        intro x hx _
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        exact hx
      have hE₁R : ∀ e ∈ Q₁.edges, e ∉ (Walk.cons hab .nil).edges := fun e he1 heR ↦ by
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at heR
        exact he_notC ((hQ_covE s(a, b)).mpr (Or.inl (heR ▸ he1)))
      have hER₂ : ∀ e ∈ (Walk.cons hab .nil).edges, e ∉ Q₂.edges := fun e heR he2 ↦ by
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at heR
        exact he_notC ((hQ_covE s(a, b)).mpr (Or.inr (heR ▸ he2)))
      have htriad : TauCeti.IsThetaTriad
          (walkPath γ Q₁) (γ hab) (walkPath γ Q₂) := by
        have htriad' := ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hD hab.ne
          hQ₁ (Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]))
          hQ₂ hV₁R hVR₂ hQ_disjV hE₁R hER₂ hQ_disjE
        rwa [walkPath_cons_nil] at htriad'
      have hJ_eq : J = range (walkPath γ Q₁) ∪ range (walkPath γ Q₂) :=
        ChenYuPlanar.cycleCurve_eq_range_union hD hab.ne hQ_covE
      have hcross : γ hab '' Ioo (0 : unitInterval) 1 ⊆
          TauCeti.filledHull (range (walkPath γ Q₁) ∪
            range (walkPath γ Q₂)) \
            (range (walkPath γ Q₁) ∪ range (walkPath γ Q₂)) := by
        rw [← hJ_eq, ← TauCeti.jordanInside_def]
        exact hin
      have hsplit := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
      have hdisj_U := htriad.disjoint_inside_of_crosscut hcross
      have hf_in_sub : innerFaceSet f ⊆
          (TauCeti.filledHull (range (walkPath γ Q₁) ∪
            range (walkPath γ Q₂)) \
            (range (walkPath γ Q₁) ∪ range (walkPath γ Q₂))) \
            range (γ hab) := by
        intro z hz
        refine ⟨?_, fun hzg ↦ (disjoint_innerFaceSet_planarDrawingSet f).notMem_of_mem_left hz
          (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzg⟩))⟩
        rw [← hJ_eq, ← TauCeti.jordanInside_def]
        exact hf_sub_inside hz
      rw [hsplit] at hf_in_sub
      have hU₁_open : IsOpen (TauCeti.filledHull (range (walkPath γ Q₁) ∪
          range (γ hab)) \ (range (walkPath γ Q₁) ∪ range (γ hab))) := by
        rw [← TauCeti.jordanInside_def]
        exact htriad.isJordanCurve_union_left.isOpen_jordanInside
      have hU₂_open : IsOpen (TauCeti.filledHull (range (walkPath γ Q₂) ∪
          range (γ hab)) \ (range (walkPath γ Q₂) ∪ range (γ hab))) := by
        rw [← TauCeti.jordanInside_def]
        exact htriad.symm₂₃.isJordanCurve_union_mid.isOpen_jordanInside
      rcases hf_conn.isPreconnected.subset_or_subset hU₁_open hU₂_open hdisj_U hf_in_sub with
        hfU₁ | hfU₂
      · have hQ₂_nn : ¬ Q₂.Nil := Walk.not_nil_of_ne hab.ne
        let b' := Q₂.snd
        have hab' : G.Adj a b' := Q₂.adj_snd hQ₂_nn
        have he₂_Q₂ : s(a, b') ∈ Q₂.edges := by
          cases Q₂ with
          | nil => exact (hQ₂_nn Walk.Nil.nil).elim
          | cons _ p_tail => simp [b']
        have he₂_C : s(a, b') ∈ ChenYuPlanar.cycleEdgeSet C := (hQ_covE _).mpr (Or.inr he₂_Q₂)
        obtain ⟨_, z₂, hz₂_int, hz₂_fr⟩ := hc_edges_sub (hC_edges ▸ he₂_C)
        rw [hD.edgeInterior_mk hab'] at hz₂_int
        have hz₂_cl : z₂ ∈ TauCeti.filledHull
            (range (walkPath γ Q₁) ∪ range (γ hab)) := by
          have := closure_mono hfU₁ hz₂_fr.1
          rwa [← TauCeti.jordanInside_def,
            htriad.isJordanCurve_union_left.closure_jordanInside] at this
        have hz₂_J : z₂ ∈ J :=
          ChenYuPlanar.edge_range_subset_cycleCurve hab' he₂_C (image_subset_range _ _ hz₂_int)
        by_cases hz₂_in_bdy : z₂ ∈ range (walkPath γ Q₁) ∪ range (γ hab)
        · rcases hz₂_in_bdy with hzQ₁ | hzg
          · rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hzQ₁
            rcases hzQ₁ with hEq | ⟨u', v', hu'v', heQ₁, hzu'v'⟩
            · exact hD.vertex_notMem_image_Ioo hab' a (hEq ▸ hz₂_int)
            · have hne : s(a, b') ≠ s(u', v') := fun hEq ↦ hQ_disjE s(u', v') heQ₁ (hEq ▸ he₂_Q₂)
              exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hab' hu'v' hne)
                hz₂_int hzu'v'
          · have hne : s(a, b') ≠ s(a, b) := fun hEq ↦ he_notC (hEq ▸ he₂_C)
            exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hab' hab hne) hz₂_int hzg
        · have hz₂_U₁ : z₂ ∈ TauCeti.jordanInside
              (range (walkPath γ Q₁) ∪ range (γ hab)) :=
            TauCeti.mem_jordanInside_iff.mpr ⟨hz₂_cl, hz₂_in_bdy⟩
          have hz₂_in_J : z₂ ∈ TauCeti.jordanInside J := by
            rw [TauCeti.jordanInside_def, hJ_eq]
            have hsub := htriad.inside_eq_union_of_crosscut hcross
            have : TauCeti.filledHull (range (walkPath γ Q₁) ∪ range (γ hab)) \
                (range (walkPath γ Q₁) ∪ range (γ hab)) ⊆
                TauCeti.filledHull (range (walkPath γ Q₁) ∪
                  range (walkPath γ Q₂)) \
                  (range (walkPath γ Q₁) ∪ range (walkPath γ Q₂)) := by
              rw [hsub]
              exact subset_union_left.trans subset_union_left
            rw [TauCeti.jordanInside_def] at hz₂_U₁
            exact this hz₂_U₁
          exact (TauCeti.disjoint_jordanInside_self J).notMem_of_mem_left hz₂_in_J hz₂_J
      · have hQ₁_nn : ¬ Q₁.Nil := Walk.not_nil_of_ne hab.ne
        let b' := Q₁.snd
        have hab' : G.Adj a b' := Q₁.adj_snd hQ₁_nn
        have he₁_Q₁ : s(a, b') ∈ Q₁.edges := by
          cases Q₁ with
          | nil => exact (hQ₁_nn Walk.Nil.nil).elim
          | cons _ p_tail => simp [b']
        have he₁_C : s(a, b') ∈ ChenYuPlanar.cycleEdgeSet C := (hQ_covE _).mpr (Or.inl he₁_Q₁)
        obtain ⟨_, z₁, hz₁_int, hz₁_fr⟩ := hc_edges_sub (hC_edges ▸ he₁_C)
        rw [hD.edgeInterior_mk hab'] at hz₁_int
        have hz₁_cl : z₁ ∈ TauCeti.filledHull
            (range (walkPath γ Q₂) ∪ range (γ hab)) := by
          have := closure_mono hfU₂ hz₁_fr.1
          rwa [← TauCeti.jordanInside_def,
            htriad.symm₂₃.isJordanCurve_union_mid.closure_jordanInside] at this
        have hz₁_J : z₁ ∈ J :=
          ChenYuPlanar.edge_range_subset_cycleCurve hab' he₁_C (image_subset_range _ _ hz₁_int)
        by_cases hz₁_in_bdy : z₁ ∈ range (walkPath γ Q₂) ∪ range (γ hab)
        · rcases hz₁_in_bdy with hzQ₂ | hzg
          · rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hzQ₂
            rcases hzQ₂ with hEq | ⟨u', v', hu'v', heQ₂, hzu'v'⟩
            · exact hD.vertex_notMem_image_Ioo hab' a (hEq ▸ hz₁_int)
            · have hne : s(a, b') ≠ s(u', v') := fun hEq ↦ hQ_disjE s(a, b') he₁_Q₁ (hEq ▸ heQ₂)
              exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hab' hu'v' hne)
                hz₁_int hzu'v'
          · have hne : s(a, b') ≠ s(a, b) := fun hEq ↦ he_notC (hEq ▸ he₁_C)
            exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne hab' hab hne) hz₁_int hzg
        · have hz₁_U₂ : z₁ ∈ TauCeti.jordanInside
              (range (walkPath γ Q₂) ∪ range (γ hab)) :=
            TauCeti.mem_jordanInside_iff.mpr ⟨hz₁_cl, hz₁_in_bdy⟩
          have hz₁_in_J : z₁ ∈ TauCeti.jordanInside J := by
            rw [TauCeti.jordanInside_def, hJ_eq]
            have hsub := htriad.inside_eq_union_of_crosscut hcross
            have : TauCeti.filledHull (range (walkPath γ Q₂) ∪ range (γ hab)) \
                (range (walkPath γ Q₂) ∪ range (γ hab)) ⊆
                TauCeti.filledHull (range (walkPath γ Q₁) ∪
                  range (walkPath γ Q₂)) \
                  (range (walkPath γ Q₁) ∪ range (walkPath γ Q₂)) := by
              rw [hsub]
              exact subset_union_right.trans subset_union_left
            rw [TauCeti.jordanInside_def] at hz₁_U₂
            exact this hz₁_U₂
          exact (TauCeti.disjoint_jordanInside_self J).notMem_of_mem_left hz₁_in_J hz₁_J
    · exact Set.disjoint_left.mpr fun z hze hz_in ↦
        Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J) hz_in (hout hze)
  have hjordanInside_disj_D : Disjoint (TauCeti.jordanInside J) (planarDrawingSet G ν γ) := by
    refine Set.disjoint_left.mpr fun z hz_in hzD ↦ ?_
    rw [mem_planarDrawingSet_iff] at hzD
    rcases hzD with ⟨u, rfl⟩ | ⟨a, b, hab, hzab⟩
    · exact hno_vertex_inside u hz_in
    · by_cases heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C
      · exact (TauCeti.disjoint_jordanInside_self J).notMem_of_mem_left hz_in
          (ChenYuPlanar.edge_range_subset_cycleCurve hab heC hzab)
      · obtain ⟨t, rfl⟩ := hzab
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : unitInterval)) (b := 1) t.2 with
          rfl | rfl | ht
        · rw [(γ hab).source] at hz_in; exact hno_vertex_inside a hz_in
        · rw [(γ hab).target] at hz_in; exact hno_vertex_inside b hz_in
        · exact Set.disjoint_left.mp (hchord_disj hab heC) ⟨t, ht, rfl⟩ hz_in
  have hf_eq_jordanInside : innerFaceSet f = TauCeti.jordanInside J := by
    refine Subset.antisymm hf_sub_inside ?_
    obtain ⟨x, hx⟩ := nonempty_innerFaceSet f
    have hx_in : x ∈ TauCeti.jordanInside J := hf_sub_inside hx
    obtain ⟨xf, hxf, -, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
    rw [innerFaceSet_def, hfeq] at hx ⊢
    rw [connectedComponentIn_eq hx]
    have hin_conn : IsPreconnected (TauCeti.jordanInside J) :=
      hJC.isConnected_jordanInside.isPreconnected
    exact hin_conn.subset_connectedComponentIn hx_in
      (fun z hzD ↦ Set.disjoint_left.mp hjordanInside_disj_D hzD)
  have hfr_eq_J : frontier (innerFaceSet f) = J := by
    rw [hf_eq_jordanInside, TauCeti.jordanInside_def]
    exact hJC.frontier_filledHull_sdiff
  have hedges_eq : innerFaceEdges f = {e | e ∈ c.edges} := by
    refine Subset.antisymm (fun e he ↦ ?_) hc_edges_sub
    rcases he with ⟨heG, z, hze_int, hz_fr⟩
    rw [hfr_eq_J, ChenYuPlanar.mem_cycleCurve_iff] at hz_fr
    obtain ⟨a, b, hab, heC, hzab⟩ := hz_fr
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := heG
    rw [hD.edgeInterior_mk huv] at hze_int
    by_cases hEq : s(u, v) = s(a, b)
    · exact hC_edges ▸ (hEq ▸ heC)
    · exfalso
      obtain ⟨t, ht, htz⟩ := hze_int
      rw [← htz] at hzab
      have hend := hD.endpoints_of_mem_inter_range huv hab hEq (mem_range_self t) hzab
      rcases hend.1 with hEq0 | hEq1
      · exact hD.vertex_notMem_image_Ioo huv u ⟨t, ht, hEq0⟩
      · exact hD.vertex_notMem_image_Ioo huv v ⟨t, ht, hEq1⟩
  have hinduced : ∀ ⦃x y : V⦄, x ∈ c.support → y ∈ c.support → G.Adj x y → s(x, y) ∈ c.edges := by
    intro x y hx hy hxy
    by_contra hxy_not
    have hxy_notC : s(x, y) ∉ ChenYuPlanar.cycleEdgeSet C := hC_edges ▸ hxy_not
    have hxC : x ∈ C := (hC_mem x).mpr hx
    have hyC : y ∈ C := (hC_mem y).mpr hy
    have he_out : γ hxy '' Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanOutside J := by
      have hdisj_J := ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD hxy hxy_notC
      intro z hze
      have hne_J : z ∉ J := Set.disjoint_left.mp hdisj_J hze
      rw [TauCeti.jordanOutside_def, mem_compl_iff]
      intro hzf
      exact Set.disjoint_left.mp (hchord_disj hxy hxy_notC) hze
        (TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hne_J⟩)
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ_disjV, hQ_covV, hQ_covE, hQ_disjE⟩ :=
      hC_simp.split_at hxC hyC hxy.ne
    have hV₁R : ∀ z ∈ Q₁.support, z ∈ (Walk.cons hxy .nil).support → z = x ∨ z = y := by
      intro z _ hz
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz
    have hVR₂ : ∀ z ∈ (Walk.cons hxy .nil).support, z ∈ Q₂.support → z = x ∨ z = y := by
      intro z hz _
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact hz
    have hE₁R : ∀ e ∈ Q₁.edges, e ∉ (Walk.cons hxy .nil).edges := fun e he1 heR ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at heR
      exact hxy_notC ((hQ_covE s(x, y)).mpr (Or.inl (heR ▸ he1)))
    have hER₂ : ∀ e ∈ (Walk.cons hxy .nil).edges, e ∉ Q₂.edges := fun e heR he2 ↦ by
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at heR
      exact hxy_notC ((hQ_covE s(x, y)).mpr (Or.inr (heR ▸ he2)))
    have htriad : TauCeti.IsThetaTriad
        (walkPath γ Q₁) (γ hxy) (walkPath γ Q₂) := by
      have htriad' := ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hD hxy.ne
        hQ₁ (Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]))
        hQ₂ hV₁R hVR₂ hQ_disjV hE₁R hER₂ hQ_disjE
      rwa [walkPath_cons_nil] at htriad'
    have hJ_eq : J = range (walkPath γ Q₁) ∪ range (walkPath γ Q₂) :=
      ChenYuPlanar.cycleCurve_eq_range_union hD hxy.ne hQ_covE
    have hQ₁_len2 : 2 ≤ Q₁.length := by
      by_contra hlt
      have hlen1 : Q₁.length = 1 := by
        have hpos : 0 < Q₁.length := by
          cases Q₁ with
          | nil => exact (hxy.ne rfl).elim
          | cons _ _ => simp
        omega
      cases Q₁ with
      | nil => simp at hlen1
      | @cons _ w _ h1 q =>
        cases q with
        | cons _ _ => simp at hlen1
        | nil => exact hxy_notC ((hQ_covE _).mpr (Or.inl (by simp)))
    have hQ₂_len2 : 2 ≤ Q₂.length := by
      by_contra hlt
      have hlen1 : Q₂.length = 1 := by
        have hpos : 0 < Q₂.length := by
          cases Q₂ with
          | nil => exact (hxy.ne rfl).elim
          | cons _ _ => simp
        omega
      cases Q₂ with
      | nil => simp at hlen1
      | @cons _ w _ h1 q =>
        cases q with
        | cons _ _ => simp at hlen1
        | nil => exact hxy_notC ((hQ_covE _).mpr (Or.inr (by simp)))
    have h_no_vertex_inside' : ∀ {C' : Set ℂ}, TauCeti.IsJordanCurve C' →
        C' ⊆ planarDrawingSet G ν γ → ∀ u : V, ν u ∉ TauCeti.jordanInside C' := by
      intro C' hJC' hC'_sub u hu_in
      obtain ⟨z, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp
        (hO.vertex_mem_closure_outerFace u) (TauCeti.jordanInside C')
        hJC'.isOpen_jordanInside hu_in
      exact mem_outerFace_iff.mp hz_out
        (TauCeti.filledHull_mono hC'_sub (TauCeti.mem_jordanInside_iff.mp hz_in).1)
    have hQ₁_sub_D : range (walkPath γ Q₁) ⊆ planarDrawingSet G ν γ :=
      hwalkPath_range_sub Q₁
    have hQ₂_sub_D : range (walkPath γ Q₂) ⊆ planarDrawingSet G ν γ :=
      hwalkPath_range_sub Q₂
    have hxy_sub_D : range (γ hxy) ⊆ planarDrawingSet G ν γ := fun z hz ↦
      mem_planarDrawingSet_iff.mpr (Or.inr ⟨x, y, hxy, hz⟩)
    rcases htriad.crosscut_trichotomy with hcross | hcross | hcross
    · have hmid : γ hxy ⟨1 / 2, by norm_num, by norm_num⟩ ∈
          γ hxy '' Ioo (0 : unitInterval) 1 :=
        ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
      rw [← hJ_eq, ← TauCeti.jordanInside_def] at hcross
      exact (TauCeti.disjoint_jordanInside_jordanOutside J).notMem_of_mem_left
        (hcross hmid) (he_out hmid)
    · have hQ₂_snd_mem : ν Q₂.snd ∈ walkPath γ Q₂ '' Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_walkPath hQ₂ hxy.ne)]
        refine ⟨ChenYuPlanar.vertex_mem_range_walkPath hD Q₂
            (Walk.getVert_mem_support Q₂ 1), ?_⟩
        rintro (hEq | hEq)
        · have hx_eq := hD.injective_vertex hEq
          have h1 : Q₂.getVert 1 = Q₂.getVert 0 := by simpa using hx_eq
          have h01 : (1 : ℕ) = 0 := hQ₂.getVert_injOn
            (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega) h1
          omega
        · have hy_eq := hD.injective_vertex hEq
          have h1 : Q₂.getVert 1 = Q₂.getVert Q₂.length := by simpa using hy_eq
          have hlen : (1 : ℕ) = Q₂.length := hQ₂.getVert_injOn
            (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega) h1
          omega
      exact h_no_vertex_inside' htriad.isJordanCurve_union_left
        (union_subset hQ₁_sub_D hxy_sub_D) Q₂.snd (TauCeti.jordanInside_def _ ▸ hcross hQ₂_snd_mem)
    · have hQ₁_snd_mem : ν Q₁.snd ∈ walkPath γ Q₁ '' Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_walkPath hQ₁ hxy.ne)]
        refine ⟨ChenYuPlanar.vertex_mem_range_walkPath hD Q₁
            (Walk.getVert_mem_support Q₁ 1), ?_⟩
        rintro (hEq | hEq)
        · have hx_eq := hD.injective_vertex hEq
          have h1 : Q₁.getVert 1 = Q₁.getVert 0 := by simpa using hx_eq
          have h01 : (1 : ℕ) = 0 := hQ₁.getVert_injOn
            (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega) h1
          omega
        · have hy_eq := hD.injective_vertex hEq
          have h1 : Q₁.getVert 1 = Q₁.getVert Q₁.length := by simpa using hy_eq
          have hlen : (1 : ℕ) = Q₁.length := hQ₁.getVert_injOn
            (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega) h1
          omega
      have hcomm : range (γ hxy) ∪ range (walkPath γ Q₂) =
          range (walkPath γ Q₂) ∪ range (γ hxy) := union_comm _ _
      rw [hcomm, ← TauCeti.jordanInside_def] at hcross
      exact h_no_vertex_inside' htriad.symm₂₃.isJordanCurve_union_mid
        (union_subset hQ₂_sub_D hxy_sub_D) Q₁.snd (hcross hQ₁_snd_mem)
  have hfaceSize_eq : faceSize f = c.length := by
    rw [faceSize_def, hedges_eq]
    have hset : ({e | e ∈ c.edges} : Set (Sym2 V)) = (c.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  refine ⟨v, c, C, hc, hC_simp, rfl, hfaceSize_eq, ?_, hedges_eq, hinduced,
    hf_eq_jordanInside, hfr_eq_J⟩
  rw [hfaceSize_eq]
  exact hc.three_le_length

end InnerFaceBoundingCycle

end Papers.arxiv_2310_00557
