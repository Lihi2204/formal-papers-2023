/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.FacetCutDefs

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Convex.Between
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Convex.SimplicialComplex.Cone
import TauCeti.Analysis.Convex.SimplicialComplex.Glue

/-!
# Vertex-Preserving Polytope Triangulations and Walk/Cycle Displacement Helpers

Auxiliary geometric and graph-walk foundations for `GrowthPolytope.lean` (Inoue–Nakamura,
`arXiv:2310.19569`, Section 3.4 Proposition 3.14 `\label{prop:C2}` and Section 4.3 Lemma 4.13
`\label{lem:rs}`):

1. **Vertex-preserving pulling triangulation**: `exists_vertex_polytopeTriangulation` constructs,
   for every nonempty polytope $\sigma$ in a finite-dimensional real module-topology space, a
   polytope triangulation $T$ satisfying $\Delta.\mathrm{extremePoints}\ \mathbb{R} \subseteq
   \sigma.\mathrm{extremePoints}\ \mathbb{R}$ for all $\Delta \in T$.
2. **Path length and cycle/walk polytope displacement bounds**:
   `Walk.IsPath.length_le_card_sub_one`, `cycleDisplacement_mem_smul_growthPolytope`,
   `sum_cycleDisplacement_mem_smul_growthPolytope`, and `walk_displacement_mem_smul_growthPolytope`.
3. **Quotient walk covering and cycle-splicing lemmas**: `exists_walk_covering_list`,
   `exists_splice_closed_at_src`, and `exists_splice_finset_cycles_univ` for spanning walks in
   Proposition 3.14(2).
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

/-! ### 1. Vertex-Preserving Polytope Triangulations (Pulling Triangulation) -/

section VertexTriangulation

private lemma exists_vertex_simplicialComplex_euclidean {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) (hPne : P.Nonempty) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)),
      K.space = P ∧ K.faces.Finite ∧
      (⋃ s ∈ K.faces, (s : Set (EuclideanSpace ℝ (Fin d)))) ⊆ P.extremePoints ℝ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let V₀ : Finset E := hP.extremePoints_finite.toFinset
  let idx : V₀ ≃ Fin V₀.card := V₀.equivFin
  let FaceOf := {F : Set E // IsFace P F ∧ F.Nonempty}
  have hFace_fin : Finite FaceOf :=
    ((hP.finite_faces).subset
      (t := {F : Set E | IsFace P F ∧ F.Nonempty}) fun _ h ↦ h.1).to_subtype
  have hExt_sub (F : FaceOf) : F.1.extremePoints ℝ ⊆ (V₀ : Set E) := fun x hx ↦ by
    rw [F.2.1.extremePoints_eq] at hx
    exact hP.extremePoints_finite.mem_toFinset.mpr hx.1
  have hExt_ne (F : FaceOf) : (F.1.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hEq := (hP.of_isFace F.2.1).convexHull_extremePoints
    rw [hemp, convexHull_empty] at hEq
    exact F.2.2.ne_empty hEq
  let idxSet (F : FaceOf) : Finset (Fin V₀.card) :=
    (V₀.attach.filter fun v ↦ v.1 ∈ F.1.extremePoints ℝ).image idx
  have hidx_ne (F : FaceOf) : (idxSet F).Nonempty := by
    obtain ⟨x, hx⟩ := hExt_ne F
    have hxV : x ∈ V₀ := hExt_sub F hx
    exact ⟨idx ⟨x, hxV⟩, Finset.mem_image_of_mem idx
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩)⟩
  let minIdx (F : FaceOf) : Fin V₀.card := (idxSet F).min' (hidx_ne F)
  let p (F : FaceOf) : E := (idx.symm (minIdx F)).1
  have hp_mem (F : FaceOf) : p F ∈ F.1.extremePoints ℝ := by
    have hm : minIdx F ∈ idxSet F := Finset.min'_mem _ _
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp hm
    have hvs : idx.symm (minIdx F) = v := idx.symm_apply_eq.mpr hvi.symm
    dsimp only [p]
    rw [hvs]
    exact (Finset.mem_filter.mp hv).2
  have hp_in (F : FaceOf) : p F ∈ F.1 := extremePoints_subset (hp_mem F)
  have hp_P (F : FaceOf) : p F ∈ P.extremePoints ℝ := by
    have h := hp_mem F; rw [F.2.1.extremePoints_eq] at h; exact h.1
  have hp_eq {F₁ F₂ : FaceOf} (hsub : F₁.1 ⊆ F₂.1) (hmem : p F₂ ∈ F₁.1) : p F₁ = p F₂ := by
    have hsub_idx : idxSet F₁ ⊆ idxSet F₂ := by
      intro k hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      have hv1 : v.1 ∈ F₁.1.extremePoints ℝ := (Finset.mem_filter.mp hv).2
      rw [F₁.2.1.extremePoints_eq] at hv1
      have hv2 : v.1 ∈ F₂.1.extremePoints ℝ := by
        rw [F₂.2.1.extremePoints_eq]; exact ⟨hv1.1, hsub hv1.2⟩
      exact Finset.mem_image_of_mem idx (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv2⟩)
    have hle₁ : minIdx F₂ ≤ minIdx F₁ :=
      Finset.min'_le (idxSet F₂) (minIdx F₁) (hsub_idx (Finset.min'_mem _ _))
    have hp2_ext1 : p F₂ ∈ F₁.1.extremePoints ℝ := by
      rw [F₁.2.1.extremePoints_eq]; exact ⟨hp_P F₂, hmem⟩
    have hp2_V : p F₂ ∈ V₀ := hExt_sub F₁ hp2_ext1
    have hidx_p2 : idx ⟨p F₂, hp2_V⟩ = minIdx F₂ := by
      have h1 : (⟨p F₂, hp2_V⟩ : V₀) = idx.symm (minIdx F₂) := Subtype.ext rfl
      rw [h1, idx.apply_symm_apply]
    have hmem_idx1 : minIdx F₂ ∈ idxSet F₁ := by
      rw [← hidx_p2]
      exact Finset.mem_image_of_mem idx
        (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp2_ext1⟩)
    have hle₂ : minIdx F₁ ≤ minIdx F₂ := Finset.min'_le (idxSet F₁) (minIdx F₂) hmem_idx1
    dsimp only [p]
    rw [le_antisymm hle₂ hle₁]
  have hFace_ext (F : FaceOf) : IsExtreme ℝ P F.1 :=
    (hP.isFace_iff_convex_and_isExtreme.mp F.2.1).2
  let dimF (F : FaceOf) : ℕ := Module.finrank ℝ (vectorSpan ℝ F.1)
  have hdim_lt {F₁ F₂ : FaceOf} (hsub : F₁.1 ⊆ F₂.1) (hne : F₁.1 ≠ F₂.1) : dimF F₁ < dimF F₂ :=
    TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
      (hP.of_isFace F₁.2.1).convex F₁.2.2 hsub
      (disjoint_intrinsicInterior_of_isFace_ne F₁.2.1 F₂.2.1 hne)
  have hdim_le {F₁ F₂ : FaceOf} (hsub : F₁.1 ⊆ F₂.1) : dimF F₁ ≤ dimF F₂ :=
    Submodule.finrank_mono (vectorSpan_mono ℝ hsub)
  have hdim_lt_notMem {G F : FaceOf} (hG : G.1 ⊆ F.1 ∧ p F ∉ G.1) : dimF G < dimF F :=
    hdim_lt hG.1 fun hEq ↦ hG.2 (hEq ▸ hp_in F)
  have key : ∀ m : ℕ, ∃ K : {F : FaceOf // dimF F < m} → Geometry.SimplicialComplex ℝ E,
      (∀ F, (K F).space = F.1.1) ∧
      (∀ F, (K F).faces.Finite) ∧
      (∀ F, ∀ s ∈ (K F).faces, (s : Set E) ⊆ P.extremePoints ℝ) ∧
      (∀ F₁ F₂, F₁.1.1 ⊆ F₂.1.1 → (K F₂).restrict F₁.1.1 = K F₁) ∧
      (∀ F (s : Finset E), s ∈ (K F).faces ↔
        s.Nonempty ∧ (s.erase (p F.1) = ∅ ∨ ∃ (G : FaceOf) (hG : G.1 ⊆ F.1.1 ∧ p F.1 ∉ G.1),
          s.erase (p F.1) ∈ (K ⟨G, lt_trans (hdim_lt_notMem hG) F.2⟩).faces)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun F ↦ (Nat.not_lt_zero _ F.2).elim,
        fun F ↦ (Nat.not_lt_zero _ F.2).elim,
        fun F ↦ (Nat.not_lt_zero _ F.2).elim,
        fun F ↦ (Nat.not_lt_zero _ F.2).elim,
        fun F₁ ↦ (Nat.not_lt_zero _ F₁.2).elim,
        fun F ↦ (Nat.not_lt_zero _ F.2).elim⟩
    | succ m ih =>
      obtain ⟨K, hspace, hfin, hvert, hrest, hcone⟩ := ih
      have hex_eq (F : FaceOf) (hm : dimF F = m) :
          ∃ KF : Geometry.SimplicialComplex ℝ E,
            KF.space = F.1 ∧ KF.faces.Finite ∧
            (∀ s ∈ KF.faces, (s : Set E) ⊆ P.extremePoints ℝ) ∧
            (∀ s : Finset E, s ∈ KF.faces ↔
              s.Nonempty ∧ (s.erase (p F) = ∅ ∨ ∃ (G : FaceOf) (hG : G.1 ⊆ F.1 ∧ p F ∉ G.1),
                s.erase (p F) ∈ (K ⟨G, hm ▸ hdim_lt_notMem hG⟩).faces)) := by
        let J := {G : FaceOf // G.1 ⊆ F.1 ∧ p F ∉ G.1}
        have hJ_fin : Finite J := Finite.of_injective Subtype.val Subtype.val_injective
        let KG (G : J) : Geometry.SimplicialComplex ℝ E := K ⟨G.1, hm ▸ hdim_lt_notMem G.2⟩
        have hPair : Pairwise fun G₁ G₂ : J ↦ ∀ x ∈ (KG G₁).space ∩ (KG G₂).space,
            ∃ H, x ∈ H ∧ IsExtreme ℝ (KG G₁).space H ∧ IsExtreme ℝ (KG G₂).space H ∧
              (KG G₁).restrict H ≤ (KG G₂).restrict H := by
          intro G₁ G₂ _ x ⟨hx₁, hx₂⟩
          rw [hspace] at hx₁ hx₂
          let H_face : FaceOf := ⟨G₁.1.1 ∩ G₂.1.1, G₁.1.2.1.inter G₂.1.2.1, ⟨x, hx₁, hx₂⟩⟩
          have hH_lt : dimF H_face < m :=
            lt_of_le_of_lt (hdim_le Set.inter_subset_left) (hm ▸ hdim_lt_notMem G₁.2)
          refine ⟨H_face.1, ⟨hx₁, hx₂⟩, ?_, ?_, ?_⟩
          · dsimp only [KG]; rw [hspace]
            exact ⟨Set.inter_subset_left, fun a ha b hb c hc hab ↦
              ⟨ha, (hFace_ext G₂.1).left_mem_of_mem_openSegment
                (G₁.1.2.1.subset ha) (G₁.1.2.1.subset hb) hc.2 hab⟩⟩
          · dsimp only [KG]; rw [hspace]
            exact ⟨Set.inter_subset_right, fun a ha b hb c hc hab ↦
              ⟨(hFace_ext G₁.1).left_mem_of_mem_openSegment
                (G₂.1.2.1.subset ha) (G₂.1.2.1.subset hb) hc.1 hab, ha⟩⟩
          · dsimp only [KG]
            rw [hrest ⟨H_face, hH_lt⟩ ⟨G₁.1, _⟩ Set.inter_subset_left,
              hrest ⟨H_face, hH_lt⟩ ⟨G₂.1, _⟩ Set.inter_subset_right]
        let L := Geometry.SimplicialComplex.glue KG
          (Geometry.SimplicialComplex.inter_subset_convexHull_of_isExtreme hPair)
        have hL_space : L.space = ⋃ G : J, G.1.1 := by
          rw [Geometry.SimplicialComplex.space_glue]
          exact Set.iUnion_congr fun G ↦ hspace _
        have hApex : L.IsConeApex (p F) := by
          refine ⟨fun hpL ↦ ?_, fun x y hxL hyL hseg ↦ ?_⟩
          · rw [hL_space, Set.mem_iUnion] at hpL
            obtain ⟨G, hpG⟩ := hpL; exact G.2.2 hpG
          · by_contra hxy
            rw [hL_space, Set.mem_iUnion] at hxL hyL
            obtain ⟨Gx, hxGx⟩ := hxL
            obtain ⟨Gy, hyGy⟩ := hyL
            have hpx : p F ≠ x := fun hEq ↦ Gx.2.2 (hEq ▸ hxGx)
            have hopen : x ∈ openSegment ℝ (p F) y :=
              mem_openSegment_of_ne_left_right hpx (Ne.symm hxy) hseg
            exact Gx.2.2 ((hFace_ext Gx.1).left_mem_of_mem_openSegment
              (F.2.1.subset (hp_in F)) (Gy.1.2.1.subset hyGy) hxGx hopen)
        let KF := L.cone (p F) hApex
        refine ⟨KF, ?_, ?_, ?_, ?_⟩
        · rw [Geometry.SimplicialComplex.space_cone, hL_space]
          refine Set.Subset.antisymm (Set.insert_subset (hp_in F) ?_) fun x hxF ↦ ?_
          · rw [convexJoin_singleton_left]
            exact Set.iUnion₂_subset fun y hy ↦ by
              obtain ⟨G, hyG⟩ := Set.mem_iUnion.mp hy
              exact (hP.of_isFace F.2.1).convex.segment_subset (hp_in F) (G.2.1 hyG)
          · by_cases hxp : x = p F
            · exact Or.inl hxp
            have hF_poly : IsPolytope F.1 := hP.of_isFace F.2.1
            have hline_cont : Continuous (AffineMap.lineMap (p F) x : ℝ → E) := by
              have hfun : (AffineMap.lineMap (p F) x : ℝ → E) =
                  fun t : ℝ ↦ t • (x - p F) + p F :=
                funext fun t ↦ AffineMap.lineMap_apply_module' (p F) x t
              rw [hfun]
              exact (continuous_id.smul continuous_const).add continuous_const
            let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ AffineMap.lineMap (p F) x t ∈ F.1}
            have h1S : (1 : ℝ) ∈ S := ⟨le_rfl, by simp [hxF]⟩
            have hS_closed : IsClosed S :=
              isClosed_Ici.inter (hF_poly.isCompact.isClosed.preimage hline_cont)
            obtain ⟨R, hR⟩ :=
              Metric.isBounded_iff_subset_closedBall (c := p F).mp hF_poly.isCompact.isBounded
            have hnorm_pos : 0 < ‖x - p F‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
            have hS_bdd : BddAbove S := ⟨max 1 (R / ‖x - p F‖), fun t ⟨ht1, htF⟩ ↦ by
              have hdist : ‖AffineMap.lineMap (p F) x t - p F‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hR htF
              rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
                Real.norm_of_nonneg (zero_le_one.trans ht1)] at hdist
              exact le_trans ((le_div_iff₀ hnorm_pos).mpr hdist) (le_max_right _ _)⟩
            let T := sSup S
            have hTS : T ∈ S := hS_closed.csSup_mem ⟨1, h1S⟩ hS_bdd
            let z : E := AffineMap.lineMap (p F) x T
            have hzF : z ∈ F.1 := hTS.2
            let M := minimalFace F.1 z
            have hFM : IsFace F.1 M := isFace_minimalFace hF_poly hzF
            have hPM : IsFace P M := IsFace.trans hP F.2.1 hFM
            have hz_int : z ∈ intrinsicInterior ℝ M := mem_intrinsicInterior_minimalFace hF_poly hzF
            have hpM : p F ∉ M := fun hp_in_M ↦ by
              have hev : ∀ᶠ w in 𝓝 z, w ∈ affineSpan ℝ M → w ∈ M :=
                (TauCeti.mem_intrinsicInterior_iff_eventually.mp hz_int).2
              have hevT : ∀ᶠ t in 𝓝 T, AffineMap.lineMap (p F) x t ∈ affineSpan ℝ M →
                  AffineMap.lineMap (p F) x t ∈ M :=
                hline_cont.continuousAt.tendsto.eventually hev
              obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hevT
              let t' : ℝ := T + δ / 2
              have ht'_dist : dist t' T < δ := by
                rw [Real.dist_eq, show t' - T = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
                exact half_lt_self hδ_pos
              have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hTS.1
              have hx_aff : x ∈ affineSpan ℝ M := by
                have hx_eq : x = AffineMap.lineMap (p F) z T⁻¹ := by
                  dsimp only [z]
                  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
                    add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul,
                    sub_add_cancel]
                rw [hx_eq]
                exact AffineMap.lineMap_mem T⁻¹ (subset_affineSpan ℝ M hp_in_M)
                  (subset_affineSpan ℝ M (mem_minimalFace F.1 z))
              have ht'_aff : AffineMap.lineMap (p F) x t' ∈ affineSpan ℝ M :=
                AffineMap.lineMap_mem t' (subset_affineSpan ℝ M hp_in_M) hx_aff
              have ht'_M : AffineMap.lineMap (p F) x t' ∈ M := hδ ht'_dist ht'_aff
              have ht'_S : t' ∈ S := ⟨by dsimp only [t']; linarith [hTS.1], hFM.subset ht'_M⟩
              have ht'_le : t' ≤ T := le_csSup hS_bdd ht'_S
              dsimp only [t'] at ht'_le
              linarith
            let GM : J := ⟨⟨M, hPM, ⟨z, mem_minimalFace F.1 z⟩⟩, ⟨hFM.subset, hpM⟩⟩
            have hz_union : z ∈ ⋃ G : J, G.1.1 :=
              Set.mem_iUnion.mpr ⟨GM, mem_minimalFace F.1 z⟩
            exact Or.inr (mem_convexJoin.mpr
              ⟨p F, rfl, z, hz_union, TauCeti.mem_segment_lineMap_of_one_le hTS.1⟩)
        · rw [Geometry.SimplicialComplex.finite_faces_cone_iff]
          exact (Set.finite_iUnion fun G : J ↦ hfin _).subset fun s hs ↦
            Set.mem_iUnion.mpr ((Geometry.SimplicialComplex.mem_glue_faces _).mp hs)
        · intro s hs x hx
          rw [Geometry.SimplicialComplex.mem_cone_faces] at hs
          by_cases hxp : x = p F
          · exact hxp ▸ hp_P F
          · have hx_er : x ∈ s.erase (p F) := Finset.mem_erase.mpr ⟨hxp, hx⟩
            rcases hs.2 with hemp | hsL
            · rw [hemp] at hx_er; exact False.elim (Finset.notMem_empty x hx_er)
            · obtain ⟨G, hsG⟩ := (Geometry.SimplicialComplex.mem_glue_faces _).mp hsL
              exact hvert _ _ hsG hx_er
        · intro s
          rw [Geometry.SimplicialComplex.mem_cone_faces,
            Geometry.SimplicialComplex.mem_glue_faces]
          exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.imp id fun ⟨G, hG⟩ ↦ ⟨G.1, G.2, hG⟩⟩,
            fun ⟨hne, h⟩ ↦ ⟨hne, h.imp id fun ⟨G, hG, hsG⟩ ↦ ⟨⟨G, hG⟩, hsG⟩⟩⟩
      choose K_eq hK_eq using fun (F : {F : FaceOf // dimF F = m}) ↦ hex_eq F.1 F.2
      let K' (F : {F : FaceOf // dimF F < m + 1}) : Geometry.SimplicialComplex ℝ E :=
        if hlt : dimF F.1 < m then K ⟨F.1, hlt⟩
        else K_eq ⟨F.1, by omega⟩
      have hK'_lt (F : FaceOf) (h1 : dimF F < m) (h2 : dimF F < m + 1) :
          K' ⟨F, h2⟩ = K ⟨F, h1⟩ := by simp [K', h1]
      have hK'_eq (F : FaceOf) (h1 : dimF F = m) (h2 : dimF F < m + 1) :
          K' ⟨F, h2⟩ = K_eq ⟨F, h1⟩ := by
        have hn : ¬ dimF F < m := by omega
        simp [K', hn]
      refine ⟨K', ?_, ?_, ?_, ?_, ?_⟩
      · intro F
        by_cases hlt : dimF F.1 < m
        · rw [hK'_lt F.1 hlt F.2]; exact hspace _
        · have hm : dimF F.1 = m := by omega
          rw [hK'_eq F.1 hm F.2]; exact (hK_eq ⟨F.1, hm⟩).1
      · intro F
        by_cases hlt : dimF F.1 < m
        · rw [hK'_lt F.1 hlt F.2]; exact hfin _
        · have hm : dimF F.1 = m := by omega
          rw [hK'_eq F.1 hm F.2]; exact (hK_eq ⟨F.1, hm⟩).2.1
      · intro F s hs
        by_cases hlt : dimF F.1 < m
        · rw [hK'_lt F.1 hlt F.2] at hs; exact hvert _ s hs
        · have hm : dimF F.1 = m := by omega
          rw [hK'_eq F.1 hm F.2] at hs; exact (hK_eq ⟨F.1, hm⟩).2.2.1 s hs
      · intro F₁ F₂ hsub
        by_cases hlt₂ : dimF F₂.1 < m
        · have hlt₁ : dimF F₁.1 < m := lt_of_le_of_lt (hdim_le hsub) hlt₂
          rw [hK'_lt F₁.1 hlt₁ F₁.2, hK'_lt F₂.1 hlt₂ F₂.2]
          exact hrest ⟨F₁.1, hlt₁⟩ ⟨F₂.1, hlt₂⟩ hsub
        · have hm₂ : dimF F₂.1 = m := by omega
          by_cases hEq : F₁.1.1 = F₂.1.1
          · have hF_eq : F₁ = F₂ := Subtype.ext (Subtype.ext hEq)
            subst hF_eq
            refine Geometry.SimplicialComplex.restrict_eq_self_of_space_subset ?_
            rw [hK'_eq F₁.1 hm₂ F₁.2, (hK_eq ⟨F₁.1, hm₂⟩).1]
          · have hlt₁ : dimF F₁.1 < m := (hdim_lt hsub hEq).trans_eq hm₂
            rw [hK'_lt F₁.1 hlt₁ F₁.2, hK'_eq F₂.1 hm₂ F₂.2]
            ext s
            rw [Geometry.SimplicialComplex.mem_restrict_faces, (hK_eq ⟨F₂.1, hm₂⟩).2.2.2]
            by_cases hp_mem₁ : p F₂.1 ∈ F₁.1.1
            · have hp_same : p F₁.1 = p F₂.1 := hp_eq hsub hp_mem₁
              constructor
              · rintro ⟨⟨hne, hdisj⟩, hsF₁⟩
                rw [hcone ⟨F₁.1, hlt₁⟩ s]
                rcases hdisj with hemp | ⟨G, hG, hsG⟩
                · refine ⟨hne, Or.inl ?_⟩
                  rw [hp_same]; exact hemp
                · let s₀ := s.erase (p F₂.1)
                  have hs₀_ne : s₀.Nonempty :=
                    (K ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩).nonempty_of_mem_faces hsG
                  have hs₀_G : (s₀ : Set E) ⊆ G.1 :=
                    hspace ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩ ▸
                      (K ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩).subset_space hsG
                  have hs₀_F₁ : (s₀ : Set E) ⊆ F₁.1.1 :=
                    (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hsF₁
                  let H : FaceOf := ⟨G.1 ∩ F₁.1.1, G.2.1.inter F₁.1.2.1,
                    let ⟨w, hw⟩ := hs₀_ne; ⟨w, hs₀_G hw, hs₀_F₁ hw⟩⟩
                  have hH_sub : H.1 ⊆ F₁.1.1 ∧ p F₁.1 ∉ H.1 :=
                    ⟨Set.inter_subset_right, fun hpH ↦ hG.2 (hp_same ▸ hpH.1)⟩
                  have hH_lt : dimF H < m := lt_trans (hdim_lt_notMem hH_sub) hlt₁
                  refine ⟨hne, Or.inr ⟨H, hH_sub, ?_⟩⟩
                  rw [hp_same]
                  have hrest_HG := hrest ⟨H, hH_lt⟩ ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩
                    Set.inter_subset_left
                  rw [← hrest_HG, Geometry.SimplicialComplex.mem_restrict_faces]
                  exact ⟨hsG, Set.subset_inter hs₀_G hs₀_F₁⟩
              · intro hs_in
                have hsF₁ : (s : Set E) ⊆ F₁.1.1 :=
                  hspace ⟨F₁.1, hlt₁⟩ ▸ (K ⟨F₁.1, hlt₁⟩).subset_space hs_in
                obtain ⟨hne, hdisj⟩ := (hcone ⟨F₁.1, hlt₁⟩ s).mp hs_in
                rcases hdisj with hemp | ⟨G, hG, hsG⟩
                · refine ⟨⟨hne, Or.inl ?_⟩, hsF₁⟩
                  rw [← hp_same]; exact hemp
                · have hG₂ : G.1 ⊆ F₂.1.1 ∧ p F₂.1 ∉ G.1 :=
                    ⟨hG.1.trans hsub, by rw [← hp_same]; exact hG.2⟩
                  refine ⟨⟨hne, Or.inr ⟨G, hG₂, ?_⟩⟩, hsF₁⟩
                  rw [← hp_same]
                  exact hsG
            · constructor
              · rintro ⟨⟨hne, hdisj⟩, hsF₁⟩
                have hp_not_s : p F₂.1 ∉ s := fun hps ↦ hp_mem₁ (hsF₁ hps)
                rw [Finset.erase_eq_of_notMem hp_not_s] at hdisj
                obtain ⟨G, hG, hsG⟩ := hdisj.resolve_left hne.ne_empty
                have hs_G : (s : Set E) ⊆ G.1 :=
                  hspace ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩ ▸
                    (K ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩).subset_space hsG
                let H : FaceOf := ⟨G.1 ∩ F₁.1.1, G.2.1.inter F₁.1.2.1,
                  let ⟨w, hw⟩ := hne; ⟨w, hs_G hw, hsF₁ hw⟩⟩
                have hH_lt : dimF H < m := lt_of_le_of_lt (hdim_le Set.inter_subset_right) hlt₁
                have hsH : s ∈ (K ⟨H, hH_lt⟩).faces := by
                  rw [← hrest ⟨H, hH_lt⟩ ⟨G, hm₂ ▸ hdim_lt_notMem hG⟩ Set.inter_subset_left,
                    Geometry.SimplicialComplex.mem_restrict_faces]
                  exact ⟨hsG, Set.subset_inter hs_G hsF₁⟩
                rw [← hrest ⟨H, hH_lt⟩ ⟨F₁.1, hlt₁⟩ Set.inter_subset_right,
                  Geometry.SimplicialComplex.mem_restrict_faces] at hsH
                exact hsH.1
              · intro hsF₁_in
                have hsF₁ : (s : Set E) ⊆ F₁.1.1 :=
                  hspace ⟨F₁.1, hlt₁⟩ ▸ (K ⟨F₁.1, hlt₁⟩).subset_space hsF₁_in
                have hp_not_s : p F₂.1 ∉ s := fun hps ↦ hp_mem₁ (hsF₁ hps)
                refine ⟨⟨(K ⟨F₁.1, hlt₁⟩).nonempty_of_mem_faces hsF₁_in, Or.inr ?_⟩, hsF₁⟩
                rw [Finset.erase_eq_of_notMem hp_not_s]
                exact ⟨F₁.1, ⟨hsub, hp_mem₁⟩, hsF₁_in⟩
      · intro F s
        by_cases hlt : dimF F.1 < m
        · rw [hK'_lt F.1 hlt F.2, hcone ⟨F.1, hlt⟩ s]
          refine and_congr_right fun _ ↦ or_congr_right (exists_congr fun G ↦
            exists_congr fun hG ↦ ?_)
          rw [hK'_lt G (lt_trans (hdim_lt_notMem hG) hlt) _]
        · have hm : dimF F.1 = m := by omega
          rw [hK'_eq F.1 hm F.2, (hK_eq ⟨F.1, hm⟩).2.2.2 s]
          refine and_congr_right fun _ ↦ or_congr_right (exists_congr fun G ↦
            exists_congr fun hG ↦ ?_)
          rw [hK'_lt G (hm ▸ hdim_lt_notMem hG) _]
  obtain ⟨K, hspace, hfin, hvert, -, -⟩ := key (d + 1)
  let F_top : FaceOf := ⟨P, isFace_self P, hPne⟩
  have htop_lt : dimF F_top < d + 1 :=
    Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (n := d)))
  refine ⟨K ⟨F_top, htop_lt⟩, hspace _, hfin _, Set.iUnion₂_subset (hvert _)⟩

/-- Every nonempty polytope $\sigma$ in a finite-dimensional real module-topology space admits a
polytope triangulation $T$ whose simplex vertices all belong to
$V(\sigma) = \sigma.\mathrm{extremePoints}\ \mathbb{R}$ (`bound_v12.tex` Proposition 3.14(2),
line 701). -/
theorem exists_vertex_polytopeTriangulation {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] [FiniteDimensional ℝ E] {σ : Set E}
    (hσ : IsPolytope σ) (hσne : σ.Nonempty) :
    ∃ T : Set (Set E),
      IsPolytopeTriangulation σ T ∧ ∀ Δ ∈ T, Δ.extremePoints ℝ ⊆ σ.extremePoints ℝ := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  have hσ' : IsPolytope ((e : E → F) '' σ) := hσ.image_linearMap e.toLinearMap
  obtain ⟨K, hKs, hKfin, hKvert⟩ :=
    exists_vertex_simplicialComplex_euclidean hσ' (hσne.image e)
  obtain ⟨hT'₁, hT'₂⟩ :=
    isPolytopeTriangulation_of_simplicialComplex hσ' (hσne.image e) K hKfin hKs
  let T' : Set (Set F) :=
    {Δ | ∃ s ∈ K.faces, s.card = affineDim ((e : E → F) '' σ) + 1 ∧ Δ = convexHull ℝ (s : Set F)}
  refine ⟨(Set.image (e.symm : F → E)) '' T', ?_, ?_⟩
  · have hback := (isPolytopeTriangulation_image_continuousLinearEquiv e.symm ((e : E → F) '' σ)
      T').mpr hT'₁
    rwa [show ((e.symm : F → E) '' ((e : E → F) '' σ)) = σ by ext; simp] at hback
  · rintro _ ⟨Δ', hΔ', rfl⟩ x hx
    rw [← continuousLinearEquiv_image_extremePoints e.symm Δ'] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz_ext : z ∈ ((e : E → F) '' σ).extremePoints ℝ := hKvert (hT'₂ Δ' hΔ' hz)
    rw [← continuousLinearEquiv_image_extremePoints e σ] at hz_ext
    obtain ⟨w, hw, hwe⟩ := hz_ext
    simpa [← hwe] using hw

end VertexTriangulation

/-! ### 2. Path Length Bound and Cycle/Walk Polytope Displacement Bounds -/

namespace WeightedDirectedGraph

/-- On a finite vertex type, every path `p` satisfies `p.length ≤ Nat.card V - 1`. -/
theorem Walk.IsPath.length_le_card_sub_one {V E : Type*} [Finite V]
    {G : WeightedDirectedGraph V E} {p : G.Walk} (hp : p.IsPath) :
    p.length ≤ Nat.card V - 1 := by
  have h := hp.length_add_one_le_card
  omega

section CycleAndWalkBounds

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Every quotient cycle displacement $\mu(\langle q \rangle)$ lies in $w(q) \cdot P_\Gamma$
(`bound_v12.tex` line 1639). -/
theorem cycleDisplacement_mem_smul_growthPolytope (q : (G.quotientGraph L).cycles) :
    LatticeReal.coeLattice L (G.cycleDisplacement L q.1 q.2) ∈
      (q.1.weight : ℝ) • G.growthPolytope L :=
  Set.mem_smul_set.mpr
    ⟨G.cycleNormMap L q, G.cycleNormMap_mem_growthPolytope (L := L) q,
      G.weight_smul_cycleNormMap (L := L) q⟩

/-- Any nonnegative integer combination $\sum_{q \in s} a(q) \mu(\langle q \rangle)$ of cycle
displacements lies in $(\sum_{q \in s} a(q) w(q)) \cdot P_\Gamma$ (`bound_v12.tex` line 1655). -/
theorem sum_cycleDisplacement_mem_smul_growthPolytope
    (s : Finset (G.quotientGraph L).cycles) (a : (G.quotientGraph L).cycles → ℕ) :
    LatticeReal.coeLattice L (∑ q ∈ s, a q • G.cycleDisplacement L q.1 q.2) ∈
      ((∑ q ∈ s, a q * q.1.weight : ℕ) : ℝ) • G.growthPolytope L := by
  set W : ℕ := ∑ q ∈ s, a q * q.1.weight
  rcases Nat.eq_zero_or_pos W with hW0 | hW_pos
  · have hzero_sum : ∑ q ∈ s, a q • G.cycleDisplacement L q.1 q.2 = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hterm0 : a q * q.1.weight = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq).trans hW0.le)
      have ha0 : a q = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (G.cycle_weight_pos (L := L) q).ne'
      simp [ha0]
    rw [hzero_sum, map_zero, hW0, Nat.cast_zero]
    exact Set.mem_smul_set.mpr ⟨0, G.zero_mem_growthPolytope (L := L), zero_smul ℝ 0⟩
  · have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
    refine Set.mem_smul_set.mpr
      ⟨∑ q ∈ s, (((a q * q.1.weight : ℕ) : ℝ) / (W : ℝ)) • G.cycleNormMap L q, ?_, ?_⟩
    · refine (G.convex_growthPolytope (L := L)).sum_mem
        (fun q _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
        (fun q _ ↦ G.cycleNormMap_mem_growthPolytope (L := L) q)
      rw [← Finset.sum_div, ← Nat.cast_sum, div_self hW_ne]
    · rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hW_ne, Nat.cast_mul, mul_smul,
        G.weight_smul_cycleNormMap (L := L) q, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- The homology displacement of a nonnegative integer cycle chain equals the linear combination of
`G.cycleDisplacement L`. -/
theorem homologyMap_cycle_sum_eq (a : (G.quotientGraph L).cycles →₀ ℕ) :
    G.homologyMap L
      ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain, (G.quotientGraph L).cycle_sum_mem_homology1 a⟩ =
      ∑ c ∈ a.support, a c • G.cycleDisplacement L c.1 c.2 := by
  have : Module.Free ℤ L := hG_per.free_lattice
  obtain ⟨Φ₀, hΦ₀⟩ := G.exists_isPeriodicRealization L
  apply LatticeReal.coeLattice_injective (L := L)
  rw [G.coeLattice_homologyMap Φ₀ hΦ₀]
  change G.chainRealizationMap L Φ₀ hΦ₀ (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) = _
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  exact congrArg (a c • ·) (G.coeLattice_homologyMap Φ₀ hΦ₀
    ⟨c.1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle c.2⟩).symm

/-- The chain weight of a nonnegative integer cycle chain equals `∑ c ∈ a.support, a c * c.weight`.
-/
theorem chainWeight_cycle_sum_eq (a : (G.quotientGraph L).cycles →₀ ℕ) :
    (G.quotientGraph L).chainWeight (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) =
      ((∑ c ∈ a.support, a c * c.1.weight : ℕ) : ℤ) := by
  rw [Finsupp.sum, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [chainWeight_toChain]

/-- For any walk `p` in `G` whose quotient walk `p.toQuotient L` is closed, the displacement
`Φ p.tgt - Φ p.src` lies in `(p.weight : ℝ) • G.growthPolytope L`. -/
theorem walk_displacement_mem_smul_growthPolytope
    {Φ : V → LatticeReal L} (hΦ : IsPeriodicRealization L Φ) (p : G.Walk)
    (hclosed : (p.toQuotient L).src = (p.toQuotient L).tgt) :
    Φ p.tgt - Φ p.src ∈ (p.weight : ℝ) • G.growthPolytope L := by
  obtain ⟨q₀, a, _, _, _, _, _, hchain, hnil_eq⟩ := exists_walkablePair_of_walk (p.toQuotient L)
  rw [hnil_eq hclosed, Walk.toChain_nil, zero_add] at hchain
  let z_hom : (G.quotientGraph L).homology1 :=
    ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain, (G.quotientGraph L).cycle_sum_mem_homology1 a⟩
  have hchain_nil : (p.toQuotient L).toChain =
      ((Walk.nil G p.src).toQuotient L).toChain + z_hom.1 := by
    simpa [z_hom] using hchain
  obtain ⟨htgt_eq, hw_eq⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add
    (p := Walk.nil G p.src) (p' := p) rfl (by simpa using hclosed.symm) z_hom hchain_nil
  rw [Walk.nil_tgt] at htgt_eq
  rw [Walk.nil_weight, Nat.cast_zero, zero_add, G.chainWeight_cycle_sum_eq L a] at hw_eq
  have hw_nat : p.weight = ∑ c ∈ a.support, a c * c.1.weight := Int.ofNat_inj.mp hw_eq
  rw [htgt_eq, hΦ _ p.src, LatticeReal.vadd_sub_self, G.homologyMap_cycle_sum_eq L a, hw_nat]
  exact G.sum_cycleDisplacement_mem_smul_growthPolytope L a.support a

end CycleAndWalkBounds

/-! ### 3. Walk-Covering and Cycle-Splicing Helpers -/

/-- On a strongly connected graph `H`, for any finite list of vertices `l` and endpoints `s, t`,
there exists a walk from `s` to `t` visiting every vertex in `l`. -/
theorem exists_walk_covering_list {V' E' : Type*} {H : WeightedDirectedGraph V' E'}
    (hH : H.IsStronglyConnected) (l : List V') (s t : V') :
    ∃ q : H.Walk, q.src = s ∧ q.tgt = t ∧ {v | v ∈ l} ⊆ q.support := by
  induction l generalizing s with
  | nil =>
    obtain ⟨q, hqs, hqt⟩ := (H.isStronglyConnected_iff_exists_walk.mp hH) s t
    exact ⟨q, hqs, hqt, by simp⟩
  | cons u us ih =>
    obtain ⟨q₁, hq₁s, hq₁t⟩ := (H.isStronglyConnected_iff_exists_walk.mp hH) s u
    obtain ⟨q₂, hq₂s, hq₂t, hq₂supp⟩ := ih u
    refine ⟨q₁.append q₂ (hq₁t.trans hq₂s.symm), hq₁s, by simp [hq₂t], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [Walk.append_support]; exact Or.inl (hq₁t ▸ q₁.tgt_mem_support)
    · rw [Walk.append_support]; exact Or.inr (hq₂supp hv)

/-- Splicing a closed walk `c` into a walk `q` whose support contains `c.src` preserves endpoints,
enlarges support, and adds `c.toChain` in `Chain1`. -/
theorem exists_splice_closed_at_src {V' E' : Type*} {H : WeightedDirectedGraph V' E'}
    (q c : H.Walk) (hc : c.src = c.tgt) (hmem : c.src ∈ q.support) :
    ∃ q' : H.Walk, q'.src = q.src ∧ q'.tgt = q.tgt ∧
      q.support ⊆ q'.support ∧ q'.toChain = q.toChain + c.toChain := by
  rcases q with ⟨s, es, hchain, hhead⟩
  induction es generalizing s with
  | nil =>
    have hnil : (⟨s, [], hchain, hhead⟩ : H.Walk) = Walk.nil H s := rfl
    rw [hnil] at hmem ⊢
    have hcs : c.src = s := by simpa using hmem
    exact ⟨c, hcs, hc.symm.trans hcs, fun x hx ↦ by
      have hxs : x = s := by simpa using hx
      exact hxs ▸ hcs ▸ c.src_mem_support, by simp⟩
  | cons e es ih =>
    have hs : H.src e = s := hhead e rfl
    subst hs
    let q₁ : H.Walk :=
      ⟨H.tgt e, es, (List.isChain_cons.mp hchain).2, fun e₂ he₂ ↦ by
        cases es with
        | nil => simp at he₂
        | cons a as =>
          simp only [List.head?_cons, Option.some.injEq] at he₂
          exact he₂ ▸ (List.isChain_cons_cons.mp hchain).1.symm⟩
    have hsrc_q₁ : H.tgt e = q₁.src := rfl
    have hq_eq : (⟨H.src e, e :: es, hchain, hhead⟩ : H.Walk) = Walk.cons e q₁ hsrc_q₁ :=
      Walk.ext rfl rfl
    rw [hq_eq, Walk.cons_support, Set.mem_insert_iff] at hmem
    rcases hmem with hce | hcq₁
    · let q₀ : H.Walk := Walk.cons e q₁ hsrc_q₁
      let q' := c.append q₀ (hc.symm.trans hce)
      exact ⟨q', hce, by rw [hq_eq]; simp [q', q₀],
        fun x hx ↦ by
          rw [hq_eq] at hx; dsimp only [q', q₀]; rw [Walk.append_support]; exact Or.inr hx,
        by rw [hq_eq]; simp [q', q₀, add_comm]⟩
    · obtain ⟨q₁', hq₁'s, hq₁'t, hq₁'supp, hq₁'ch⟩ := ih (H.tgt e) q₁.valid.1 q₁.valid.2 hcq₁
      let q' := Walk.cons e q₁' (hsrc_q₁.trans hq₁'s.symm)
      refine ⟨q', rfl, by rw [hq_eq, Walk.cons_tgt, Walk.cons_tgt, hq₁'t], ?_, ?_⟩
      · rw [hq_eq, Walk.cons_support, Walk.cons_support]
        exact Set.insert_subset_insert hq₁'supp
      · rw [hq_eq, Walk.toChain_cons, Walk.toChain_cons, hq₁'ch, add_assoc]

/-- Splicing any finite nonnegative integer combination of cycles into a spanning walk `q`
(`q.support = Set.univ`) produces a spanning walk with the same endpoints and summed `toChain`. -/
theorem exists_splice_finset_cycles_univ {V' E' : Type*} {H : WeightedDirectedGraph V' E'}
    {ι : Type*} (s : Finset ι) (q : H.Walk) (hq_univ : q.support = Set.univ)
    (c : ι → H.cycles) (k : ι → ℕ) :
    ∃ q' : H.Walk, q'.src = q.src ∧ q'.tgt = q.tgt ∧ q'.support = Set.univ ∧
      q'.toChain = q.toChain + ∑ i ∈ s, (k i : ℤ) • (c i).1.toChain := by
  classical
  have hiter (q₀ : H.Walk) (hq₀ : q₀.support = Set.univ) (cy : H.cycles) (m : ℕ) :
      ∃ q' : H.Walk, q'.src = q₀.src ∧ q'.tgt = q₀.tgt ∧ q'.support = Set.univ ∧
        q'.toChain = q₀.toChain + (m : ℤ) • cy.1.toChain := by
    induction m with
    | zero => exact ⟨q₀, rfl, rfl, hq₀, by simp⟩
    | succ m ihm =>
      obtain ⟨qm, hqms, hqmt, hqmu, hqmch⟩ := ihm
      obtain ⟨q', hq's, hq't, hq'supp, hq'ch⟩ :=
        exists_splice_closed_at_src qm cy.1 cy.2.2.1 (hqmu ▸ Set.mem_univ _)
      refine ⟨q', hq's.trans hqms, hq't.trans hqmt,
        Set.eq_univ_of_univ_subset (hqmu ▸ hq'supp), ?_⟩
      rw [hq'ch, hqmch, Nat.cast_succ, add_smul, one_smul, add_assoc]
  induction s using Finset.induction_on with
  | empty => exact ⟨q, rfl, rfl, hq_univ, by simp⟩
  | insert a s has ih =>
    obtain ⟨q₁, hq₁s, hq₁t, hq₁u, hq₁ch⟩ := ih
    obtain ⟨q₂, hq₂s, hq₂t, hq₂u, hq₂ch⟩ := hiter q₁ hq₁u (c a) (k a)
    refine ⟨q₂, hq₂s.trans hq₁s, hq₂t.trans hq₁t, hq₂u, ?_⟩
    rw [hq₂ch, hq₁ch, Finset.sum_insert has, add_assoc, add_comm ((k a : ℤ) • _)]

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
