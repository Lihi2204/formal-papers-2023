module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.WalkPath
public import Papers.arxiv_2309_06053.MarginalWalk

/-!
# Preservation of Refined Graph Connections under Marginalization and the District Criterion

This module formalizes Section 4 (`Theorem 2`, `Corollary 1`, and Section 4.2 `Corollary 2`
together with the `District Criterion`) of `arXiv:2309.06053` (*Confounder selection via iterative
graph expansion* by F. Richard Guo and Qingyuan Zhao) on `Statistics.DirectedMixedGraph V` under
standard Lean axioms.

## Main results

- **Preservation of refined connections and setwise separations under marginalization**
  (`Theorem 2` and Verma–Pearl–Evans $m$-separation preservation):
  `thm2_preserve_directed`, `thm2_preserve_confArc`, `thm2_preserve_confPath`,
  `thm2_preserve_mConn`, `mConnected_latentProjection_iff`, `isMSeparated_latentProjection_iff`,
  `setConfArcSep_latentProjection_iff`, `setConfPathSep_latentProjection_iff`.
- **Agreement of refined connections across two marginalizations of a common ADMG**
  (`Corollary 1`):
  `cor1_preserve_two_projections_directed`, `cor1_preserve_two_projections_confArc`,
  `cor1_preserve_two_projections_confPath`, `cor1_preserve_two_projections_mConn`.
- **Minimal marginal characterizations and the district criterion for sufficient adjustment sets**
  (`Corollary 2` and `Section 4.2`):
  `cor2_directed_iff`, `cor2_confArc_iff`, `cor2_confArc_sdiff_iff`,
  `cor2_confPath_iff_hasBidirectedPath`, `cor2_confPath_iff_sameDistrict`,
  `cor2_mConn_iff_isColliderConnected`, `isSufficientAdjustmentSet_iff_not_sameDistrict`, and
  `district_criterion_sufficientAdjustmentSet`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Preservation of refined connections and setwise separations under marginalization -/

section MarginalPreservation
variable {V : Type*}

/-- Marginalizing an ADMG `G` onto any vertex subset `V'` containing `A`, `B`, and `C` preserves
directed connection `HasDirectedConn`. -/
theorem thm2_preserve_directed {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    HasDirectedConn G A B C ↔
      HasDirectedConn (G.latentProjection V') ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C} := by
  exact (hasDirectedConn_iff_nonempty_unblockedSimpleDirectedWalks hG).trans <|
    (lemma3_walk_preserve_directed hG hAV' hBV' hCV').trans
      (hasDirectedConn_iff_nonempty_unblockedSimpleDirectedWalks (hG.latentProjection V')).symm

/-- Marginalizing an ADMG `G` onto any vertex subset `V'` containing `A`, `B`, and `C` preserves
confounding-arc connection `HasConfArcConn`. -/
theorem thm2_preserve_confArc {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    HasConfArcConn G A B C ↔
      HasConfArcConn (G.latentProjection V') ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C} := by
  exact (hasConfArcConn_iff_nonempty_unblockedSimpleConfArcWalks hG).trans <|
    (lemma3_walk_preserve_confArc hG hAV' hBV' hCV').trans
      (hasConfArcConn_iff_nonempty_unblockedSimpleConfArcWalks (hG.latentProjection V')).symm

/-- Marginalizing an ADMG `G` onto any vertex subset `V'` containing `A`, `B`, and `C` preserves
confounding-path connection `HasConfPathConn`. -/
theorem thm2_preserve_confPath {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    HasConfPathConn G A B C ↔
      HasConfPathConn (G.latentProjection V') ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C} := by
  exact (hasConfPathConn_iff_nonempty_unblockedSimpleConfWalks hG).trans <|
    (lemma3_walk_preserve_confPath hG hAV' hBV' hCV').trans
      (hasConfPathConn_iff_nonempty_unblockedSimpleConfWalks (hG.latentProjection V')).symm

/-- Marginalizing an ADMG `G` onto any vertex subset `V'` containing `A`, `B`, and `C` preserves
pairwise $m$-connection `HasMConn`. -/
theorem thm2_preserve_mConn {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    HasMConn G A B C ↔
      HasMConn (G.latentProjection V') ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C} := by
  exact (hasMConn_iff_nonempty_unblockedSimpleWalks hG).trans <|
    (lemma3_walk_preserve_mConn hG hAV' hBV' hCV').trans
      (hasMConn_iff_nonempty_unblockedSimpleWalks (hG.latentProjection V')).symm

/-- Marginalizing an ADMG `G` onto any vertex subset `V'` containing `A`, `B`, and `C` preserves
`DirectedMixedGraph.MConnected`. -/
theorem mConnected_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V') :
    G.MConnected A B C ↔
      (G.latentProjection V').MConnected ⟨A, hAV'⟩ ⟨B, hBV'⟩ {x : V' | x.1 ∈ C} := by
  rw [← hasMConn_iff_mConnected, ← hasMConn_iff_mConnected]
  exact thm2_preserve_mConn hG hAV' hBV' hCV'

private lemma exists_active_walk_iff_eq_or_hasMConn {W : Type*} {H : DirectedMixedGraph W}
    (hH : H.IsADMG) {X Y C : Set W} :
    (∃ x ∈ X, ∃ y ∈ Y, ∃ p : H.Walk x y, p.IsActive C) ↔
      ∃ x ∈ X, ∃ y ∈ Y, x ∉ C ∧ y ∉ C ∧ (x = y ∨ HasMConn H x y C) := by
  classical
  refine ⟨fun ⟨x, hx, y, hy, p, hp⟩ ↦ ?_, fun ⟨x, hx, y, hy, hxC, hyC, hor⟩ ↦ ?_⟩
  · obtain ⟨q, hpath, hact⟩ := hH.exists_isPath_isActive hp
    obtain ⟨hxC, hyC, hunb⟩ := Walk.isActive_iff.mp hact
    by_cases hxy : x = y
    · exact ⟨x, hx, y, hy, hxC, hyC, .inl hxy⟩
    · refine ⟨x, hx, y, hy, hxC, hyC, .inr ?_⟩
      exact hasMConn_iff_mConnected.mpr
        (mConnected_iff.mpr ⟨q, Walk.length_pos_of_ne hxy q, hpath, hunb⟩)
  · rcases hor with rfl | hm
    · exact ⟨x, hx, x, hy, .nil, Walk.isActive_iff.mpr ⟨hxC, hyC, Walk.isAncestrallyUnblocked_nil⟩⟩
    · obtain ⟨p, _, _, hunb⟩ := mConnected_iff.mp (hasMConn_iff_mConnected.mp hm)
      exact ⟨x, hx, y, hy, p, Walk.isActive_iff.mpr ⟨hxC, hyC, hunb⟩⟩

/-- Setwise $m$-separation `IsMSeparated` in an ADMG `G` is preserved under latent projection onto
any vertex subset `V'` containing `X`, `Y`, and `C`. -/
theorem isMSeparated_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y C V' : Set V} (hXV' : X ⊆ V') (hYV' : Y ⊆ V') (hCV' : C ⊆ V') :
    G.IsMSeparated X Y C ↔
      (G.latentProjection V').IsMSeparated
        {x : V' | x.1 ∈ X} {y : V' | y.1 ∈ Y} {z : V' | z.1 ∈ C} := by
  rw [isMSeparated_iff, isMSeparated_iff, exists_active_walk_iff_eq_or_hasMConn hG,
    exists_active_walk_iff_eq_or_hasMConn (hG.latentProjection V')]
  refine not_congr ⟨fun ⟨x, hx, y, hy, hxC, hyC, hor⟩ ↦ ?_,
    fun ⟨x', hx', y', hy', hx'C, hy'C, hor⟩ ↦ ?_⟩
  · refine ⟨⟨x, hXV' hx⟩, hx, ⟨y, hYV' hy⟩, hy, hxC, hyC, ?_⟩
    exact hor.imp Subtype.ext (thm2_preserve_mConn hG (hXV' hx) (hYV' hy) hCV').mp
  · refine ⟨x'.1, hx', y'.1, hy', hx'C, hy'C, ?_⟩
    exact hor.imp (congrArg Subtype.val) (thm2_preserve_mConn hG x'.2 y'.2 hCV').mpr

/-- Setwise confounding-arc separation `SetConfArcSep` in an ADMG `G` is preserved under latent
projection onto any vertex subset `V'` containing `X`, `Y`, and `C`. -/
theorem setConfArcSep_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y C V' : Set V} (hXV' : X ⊆ V') (hYV' : Y ⊆ V') (hCV' : C ⊆ V') :
    SetConfArcSep G X Y C ↔
      SetConfArcSep (G.latentProjection V')
        {x : V' | x.1 ∈ X} {y : V' | y.1 ∈ Y} {z : V' | z.1 ∈ C} := by
  simp only [setConfArcSep_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← thm2_preserve_confArc hG x.2 y.2 hCV']
    exact h x.1 hx y.1 hy
  · rw [thm2_preserve_confArc hG (hXV' hx) (hYV' hy) hCV']
    exact h ⟨x, hXV' hx⟩ hx ⟨y, hYV' hy⟩ hy

/-- Setwise confounding-path separation `SetConfPathSep` in an ADMG `G` is preserved under latent
projection onto any vertex subset `V'` containing `X`, `Y`, and `C`. -/
theorem setConfPathSep_latentProjection_iff {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y C V' : Set V} (hXV' : X ⊆ V') (hYV' : Y ⊆ V') (hCV' : C ⊆ V') :
    SetConfPathSep G X Y C ↔
      SetConfPathSep (G.latentProjection V')
        {x : V' | x.1 ∈ X} {y : V' | y.1 ∈ Y} {z : V' | z.1 ∈ C} := by
  simp only [setConfPathSep_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← thm2_preserve_confPath hG x.2 y.2 hCV']
    exact h x.1 hx y.1 hy
  · rw [thm2_preserve_confPath hG (hXV' hx) (hYV' hy) hCV']
    exact h ⟨x, hXV' hx⟩ hx ⟨y, hYV' hy⟩ hy

end MarginalPreservation

/-! ### Agreement of refined connections across two projections of a common ADMG -/

section TwoProjections
variable {V : Type*}

/-- Two latent projections `G.latentProjection V₁` and `G.latentProjection V₂` of the same ADMG
`G` agree on `HasDirectedConn` whenever both vertex subsets contain `A`, `B`, and `C`. -/
theorem cor1_preserve_two_projections_directed {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₁ V₂ : Set V} (hAV₁ : A ∈ V₁) (hBV₁ : B ∈ V₁) (hCV₁ : C ⊆ V₁)
    (hAV₂ : A ∈ V₂) (hBV₂ : B ∈ V₂) (hCV₂ : C ⊆ V₂) :
    HasDirectedConn (G.latentProjection V₁) ⟨A, hAV₁⟩ ⟨B, hBV₁⟩ {x : V₁ | x.1 ∈ C} ↔
      HasDirectedConn (G.latentProjection V₂) ⟨A, hAV₂⟩ ⟨B, hBV₂⟩ {x : V₂ | x.1 ∈ C} := by
  exact (thm2_preserve_directed hG hAV₁ hBV₁ hCV₁).symm.trans
    (thm2_preserve_directed hG hAV₂ hBV₂ hCV₂)

/-- Two latent projections `G.latentProjection V₁` and `G.latentProjection V₂` of the same ADMG
`G` agree on `HasConfArcConn` whenever both vertex subsets contain `A`, `B`, and `C`. -/
theorem cor1_preserve_two_projections_confArc {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₁ V₂ : Set V} (hAV₁ : A ∈ V₁) (hBV₁ : B ∈ V₁) (hCV₁ : C ⊆ V₁)
    (hAV₂ : A ∈ V₂) (hBV₂ : B ∈ V₂) (hCV₂ : C ⊆ V₂) :
    HasConfArcConn (G.latentProjection V₁) ⟨A, hAV₁⟩ ⟨B, hBV₁⟩ {x : V₁ | x.1 ∈ C} ↔
      HasConfArcConn (G.latentProjection V₂) ⟨A, hAV₂⟩ ⟨B, hBV₂⟩ {x : V₂ | x.1 ∈ C} := by
  exact (thm2_preserve_confArc hG hAV₁ hBV₁ hCV₁).symm.trans
    (thm2_preserve_confArc hG hAV₂ hBV₂ hCV₂)

/-- Two latent projections `G.latentProjection V₁` and `G.latentProjection V₂` of the same ADMG
`G` agree on `HasConfPathConn` whenever both vertex subsets contain `A`, `B`, and `C`. -/
theorem cor1_preserve_two_projections_confPath {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₁ V₂ : Set V} (hAV₁ : A ∈ V₁) (hBV₁ : B ∈ V₁) (hCV₁ : C ⊆ V₁)
    (hAV₂ : A ∈ V₂) (hBV₂ : B ∈ V₂) (hCV₂ : C ⊆ V₂) :
    HasConfPathConn (G.latentProjection V₁) ⟨A, hAV₁⟩ ⟨B, hBV₁⟩ {x : V₁ | x.1 ∈ C} ↔
      HasConfPathConn (G.latentProjection V₂) ⟨A, hAV₂⟩ ⟨B, hBV₂⟩ {x : V₂ | x.1 ∈ C} := by
  exact (thm2_preserve_confPath hG hAV₁ hBV₁ hCV₁).symm.trans
    (thm2_preserve_confPath hG hAV₂ hBV₂ hCV₂)

/-- Two latent projections `G.latentProjection V₁` and `G.latentProjection V₂` of the same ADMG
`G` agree on `HasMConn` whenever both vertex subsets contain `A`, `B`, and `C`. -/
theorem cor1_preserve_two_projections_mConn {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₁ V₂ : Set V} (hAV₁ : A ∈ V₁) (hBV₁ : B ∈ V₁) (hCV₁ : C ⊆ V₁)
    (hAV₂ : A ∈ V₂) (hBV₂ : B ∈ V₂) (hCV₂ : C ⊆ V₂) :
    HasMConn (G.latentProjection V₁) ⟨A, hAV₁⟩ ⟨B, hBV₁⟩ {x : V₁ | x.1 ∈ C} ↔
      HasMConn (G.latentProjection V₂) ⟨A, hAV₂⟩ ⟨B, hBV₂⟩ {x : V₂ | x.1 ∈ C} := by
  exact (thm2_preserve_mConn hG hAV₁ hBV₁ hCV₁).symm.trans
    (thm2_preserve_mConn hG hAV₂ hBV₂ hCV₂)

end TwoProjections

/-! ### Minimal marginal characterizations and the district criterion -/

section DistrictCriterion
variable {V : Type*}

private lemma interiorSupport_subset_of_isPath_minimal {W : Type*} {H : DirectedMixedGraph W}
    {a b : W} {C₀ : Set W} (hmin : ∀ x : W, x = a ∨ x = b ∨ x ∈ C₀) {p : H.Walk a b}
    (hl : 0 < p.length) (hp : p.IsPath) :
    ∀ z ∈ p.interiorSupport, z ∈ C₀ := by
  rw [Walk.isPath_iff, Walk.support_eq_cons_interiorSupport_concat hl] at hp
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append] at hp
  intro z hz
  rcases hmin z with rfl | rfl | hzC
  · exact (hp.1.1 hz).elim
  · exact (hp.2.2.2 z hz z rfl rfl).elim
  · exact hzC

private lemma nonColliders_eq_nil_of_unblocked_minimal {W : Type*} {H : DirectedMixedGraph W}
    {a b : W} {C₀ : Set W} (hmin : ∀ x : W, x = a ∨ x = b ∨ x ∈ C₀) {p : H.Walk a b}
    (hl : 0 < p.length) (hp : p.IsPath) (hunb : p.IsAncestrallyUnblocked C₀) :
    p.nonColliders = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro z hz
  have hzC := interiorSupport_subset_of_isPath_minimal hmin hl hp z
    (Walk.mem_interiorSupport_iff.mpr (.inr hz))
  exact (Walk.isAncestrallyUnblocked_iff.mp hunb).1 z hz hzC

private lemma isAncestrallyUnblocked_of_nonColliders_eq_nil_minimal {W : Type*}
    {H : DirectedMixedGraph W} {a b : W} {C₀ : Set W} (hmin : ∀ x : W, x = a ∨ x = b ∨ x ∈ C₀)
    {p : H.Walk a b} (hl : 0 < p.length) (hp : p.IsPath) (hnc : p.nonColliders = []) :
    p.IsAncestrallyUnblocked C₀ := by
  rw [Walk.isAncestrallyUnblocked_iff]
  refine ⟨by simp [hnc], fun z hz ↦ H.subset_ancestorSet C₀ ?_⟩
  exact interiorSupport_subset_of_isPath_minimal hmin hl hp z
    (Walk.mem_interiorSupport_iff.mpr (.inl hz))

private lemma isBidirected_of_nonColliders_eq_nil_of_heads {W : Type*} {H : DirectedMixedGraph W}
    {a b : W} {p : H.Walk a b} (hl : 0 < p.length) (hinit : p.hasInitHead = true)
    (hterm : p.hasTermHead = true) (hnc : p.nonColliders = []) :
    p.IsBidirected := by
  induction p with
  | nil => simp at hl
  | cons s₁ q ih =>
    rw [Walk.hasInitHead_cons] at hinit
    cases q with
    | nil =>
      rw [Walk.hasTermHead_cons_nil] at hterm
      exact Walk.isBidirected_cons.mpr
        ⟨Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hinit, hterm⟩, Walk.isBidirected_nil⟩
    | cons s₂ r =>
      rw [Walk.nonColliders_cons_cons] at hnc
      rw [Walk.hasTermHead_cons_cons] at hterm
      cases hcol : s₁.hasTermHead && s₂.hasInitHead
      · rw [hcol] at hnc; simp at hnc
      · rw [hcol] at hnc
        simp only [↓reduceIte] at hnc
        obtain ⟨hs₁_term, hs₂_init⟩ := Bool.and_eq_true_iff.mp hcol
        exact Walk.isBidirected_cons.mpr
          ⟨Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hinit, hs₁_term⟩,
            ih (by simp) (by simpa using hs₂_init) hterm hnc⟩

private lemma heads_of_isBidirected_pos {W : Type*} {H : DirectedMixedGraph W} {a b : W}
    {p : H.Walk a b} (hl : 0 < p.length) (hbi : p.IsBidirected) :
    p.hasInitHead = true ∧ p.hasTermHead = true ∧ p.nonColliders = [] := by
  induction p with
  | nil => simp at hl
  | cons s₁ q ih =>
    obtain ⟨hs₁, hq⟩ := Walk.isBidirected_cons.mp hbi
    obtain ⟨hi₁, ht₁⟩ := Step.isBidir_iff_hasInitHead_and_hasTermHead.mp hs₁
    cases q with
    | nil => exact ⟨by simpa using hi₁, by simpa using ht₁, Walk.nonColliders_cons_nil s₁⟩
    | cons s₂ r =>
      obtain ⟨hi₂, ht_q, hnc_q⟩ := ih (by simp) hq
      rw [Walk.hasInitHead_cons] at hi₂
      refine ⟨by simpa using hi₁, by simpa using ht_q, ?_⟩
      rw [Walk.nonColliders_cons_cons, ht₁, hi₂]
      simpa using hnc_q

private lemma minimal_partition_of_subset {A B : V} {C V₀ : Set V} (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) (x : V₀) :
    x = ⟨A, hAV₀⟩ ∨ x = ⟨B, hBV₀⟩ ∨ x ∈ {z : V₀ | z.1 ∈ C} := by
  rcases hV₀ x.2 with (hA | hB) | hC
  · exact .inl (Subtype.ext hA)
  · exact .inr (.inl (Subtype.ext hB))
  · exact .inr (.inr hC)

/-- Generalized minimal-marginal characterization of `HasDirectedConn`: on any ADMG `G` and any
vertex subset `V₀` with `A, B ∈ V₀`, `C ⊆ V₀`, and `V₀ ⊆ {A, B} ∪ C`, `HasDirectedConn G A B C`
holds iff `⟨A, hAV₀⟩ → ⟨B, hBV₀⟩` is a single directed edge in `G.latentProjection V₀`. -/
theorem cor2_directed_iff_of_subset {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V₀ : Set V} (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀) (hCV₀ : C ⊆ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) :
    HasDirectedConn G A B C ↔
      (G.latentProjection V₀).directed.Adj ⟨A, hAV₀⟩ ⟨B, hBV₀⟩ := by
  rw [thm2_preserve_directed hG hAV₀ hBV₀ hCV₀, hasDirectedConn_iff]
  have hmin := minimal_partition_of_subset hAV₀ hBV₀ hV₀
  refine ⟨fun ⟨p, hp_mem⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · rw [mem_unblockedDirectedPaths_iff, mem_directedPaths_iff] at hp_mem
    obtain ⟨⟨hl, hp, hdir⟩, hunb⟩ := hp_mem
    have hnc := nonColliders_eq_nil_of_unblocked_minimal hmin hl hp hunb
    have hint : p.interiorSupport = [] :=
      hdir.isColliderFree.nonColliders_eq_interiorSupport.symm.trans hnc
    cases p with
    | nil => simp at hl
    | cons s q =>
      cases q with
      | nil => exact (Walk.isDirected_cons.mp hdir).1.adj
      | cons _ _ => simp at hint
  · have hne : (⟨A, hAV₀⟩ : V₀) ≠ ⟨B, hBV₀⟩ :=
      fun heq ↦ isLoopless_latentProjection_directed G V₀ _ (heq ▸ hadj)
    exact ⟨.single (.fwd hadj), mem_unblockedDirectedPaths_iff.mpr
      ⟨mem_directedPaths_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr hne, by simp⟩, by simp⟩⟩

/-- In an ADMG `G`, `HasDirectedConn G A B C` holds if and only if `A → B` is a directed edge in
the minimal marginal graph `G.latentProjection ({A, B} ∪ C)`. -/
theorem cor2_directed_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    HasDirectedConn G A B C ↔
      (G.latentProjection (({A, B} : Set V) ∪ C)).directed.Adj
        ⟨A, Or.inl (Or.inl rfl)⟩ ⟨B, Or.inl (Or.inr rfl)⟩ := by
  exact cor2_directed_iff_of_subset hG (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
    subset_union_right Subset.rfl

/-- Generalized minimal-marginal characterization of `HasConfArcConn`: on any ADMG `G` and any
vertex subset `V₀` with `A, B ∈ V₀`, `C ⊆ V₀`, and `V₀ ⊆ {A, B} ∪ C`, `HasConfArcConn G A B C`
holds iff `⟨A, hAV₀⟩ ↔ ⟨B, hBV₀⟩` is a bidirected edge in `G.latentProjection V₀`. -/
theorem cor2_confArc_iff_of_subset {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V₀ : Set V} (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀) (hCV₀ : C ⊆ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) :
    HasConfArcConn G A B C ↔
      (G.latentProjection V₀).bidirected.Adj ⟨A, hAV₀⟩ ⟨B, hBV₀⟩ := by
  rw [thm2_preserve_confArc hG hAV₀ hBV₀ hCV₀, hasConfArcConn_iff]
  have hmin := minimal_partition_of_subset hAV₀ hBV₀ hV₀
  refine ⟨fun ⟨p, hp_mem⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · rw [mem_unblockedConfoundingArcs_iff, mem_confoundingArcs_iff] at hp_mem
    obtain ⟨⟨hl, hp, hi, ht, hcf⟩, hunb⟩ := hp_mem
    have hnc := nonColliders_eq_nil_of_unblocked_minimal hmin hl hp hunb
    have hint : p.interiorSupport = [] := hcf.nonColliders_eq_interiorSupport.symm.trans hnc
    cases p with
    | nil => simp at hl
    | cons s q =>
      cases q with
      | nil =>
        rw [Walk.hasInitHead_cons] at hi
        rw [Walk.hasTermHead_cons_nil] at ht
        exact (Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hi, ht⟩).adj
      | cons _ _ => simp at hint
  · exact ⟨.single (.bidir hadj), mem_unblockedConfoundingArcs_iff.mpr
      ⟨mem_confoundingArcs_iff.mpr ⟨by simp, Walk.isPath_cons_nil_iff.mpr hadj.ne, by simp,
        by simp, Walk.isColliderFree_cons_nil _⟩, by simp⟩⟩

/-- In an ADMG `G`, `HasConfArcConn G A B C` holds if and only if `A ↔ B` is a bidirected edge in
the minimal marginal graph `G.latentProjection ({A, B} ∪ C)`. -/
theorem cor2_confArc_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V} {C : Set V} :
    HasConfArcConn G A B C ↔
      (G.latentProjection (({A, B} : Set V) ∪ C)).bidirected.Adj
        ⟨A, Or.inl (Or.inl rfl)⟩ ⟨B, Or.inl (Or.inr rfl)⟩ := by
  exact cor2_confArc_iff_of_subset hG (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
    subset_union_right Subset.rfl

/-- For any vertex subset `V'` of an ADMG `G` and `A, B ∈ V'`, `HasConfArcConn G A B (V' \ {A, B})`
holds if and only if `⟨A, hA⟩ ↔ ⟨B, hB⟩` is a bidirected edge in `G.latentProjection V'`. -/
theorem cor2_confArc_sdiff_iff {G : DirectedMixedGraph V} (hG : G.IsADMG) {V' : Set V} {A B : V}
    (hA : A ∈ V') (hB : B ∈ V') :
    HasConfArcConn G A B (V' \ {A, B}) ↔
      (G.latentProjection V').bidirected.Adj ⟨A, hA⟩ ⟨B, hB⟩ := by
  refine cor2_confArc_iff_of_subset hG hA hB sdiff_subset fun x hx ↦ ?_
  classical
  by_cases hxAB : x ∈ ({A, B} : Set V)
  · exact .inl hxAB
  · exact .inr ⟨hx, hxAB⟩

/-- Generalized minimal-marginal characterization of `HasConfPathConn` via `HasBidirectedPath`. -/
theorem cor2_confPath_iff_hasBidirectedPath_of_subset {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₀ : Set V} (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀) (hCV₀ : C ⊆ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) :
    HasConfPathConn G A B C ↔
      HasBidirectedPath (G.latentProjection V₀) ⟨A, hAV₀⟩ ⟨B, hBV₀⟩ := by
  rw [thm2_preserve_confPath hG hAV₀ hBV₀ hCV₀, hasConfPathConn_iff, hasBidirectedPath_iff]
  have hmin := minimal_partition_of_subset hAV₀ hBV₀ hV₀
  refine ⟨fun ⟨p, hp_mem⟩ ↦ ?_, fun ⟨p, hl, hp, hbi⟩ ↦ ?_⟩
  · rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hp_mem
    obtain ⟨⟨hl, hp, hi, ht⟩, hunb⟩ := hp_mem
    have hnc := nonColliders_eq_nil_of_unblocked_minimal hmin hl hp hunb
    exact ⟨p, hl, hp, isBidirected_of_nonColliders_eq_nil_of_heads hl hi ht hnc⟩
  · obtain ⟨hi, ht, hnc⟩ := heads_of_isBidirected_pos hl hbi
    exact ⟨p, mem_unblockedConfoundingPaths_iff.mpr
      ⟨mem_confoundingPaths_iff.mpr ⟨hl, hp, hi, ht⟩,
        isAncestrallyUnblocked_of_nonColliders_eq_nil_minimal hmin hl hp hnc⟩⟩

/-- In an ADMG `G`, `HasConfPathConn G A B C` holds if and only if there is a positive-length
purely bidirected path between `A` and `B` in `G.latentProjection ({A, B} ∪ C)`. -/
theorem cor2_confPath_iff_hasBidirectedPath {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C : Set V} :
    HasConfPathConn G A B C ↔
      HasBidirectedPath (G.latentProjection (({A, B} : Set V) ∪ C))
        ⟨A, Or.inl (Or.inl rfl)⟩ ⟨B, Or.inl (Or.inr rfl)⟩ := by
  exact cor2_confPath_iff_hasBidirectedPath_of_subset hG (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr rfl)) subset_union_right Subset.rfl

/-- Generalized minimal-marginal characterization of `HasConfPathConn` via `SameDistrict` for
distinct vertices `A ≠ B`. -/
theorem cor2_confPath_iff_sameDistrict_of_subset {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₀ : Set V} (hne : A ≠ B) (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀) (hCV₀ : C ⊆ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) :
    HasConfPathConn G A B C ↔
      (G.latentProjection V₀).SameDistrict ⟨A, hAV₀⟩ ⟨B, hBV₀⟩ := by
  rw [cor2_confPath_iff_hasBidirectedPath_of_subset hG hAV₀ hBV₀ hCV₀ hV₀]
  exact hasBidirectedPath_iff_sameDistrict (fun h ↦ hne (congrArg Subtype.val h))

/-- For distinct vertices `A ≠ B` in an ADMG `G`, `HasConfPathConn G A B C` holds if and only if
`A` and `B` lie in the same district of `G.latentProjection ({A, B} ∪ C)`. -/
theorem cor2_confPath_iff_sameDistrict {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C : Set V} (hne : A ≠ B) :
    HasConfPathConn G A B C ↔
      (G.latentProjection (({A, B} : Set V) ∪ C)).SameDistrict
        ⟨A, Or.inl (Or.inl rfl)⟩ ⟨B, Or.inl (Or.inr rfl)⟩ := by
  exact cor2_confPath_iff_sameDistrict_of_subset hG hne (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr rfl)) subset_union_right Subset.rfl

/-- Generalized minimal-marginal characterization of `HasMConn` via `IsColliderConnected`. -/
theorem cor2_mConn_iff_isColliderConnected_of_subset {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {A B : V} {C V₀ : Set V} (hAV₀ : A ∈ V₀) (hBV₀ : B ∈ V₀) (hCV₀ : C ⊆ V₀)
    (hV₀ : V₀ ⊆ ({A, B} : Set V) ∪ C) :
    HasMConn G A B C ↔
      IsColliderConnected (G.latentProjection V₀) ⟨A, hAV₀⟩ ⟨B, hBV₀⟩ := by
  rw [thm2_preserve_mConn hG hAV₀ hBV₀ hCV₀, hasMConn_iff, isColliderConnected_iff]
  have hmin := minimal_partition_of_subset hAV₀ hBV₀ hV₀
  refine ⟨fun ⟨p, hp_mem⟩ ↦ ?_, fun ⟨p, hl, hp, hnc⟩ ↦ ?_⟩
  · rw [mem_unblockedAllPaths_iff, mem_allPaths_iff] at hp_mem
    obtain ⟨⟨hl, hp⟩, hunb⟩ := hp_mem
    exact ⟨p, hl, hp, nonColliders_eq_nil_of_unblocked_minimal hmin hl hp hunb⟩
  · exact ⟨p, mem_unblockedAllPaths_iff.mpr
      ⟨mem_allPaths_iff.mpr ⟨hl, hp⟩,
        isAncestrallyUnblocked_of_nonColliders_eq_nil_minimal hmin hl hp hnc⟩⟩

/-- In an ADMG `G`, `HasMConn G A B C` holds if and only if `A` and `B` are collider-connected in
`G.latentProjection ({A, B} ∪ C)`. -/
theorem cor2_mConn_iff_isColliderConnected {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C : Set V} :
    HasMConn G A B C ↔
      IsColliderConnected (G.latentProjection (({A, B} : Set V) ∪ C))
        ⟨A, Or.inl (Or.inl rfl)⟩ ⟨B, Or.inl (Or.inr rfl)⟩ := by
  exact cor2_mConn_iff_isColliderConnected_of_subset hG (Or.inl (Or.inl rfl))
    (Or.inl (Or.inr rfl)) subset_union_right Subset.rfl

/-- Generalized district criterion: for distinct `X ≠ Y` in an ADMG `G`, an adjustment set `S` is
sufficient for `(X, Y)` iff `X` and `Y` lie in distinct districts of `G.latentProjection V₀` for
any `V₀` with `X, Y ∈ V₀`, `S ⊆ V₀`, and `V₀ ⊆ {X, Y} ∪ S`. -/
theorem district_criterion_sufficientAdjustmentSet_of_subset {G : DirectedMixedGraph V}
    (hG : G.IsADMG) {X Y : V} {S V₀ : Set V} (hne : X ≠ Y) (hS : IsAdjustmentSet G X Y S)
    (hXV₀ : X ∈ V₀) (hYV₀ : Y ∈ V₀) (hSV₀ : S ⊆ V₀) (hV₀ : V₀ ⊆ ({X, Y} : Set V) ∪ S) :
    IsSufficientAdjustmentSet G X Y S ↔
      ¬ (G.latentProjection V₀).SameDistrict ⟨X, hXV₀⟩ ⟨Y, hYV₀⟩ := by
  rw [isSufficientAdjustmentSet_iff, and_iff_right hS,
    cor2_confPath_iff_sameDistrict_of_subset hG hne hXV₀ hYV₀ hSV₀ hV₀]

/-- For distinct vertices `X ≠ Y` in an ADMG `G`, a set `S` is a sufficient adjustment set for
`X` and `Y` if and only if `S` is an adjustment set for `X` and `Y` and `X`, `Y` lie in distinct
districts of `G.latentProjection ({X, Y} ∪ S)`. -/
theorem isSufficientAdjustmentSet_iff_not_sameDistrict {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} {S : Set V} (hne : X ≠ Y) :
    IsSufficientAdjustmentSet G X Y S ↔
      IsAdjustmentSet G X Y S ∧
        ¬ (G.latentProjection (({X, Y} : Set V) ∪ S)).SameDistrict
          ⟨X, Or.inl (Or.inl rfl)⟩ ⟨Y, Or.inl (Or.inr rfl)⟩ := by
  rw [isSufficientAdjustmentSet_iff, cor2_confPath_iff_sameDistrict hG hne]

/-- **District Criterion**: for distinct vertices `X ≠ Y` in an ADMG `G` and any adjustment set `S`
for `X` and `Y`, `S` is sufficient for `X` and `Y` if and only if `X` and `Y` belong to different
districts of the minimal marginal graph `G.latentProjection ({X, Y} ∪ S)`. -/
theorem district_criterion_sufficientAdjustmentSet {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y : V} {S : Set V} (hne : X ≠ Y) (hS : IsAdjustmentSet G X Y S) :
    IsSufficientAdjustmentSet G X Y S ↔
      ¬ (G.latentProjection (({X, Y} : Set V) ∪ S)).SameDistrict
        ⟨X, Or.inl (Or.inl rfl)⟩ ⟨Y, Or.inl (Or.inr rfl)⟩ := by
  rw [isSufficientAdjustmentSet_iff_not_sameDistrict hG hne, and_iff_right hS]

end DistrictCriterion

end Papers.arxiv_2309_06053
