module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2311_05968.SurroundingPolygonProjections

/-!
# Half-Space Separation and Geodesic Convexity for Surrounding Polygons

Develops Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) projection geometry
for `SurroundingPolygonData X`: alternating endpoints of intersecting lines, cyclic-order
preservation for `projCircle`, and geodesic convexity of open and closed half-spaces in `K`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Helpers -/

section Helpers

private lemma isIsometricLine_isometry {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Isometry σ :=
  Isometry.of_dist_eq fun s t ↦ by rw [Metric.isIsometricLine_iff.mp hσ s t, Real.dist_eq]

private lemma isIsometricLine_continuous {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Continuous σ :=
  (isIsometricLine_isometry hσ).continuous

private lemma isIsometricLine_injective {X : Type*} [MetricSpace X] {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) : Function.Injective σ :=
  (isIsometricLine_isometry hσ).injective

private lemma Ioo_eq_Ioo_endpoints {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁)
    (heq : Ioo a₁ b₁ = Ioo a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmid : (a₁ + b₁) / 2 ∈ Ioo a₂ b₂ := heq ▸ ⟨by linarith, by linarith⟩
  have h₂ : a₂ < b₂ := hmid.1.trans hmid.2
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (a₁ + min a₂ b₁) / 2 ∈ Ioo a₁ b₁ :=
        ⟨by linarith [lt_min hlt h₁], by linarith [min_le_right a₂ b₁]⟩
      have hm2 := heq ▸ hm
      linarith [hm2.1, min_le_left a₂ b₁]
    · have hm : (a₂ + min a₁ b₂) / 2 ∈ Ioo a₂ b₂ :=
        ⟨by linarith [lt_min hgt h₂], by linarith [min_le_right a₁ b₂]⟩
      have hm1 := heq.symm ▸ hm
      linarith [hm1.1, min_le_left a₁ b₂]
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (max a₂ b₁ + b₂) / 2 ∈ Ioo a₂ b₂ :=
        ⟨by linarith [le_max_left a₂ b₁], by linarith [max_lt h₂ hlt]⟩
      have hm1 := heq.symm ▸ hm
      linarith [hm1.2, le_max_right a₂ b₁]
    · have hm : (max a₁ b₂ + b₁) / 2 ∈ Ioo a₁ b₁ :=
        ⟨by linarith [le_max_left a₁ b₂], by linarith [max_lt h₁ hgt]⟩
      have hm2 := heq ▸ hm
      linarith [hm2.2, le_max_right a₁ b₂]
  exact ⟨ha, hb⟩

private lemma alternatingOnCircle_swap_left {ξ₁ ξ₂ η₁ η₂ : CirclePt}
    (h : AlternatingOnCircle ξ₁ ξ₂ η₁ η₂) : AlternatingOnCircle ξ₂ ξ₁ η₁ η₂ := by
  rcases h with h1 | h2
  · exact Or.inr h1.rotate.rotate
  · exact Or.inl h2.rotate.rotate

private lemma alternatingOnCircle_swap_right {ξ₁ ξ₂ η₁ η₂ : CirclePt}
    (h : AlternatingOnCircle ξ₁ ξ₂ η₁ η₂) : AlternatingOnCircle ξ₁ ξ₂ η₂ η₁ :=
  h.symm

end Helpers

namespace SurroundingPolygonData

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)

/-! ### 2. Alternating Endpoints and `projCircle` Cyclic Order -/

include S in
private lemma subsingleton_inter_diskTrace_curveOfLine {σ₁ σ₂ : ℝ → X}
    (hσ₁ : Metric.IsIsometricLine σ₁) (hσ₂ : Metric.IsIsometricLine σ₂)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) (hne₂ : (range σ₂ ∩ S.K).Nonempty)
    (hrange : range σ₁ ≠ range σ₂) :
    ((S.curveOfLine hσ₁ hne₁).diskTrace ∩ (S.curveOfLine hσ₂ hne₂).diskTrace).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  have hz₁D : z₁ ∈ Disk2D := hz₁.1.2
  have hz₂D : z₂ ∈ Disk2D := hz₂.1.2
  let x₁ : ↥S.K := S.KHomeoDisk.symm ⟨z₁, hz₁D⟩
  let x₂ : ↥S.K := S.KHomeoDisk.symm ⟨z₂, hz₂D⟩
  have hx₁_disk : (S.KDiskPt x₁).1 = z₁ := by
    have := S.KHomeoDisk_apply x₁
    have heq : S.KHomeoDisk x₁ = ⟨z₁, hz₁D⟩ := S.KHomeoDisk.apply_symm_apply _
    rw [← this, heq]
  have hx₂_disk : (S.KDiskPt x₂).1 = z₂ := by
    have := S.KHomeoDisk_apply x₂
    have heq : S.KHomeoDisk x₂ = ⟨z₂, hz₂D⟩ := S.KHomeoDisk.apply_symm_apply _
    rw [← this, heq]
  have hx₁_in : x₁.1 ∈ range σ₁ ∩ range σ₂ :=
    ⟨(S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ x₁).mp (hx₁_disk.symm ▸ hz₁.1),
      (S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ x₁).mp (hx₁_disk.symm ▸ hz₁.2)⟩
  have hx₂_in : x₂.1 ∈ range σ₁ ∩ range σ₂ :=
    ⟨(S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ x₂).mp (hx₂_disk.symm ▸ hz₂.1),
      (S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ x₂).mp (hx₂_disk.symm ▸ hz₂.2)⟩
  have hx_eq : x₁ = x₂ := Subtype.ext
    (S.inter_subsingleton_of_isIsometricLine_ne hσ₁ hσ₂ hrange hx₁_in hx₂_in)
  rw [← hx₁_disk, ← hx₂_disk, hx_eq]

/-- Distinct isometric lines meeting inside `S.K` have alternating endpoints on `S¹`. -/
theorem alternatingOnCircle_of_isIsometricLine {σ₁ σ₂ : ℝ → X}
    (hσ₁ : Metric.IsIsometricLine σ₁) (hσ₂ : Metric.IsIsometricLine σ₂)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) (hne₂ : (range σ₂ ∩ S.K).Nonempty)
    (hrange : range σ₁ ≠ range σ₂) (hinter : (range σ₁ ∩ range σ₂ ∩ S.K).Nonempty) :
    AlternatingOnCircle (S.curveOfLine hσ₁ hne₁).startPt (S.curveOfLine hσ₁ hne₁).endPt
      (S.curveOfLine hσ₂ hne₂).startPt (S.curveOfLine hσ₂ hne₂).endPt := by
  set c₁ := S.curveOfLine hσ₁ hne₁
  set c₂ := S.curveOfLine hσ₂ hne₂
  have htr := S.intersectsTransversely_of_isIsometricLine hσ₁ hσ₂ hne₁ hne₂ hrange hinter
  have hsub_tr := S.subsingleton_inter_diskTrace_curveOfLine hσ₁ hσ₂ hne₁ hne₂ hrange
  obtain ⟨p, ⟨hp₁, hp₂⟩, hpK⟩ := hinter
  have hdisj_end : ∀ α ∈ c₂.endpoints, α ∉ c₁.endpoints := fun α hα₂ hα₁ ↦ by
    let θ := S.boundary.toCircle.symm α
    have hα_eq : S.boundary.toCircle θ = α := S.boundary.toCircle.apply_symm_apply α
    have hθ₁ : θ.1 ∈ range σ₁ := (S.endpoints_curveOfLine hσ₁ hne₁ θ).mp (hα_eq.symm ▸ hα₁)
    have hθ₂ : θ.1 ∈ range σ₂ := (S.endpoints_curveOfLine hσ₂ hne₂ θ).mp (hα_eq.symm ▸ hα₂)
    have hp_ne_θ : p ≠ θ.1 := S.mem_K_ne_mem_frontier_K hpK θ.2
    exact hp_ne_θ (S.inter_subsingleton_of_isIsometricLine_ne hσ₁ hσ₂ hrange ⟨hp₁, hp₂⟩ ⟨hθ₁, hθ₂⟩)
  have hp_tr : (S.KDiskPt ⟨p, hpK⟩).1 ∈ c₁.diskTrace ∩ c₂.diskTrace :=
    ⟨(S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨p, hpK⟩).mpr hp₁,
      (S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨p, hpK⟩).mpr hp₂⟩
  obtain ⟨⟨t₀, ht₀⟩, -⟩ := hp_tr.2
  have ht₀_ioo : t₀ ∈ Ioo (0 : unitInterval) 1 :=
    (c₂.toFun_mem_disk_iff t₀).mp (ht₀.symm ▸ (S.KDiskPt ⟨p, hpK⟩).2)
  have hc₂_avoid : ∀ t : unitInterval, t ∈ Ioo (0 : unitInterval) 1 → t ≠ t₀ →
      c₂.toFun t ∈ c₁.cwSide ∪ c₁.ccwSide := fun t ht hne_t ↦ by
    rw [← c₁.disk_sdiff_image_eq_union]
    refine ⟨c₂.toFun_mem_disk_of_mem_Ioo ht, fun hmem ↦ hne_t (c₂.injective_toFun ?_)⟩
    have htr1 : c₂.toFun t ∈ c₁.diskTrace ∩ c₂.diskTrace :=
      ⟨⟨hmem, c₂.toFun_mem_disk_of_mem_Ioo ht⟩, ⟨⟨t, rfl⟩, c₂.toFun_mem_disk_of_mem_Ioo ht⟩⟩
    exact (hsub_tr htr1 hp_tr).trans ht₀.symm
  have hmem_open : ∀ α ∈ c₂.endpoints,
      α ∈ openCwArc c₁.startPt c₁.endPt ∨ α ∈ openCwArc c₁.endPt c₁.startPt := fun α hα ↦ by
    have hns : α ≠ c₁.startPt := fun e ↦ hdisj_end α hα (e ▸ c₁.startPt_mem_endpoints)
    have hne' : α ≠ c₁.endPt := fun e ↦ hdisj_end α hα (e ▸ c₁.endPt_mem_endpoints)
    rcases (cwArc_union_cwArc_symm c₁.startPt_ne_endPt ▸ mem_univ α) with h1 | h2
    · exact Or.inl ⟨h1, by simp [hns, hne']⟩
    · exact Or.inr ⟨h2, by simp [hns, hne']⟩
  have hleft_conn : IsPreconnected (c₂.toFun '' Ioo (0 : unitInterval) t₀) :=
    (isConnected_Ioo ht₀_ioo.1).isPreconnected.image c₂.toFun c₂.continuous_toFun.continuousOn
  have hright_conn : IsPreconnected (c₂.toFun '' Ioo t₀ 1) :=
    (isConnected_Ioo ht₀_ioo.2).isPreconnected.image c₂.toFun c₂.continuous_toFun.continuousOn
  have hleft_sub : c₂.toFun '' Ioo (0 : unitInterval) t₀ ⊆ c₁.cwSide ∪ c₁.ccwSide := by
    rintro _ ⟨t, ht, rfl⟩
    exact hc₂_avoid t ⟨ht.1, ht.2.trans ht₀_ioo.2⟩ ht.2.ne
  have hright_sub : c₂.toFun '' Ioo t₀ 1 ⊆ c₁.cwSide ∪ c₁.ccwSide := by
    rintro _ ⟨t, ht, rfl⟩
    exact hc₂_avoid t ⟨ht₀_ioo.1.trans ht.1, ht.2⟩ ht.1.ne'
  rcases hmem_open c₂.startPt c₂.startPt_mem_endpoints with hs1 | hs2 <;>
    rcases hmem_open c₂.endPt c₂.endPt_mem_endpoints with he1 | he2
  · exfalso
    obtain ⟨δ₁, hδ₁, hnear₁⟩ := ProperDiskCurve.eventually_mem_cwSide_at_zero (c₁ := c₁) hs1
    obtain ⟨δ₂, hδ₂, hnear₂⟩ := ProperDiskCurve.eventually_mem_cwSide_at_one (c₁ := c₁) he1
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := ht₀_ioo.1
    have ht₀_lt : (t₀ : ℝ) < 1 := ht₀_ioo.2
    let t₁ : unitInterval := ⟨min (δ₁ / 2) ((t₀ : ℝ) / 2),
      le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
    let t₂ : unitInterval := ⟨max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2),
      le_trans (by linarith) (le_max_right _ _), max_le (by linarith) (by linarith)⟩
    have ht₁_mem : t₁ ∈ Ioo (0 : unitInterval) t₀ := by
      change (0 : ℝ) < min (δ₁ / 2) ((t₀ : ℝ) / 2) ∧ min (δ₁ / 2) ((t₀ : ℝ) / 2) < (t₀ : ℝ)
      exact ⟨lt_min (by linarith) (half_pos ht₀_pos),
        (min_le_right _ _).trans_lt (half_lt_self ht₀_pos)⟩
    have ht₂_mem : t₂ ∈ Ioo t₀ 1 := by
      change (t₀ : ℝ) < max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2) ∧
        max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2) < 1
      exact ⟨(by linarith : (t₀ : ℝ) < ((t₀ : ℝ) + 1) / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
    have hL : c₂.toFun '' Ioo (0 : unitInterval) t₀ ⊆ c₁.cwSide :=
      hleft_conn.subset_left_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
        c₁.disjoint_cwSide_ccwSide hleft_sub
        ⟨c₂.toFun t₁, ⟨t₁, ht₁_mem, rfl⟩,
          hnear₁ t₁ ht₁_mem.1 ((min_le_left _ _).trans_lt (by linarith))⟩
    have hR : c₂.toFun '' Ioo t₀ 1 ⊆ c₁.cwSide :=
      hright_conn.subset_left_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
        c₁.disjoint_cwSide_ccwSide hright_sub
        ⟨c₂.toFun t₂, ⟨t₂, ht₂_mem, rfl⟩,
          hnear₂ t₂ ((by linarith : 1 - δ₂ < 1 - δ₂ / 2).trans_le (le_max_left _ _)) ht₂_mem.2⟩
    obtain ⟨z, ⟨⟨u, rfl⟩, hzD⟩, hz_ccw⟩ := (intersectsTransversely_def c₂ c₁).mp htr |>.2
    have hu_ioo := (c₂.toFun_mem_disk_iff u).mp hzD
    rcases lt_trichotomy u t₀ with hlt | rfl | hgt
    · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide (hL ⟨u, ⟨hu_ioo.1, hlt⟩, rfl⟩) hz_ccw
    · exact disjoint_left.mp c₁.ccwSide_disjoint_image hz_ccw (ht₀.symm ▸ hp_tr.1.1)
    · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide (hR ⟨u, ⟨hgt, hu_ioo.2⟩, rfl⟩) hz_ccw
  · exact Or.inl ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr
      ⟨c₁.startPt_ne_endPt, hs1, he2⟩)
  · exact Or.inr ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr
      ⟨c₁.startPt_ne_endPt, he1, hs2⟩)
  · exfalso
    obtain ⟨δ₁, hδ₁, hnear₁⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_zero (c₁ := c₁) hs2
    obtain ⟨δ₂, hδ₂, hnear₂⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := c₁) he2
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := ht₀_ioo.1
    have ht₀_lt : (t₀ : ℝ) < 1 := ht₀_ioo.2
    let t₁ : unitInterval := ⟨min (δ₁ / 2) ((t₀ : ℝ) / 2),
      le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
    let t₂ : unitInterval := ⟨max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2),
      le_trans (by linarith) (le_max_right _ _), max_le (by linarith) (by linarith)⟩
    have ht₁_mem : t₁ ∈ Ioo (0 : unitInterval) t₀ := by
      change (0 : ℝ) < min (δ₁ / 2) ((t₀ : ℝ) / 2) ∧ min (δ₁ / 2) ((t₀ : ℝ) / 2) < (t₀ : ℝ)
      exact ⟨lt_min (by linarith) (half_pos ht₀_pos),
        (min_le_right _ _).trans_lt (half_lt_self ht₀_pos)⟩
    have ht₂_mem : t₂ ∈ Ioo t₀ 1 := by
      change (t₀ : ℝ) < max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2) ∧
        max (1 - δ₂ / 2) (((t₀ : ℝ) + 1) / 2) < 1
      exact ⟨(by linarith : (t₀ : ℝ) < ((t₀ : ℝ) + 1) / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
    have hL : c₂.toFun '' Ioo (0 : unitInterval) t₀ ⊆ c₁.ccwSide :=
      hleft_conn.subset_right_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
        c₁.disjoint_cwSide_ccwSide hleft_sub
        ⟨c₂.toFun t₁, ⟨t₁, ht₁_mem, rfl⟩,
          hnear₁ t₁ ht₁_mem.1 ((min_le_left _ _).trans_lt (by linarith))⟩
    have hR : c₂.toFun '' Ioo t₀ 1 ⊆ c₁.ccwSide :=
      hright_conn.subset_right_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
        c₁.disjoint_cwSide_ccwSide hright_sub
        ⟨c₂.toFun t₂, ⟨t₂, ht₂_mem, rfl⟩,
          hnear₂ t₂ ((by linarith : 1 - δ₂ < 1 - δ₂ / 2).trans_le (le_max_left _ _)) ht₂_mem.2⟩
    obtain ⟨z, ⟨⟨u, rfl⟩, hzD⟩, hz_cw⟩ := (intersectsTransversely_def c₂ c₁).mp htr |>.1
    have hu_ioo := (c₂.toFun_mem_disk_iff u).mp hzD
    rcases lt_trichotomy u t₀ with hlt | rfl | hgt
    · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide hz_cw (hL ⟨u, ⟨hu_ioo.1, hlt⟩, rfl⟩)
    · exact disjoint_left.mp c₁.cwSide_disjoint_image hz_cw (ht₀.symm ▸ hp_tr.1.1)
    · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide hz_cw (hR ⟨u, ⟨hgt, hu_ioo.2⟩, rfl⟩)

private lemma mem_endpoints_curveOfLine_of_line_through (x : ↥S.K) (θ : S.boundary.BoundaryPt) :
    let hne := S.mem_K_ne_mem_frontier_K x.2 θ.2
    let hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)
    let hne_K : (range (Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne)) ∩
        S.K).Nonempty := ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
    let c := S.curveOfLine hspec.1 hne_K
    c.endpoints = {S.boundary.toCircle θ, S.boundary.toCircle (S.projBoundary x θ)} := by
  intro hne hspec hne_K c
  have h₁ : S.boundary.toCircle θ ∈ c.endpoints :=
    (S.endpoints_curveOfLine hspec.1 hne_K θ).mpr ⟨dist x.1 θ.1, hspec.2.2⟩
  have h₂ : S.boundary.toCircle (S.projBoundary x θ) ∈ c.endpoints :=
    (S.endpoints_curveOfLine hspec.1 hne_K (S.projBoundary x θ)).mpr (S.projBoundary_mem_range x θ)
  have hne₁₂ : S.boundary.toCircle θ ≠ S.boundary.toCircle (S.projBoundary x θ) :=
    fun e ↦ (S.projBoundary_ne_self x θ).symm (S.boundary.toCircle.injective e)
  rw [ProperDiskCurve.endpoints_def] at h₁ h₂ ⊢
  rcases h₁ with hs | hs <;> rcases h₂ with he | he
  · exact absurd (hs.trans he.symm) hne₁₂
  · rw [← hs, ← he]
  · rw [← hs, ← he, pair_comm]
  · exact absurd (hs.trans he.symm) hne₁₂

theorem alternatingOnCircle_projCircle (x : ↥S.K) {α₁ α₂ : CirclePt}
    (h₁ : α₂ ≠ α₁) (h₂ : α₂ ≠ S.projCircle x α₁) :
    AlternatingOnCircle α₁ (S.projCircle x α₁) α₂ (S.projCircle x α₂) := by
  let θ₁ := S.boundary.toCircle.symm α₁
  let θ₂ := S.boundary.toCircle.symm α₂
  have hα₁ : S.boundary.toCircle θ₁ = α₁ := S.boundary.toCircle.apply_symm_apply α₁
  have hα₂ : S.boundary.toCircle θ₂ = α₂ := S.boundary.toCircle.apply_symm_apply α₂
  let hne₁ := S.mem_K_ne_mem_frontier_K x.2 θ₁.2
  let hne₂ := S.mem_K_ne_mem_frontier_K x.2 θ₂.2
  let σ₁ := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ₁.1 hne₁)
  let σ₂ := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ₂.1 hne₂)
  have hspec₁ := Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ₁.1 hne₁)
  have hspec₂ := Classical.choose_spec
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ₂.1 hne₂)
  let hne₁K : (range σ₁ ∩ S.K).Nonempty := ⟨x.1, ⟨0, hspec₁.2.1⟩, x.2⟩
  let hne₂K : (range σ₂ ∩ S.K).Nonempty := ⟨x.1, ⟨0, hspec₂.2.1⟩, x.2⟩
  have hrange : range σ₁ ≠ range σ₂ := fun e ↦ by
    have hθ₂_in : θ₂.1 ∈ range σ₁ := e ▸ ⟨dist x.1 θ₂.1, hspec₂.2.2⟩
    have hmem := (S.endpoints_curveOfLine hspec₁.1 hne₁K θ₂).mpr hθ₂_in
    rw [S.mem_endpoints_curveOfLine_of_line_through x θ₁, hα₁, hα₂] at hmem
    rcases hmem with ha | ha
    · exact h₁ ha
    · exact h₂ (ha.trans (S.projCircle_def x α₁).symm)
  have hinter : (range σ₁ ∩ range σ₂ ∩ S.K).Nonempty :=
    ⟨x.1, ⟨⟨0, hspec₁.2.1⟩, ⟨0, hspec₂.2.1⟩⟩, x.2⟩
  have halt := S.alternatingOnCircle_of_isIsometricLine hspec₁.1 hspec₂.1 hne₁K hne₂K hrange hinter
  have he₁ := S.mem_endpoints_curveOfLine_of_line_through x θ₁
  have he₂ := S.mem_endpoints_curveOfLine_of_line_through x θ₂
  dsimp only at he₁ he₂
  rw [ProperDiskCurve.endpoints_def] at he₁ he₂
  have hc₁_eq : ((S.curveOfLine hspec₁.1 hne₁K).startPt = α₁ ∧
        (S.curveOfLine hspec₁.1 hne₁K).endPt = S.projCircle x α₁) ∨
      ((S.curveOfLine hspec₁.1 hne₁K).startPt = S.projCircle x α₁ ∧
        (S.curveOfLine hspec₁.1 hne₁K).endPt = α₁) := by
    have hs : (S.curveOfLine hspec₁.1 hne₁K).startPt ∈
        ({α₁, S.projCircle x α₁} : Set CirclePt) := by
      rw [S.projCircle_def x α₁, ← hα₁, S.boundary.toCircle.symm_apply_apply, ← he₁]
      exact Or.inl rfl
    have he : (S.curveOfLine hspec₁.1 hne₁K).endPt ∈ ({α₁, S.projCircle x α₁} : Set CirclePt) := by
      rw [S.projCircle_def x α₁, ← hα₁, S.boundary.toCircle.symm_apply_apply, ← he₁]
      exact Or.inr rfl
    have hne_s := (S.curveOfLine hspec₁.1 hne₁K).startPt_ne_endPt
    rcases hs with h1' | h1' <;> rcases he with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne_s
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hne_s
  have hc₂_eq : ((S.curveOfLine hspec₂.1 hne₂K).startPt = α₂ ∧
        (S.curveOfLine hspec₂.1 hne₂K).endPt = S.projCircle x α₂) ∨
      ((S.curveOfLine hspec₂.1 hne₂K).startPt = S.projCircle x α₂ ∧
        (S.curveOfLine hspec₂.1 hne₂K).endPt = α₂) := by
    have hs : (S.curveOfLine hspec₂.1 hne₂K).startPt ∈
        ({α₂, S.projCircle x α₂} : Set CirclePt) := by
      rw [S.projCircle_def x α₂, ← hα₂, S.boundary.toCircle.symm_apply_apply, ← he₂]
      exact Or.inl rfl
    have he : (S.curveOfLine hspec₂.1 hne₂K).endPt ∈ ({α₂, S.projCircle x α₂} : Set CirclePt) := by
      rw [S.projCircle_def x α₂, ← hα₂, S.boundary.toCircle.symm_apply_apply, ← he₂]
      exact Or.inr rfl
    have hne_s := (S.curveOfLine hspec₂.1 hne₂K).startPt_ne_endPt
    rcases hs with h1' | h1' <;> rcases he with h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne_s
    · exact Or.inl ⟨h1', h2'⟩
    · exact Or.inr ⟨h1', h2'⟩
    · exact absurd (h1'.trans h2'.symm) hne_s
  rcases hc₁_eq with ⟨hs₁, he₁'⟩ | ⟨hs₁, he₁'⟩ <;> rcases hc₂_eq with ⟨hs₂, he₂'⟩ | ⟨hs₂, he₂'⟩
  · rw [hs₁, he₁', hs₂, he₂'] at halt; exact halt
  · rw [hs₁, he₁', hs₂, he₂'] at halt; exact alternatingOnCircle_swap_right halt
  · rw [hs₁, he₁', hs₂, he₂'] at halt; exact alternatingOnCircle_swap_left halt
  · rw [hs₁, he₁', hs₂, he₂'] at halt
    exact alternatingOnCircle_swap_left (alternatingOnCircle_swap_right halt)

theorem projCircle_mem_openCwArc (x : ↥S.K) {α₁ α₂ : CirclePt}
    (h : α₂ ∈ openCwArc α₁ (S.projCircle x α₁)) :
    S.projCircle x α₂ ∈ openCwArc (S.projCircle x α₁) α₁ := by
  have halt := S.alternatingOnCircle_projCircle x (openCwArc.ne_left h) (openCwArc.ne_right h)
  rcases halt with h1 | h2
  · exact ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h1).2.2
  · exfalso
    have h2' := ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp h2).2.2
    exact (not_mem_cwArc_iff (S.projCircle_ne_self x α₁).symm (openCwArc.ne_left h)
      (openCwArc.ne_right h)).mpr h2'.1 h.1

theorem projCircle_strictCyclicOrder (x : ↥S.K) {α₁ α₂ α₃ : CirclePt}
    (h₁₂ : α₂ ∈ openCwArc α₁ (S.projCircle x α₁))
    (h₂₃ : α₃ ∈ openCwArc α₂ (S.projCircle x α₁)) :
    S.projCircle x α₃ ∈ openCwArc (S.projCircle x α₂) α₁ := by
  set y₁ := S.projCircle x α₁
  set y₂ := S.projCircle x α₂
  set y₃ := S.projCircle x α₃
  have hy₂ : y₂ ∈ openCwArc y₁ α₁ := S.projCircle_mem_openCwArc x h₁₂
  have hcyc : StrictCyclicOrder4 α₁ α₂ y₁ y₂ :=
    (strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mpr ⟨(S.projCircle_ne_self x α₁).symm, h₁₂, hy₂⟩
  have hα₃_1 : α₃ ∈ openCwArc α₁ y₁ := by
    have h1 := mem_openCwArc_iff.mp h₁₂
    have h2 := mem_openCwArc_iff.mp h₂₃
    have hadd1 := cwArcLen_add_of_le h1.2.le
    have hle : cwArcLen α₁ α₂ ≤ cwArcLen α₁ α₃ := by
      by_contra hlt; push Not at hlt
      have hadd := cwArcLen_add_of_le hlt.le
      have hs := cwArcLen_add_symm (openCwArc.ne_left h₂₃).symm
      linarith [cwArcLen_nonneg α₁ α₃, cwArcLen_lt_two_pi α₁ y₁]
    have hadd2 := cwArcLen_add_of_le hle
    exact mem_openCwArc_iff.mpr ⟨by linarith, by linarith⟩
  have hα₃_2 : α₃ ∈ openCwArc α₂ y₂ := by
    have hy₁_in : y₁ ∈ openCwArc α₂ y₂ :=
      ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc.rotate).2.1
    have h1 := mem_openCwArc_iff.mp h₂₃
    have h2 := mem_openCwArc_iff.mp hy₁_in
    exact mem_openCwArc_iff.mpr ⟨h1.1, h1.2.trans h2.2⟩
  have hy₃_1 : y₃ ∈ openCwArc y₁ α₁ := S.projCircle_mem_openCwArc x hα₃_1
  have hy₃_2 : y₃ ∈ openCwArc y₂ α₂ := S.projCircle_mem_openCwArc x hα₃_2
  have h1 := mem_openCwArc_iff.mp hy₂
  have h2 := mem_openCwArc_iff.mp hy₃_1
  have h3 := mem_openCwArc_iff.mp hy₃_2
  have hα₁_in : α₁ ∈ openCwArc y₂ α₂ :=
    ((strictCyclicOrder4_iff_mem_openCwArc _ _ _ _).mp hcyc.rotate.rotate.rotate).2.1
  have hgt : cwArcLen y₁ y₂ < cwArcLen y₁ y₃ := by
    by_contra hle; push Not at hle
    have hadd := cwArcLen_add_of_le hle
    have hadd_y2 := cwArcLen_add_of_le h1.2.le
    have hs_y2y3 : cwArcLen y₂ y₃ + cwArcLen y₃ y₂ = 2 * Real.pi :=
      cwArcLen_add_symm (openCwArc.ne_left hy₃_2).symm
    have hlt2 := cwArcLen_lt_two_pi y₂ α₂
    have hsum_cyc : cwArcLen α₁ α₂ + cwArcLen α₂ y₁ + cwArcLen y₁ y₂ + cwArcLen y₂ α₁ =
        2 * Real.pi := hcyc.1
    have hlt_y2α2 : cwArcLen y₂ α₂ = cwArcLen y₂ α₁ + cwArcLen α₁ α₂ := by
      have hle' := (mem_openCwArc_iff.mp hα₁_in).2.le
      exact (cwArcLen_add_of_le hle').symm
    linarith [hcyc.2.2.1, hcyc.2.1]
  have hadd_a := cwArcLen_add_of_le hgt.le
  have hadd_b := cwArcLen_add_of_le h1.2.le
  exact mem_openCwArc_iff.mpr ⟨h3.1, by linarith⟩

/-! ### 3. Half-Space Separation and Geodesic Convexity in `S.K` -/

theorem mem_diskTrace_curveOfLine_iff_projCircle_eq {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (range σ ∩ S.K).Nonempty) (x : ↥S.K) :
    (S.KDiskPt x).1 ∈ (S.curveOfLine hσ hne).diskTrace ↔
      S.projCircle x (S.curveOfLine hσ hne).startPt = (S.curveOfLine hσ hne).endPt := by
  set L := S.curveOfLine hσ hne
  let θ := S.boundary.toCircle.symm L.startPt
  let ξ := S.boundary.toCircle.symm L.endPt
  have hθ_eq : S.boundary.toCircle θ = L.startPt := S.boundary.toCircle.apply_symm_apply _
  have hξ_eq : S.boundary.toCircle ξ = L.endPt := S.boundary.toCircle.apply_symm_apply _
  have hθ_in : θ.1 ∈ range σ :=
    (S.endpoints_curveOfLine hσ hne θ).mp (hθ_eq.symm ▸ L.startPt_mem_endpoints)
  have hξ_in : ξ.1 ∈ range σ :=
    (S.endpoints_curveOfLine hσ hne ξ).mp (hξ_eq.symm ▸ L.endPt_mem_endpoints)
  have hθξ : θ.1 ≠ ξ.1 := fun e ↦ L.startPt_ne_endPt (by
    rw [← hθ_eq, ← hξ_eq]; exact congrArg S.boundary.toCircle (Subtype.ext e))
  constructor
  · intro hx
    have hx_in : x.1 ∈ range σ := (S.mem_diskTrace_curveOfLine_iff hσ hne x).mp hx
    let hne_xθ := S.mem_K_ne_mem_frontier_K x.2 θ.2
    set σ_xθ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
    have hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
    have hrange_eq : range σ = range σ_xθ := by
      by_contra hne_r
      exact S.mem_K_ne_mem_frontier_K x.2 θ.2
        (S.inter_subsingleton_of_isIsometricLine_ne hσ hspec.1 hne_r
          ⟨hx_in, ⟨0, hspec.2.1⟩⟩ ⟨hθ_in, ⟨dist x.1 θ.1, hspec.2.2⟩⟩)
    have hξ_on : ξ.1 ∈ range σ_xθ := hrange_eq ▸ hξ_in
    have hproj_eq : S.projBoundary x θ = ξ := by
      let hs := S.exists_interval_of_isIsometricLine hspec.1 ⟨x.1, ⟨0, hspec.2.1⟩, x.2⟩
      have h_aux := S.projBoundary_between_aux x θ
      dsimp only at h_aux
      have h_b : hs.choose_spec.choose = dist x.1 θ.1 := h_aux.2.1
      obtain ⟨s, hs_eq⟩ := hξ_on
      change Classical.choose
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ) s =
        ξ.1 at hs_eq
      have hs_not : s ∉ Ioo hs.choose hs.choose_spec.choose := fun hm ↦
        S.mem_K_ne_mem_frontier_K (hs.choose_spec.choose_spec.2.1.symm.subset hm) ξ.2 hs_eq
      have hs_cl : s ∈ Icc hs.choose hs.choose_spec.choose := by
        have hmem_pre : s ∈ σ_xθ ⁻¹' closure S.K := by
          change σ_xθ s ∈ closure S.K
          rw [show σ_xθ s = ξ.1 from hs_eq]
          exact frontier_subset_closure (S.boundary_carrier ▸ ξ.2)
        have h_eq_cl := hs.choose_spec.choose_spec.2.2.1
        change s ∈ σ_xθ ⁻¹' closure S.K at hmem_pre
        rwa [h_eq_cl] at hmem_pre
      rcases eq_or_lt_of_le hs_cl.1 with rfl | hgt
      · have h_val := S.projBoundary_val x θ
        dsimp only at h_val
        exact Subtype.ext (h_val.trans hs_eq)
      · have hs_eq_b : s = hs.choose_spec.choose :=
          le_antisymm hs_cl.2 (le_of_not_gt fun hlt ↦ hs_not ⟨hgt, hlt⟩)
        exfalso; apply hθξ
        calc θ.1 = σ_xθ (dist x.1 θ.1) := hspec.2.2.symm
          _ = σ_xθ s := congrArg σ_xθ (hs_eq_b.trans h_b).symm
          _ = ξ.1 := hs_eq
    rw [S.projCircle_def, hproj_eq, hξ_eq]
  · intro hproj
    have hproj_bd : S.projBoundary x θ = ξ := by
      apply S.boundary.toCircle.injective
      rw [hξ_eq, ← S.projCircle_def]; exact hproj
    let hne_xθ := S.mem_K_ne_mem_frontier_K x.2 θ.2
    let σ_xθ := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
    have hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.1 θ.1 hne_xθ)
    have hrange_eq : range σ_xθ = range σ := by
      by_contra hne_r
      have hξ_on : ξ.1 ∈ range σ_xθ := by
        rw [← hproj_bd]; exact S.projBoundary_mem_range x θ
      exact hθξ (S.inter_subsingleton_of_isIsometricLine_ne hspec.1 hσ hne_r
        ⟨⟨dist x.1 θ.1, hspec.2.2⟩, hθ_in⟩ ⟨hξ_on, hξ_in⟩)
    exact (S.mem_diskTrace_curveOfLine_iff hσ hne x).mpr (hrange_eq ▸ ⟨0, hspec.2.1⟩)

theorem mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty) (x : ↥S.K) :
    (S.KDiskPt x).1 ∈ (S.curveOfLine hσ hne).cwSide ↔
      S.projCircle x (S.curveOfLine hσ hne).startPt ∈
        openCwArc (S.curveOfLine hσ hne).startPt (S.curveOfLine hσ hne).endPt := by
  set L := S.curveOfLine hσ hne
  let θ := S.boundary.toCircle.symm L.startPt
  have hθ_eq : S.boundary.toCircle θ = L.startPt := S.boundary.toCircle.apply_symm_apply _
  have hcw_of : ∀ y : ↥S.K,
      S.projCircle y L.startPt ∈ openCwArc L.startPt L.endPt →
      (S.KDiskPt y).1 ∈ L.cwSide := by
    intro y hy_arc
    let c := S.curveFrom y θ
    have hdisj : L.diskTrace ∩ c.diskTrace = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzL, hzc⟩
      have hzD : z ∈ Disk2D := hzL.2
      let w : ↥S.K := S.KHomeoDisk.symm ⟨z, hzD⟩
      have hw_disk : (S.KDiskPt w).1 = z := by
        have := S.KHomeoDisk_apply w
        have heq : S.KHomeoDisk w = ⟨z, hzD⟩ := S.KHomeoDisk.apply_symm_apply _
        rw [← this, heq]
      have hw_σ : w.1 ∈ range σ :=
        (S.mem_diskTrace_curveOfLine_iff hσ hne w).mp (hw_disk.symm ▸ hzL)
      have hw_σc : w.1 ∈ range (Classical.choose
          (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
            (S.mem_K_ne_mem_frontier_K y.2 θ.2))) :=
        (S.mem_diskTrace_curveFrom_iff y θ w).mp (hw_disk.symm ▸ hzc)
      have hspec := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
          (S.mem_K_ne_mem_frontier_K y.2 θ.2))
      have hne_r : range σ ≠ range (Classical.choose
          (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
            (S.mem_K_ne_mem_frontier_K y.2 θ.2))) := fun e ↦ by
        have hy_on : y.1 ∈ range σ := e ▸ ⟨0, hspec.2.1⟩
        have hproj_eq := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne y).mp
          ((S.mem_diskTrace_curveOfLine_iff hσ hne y).mpr hy_on)
        exact openCwArc.ne_right hy_arc hproj_eq
      have hθ_on : θ.1 ∈ range σ :=
        (S.endpoints_curveOfLine hσ hne θ).mp (hθ_eq.symm ▸ L.startPt_mem_endpoints)
      exact S.mem_K_ne_mem_frontier_K w.2 θ.2
        (S.inter_subsingleton_of_isIsometricLine_ne hσ hspec.1 hne_r
          ⟨hw_σ, hw_σc⟩ ⟨hθ_on, ⟨dist y.1 θ.1, hspec.2.2⟩⟩)
    have hsub : c.diskTrace ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
      rw [← L.disk_sdiff_image_eq_union]
      exact ⟨hz.2, fun hzL ↦ Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨⟨hzL, hz.2⟩, hz⟩⟩
    obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_cwSide_at_one (c₁ := L) (c₂ := c) (by
      rw [S.curveFrom_endPt y θ, ← S.projCircle_def y L.startPt]
      exact hy_arc)
    let t : unitInterval := ⟨max (1 - δ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num)⟩
    have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht1 : (t : ℝ) < 1 := max_lt (by linarith) (by norm_num)
    have hmeet : (c.diskTrace ∩ L.cwSide).Nonempty :=
      ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
        hnear t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1⟩
    exact c.isConnected_diskTrace.isPreconnected.subset_left_of_subset_union
      L.cwSide_isOpen L.ccwSide_isOpen L.disjoint_cwSide_ccwSide hsub hmeet
      (S.left_mem_diskTrace_curveFrom y θ)
  have hccw_of : ∀ y : ↥S.K,
      S.projCircle y L.startPt ∈ openCwArc L.endPt L.startPt →
      (S.KDiskPt y).1 ∈ L.ccwSide := by
    intro y hy_arc
    let c := S.curveFrom y θ
    have hdisj : L.diskTrace ∩ c.diskTrace = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzL, hzc⟩
      have hzD : z ∈ Disk2D := hzL.2
      let w : ↥S.K := S.KHomeoDisk.symm ⟨z, hzD⟩
      have hw_disk : (S.KDiskPt w).1 = z := by
        have := S.KHomeoDisk_apply w
        have heq : S.KHomeoDisk w = ⟨z, hzD⟩ := S.KHomeoDisk.apply_symm_apply _
        rw [← this, heq]
      have hw_σ : w.1 ∈ range σ :=
        (S.mem_diskTrace_curveOfLine_iff hσ hne w).mp (hw_disk.symm ▸ hzL)
      have hw_σc : w.1 ∈ range (Classical.choose
          (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
            (S.mem_K_ne_mem_frontier_K y.2 θ.2))) :=
        (S.mem_diskTrace_curveFrom_iff y θ w).mp (hw_disk.symm ▸ hzc)
      have hspec := Classical.choose_spec
        (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
          (S.mem_K_ne_mem_frontier_K y.2 θ.2))
      have hne_r : range σ ≠ range (Classical.choose
          (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight y.1 θ.1
            (S.mem_K_ne_mem_frontier_K y.2 θ.2))) := fun e ↦ by
        have hy_on : y.1 ∈ range σ := e ▸ ⟨0, hspec.2.1⟩
        have hproj_eq := (S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne y).mp
          ((S.mem_diskTrace_curveOfLine_iff hσ hne y).mpr hy_on)
        exact openCwArc.ne_left hy_arc hproj_eq
      have hθ_on : θ.1 ∈ range σ :=
        (S.endpoints_curveOfLine hσ hne θ).mp (hθ_eq.symm ▸ L.startPt_mem_endpoints)
      exact S.mem_K_ne_mem_frontier_K w.2 θ.2
        (S.inter_subsingleton_of_isIsometricLine_ne hσ hspec.1 hne_r
          ⟨hw_σ, hw_σc⟩ ⟨hθ_on, ⟨dist y.1 θ.1, hspec.2.2⟩⟩)
    have hsub : c.diskTrace ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
      rw [← L.disk_sdiff_image_eq_union]
      exact ⟨hz.2, fun hzL ↦ Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨⟨hzL, hz.2⟩, hz⟩⟩
    obtain ⟨δ, hδ, hnear⟩ := ProperDiskCurve.eventually_mem_ccwSide_at_one (c₁ := L) (c₂ := c) (by
      rw [S.curveFrom_endPt y θ, ← S.projCircle_def y L.startPt]
      exact hy_arc)
    let t : unitInterval := ⟨max (1 - δ / 2) (1 / 2), le_trans (by norm_num) (le_max_right _ _),
      max_le (by linarith) (by norm_num)⟩
    have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have ht1 : (t : ℝ) < 1 := max_lt (by linarith) (by norm_num)
    have hmeet : (c.diskTrace ∩ L.ccwSide).Nonempty :=
      ⟨c.toFun t, ⟨⟨t, rfl⟩, c.toFun_mem_disk_of_mem_Ioo ⟨ht0, ht1⟩⟩,
        hnear t (lt_of_lt_of_le (by linarith) (le_max_left _ _)) ht1⟩
    exact c.isConnected_diskTrace.isPreconnected.subset_right_of_subset_union
      L.cwSide_isOpen L.ccwSide_isOpen L.disjoint_cwSide_ccwSide hsub hmeet
      (S.left_mem_diskTrace_curveFrom y θ)
  refine ⟨fun hx ↦ ?_, hcw_of x⟩
  have hy_ne_s : S.projCircle x L.startPt ≠ L.startPt := S.projCircle_ne_self x L.startPt
  have hy_ne_e : S.projCircle x L.startPt ≠ L.endPt := fun heq ↦
    disjoint_left.mp L.cwSide_disjoint_image hx
      ((S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne x).mpr heq).1
  rcases (cwArc_union_cwArc_symm L.startPt_ne_endPt ▸ mem_univ (S.projCircle x L.startPt)) with
      h1 | h2
  · exact ⟨h1, by rintro (h | h) <;> [exact absurd h hy_ne_s; exact absurd h hy_ne_e]⟩
  · exfalso
    exact disjoint_left.mp L.disjoint_cwSide_ccwSide hx
      (hccw_of x ⟨h2, by rintro (h | h) <;> [exact absurd h hy_ne_e; exact absurd h hy_ne_s]⟩)

theorem mem_ccwSide_curveOfLine_iff_projCircle_mem_openCwArc {σ : ℝ → X}
    (hσ : Metric.IsIsometricLine σ) (hne : (range σ ∩ S.K).Nonempty) (x : ↥S.K) :
    (S.KDiskPt x).1 ∈ (S.curveOfLine hσ hne).ccwSide ↔
      S.projCircle x (S.curveOfLine hσ hne).startPt ∈
        openCwArc (S.curveOfLine hσ hne).endPt (S.curveOfLine hσ hne).startPt := by
  set L := S.curveOfLine hσ hne
  have hcw := S.mem_cwSide_curveOfLine_iff_projCircle_mem_openCwArc hσ hne x
  constructor
  · intro hccw
    have hy_ne_s : S.projCircle x L.startPt ≠ L.startPt := S.projCircle_ne_self x L.startPt
    have hy_ne_e : S.projCircle x L.startPt ≠ L.endPt := fun heq ↦
      disjoint_left.mp L.ccwSide_disjoint_image hccw
        ((S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne x).mpr heq).1
    rcases (cwArc_union_cwArc_symm L.startPt_ne_endPt ▸ mem_univ (S.projCircle x L.startPt)) with
        h1 | h2
    · exact absurd (hcw.mpr ⟨h1, by
          rintro (h | h) <;> [exact absurd h hy_ne_s; exact absurd h hy_ne_e]⟩)
        (disjoint_right.mp L.disjoint_cwSide_ccwSide hccw)
    · exact ⟨h2, by rintro (h | h) <;> [exact absurd h hy_ne_e; exact absurd h hy_ne_s]⟩
  · intro harc
    have hnot_tr : (S.KDiskPt x).1 ∉ L.diskTrace := fun htr ↦
      openCwArc.ne_left harc ((S.mem_diskTrace_curveOfLine_iff_projCircle_eq hσ hne x).mp htr)
    have hnot_cw : (S.KDiskPt x).1 ∉ L.cwSide := fun hcw' ↦
      (not_mem_cwArc_iff L.startPt_ne_endPt (openCwArc.ne_right harc)
        (openCwArc.ne_left harc)).mpr harc.1 (hcw.mp hcw').1
    have hcov := L.disk_eq_union.subset (S.KDiskPt x).2
    rcases hcov with (hcw' | hccw') | htr
    · exact absurd hcw' hnot_cw
    · exact hccw'
    · exact absurd htr hnot_tr

private lemma isOpen_K_side {D : Set ℂ} (hD : IsOpen D) :
    IsOpen {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ D} := by
  have heq : {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ D} =
      Subtype.val '' (S.KHomeoDisk.symm '' {d : DiskPt | d.1 ∈ D}) := by
    ext z
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨hz, hD'⟩
      refine ⟨⟨z, hz⟩, ⟨S.KDiskPt ⟨z, hz⟩, hD', ?_⟩, rfl⟩
      rw [← S.KHomeoDisk_apply]; exact S.KHomeoDisk.symm_apply_apply _
    · rintro ⟨w, ⟨d, hd, rfl⟩, rfl⟩
      refine ⟨(S.KHomeoDisk.symm d).2, ?_⟩
      have h1 : S.KDiskPt (S.KHomeoDisk.symm d) = d := by
        rw [← S.KHomeoDisk_apply, S.KHomeoDisk.apply_symm_apply]
      have heq_sub : (⟨(S.KHomeoDisk.symm d).1, (S.KHomeoDisk.symm d).2⟩ : ↥S.K) =
          S.KHomeoDisk.symm d := rfl
      rw [heq_sub, h1]; exact hd
  rw [heq]
  exact S.isOpen_K.isOpenMap_subtype_val _ (S.KHomeoDisk.symm.isOpen_image.mpr
    (hD.preimage continuous_subtype_val))

include S in
private lemma exists_unique_line_of_geodesicSegment {x y : X} (hxy : x ≠ y)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    ∃ σ : ℝ → X, Metric.IsIsometricLine σ ∧ γ '' Icc 0 1 ⊆ range σ ∧
      ∃ s_x s_y : ℝ, s_x < s_y ∧ σ s_x = x ∧ σ s_y = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc s_x s_y, γ t = σ s := by
  have := S.isStraight
  set σ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hxy)
  have hspec := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hxy)
  refine ⟨σ, hspec.1, ?_, 0, dist x y, dist_pos.mpr hxy, hspec.2.1, hspec.2.2, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h_seg : TauCeti.IsGeodesicSegment (fun u ↦ σ (u * dist x y)) x y := by
      dsimp only [σ]
      refine ⟨by rw [zero_mul, hspec.2.1], by rw [one_mul, hspec.2.2], fun u₁ _ u₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    have huniq := Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ h_seg t ht
    exact ⟨t * dist x y, huniq.symm⟩
  · intro t ht
    have h_seg : TauCeti.IsGeodesicSegment (fun u ↦ σ (u * dist x y)) x y := by
      dsimp only [σ]
      refine ⟨by rw [zero_mul, hspec.2.1], by rw [one_mul, hspec.2.2], fun u₁ _ u₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    have huniq := Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ h_seg t ht
    exact ⟨t * dist x y, ⟨mul_nonneg ht.1 dist_nonneg,
      mul_le_of_le_one_left dist_nonneg ht.2⟩, huniq⟩

/-- The open clockwise half-space in `S.K` bounded by `curveOfLine hσ₁ hne₁` is geodesically
convex in `(X, ρ)`. -/
theorem isConvex_K_cwSide {σ₁ : ℝ → X} (hσ₁ : Metric.IsIsometricLine σ₁)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) :
    Metric.IsGeodesicallyConvex
      {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ₁ hne₁).cwSide} := by
  set c₁ := S.curveOfLine hσ₁ hne₁
  let A := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.cwSide}
  let B := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.ccwSide}
  have hA_open : IsOpen A := S.isOpen_K_side c₁.cwSide_isOpen
  have hB_open : IsOpen B := S.isOpen_K_side c₁.ccwSide_isOpen
  have hAB : Disjoint A B := disjoint_left.mpr fun z ⟨_, hcw⟩ ⟨_, hccw⟩ ↦
    disjoint_left.mp c₁.disjoint_cwSide_ccwSide hcw hccw
  rw [Metric.isGeodesicallyConvex_iff]
  intro γ x y hγ hxA hyA t ht
  by_cases hxy : x = y
  · subst hxy
    have hγt : γ t = x := by
      have hdist : dist x (γ t) = 0 := by rw [hγ.dist_source_apply ht, dist_self, mul_zero]
      exact (dist_eq_zero.mp hdist).symm
    rwa [hγt]
  · have hxK := hxA.1
    have hyK := hyA.1
    have hγK : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.K :=
      fun u hu ↦ (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hxK hyK u hu
    obtain ⟨σ₂, hσ₂, hγ_sub, s_x, s_y, _, hs_x, hs_y, hparam⟩ :=
      S.exists_unique_line_of_geodesicSegment hxy hγ
    have hne_r : range σ₁ ≠ range σ₂ := fun e ↦
      disjoint_left.mp c₁.cwSide_disjoint_image hxA.2
        ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨x, hxK⟩).mpr (e ▸ ⟨s_x, hs_x⟩)).1
    have h_no_line : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ range σ₁ := by
      intro u hu hu_σ₁
      have hu_01 : u ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hu.1 (fun e ↦ ?_), lt_of_le_of_ne hu.2 (fun e ↦ ?_)⟩
        · rw [← e, hγ.source] at hu_σ₁
          exact disjoint_left.mp c₁.cwSide_disjoint_image hxA.2
            ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨x, hxK⟩).mpr hu_σ₁).1
        · rw [e, hγ.target] at hu_σ₁
          exact disjoint_left.mp c₁.cwSide_disjoint_image hyA.2
            ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨y, hyK⟩).mpr hu_σ₁).1
      have hne₂ : (range σ₂ ∩ S.K).Nonempty := ⟨x, ⟨s_x, hs_x⟩, hxK⟩
      have hinter : (range σ₁ ∩ range σ₂ ∩ S.K).Nonempty :=
        ⟨γ u, ⟨hu_σ₁, hγ_sub ⟨u, hu, rfl⟩⟩, hγK u hu⟩
      have htr := S.intersectsTransversely_of_isIsometricLine hσ₁ hσ₂ hne₁ hne₂ hne_r hinter
      set c₂ := S.curveOfLine hσ₂ hne₂
      obtain ⟨t_u, ht_u⟩ :=
        ((S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨γ u, hγK u hu⟩).mpr
          (hγ_sub ⟨u, hu, rfl⟩)).1
      have ht_u_ioo : t_u ∈ Ioo (0 : unitInterval) 1 :=
        (c₂.toFun_mem_disk_iff t_u).mp (ht_u.symm ▸ (S.KDiskPt ⟨γ u, hγK u hu⟩).2)
      have hsub_tr := S.subsingleton_inter_diskTrace_curveOfLine hσ₁ hσ₂ hne₁ hne₂ hne_r
      have hc₂_avoid : ∀ s : unitInterval, s ∈ Ioo (0 : unitInterval) 1 → s ≠ t_u →
          c₂.toFun s ∈ c₁.cwSide ∪ c₁.ccwSide := fun s hs hne_s ↦ by
        rw [← c₁.disk_sdiff_image_eq_union]
        refine ⟨c₂.toFun_mem_disk_of_mem_Ioo hs, fun hm ↦ hne_s (c₂.injective_toFun ?_)⟩
        have h1 : c₂.toFun s ∈ c₁.diskTrace ∩ c₂.diskTrace :=
          ⟨⟨hm, c₂.toFun_mem_disk_of_mem_Ioo hs⟩, ⟨⟨s, rfl⟩, c₂.toFun_mem_disk_of_mem_Ioo hs⟩⟩
        have h2 : (S.KDiskPt ⟨γ u, hγK u hu⟩).1 ∈ c₁.diskTrace ∩ c₂.diskTrace :=
          ⟨(S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ u, hγK u hu⟩).mpr hu_σ₁,
            (S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ ⟨γ u, hγK u hu⟩).mpr
              (hγ_sub ⟨u, hu, rfl⟩)⟩
        exact (hsub_tr h1 h2).trans ht_u.symm
      have hL_conn : IsPreconnected (c₂.toFun '' Ioo (0 : unitInterval) t_u) :=
        (isConnected_Ioo ht_u_ioo.1).isPreconnected.image c₂.toFun c₂.continuous_toFun.continuousOn
      have hR_conn : IsPreconnected (c₂.toFun '' Ioo t_u 1) :=
        (isConnected_Ioo ht_u_ioo.2).isPreconnected.image c₂.toFun c₂.continuous_toFun.continuousOn
      have hL_sub : c₂.toFun '' Ioo (0 : unitInterval) t_u ⊆ c₁.cwSide ∪ c₁.ccwSide := by
        rintro _ ⟨s, hs, rfl⟩; exact hc₂_avoid s ⟨hs.1, hs.2.trans ht_u_ioo.2⟩ hs.2.ne
      have hR_sub : c₂.toFun '' Ioo t_u 1 ⊆ c₁.cwSide ∪ c₁.ccwSide := by
        rintro _ ⟨s, hs, rfl⟩; exact hc₂_avoid s ⟨ht_u_ioo.1.trans hs.1, hs.2⟩ hs.1.ne'
      obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hparam u hu
      have hs₀_ioo : s₀ ∈ Ioo s_x s_y := by
        refine ⟨lt_of_le_of_ne hs₀_mem.1 (fun e ↦ ?_), lt_of_le_of_ne hs₀_mem.2 (fun e ↦ ?_)⟩
        · have hx_eq : x = γ u := hs_x.symm.trans (e ▸ hs₀_eq.symm)
          exact hu_01.1.ne' (by
            have h1 := hγ.dist_source_apply hu
            rw [← hx_eq, dist_self] at h1
            have : u * dist x y = 0 := h1.symm
            exact (mul_eq_zero.mp this).resolve_right (dist_pos.mpr hxy).ne')
        · have hy_eq : y = γ u := hs_y.symm.trans (e ▸ hs₀_eq.symm)
          exact hu_01.2.ne (by
            have h1 := hγ.dist_apply_target hu
            rw [← hy_eq, dist_self] at h1
            have : (1 - u) * dist x y = 0 := h1.symm
            linarith [(mul_eq_zero.mp this).resolve_right (dist_pos.mpr hxy).ne'])
      have h_in_tr : ∀ p : ↥S.K, p.1 ∈ range σ₂ → p.1 ≠ γ u →
          ∃ s : unitInterval, s ∈ Ioo (0 : unitInterval) 1 ∧
            c₂.toFun s = (S.KDiskPt p).1 := fun p hp _ ↦ by
        obtain ⟨s, hs⟩ := ((S.mem_diskTrace_curveOfLine_iff hσ₂ hne₂ p).mpr hp).1
        exact ⟨s, (c₂.toFun_mem_disk_iff s).mp (hs.symm ▸ (S.KDiskPt p).2), hs⟩
      obtain ⟨s₁, hs₁_ioo, hs₁_eq⟩ := h_in_tr ⟨x, hxK⟩ ⟨s_x, hs_x⟩ fun e ↦
        hs₀_ioo.1.ne (isIsometricLine_injective hσ₂ (hs_x.trans (e.trans hs₀_eq)))
      obtain ⟨s₂, hs₂_ioo, hs₂_eq⟩ := h_in_tr ⟨y, hyK⟩ ⟨s_y, hs_y⟩ fun e ↦
        hs₀_ioo.2.ne' (isIsometricLine_injective hσ₂ (hs_y.trans (e.trans hs₀_eq)))
      let h2 := S.exists_interval_of_isIsometricLine hσ₂ hne₂
      set a₂ := h2.choose
      set b₂ := h2.choose_spec.choose
      have hab₂ : a₂ < b₂ := h2.choose_spec.choose_spec.1
      have hc₂_eq : c₂ = S.curveOfInterval hσ₂ hab₂ h2.choose_spec.choose_spec.2.1
          h2.choose_spec.choose_spec.2.2.1 := S.curveOfLine_eq hσ₂ hne₂
      have hx_param : a₂ + (s₁ : ℝ) * (b₂ - a₂) = s_x := by
        have hΦ : (S.Φ ⟨x, subset_closure hxK⟩).1 =
            (S.Φ ⟨σ₂ (a₂ + (s₁ : ℝ) * (b₂ - a₂)),
              h2.choose_spec.choose_spec.2.2.1.symm.subset
                ⟨by nlinarith [s₁.2.1, hab₂], by nlinarith [s₁.2.2, hab₂]⟩⟩).1 := by
          rw [← S.KDiskPt_val ⟨x, hxK⟩, ← hs₁_eq, hc₂_eq,
            S.curveOfInterval_toFun hσ₂ hab₂ h2.choose_spec.choose_spec.2.1
              h2.choose_spec.choose_spec.2.2.1 s₁]
        exact isIsometricLine_injective hσ₂ ((S.Φ_val_injective hΦ).symm.trans hs_x.symm)
      have hy_param : a₂ + (s₂ : ℝ) * (b₂ - a₂) = s_y := by
        have hΦ : (S.Φ ⟨y, subset_closure hyK⟩).1 =
            (S.Φ ⟨σ₂ (a₂ + (s₂ : ℝ) * (b₂ - a₂)),
              h2.choose_spec.choose_spec.2.2.1.symm.subset
                ⟨by nlinarith [s₂.2.1, hab₂], by nlinarith [s₂.2.2, hab₂]⟩⟩).1 := by
          rw [← S.KDiskPt_val ⟨y, hyK⟩, ← hs₂_eq, hc₂_eq,
            S.curveOfInterval_toFun hσ₂ hab₂ h2.choose_spec.choose_spec.2.1
              h2.choose_spec.choose_spec.2.2.1 s₂]
        exact isIsometricLine_injective hσ₂ ((S.Φ_val_injective hΦ).symm.trans hs_y.symm)
      have hu_param : a₂ + (t_u : ℝ) * (b₂ - a₂) = s₀ := by
        have hΦ : (S.Φ ⟨γ u, subset_closure (hγK u hu)⟩).1 =
            (S.Φ ⟨σ₂ (a₂ + (t_u : ℝ) * (b₂ - a₂)),
              h2.choose_spec.choose_spec.2.2.1.symm.subset
                ⟨by nlinarith [t_u.2.1, hab₂], by nlinarith [t_u.2.2, hab₂]⟩⟩).1 := by
          rw [← S.KDiskPt_val ⟨γ u, hγK u hu⟩, ← ht_u, S.curveOfLine_eq hσ₂ hne₂,
            S.curveOfInterval_toFun hσ₂ hab₂ h2.choose_spec.choose_spec.2.1
              h2.choose_spec.choose_spec.2.2.1 t_u]
        exact isIsometricLine_injective hσ₂ ((S.Φ_val_injective hΦ).symm.trans hs₀_eq)
      have hpos_b : 0 < b₂ - a₂ := sub_pos.mpr hab₂
      have hs₁_lt : s₁ < t_u := by
        change (s₁ : ℝ) < (t_u : ℝ); nlinarith [hs₀_ioo.1]
      have ht_u_lt : t_u < s₂ := by
        change (t_u : ℝ) < (s₂ : ℝ); nlinarith [hs₀_ioo.2]
      have hL_cw : c₂.toFun '' Ioo (0 : unitInterval) t_u ⊆ c₁.cwSide :=
        hL_conn.subset_left_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
          c₁.disjoint_cwSide_ccwSide hL_sub
          ⟨c₂.toFun s₁, ⟨s₁, ⟨hs₁_ioo.1, hs₁_lt⟩, rfl⟩, hs₁_eq ▸ hxA.2⟩
      have hR_cw : c₂.toFun '' Ioo t_u 1 ⊆ c₁.cwSide :=
        hR_conn.subset_left_of_subset_union c₁.cwSide_isOpen c₁.ccwSide_isOpen
          c₁.disjoint_cwSide_ccwSide hR_sub
          ⟨c₂.toFun s₂, ⟨s₂, ⟨ht_u_lt, hs₂_ioo.2⟩, rfl⟩, hs₂_eq ▸ hyA.2⟩
      obtain ⟨z, ⟨⟨w, rfl⟩, hzD⟩, hz_ccw⟩ := (intersectsTransversely_def c₂ c₁).mp htr |>.2
      have hw_ioo := (c₂.toFun_mem_disk_iff w).mp hzD
      rcases lt_trichotomy w t_u with hlt | rfl | hgt
      · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide
          (hL_cw ⟨w, ⟨hw_ioo.1, hlt⟩, rfl⟩) hz_ccw
      · exact disjoint_left.mp c₁.ccwSide_disjoint_image hz_ccw
          (ht_u ▸ ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ u, hγK u hu⟩).mpr hu_σ₁).1)
      · exact disjoint_left.mp c₁.disjoint_cwSide_ccwSide
          (hR_cw ⟨w, ⟨hgt, hw_ioo.2⟩, rfl⟩) hz_ccw
    have hcov : γ '' Icc 0 1 ⊆ A ∪ B := by
      rintro _ ⟨u, hu, rfl⟩
      have hmemD : (S.KDiskPt ⟨γ u, hγK u hu⟩).1 ∈ c₁.cwSide ∪ c₁.ccwSide ∪ c₁.diskTrace :=
        c₁.disk_eq_union.subset (S.KDiskPt ⟨γ u, hγK u hu⟩).2
      rcases hmemD with (hcw | hccw) | htr
      · exact Or.inl ⟨hγK u hu, hcw⟩
      · exact Or.inr ⟨hγK u hu, hccw⟩
      · exact absurd ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ u, hγK u hu⟩).mp htr)
          (h_no_line u hu)
    have hsubA := (isConnected_Icc zero_le_one).isPreconnected.image γ hγ.continuousOn
      |>.subset_left_of_subset_union hA_open hB_open hAB hcov
      ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ.source⟩, hxA⟩
    exact hsubA ⟨t, ht, rfl⟩

theorem curveOfLine_neg_cwSide {σ₁ : ℝ → X} (hσ₁ : Metric.IsIsometricLine σ₁)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty)
    (hσ₁' : Metric.IsIsometricLine (fun t ↦ σ₁ (-t)))
    (hne₁' : (range (fun t ↦ σ₁ (-t)) ∩ S.K).Nonempty) :
    (S.curveOfLine hσ₁' hne₁').cwSide = (S.curveOfLine hσ₁ hne₁).ccwSide := by
  let σ₁' : ℝ → X := fun t ↦ σ₁ (-t)
  let h := S.exists_interval_of_isIsometricLine hσ₁ hne₁
  let h' := S.exists_interval_of_isIsometricLine hσ₁' hne₁'
  set a := h.choose; set b := h.choose_spec.choose
  have hs := h.choose_spec.choose_spec
  have hK' : σ₁' ⁻¹' S.K = Ioo (-b) (-a) := by
    ext t; change -t ∈ σ₁ ⁻¹' S.K ↔ t ∈ Ioo (-b) (-a)
    rw [hs.2.1, mem_Ioo, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hab' := Ioo_eq_Ioo_endpoints (by linarith [hs.1] : -b < -a)
    (hK'.symm.trans h'.choose_spec.choose_spec.2.1)
  rw [← ProperDiskCurve.cwSide_reverse]
  refine ProperDiskCurve.cwSide_eq_of_image_eq_same_start ?_ ?_
  · ext z
    simp only [ProperDiskCurve.image_def, mem_range]
    constructor <;> rintro ⟨t, rfl⟩
    · refine ⟨t, ?_⟩
      rw [ProperDiskCurve.reverse_apply]
      rw [S.curveOfLine_eq hσ₁ hne₁, S.curveOfLine_eq hσ₁' hne₁',
        S.curveOfInterval_toFun hσ₁' h'.choose_spec.choose_spec.1
          h'.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.2.2.1 t,
        S.curveOfInterval_toFun hσ₁ hs.1 hs.2.1 hs.2.2.1 (unitInterval.symm t)]
      refine congrArg (fun p ↦ (S.Φ p).1) (Subtype.ext ?_)
      dsimp only
      congr 1
      rw [unitInterval.coe_symm_eq, ← hab'.2, ← hab'.1]; dsimp only [a, b]; ring
    · refine ⟨t, ?_⟩
      rw [ProperDiskCurve.reverse_apply]
      rw [S.curveOfLine_eq hσ₁ hne₁, S.curveOfLine_eq hσ₁' hne₁',
        S.curveOfInterval_toFun hσ₁' h'.choose_spec.choose_spec.1
          h'.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.2.2.1 t,
        S.curveOfInterval_toFun hσ₁ hs.1 hs.2.1 hs.2.2.1 (unitInterval.symm t)]
      refine congrArg (fun p ↦ (S.Φ p).1) (Subtype.ext ?_)
      dsimp only
      congr 1
      rw [unitInterval.coe_symm_eq, ← hab'.2, ← hab'.1]; dsimp only [a, b]; ring
  · simp only [ProperDiskCurve.startPt_reverse]
    rw [S.curveOfLine_startPt hσ₁' hne₁', S.curveOfLine_endPt hσ₁ hne₁]
    congr 1; apply Subtype.ext
    change σ₁' h'.choose = σ₁ b
    rw [← hab'.1]; dsimp only [σ₁']; rw [neg_neg]

/-- The open counterclockwise half-space in `S.K` bounded by `curveOfLine hσ₁ hne₁` is
geodesically convex in `(X, ρ)`. -/
theorem isConvex_K_ccwSide {σ₁ : ℝ → X} (hσ₁ : Metric.IsIsometricLine σ₁)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) :
    Metric.IsGeodesicallyConvex
      {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ₁ hne₁).ccwSide} := by
  let σ₁' : ℝ → X := fun t ↦ σ₁ (-t)
  have hσ₁' : Metric.IsIsometricLine σ₁' := by
    rw [Metric.isIsometricLine_iff]; intro s t
    rw [Metric.isIsometricLine_iff.mp hσ₁, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hne₁' : (range σ₁' ∩ S.K).Nonempty := by
    obtain ⟨w, ⟨t, rfl⟩, hwK⟩ := hne₁; exact ⟨σ₁ t, ⟨-t, by simp [σ₁']⟩, hwK⟩
  have heq_side := S.curveOfLine_neg_cwSide hσ₁ hne₁ hσ₁' hne₁'
  simpa only [heq_side] using S.isConvex_K_cwSide hσ₁' hne₁'

/-- The closed clockwise half-space in `S.K` bounded by `curveOfLine hσ₁ hne₁` is geodesically
convex in `(X, ρ)`. -/
theorem isConvex_K_cwClosedSide {σ₁ : ℝ → X} (hσ₁ : Metric.IsIsometricLine σ₁)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) :
    Metric.IsGeodesicallyConvex
      {z : X | ∃ hz : z ∈ S.K,
        (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ₁ hne₁).cwClosedSide} := by
  set c₁ := S.curveOfLine hσ₁ hne₁
  let A := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.cwSide}
  let B := {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.ccwSide}
  have hAB : Disjoint A B := disjoint_left.mpr fun z ⟨_, hcw⟩ ⟨_, hccw⟩ ↦
    disjoint_left.mp c₁.disjoint_cwSide_ccwSide hcw hccw
  have hcw_eq : {z : X | ∃ hz : z ∈ S.K, (S.KDiskPt ⟨z, hz⟩).1 ∈ c₁.cwClosedSide} =
      A ∪ (S.K ∩ range σ₁) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hzK, hcl⟩
      have h1 : (S.KDiskPt ⟨z, hzK⟩).1 ∈ c₁.cwClosedSide ∩ Disk2D :=
        ⟨hcl, (S.KDiskPt ⟨z, hzK⟩).2⟩
      rw [← c₁.closure_cwSide, closure_eq_interior_union_frontier, c₁.cwSide_isOpen.interior_eq,
        c₁.frontier_cwSide] at h1
      rcases h1 with ⟨hcw | (⟨θ, _, hθ⟩ | him), hzD⟩
      · exact Or.inl ⟨hzK, hcw⟩
      · exfalso; linarith [circlePt_norm θ, mem_ball_zero_iff.mp (hθ ▸ hzD)]
      · exact Or.inr ⟨hzK, (S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨z, hzK⟩).mp ⟨him, hzD⟩⟩
    · rintro (⟨hzK, hcw⟩ | ⟨hzK, hσ⟩)
      · exact ⟨hzK, c₁.closure_cwSide ▸ subset_closure hcw⟩
      · have htr := (S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨z, hzK⟩).mpr hσ
        exact ⟨hzK, c₁.closure_cwSide ▸ frontier_subset_closure
          (c₁.frontier_cwSide ▸ Or.inr htr.1)⟩
  rw [hcw_eq, Metric.isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  by_cases hxy : x = y
  · subst hxy
    have hγt : γ t = x :=
      (dist_eq_zero.mp (by rw [hγ.dist_source_apply ht, dist_self, mul_zero])).symm
    rwa [hγt]
  · have hxK : x ∈ S.K := by rcases hx with h | h <;> exact h.1
    have hyK : y ∈ S.K := by rcases hy with h | h <;> exact h.1
    have hzK : γ t ∈ S.K := (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hxK hyK t ht
    obtain ⟨σ₂, hσ₂, hγ_sub, s_x, s_y, _, hs_x, hs_y, _⟩ :=
      S.exists_unique_line_of_geodesicSegment hxy hγ
    by_cases heq_range : range σ₁ = range σ₂
    · exact Or.inr ⟨hzK, heq_range ▸ hγ_sub ⟨t, ht, rfl⟩⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rwa [hγ.source]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rwa [hγ.target]
        · have hsub := S.inter_subsingleton_of_isIsometricLine_ne hσ₁ hσ₂ heq_range
          rcases hx with hxA | ⟨_, hxσ⟩ <;> rcases hy with hyA | ⟨_, hyσ⟩
          · exact Or.inl ((Metric.isGeodesicallyConvex_iff.mp
              (S.isConvex_K_cwSide hσ₁ hne₁)) hγ hxA hyA t ht)
          · by_contra hnot
            have hnot_A : γ t ∉ A := fun h ↦ hnot (Or.inl h)
            have hnot_σ : γ t ∉ range σ₁ := fun h ↦ by
              have hy_eq : γ t = y := hsub ⟨h, hγ_sub ⟨t, ht, rfl⟩⟩ ⟨hyσ, ⟨s_y, hs_y⟩⟩
              have := hγ.dist_apply_target ht
              rw [hy_eq, dist_self] at this
              have := (mul_eq_zero.mp this.symm).resolve_right (dist_pos.mpr hxy).ne'
              linarith
            have hmemD : (S.KDiskPt ⟨γ t, hzK⟩).1 ∈ c₁.cwSide ∪ c₁.ccwSide ∪ c₁.diskTrace :=
              c₁.disk_eq_union.subset (S.KDiskPt ⟨γ t, hzK⟩).2
            have hzB : γ t ∈ B := by
              rcases hmemD with (hcw | hccw) | htr
              · exact absurd ⟨hzK, hcw⟩ hnot_A
              · exact ⟨hzK, hccw⟩
              · exact absurd ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ t, hzK⟩).mp htr) hnot_σ
            have hex_cross : ∃ u ∈ Icc 0 t, γ u ∈ range σ₁ := by
              by_contra hno_c
              have hsubAB : Icc 0 t ⊆ γ ⁻¹' A ∪ γ ⁻¹' B := fun u hu ↦ by
                have huK := (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hxK hyK u
                  ⟨hu.1, hu.2.trans ht1.le⟩
                have hd := c₁.disk_eq_union.subset (S.KDiskPt ⟨γ u, huK⟩).2
                rcases hd with (hcw | hccw) | htr
                · exact Or.inl ⟨huK, hcw⟩
                · exact Or.inr ⟨huK, hccw⟩
                · exact absurd ⟨u, hu,
                    (S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ u, huK⟩).mp htr⟩ hno_c
              have hsubA' := ((isConnected_Icc ht0.le).isPreconnected.image γ
                (hγ.continuousOn.mono (Icc_subset_Icc_right ht1.le))).subset_left_of_subset_union
                (S.isOpen_K_side c₁.cwSide_isOpen) (S.isOpen_K_side c₁.ccwSide_isOpen)
                hAB (image_subset_iff.mpr hsubAB)
                ⟨x, ⟨0, left_mem_Icc.mpr ht0.le, hγ.source⟩, hxA⟩
              exact disjoint_left.mp hAB (hsubA' ⟨t, right_mem_Icc.mpr ht0.le, rfl⟩) hzB
            obtain ⟨u, hu, huσ⟩ := hex_cross
            have huy : γ u ≠ y := fun e ↦ by
              have := hγ.dist_apply_target ⟨hu.1, hu.2.trans ht1.le⟩
              rw [e, dist_self] at this
              have := (mul_eq_zero.mp this.symm).resolve_right (dist_pos.mpr hxy).ne'
              linarith [hu.2, ht1]
            exact huy (hsub ⟨huσ, hγ_sub ⟨u, ⟨hu.1, hu.2.trans ht1.le⟩, rfl⟩⟩ ⟨hyσ, ⟨s_y, hs_y⟩⟩)
          · by_contra hnot
            have hnot_A : γ t ∉ A := fun h ↦ hnot (Or.inl h)
            have hnot_σ : γ t ∉ range σ₁ := fun h ↦ by
              have hx_eq : γ t = x := hsub ⟨h, hγ_sub ⟨t, ht, rfl⟩⟩ ⟨hxσ, ⟨s_x, hs_x⟩⟩
              have := hγ.dist_source_apply ht
              rw [hx_eq, dist_self] at this
              have := (mul_eq_zero.mp this.symm).resolve_right (dist_pos.mpr hxy).ne'
              linarith
            have hmemD : (S.KDiskPt ⟨γ t, hzK⟩).1 ∈ c₁.cwSide ∪ c₁.ccwSide ∪ c₁.diskTrace :=
              c₁.disk_eq_union.subset (S.KDiskPt ⟨γ t, hzK⟩).2
            have hzB : γ t ∈ B := by
              rcases hmemD with (hcw | hccw) | htr
              · exact absurd ⟨hzK, hcw⟩ hnot_A
              · exact ⟨hzK, hccw⟩
              · exact absurd ((S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ t, hzK⟩).mp htr) hnot_σ
            have hex_cross : ∃ u ∈ Icc t 1, γ u ∈ range σ₁ := by
              by_contra hno_c
              have hsubAB : Icc t 1 ⊆ γ ⁻¹' A ∪ γ ⁻¹' B := fun u hu ↦ by
                have huK := (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hxK hyK u
                  ⟨ht0.le.trans hu.1, hu.2⟩
                have hd := c₁.disk_eq_union.subset (S.KDiskPt ⟨γ u, huK⟩).2
                rcases hd with (hcw | hccw) | htr
                · exact Or.inl ⟨huK, hcw⟩
                · exact Or.inr ⟨huK, hccw⟩
                · exact absurd ⟨u, hu,
                    (S.mem_diskTrace_curveOfLine_iff hσ₁ hne₁ ⟨γ u, huK⟩).mp htr⟩ hno_c
              have hsubA' := ((isConnected_Icc ht1.le).isPreconnected.image γ
                (hγ.continuousOn.mono (Icc_subset_Icc_left ht0.le))).subset_left_of_subset_union
                (S.isOpen_K_side c₁.cwSide_isOpen) (S.isOpen_K_side c₁.ccwSide_isOpen)
                hAB (image_subset_iff.mpr hsubAB)
                ⟨y, ⟨1, right_mem_Icc.mpr ht1.le, hγ.target⟩, hyA⟩
              exact disjoint_left.mp hAB (hsubA' ⟨t, left_mem_Icc.mpr ht1.le, rfl⟩) hzB
            obtain ⟨u, hu, huσ⟩ := hex_cross
            have hux : γ u ≠ x := fun e ↦ by
              have := hγ.dist_source_apply ⟨ht0.le.trans hu.1, hu.2⟩
              rw [e, dist_self] at this
              have := (mul_eq_zero.mp this.symm).resolve_right (dist_pos.mpr hxy).ne'
              linarith [hu.1, ht0]
            exact hux (hsub ⟨huσ, hγ_sub ⟨u, ⟨ht0.le.trans hu.1, hu.2⟩, rfl⟩⟩ ⟨hxσ, ⟨s_x, hs_x⟩⟩)
          · exact absurd (hsub ⟨hxσ, ⟨s_x, hs_x⟩⟩ ⟨hyσ, ⟨s_y, hs_y⟩⟩) hxy

theorem isConvex_K_ccwClosedSide {σ₁ : ℝ → X} (hσ₁ : Metric.IsIsometricLine σ₁)
    (hne₁ : (range σ₁ ∩ S.K).Nonempty) :
    Metric.IsGeodesicallyConvex
      {z : X | ∃ hz : z ∈ S.K,
        (S.KDiskPt ⟨z, hz⟩).1 ∈ (S.curveOfLine hσ₁ hne₁).ccwClosedSide} := by
  let σ₁' : ℝ → X := fun t ↦ σ₁ (-t)
  have hσ₁' : Metric.IsIsometricLine σ₁' := by
    rw [Metric.isIsometricLine_iff]; intro s t
    rw [Metric.isIsometricLine_iff.mp hσ₁, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
  have hne₁' : (range σ₁' ∩ S.K).Nonempty := by
    obtain ⟨w, ⟨t, rfl⟩, hwK⟩ := hne₁; exact ⟨σ₁ t, ⟨-t, by simp [σ₁']⟩, hwK⟩
  have heq_side : (S.curveOfLine hσ₁' hne₁').cwClosedSide =
      (S.curveOfLine hσ₁ hne₁).ccwClosedSide := by
    rw [← (S.curveOfLine hσ₁' hne₁').closure_cwSide, ← (S.curveOfLine hσ₁ hne₁).closure_ccwSide,
      S.curveOfLine_neg_cwSide hσ₁ hne₁ hσ₁' hne₁']
  simpa only [heq_side] using S.isConvex_K_cwClosedSide hσ₁' hne₁'

end SurroundingPolygonData

end Papers.arxiv_2311_05968
