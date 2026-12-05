module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.CatZeroIsometry
public import PaperLib.Topology.Path.Variation
public import Papers.arxiv_2311_05968.PrescribedGeodesicMetric

/-!
# Geodesics and Completeness of the Prescribed-Geodesic Metric on Convex Polygons

Formalizes the geodesic characterization and completeness results of Section 3 of
Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

Building on `Papers.arxiv_2311_05968.PrescribedGeodesicMetric`, we prove:
- Metric additivity along $\mathcal{C}$-segments (`polyDist_add_of_mem_seg`) and the strict
  triangle inequality off $\mathcal{C}$-segments (`polyDist_lt_add_of_not_mem_seg`), giving
  metric betweenness iff membership in `[x, y]` (`polyDist_add_eq_iff_mem_seg`).
- **Theorem `\ref{basicmetric}`**: constant-speed reparametrizations `polySegment P W x y` of
  $\mathcal{C}$-segments are the unique geodesic segments in $(P, d)$, making `PolyPoint P W` a
  uniquely geodesic metric space (`instIsUniquelyGeodesicSpacePolyPoint`,
  `isGeodesicSpace_polyPoint`, `isUniquelyGeodesicSpace_polyPoint`,
  `range_isGeodesicSegment_polyPoint_eq_seg`).
- **Lemma `\ref{rayINF}` and Remark (L787–789)**: sequences approaching $\partial P$ diverge to
  $+\infty$ (`tendsto_polyDist_atTop_of_tendsto_frontier`); half-open segments `[x, v)` to
  $v \in \partial P$ are realized by isometric rays (`exists_isIsometricRay_to_frontier`);
  intersections `c ∩ P` are realized by isometric lines (`exists_isIsometricLine_through`,
  `exists_isIsometricLine_between_frontier`); and `PolyPoint P W` is straight
  (`instIsStraightSpacePolyPoint`, `isStraightSpace_polyPoint`) and geodesically complete
  (`isGeodesicallyComplete_polyPoint`), with isometric lines precisely the curves
  `{c.diskTrace ∩ P.carrier | 𝒞.Represents c}` (`isIsometricLine_polyPoint_range_eq_curve_inter`).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-! ### 1. Metric Additivity and Strict Triangle Inequality -/

section Additivity

variable {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞} {W : WeightedBoundarySet P}

private lemma toDiskPt_ne {x y : PolyPoint P W} (hxy : x ≠ y) : x.toDiskPt ≠ y.toDiskPt :=
  fun h ↦ hxy (PolyPoint.ext (by simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h))

private lemma toDiskPt_mem (x : PolyPoint P W) : x.toDiskPt.1 ∈ P.carrier := by
  rw [PolyPoint.toDiskPt_val]; exact x.mem

private lemma seg_eq_subsegment_poly {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    {x y : PolyPoint P W} {s t : I} (hs : c.toFun s = x.val) (ht : c.toFun t = y.val) :
    𝒞.seg x.toDiskPt y.toDiskPt = c.subsegment s t :=
  𝒞.seg_eq_subsegment_of_represents hc
    (hs.trans (PolyPoint.toDiskPt_val x).symm) (ht.trans (PolyPoint.toDiskPt_val y).symm)

private lemma exists_oriented_curveThrough (𝒞 : CurveSystem) {x y : DiskPt} (hxy : x ≠ y) :
    ∃ c : ProperDiskCurve, 𝒞.Represents c ∧ c.image = (𝒞.curveThrough hxy).image ∧
      ∃ u_x u_y : I, u_x < u_y ∧ c.toFun u_x = x.1 ∧ c.toFun u_y = y.1 := by
  set c₀ := 𝒞.curveThrough hxy
  obtain ⟨s_x, hs_x⟩ := 𝒞.left_mem_curveThrough hxy
  obtain ⟨s_y, hs_y⟩ := 𝒞.right_mem_curveThrough hxy
  have hne : s_x ≠ s_y := fun h ↦
    hxy (Subtype.ext (hs_x.symm.trans ((congrArg c₀.toFun h).trans hs_y)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨c₀, 𝒞.curveThrough_represents hxy, rfl, s_x, s_y, hlt, hs_x, hs_y⟩
  · refine ⟨c₀.reverse, (𝒞.curveThrough_represents hxy).reverse, c₀.image_reverse,
      σ s_x, σ s_y, ?_, by simpa using hs_x, by simpa using hs_y⟩
    change (1 : ℝ) - s_x < 1 - s_y
    linarith [show (s_y : ℝ) < s_x from hgt]

/-- Additivity of the prescribed-geodesic metric along $\mathcal{C}$-segments
(Eq. `\ref{additive}` in Theorem `\ref{basicmetric}` of `arXiv:2311.05968`). -/
theorem polyDist_add_of_mem_seg {x y z : PolyPoint P W}
    (hz : z.val ∈ 𝒞.seg x.toDiskPt y.toDiskPt) :
    dist x z + dist z y = dist x y := by
  have hz' : z.toDiskPt.1 ∈ 𝒞.seg x.toDiskPt y.toDiskPt := by
    rwa [PolyPoint.toDiskPt_val]
  rw [dist_polyPoint_eq, dist_polyPoint_eq, dist_polyPoint_eq,
    polyDist_def, polyDist_def, polyDist_def,
    ← (summable_polyDistTerm x z).tsum_add (summable_polyDistTerm z y)]
  refine tsum_congr fun k ↦ ?_
  rw [← mul_add, P.thetaPseudoDist_add_of_mem_seg (W.theta k) (toDiskPt_mem x) (toDiskPt_mem y) hz']

/-- Strict triangle inequality for any point $z \notin [x, y]$ in `PolyPoint P W`
(Theorem `\ref{basicmetric}` of `arXiv:2311.05968`). -/
theorem polyDist_lt_add_of_not_mem_seg {x y z : PolyPoint P W}
    (hz : z.val ∉ 𝒞.seg x.toDiskPt y.toDiskPt) :
    dist x y < dist x z + dist z y := by
  by_cases hxy : x = y
  · subst hxy
    have hzx : z ≠ x := by
      intro h
      rw [h] at hz
      exact hz (by simpa only [PolyPoint.toDiskPt_val] using 𝒞.left_mem_seg x.toDiskPt x.toDiskPt)
    rw [dist_self]
    exact add_pos (dist_pos.mpr hzx.symm) (dist_pos.mpr hzx)
  · have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
    set c := 𝒞.curveThrough hxy'
    by_cases hzc : z.val ∈ c.image
    · obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy'
      obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough hxy'
      rw [PolyPoint.toDiskPt_val] at hs ht
      obtain ⟨u, hu⟩ := hzc
      have hseg_xy : 𝒞.seg x.toDiskPt y.toDiskPt = c.subsegment s t :=
        seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy') hs ht
      have hu_not : u ∉ uIcc s t := fun hmem ↦ hz (hseg_xy ▸ ⟨u, hmem, hu⟩)
      have hseg_zy : x.val ∈ 𝒞.seg z.toDiskPt y.toDiskPt → dist x y < dist x z + dist z y := by
        intro hx_seg
        have hadd := polyDist_add_of_mem_seg (x := z) (y := y) (z := x) hx_seg
        have hzx : z ≠ x := fun h ↦ by
          rw [h] at hz
          exact hz (by
            simpa only [PolyPoint.toDiskPt_val] using 𝒞.left_mem_seg x.toDiskPt y.toDiskPt)
        rw [dist_comm z x] at hadd
        linarith [dist_pos.mpr hzx.symm]
      have hseg_xz : y.val ∈ 𝒞.seg x.toDiskPt z.toDiskPt → dist x y < dist x z + dist z y := by
        intro hy_seg
        have hadd := polyDist_add_of_mem_seg (x := x) (y := z) (z := y) hy_seg
        have hyz : y ≠ z := fun h ↦ by
          rw [← h] at hz
          exact hz (by
            simpa only [PolyPoint.toDiskPt_val] using 𝒞.right_mem_seg x.toDiskPt y.toDiskPt)
        rw [dist_comm y z] at hadd
        linarith [dist_pos.mpr hyz.symm]
      rw [mem_uIcc, not_or] at hu_not
      rcases le_total s t with hst | hts
      · have hnot1 : ¬ (s ≤ u ∧ u ≤ t) := hu_not.1
        rw [not_and_or, not_le, not_le] at hnot1
        rcases hnot1 with hus | htu
        · exact hseg_zy (seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy')
            hu ht ▸ ⟨s, mem_uIcc.mpr (Or.inl ⟨hus.le, hst⟩), hs⟩)
        · exact hseg_xz (seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy')
            hs hu ▸ ⟨t, mem_uIcc.mpr (Or.inl ⟨hst, htu.le⟩), ht⟩)
      · have hnot2 : ¬ (t ≤ u ∧ u ≤ s) := hu_not.2
        rw [not_and_or, not_le, not_le] at hnot2
        rcases hnot2 with hut | hsu
        · exact hseg_xz (seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy')
            hs hu ▸ ⟨t, mem_uIcc.mpr (Or.inr ⟨hut.le, hts⟩), ht⟩)
        · exact hseg_zy (seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy')
            hu ht ▸ ⟨s, mem_uIcc.mpr (Or.inr ⟨hts, hsu.le⟩), hs⟩)
    · have hxz' : x.toDiskPt ≠ z.toDiskPt := fun h ↦ by
        have hval : x.val = z.val := by
          simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h
        have hx_img : x.val ∈ c.image := by
          simpa only [PolyPoint.toDiskPt_val] using 𝒞.left_mem_curveThrough hxy'
        exact hzc (hval ▸ hx_img)
      set ξ := c.startPt
      have hxy0 : P.thetaPseudoDist ξ x.toDiskPt y.toDiskPt = 0 :=
        (P.thetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints ξ (toDiskPt_mem x) (toDiskPt_mem y)).mpr
          (Or.inr ⟨hxy', c.startPt_mem_endpoints⟩)
      have hξ_not : ξ ∉ (𝒞.curveThrough hxz').endpoints := by
        intro hmem
        have himg : c.image = (𝒞.curveThrough hxz').image :=
          𝒞.unique_of_disk_circle' (𝒞.curveThrough_represents hxy')
            (𝒞.curveThrough_represents hxz') x.toDiskPt.2 (𝒞.left_mem_curveThrough hxy')
            c.startPt_mem_endpoints (𝒞.left_mem_curveThrough hxz') hmem
        have hz_img : z.val ∈ (𝒞.curveThrough hxz').image := by
          simpa only [PolyPoint.toDiskPt_val] using 𝒞.right_mem_curveThrough hxz'
        exact hzc (himg ▸ hz_img)
      have hxz_pos : 0 < P.thetaPseudoDist ξ x.toDiskPt z.toDiskPt :=
        P.thetaPseudoDist_pos_of_ne_of_not_endpoint ξ (toDiskPt_mem x) (toDiskPt_mem z) hxz' hξ_not
      let g : CirclePt → ℝ := fun θ ↦
        P.thetaPseudoDist θ x.toDiskPt z.toDiskPt +
          P.thetaPseudoDist θ z.toDiskPt y.toDiskPt -
          P.thetaPseudoDist θ x.toDiskPt y.toDiskPt
      have hcont_pair : ∀ a b : PolyPoint P W,
          Continuous (fun θ : CirclePt ↦ P.thetaPseudoDist θ a.toDiskPt b.toDiskPt) := by
        intro a b
        have hcomp : Continuous (fun θ : CirclePt ↦
            P.thetaPseudoDist θ ⟨a.toCarrier.1, P.subset_disk a.toCarrier.2⟩
              ⟨b.toCarrier.1, P.subset_disk b.toCarrier.2⟩) :=
          Continuous.comp
            (g := fun p : CirclePt × ↥P.carrier × ↥P.carrier ↦
              P.thetaPseudoDist p.1 ⟨p.2.1.1, P.subset_disk p.2.1.2⟩
                ⟨p.2.2.1, P.subset_disk p.2.2.2⟩)
            (f := fun θ : CirclePt ↦ (θ, a.toCarrier, b.toCarrier))
            P.continuous_thetaPseudoDist
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        refine hcomp.congr fun θ ↦ ?_
        have ha : (⟨a.toCarrier.1, P.subset_disk a.toCarrier.2⟩ : DiskPt) = a.toDiskPt :=
          Subtype.ext (by simp)
        have hb : (⟨b.toCarrier.1, P.subset_disk b.toCarrier.2⟩ : DiskPt) = b.toDiskPt :=
          Subtype.ext (by simp)
        rw [ha, hb]
      have hg_cont : Continuous g :=
        ((hcont_pair x z).add (hcont_pair z y)).sub (hcont_pair x y)
      have hg0 : 0 < g ξ := by
        dsimp only [g]
        linarith [P.thetaPseudoDist_nonneg ξ z.toDiskPt y.toDiskPt]
      obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open (isOpen_lt continuous_const hg_cont) ⟨ξ, hg0⟩
      have hlt_k : W.weight k * P.thetaPseudoDist (W.theta k) x.toDiskPt y.toDiskPt <
          W.weight k * P.thetaPseudoDist (W.theta k) x.toDiskPt z.toDiskPt +
            W.weight k * P.thetaPseudoDist (W.theta k) z.toDiskPt y.toDiskPt := by
        have hk' : 0 < g (W.theta k) := hk
        dsimp only [g] at hk'
        rw [← mul_add]
        exact mul_lt_mul_of_pos_left (by linarith) (W.weight_pos k)
      rw [dist_polyPoint_eq, dist_polyPoint_eq, dist_polyPoint_eq,
        polyDist_def, polyDist_def, polyDist_def,
        ← (summable_polyDistTerm x z).tsum_add (summable_polyDistTerm z y)]
      refine (summable_polyDistTerm x y).tsum_lt_tsum (fun j ↦ ?_) hlt_k
        ((summable_polyDistTerm x z).add (summable_polyDistTerm z y))
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (P.thetaPseudoDist_triangle (W.theta j) x.toDiskPt y.toDiskPt z.toDiskPt)
        (W.weight_pos j).le

/-- Metric betweenness in `PolyPoint P W` holds if and only if $z \in [x, y]$. -/
theorem polyDist_add_eq_iff_mem_seg {x y z : PolyPoint P W} :
    dist x z + dist z y = dist x y ↔ z.val ∈ 𝒞.seg x.toDiskPt y.toDiskPt := by
  refine ⟨fun h ↦ ?_, polyDist_add_of_mem_seg⟩
  by_contra hnot
  linarith [polyDist_lt_add_of_not_mem_seg hnot]

private lemma eq_of_mem_curve_of_dist_eq {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    {x p₁ p₂ : PolyPoint P W} {u_x u₁ u₂ : I}
    (hx : c.toFun u_x = x.val) (h1 : c.toFun u₁ = p₁.val) (h2 : c.toFun u₂ = p₂.val)
    (hside : (u_x ≤ u₁ ∧ u_x ≤ u₂) ∨ (u₁ ≤ u_x ∧ u₂ ≤ u_x))
    (hdist : dist x p₁ = dist x p₂) : p₁ = p₂ := by
  have hu : u₁ = u₂ := by
    by_contra hne
    have hpne : p₁ ≠ p₂ := fun h ↦
      hne (c.injective_toFun (h1.trans ((congrArg PolyPoint.val h).trans h2.symm)))
    rcases hside with ⟨hx1, hx2⟩ | ⟨h1x, h2x⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hseg : p₁.val ∈ 𝒞.seg x.toDiskPt p₂.toDiskPt :=
          seg_eq_subsegment_poly hc hx h2 ▸ ⟨u₁, mem_uIcc.mpr (Or.inl ⟨hx1, hlt.le⟩), h1⟩
        have hadd := polyDist_add_of_mem_seg hseg
        linarith [dist_pos.mpr hpne]
      · have hseg : p₂.val ∈ 𝒞.seg x.toDiskPt p₁.toDiskPt :=
          seg_eq_subsegment_poly hc hx h1 ▸ ⟨u₂, mem_uIcc.mpr (Or.inl ⟨hx2, hgt.le⟩), h2⟩
        have hadd := polyDist_add_of_mem_seg hseg
        linarith [dist_pos.mpr hpne.symm]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hseg : p₂.val ∈ 𝒞.seg p₁.toDiskPt x.toDiskPt :=
          seg_eq_subsegment_poly hc h1 hx ▸ ⟨u₂, mem_uIcc.mpr (Or.inl ⟨hlt.le, h2x⟩), h2⟩
        have hadd := polyDist_add_of_mem_seg hseg
        rw [dist_comm p₁ x, dist_comm p₂ x] at hadd
        linarith [dist_pos.mpr hpne]
      · have hseg : p₁.val ∈ 𝒞.seg p₂.toDiskPt x.toDiskPt :=
          seg_eq_subsegment_poly hc h2 hx ▸ ⟨u₁, mem_uIcc.mpr (Or.inl ⟨hgt.le, h1x⟩), h1⟩
        have hadd := polyDist_add_of_mem_seg hseg
        rw [dist_comm p₁ x, dist_comm p₂ x] at hadd
        linarith [dist_pos.mpr hpne.symm]
  exact PolyPoint.ext (h1.symm.trans ((congrArg c.toFun hu).trans h2))

end Additivity

/-! ### 2. Geodesic Segments and Unique Geodesicity (Theorem `\ref{basicmetric}`) -/

section GeodesicSegments

variable {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞} {W : WeightedBoundarySet P}

private noncomputable def affineParam (s t u : I) : I :=
  ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
    ⟨by nlinarith [u.2.1, u.2.2, s.2.1, t.2.1],
     by nlinarith [u.2.1, u.2.2, s.2.2, t.2.2]⟩⟩

private lemma affineParam_mem_uIcc (s t u : I) : affineParam s t u ∈ uIcc s t := by
  rw [mem_uIcc]
  rcases le_total s t with hst | hts
  · left
    have hst' : (s : ℝ) ≤ t := hst
    refine ⟨?_, ?_⟩
    · change (s : ℝ) ≤ (1 - (u : ℝ)) * s + u * t; nlinarith [u.2.1, u.2.2]
    · change (1 - (u : ℝ)) * s + u * t ≤ t; nlinarith [u.2.1, u.2.2]
  · right
    have hts' : (t : ℝ) ≤ s := hts
    refine ⟨?_, ?_⟩
    · change (t : ℝ) ≤ (1 - (u : ℝ)) * s + u * t; nlinarith [u.2.1, u.2.2]
    · change (1 - (u : ℝ)) * s + u * t ≤ s; nlinarith [u.2.1, u.2.2]

private lemma affineParam_between (s t : I) {u₁ u₂ u₃ : I} (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃) :
    affineParam s t u₂ ∈ uIcc (affineParam s t u₁) (affineParam s t u₃) := by
  rw [mem_uIcc]
  have h12' : (u₁ : ℝ) ≤ u₂ := h12
  have h23' : (u₂ : ℝ) ≤ u₃ := h23
  rcases le_total s t with hst | hts
  · left
    have hst' : (s : ℝ) ≤ t := hst
    refine ⟨?_, ?_⟩
    · change (1 - (u₁ : ℝ)) * s + u₁ * t ≤ (1 - (u₂ : ℝ)) * s + u₂ * t; nlinarith
    · change (1 - (u₂ : ℝ)) * s + u₂ * t ≤ (1 - (u₃ : ℝ)) * s + u₃ * t; nlinarith
  · right
    have hts' : (t : ℝ) ≤ s := hts
    refine ⟨?_, ?_⟩
    · change (1 - (u₃ : ℝ)) * s + u₃ * t ≤ (1 - (u₂ : ℝ)) * s + u₂ * t; nlinarith
    · change (1 - (u₂ : ℝ)) * s + u₂ * t ≤ (1 - (u₁ : ℝ)) * s + u₁ * t; nlinarith

private lemma range_affineParam (s t : I) : range (affineParam s t) = uIcc s t := by
  ext v
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨u, rfl⟩; exact affineParam_mem_uIcc s t u
  · by_cases hst : s = t
    · subst hst
      rw [uIcc_self, mem_singleton_iff] at hv
      exact ⟨0, Subtype.ext (by simp [affineParam, hv])⟩
    · have hne : (t : ℝ) - (s : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hst (Subtype.ext h.symm))
      set uR := ((v : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))
      have hu : uR ∈ Icc (0 : ℝ) 1 := by
        rw [mem_uIcc] at hv
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : (s : ℝ) ≤ v := h1
          have h2' : (v : ℝ) ≤ t := h2
          have hpos : 0 < (t : ℝ) - (s : ℝ) :=
            sub_pos.mpr (lt_of_le_of_ne (le_trans h1' h2') (fun h ↦ hst (Subtype.ext h)))
          exact ⟨div_nonneg (sub_nonneg.mpr h1') hpos.le,
            (div_le_one hpos).mpr (sub_le_sub_right h2' _)⟩
        · have h1' : (t : ℝ) ≤ v := h1
          have h2' : (v : ℝ) ≤ s := h2
          have hneg : (t : ℝ) - (s : ℝ) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne (le_trans h1' h2') (fun h ↦ hst (Subtype.ext h.symm)))
          have hpos : 0 < (s : ℝ) - (t : ℝ) := by linarith
          have hu_eq : uR = ((s : ℝ) - (v : ℝ)) / ((s : ℝ) - (t : ℝ)) := by
            dsimp only [uR]; rw [← neg_div_neg_eq]; ring_nf
          rw [hu_eq]
          exact ⟨div_nonneg (sub_nonneg.mpr h2') hpos.le,
            (div_le_one hpos).mpr (sub_le_sub_left h1' _)⟩
      refine ⟨⟨uR, hu⟩, Subtype.ext ?_⟩
      change (1 - uR) * (s : ℝ) + uR * (t : ℝ) = (v : ℝ)
      dsimp only [uR]
      field_simp [hne]
      ring

private noncomputable def polyCurvePathOfNe {x y : PolyPoint P W} (hxy : x ≠ y) : Path x y :=
  let hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
  let c := 𝒞.curveThrough hxy'
  let s : I := Classical.choose (𝒞.left_mem_curveThrough hxy')
  let t : I := Classical.choose (𝒞.right_mem_curveThrough hxy')
  have hs : c.toFun s = x.toDiskPt.1 := Classical.choose_spec (𝒞.left_mem_curveThrough hxy')
  have ht : c.toFun t = y.toDiskPt.1 := Classical.choose_spec (𝒞.right_mem_curveThrough hxy')
  have hseg_eq : 𝒞.seg x.toDiskPt y.toDiskPt = c.subsegment s t :=
    𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy') hs ht
  have hmem_carrier : ∀ u : I, c.toFun (affineParam s t u) ∈ P.carrier := fun u ↦
    P.isConvex.2 x.toDiskPt y.toDiskPt (toDiskPt_mem x) (toDiskPt_mem y)
      (hseg_eq ▸ ⟨affineParam s t u, affineParam_mem_uIcc s t u, rfl⟩)
  { toFun := fun u ↦ ⟨c.toFun (affineParam s t u), hmem_carrier u⟩
    continuous_toFun := by
      have hparam_cont : Continuous (affineParam s t) := Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _
      have hcar_cont : Continuous (fun u : I ↦
          (⟨c.toFun (affineParam s t u), hmem_carrier u⟩ : ↥P.carrier)) :=
        (c.continuous_toFun.comp hparam_cont).subtype_mk _
      exact ((polyPointHomeomorph P W).symm.continuous.comp hcar_cont).congr fun u ↦
        polyPointHomeomorph_symm_apply P W _
    source' := PolyPoint.ext (by
      have h0 : affineParam s t 0 = s := Subtype.ext (by simp [affineParam])
      simpa only [h0, PolyPoint.toDiskPt_val] using hs)
    target' := PolyPoint.ext (by
      have h1 : affineParam s t 1 = t := Subtype.ext (by simp [affineParam])
      simpa only [h1, PolyPoint.toDiskPt_val] using ht) }

private lemma polyCurvePathOfNe_mem_seg_of_le {x y : PolyPoint P W} (hxy : x ≠ y)
    {u₁ u₂ u₃ : I} (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃) :
    (polyCurvePathOfNe hxy u₂).val ∈
      𝒞.seg (polyCurvePathOfNe hxy u₁).toDiskPt (polyCurvePathOfNe hxy u₃).toDiskPt := by
  have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
  let c := 𝒞.curveThrough hxy'
  let s : I := Classical.choose (𝒞.left_mem_curveThrough hxy')
  let t : I := Classical.choose (𝒞.right_mem_curveThrough hxy')
  have hseg : 𝒞.seg (polyCurvePathOfNe hxy u₁).toDiskPt (polyCurvePathOfNe hxy u₃).toDiskPt =
      c.subsegment (affineParam s t u₁) (affineParam s t u₃) :=
    seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy') rfl rfl
  rw [hseg]
  exact ⟨affineParam s t u₂, affineParam_between s t h12 h23, rfl⟩

private lemma eVariationOn_polyCurvePathOfNe {x y : PolyPoint P W} (hxy : x ≠ y) :
    eVariationOn (polyCurvePathOfNe hxy) univ = edist x y := by
  apply le_antisymm _ (Path.edist_le_eVariationOn (polyCurvePathOfNe hxy))
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨m, ⟨u, hu, _⟩⟩
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k,
      edist (polyCurvePathOfNe hxy (u (i + 1))) (polyCurvePathOfNe hxy (u i)) =
      edist (polyCurvePathOfNe hxy (u 0)) (polyCurvePathOfNe hxy (u k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, edist_comm (polyCurvePathOfNe hxy (u (k + 1))),
        edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      congr 1
      exact polyDist_add_of_mem_seg
        (polyCurvePathOfNe_mem_seg_of_le hxy (hu (Nat.zero_le k)) (hu (Nat.le_succ k)))
  rw [hsum m, edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h1 := polyDist_add_of_mem_seg
    (polyCurvePathOfNe_mem_seg_of_le hxy (u₁ := 0) (u₂ := u 0) (u₃ := u m)
      (u 0).2.1 (hu (Nat.zero_le m)))
  have h2 := polyDist_add_of_mem_seg
    (polyCurvePathOfNe_mem_seg_of_le hxy (u₁ := 0) (u₂ := u m) (u₃ := 1)
      (u m).2.1 (u m).2.2)
  rw [(polyCurvePathOfNe hxy).source] at h1 h2
  rw [(polyCurvePathOfNe hxy).target] at h2
  linarith [dist_nonneg (x := x) (y := polyCurvePathOfNe hxy (u 0)),
    dist_nonneg (x := polyCurvePathOfNe hxy (u m)) (y := y)]

private lemma boundedVariationOn_polyCurvePathOfNe {x y : PolyPoint P W} (hxy : x ≠ y) :
    BoundedVariationOn (polyCurvePathOfNe hxy) univ := by
  rw [BoundedVariationOn, eVariationOn_polyCurvePathOfNe]
  exact edist_ne_top x y

private lemma range_val_polyCurvePathOfNe {x y : PolyPoint P W} (hxy : x ≠ y) :
    PolyPoint.val '' range (polyCurvePathOfNe hxy) = 𝒞.seg x.toDiskPt y.toDiskPt := by
  have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
  let c := 𝒞.curveThrough hxy'
  let s : I := Classical.choose (𝒞.left_mem_curveThrough hxy')
  let t : I := Classical.choose (𝒞.right_mem_curveThrough hxy')
  have hs : c.toFun s = x.toDiskPt.1 := Classical.choose_spec (𝒞.left_mem_curveThrough hxy')
  have ht : c.toFun t = y.toDiskPt.1 := Classical.choose_spec (𝒞.right_mem_curveThrough hxy')
  rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hxy') hs ht,
    ProperDiskCurve.subsegment_def, ← range_affineParam s t]
  ext z
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨affineParam s t u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨polyCurvePathOfNe hxy u, ⟨u, rfl⟩, rfl⟩

/-- The constant-speed geodesic segment in `PolyPoint P W` tracing the $\mathcal{C}$-segment
$[x, y]$, constructed via `Path.constantSpeed` (Theorem `\ref{basicmetric}` of
`arXiv:2311.05968`). -/
noncomputable def polySegment (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P)
    (x y : PolyPoint P W) : ℝ → PolyPoint P W := by
  classical
  exact if hxy : x = y then fun _ ↦ x else
    IccExtend zero_le_one ((polyCurvePathOfNe hxy).constantSpeed
      (boundedVariationOn_polyCurvePathOfNe hxy))

/-- `polySegment P W x y` is a geodesic segment from `x` to `y` in `PolyPoint P W`
(Theorem `\ref{basicmetric}` of `arXiv:2311.05968`). -/
theorem isGeodesicSegment_polySegment (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P)
    (x y : PolyPoint P W) :
    TauCeti.IsGeodesicSegment (polySegment P W x y) x y := by
  classical
  unfold polySegment
  split_ifs with hxy
  · subst hxy
    exact ⟨rfl, rfl, fun _ _ _ _ ↦ by simp⟩
  · have hmem := (Path.constantSpeed_mem_geodesicPaths_iff (polyCurvePathOfNe hxy)
      (boundedVariationOn_polyCurvePathOfNe hxy)).mpr (eVariationOn_polyCurvePathOfNe hxy)
    have hgeo := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.mp hmem
    simpa only [ContinuousMap.coe_ofClass, Path.source, Path.target] using hgeo

/-- The image of `polySegment P W x y` on $[0, 1]$ equals the $\mathcal{C}$-segment $[x, y]$
(Theorem `\ref{basicmetric}` of `arXiv:2311.05968`). -/
theorem range_polySegment_eq_seg (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P)
    (x y : PolyPoint P W) :
    (fun t ↦ (polySegment P W x y t).val) '' Icc 0 1 = 𝒞.seg x.toDiskPt y.toDiskPt := by
  classical
  unfold polySegment
  split_ifs with hxy
  · subst hxy
    rw [𝒞.seg_self]
    ext z
    simp only [mem_image, mem_Icc, mem_singleton_iff, PolyPoint.toDiskPt_val]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
  · have hrange : (fun t ↦ (IccExtend zero_le_one ((polyCurvePathOfNe hxy).constantSpeed
        (boundedVariationOn_polyCurvePathOfNe hxy)) t).val) '' Icc 0 1 =
        PolyPoint.val '' range ((polyCurvePathOfNe hxy).constantSpeed
          (boundedVariationOn_polyCurvePathOfNe hxy)) := by
      ext z
      simp only [mem_image, mem_Icc, mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, by rw [Set.IccExtend_of_mem (h := zero_le_one) _ ht]⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t.1, t.2, by rw [Set.IccExtend_of_mem (h := zero_le_one) _ t.2]⟩
    rw [hrange, Path.range_constantSpeed, range_val_polyCurvePathOfNe hxy]

/-- Theorem `\ref{basicmetric}` of `arXiv:2311.05968`: `(PolyPoint P W, d)` is a uniquely geodesic
metric space (`Metric.IsUniquelyGeodesicSpace`). -/
instance instIsUniquelyGeodesicSpacePolyPoint :
    Metric.IsUniquelyGeodesicSpace (PolyPoint P W) where
  exists_isGeodesicSegment x y :=
    ⟨polySegment P W x y, isGeodesicSegment_polySegment P W x y⟩
  unique_geodesic {x y γ₁ γ₂} hγ₁ hγ₂ t ht := by
    by_cases hxy : x = y
    · subst hxy
      have h1 : dist x (γ₁ t) = 0 := by rw [hγ₁.dist_source_apply ht, dist_self, mul_zero]
      have h2 : dist x (γ₂ t) = 0 := by rw [hγ₂.dist_source_apply ht, dist_self, mul_zero]
      exact (dist_eq_zero.mp h1).symm.trans (dist_eq_zero.mp h2)
    · have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
      have hmem₁ : (γ₁ t).val ∈ 𝒞.seg x.toDiskPt y.toDiskPt :=
        polyDist_add_eq_iff_mem_seg.mp (by
          rw [hγ₁.dist_source_apply ht, hγ₁.dist_apply_target ht]; ring)
      have hmem₂ : (γ₂ t).val ∈ 𝒞.seg x.toDiskPt y.toDiskPt :=
        polyDist_add_eq_iff_mem_seg.mp (by
          rw [hγ₂.dist_source_apply ht, hγ₂.dist_apply_target ht]; ring)
      set c := 𝒞.curveThrough hxy'
      obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough hxy'
      obtain ⟨u_y, hy⟩ := 𝒞.right_mem_curveThrough hxy'
      rw [PolyPoint.toDiskPt_val] at hs hy
      have hseg := seg_eq_subsegment_poly (𝒞.curveThrough_represents hxy') hs hy
      rw [hseg] at hmem₁ hmem₂
      obtain ⟨u₁, hu₁, hval₁⟩ := hmem₁
      obtain ⟨u₂, hu₂, hval₂⟩ := hmem₂
      have hdist_eq : dist x (γ₁ t) = dist x (γ₂ t) := by
        rw [hγ₁.dist_source_apply ht, hγ₂.dist_source_apply ht]
      have hside : (s ≤ u₁ ∧ s ≤ u₂) ∨ (u₁ ≤ s ∧ u₂ ≤ s) := by
        rw [mem_uIcc] at hu₁ hu₂
        rcases le_total s u_y with hsu | hus
        · left
          refine ⟨?_, ?_⟩
          · rcases hu₁ with ⟨h, _⟩ | ⟨h1, _⟩
            · exact h
            · exact le_trans hsu h1
          · rcases hu₂ with ⟨h, _⟩ | ⟨h1, _⟩
            · exact h
            · exact le_trans hsu h1
        · right
          refine ⟨?_, ?_⟩
          · rcases hu₁ with ⟨_, h2⟩ | ⟨_, h⟩
            · exact le_trans h2 hus
            · exact h
          · rcases hu₂ with ⟨_, h2⟩ | ⟨_, h⟩
            · exact le_trans h2 hus
            · exact h
      exact eq_of_mem_curve_of_dist_eq (𝒞.curveThrough_represents hxy') hs hval₁ hval₂
        hside hdist_eq

/-- `(PolyPoint P W, d)` is a geodesic metric space (Theorem `\ref{basicmetric}`). -/
theorem isGeodesicSpace_polyPoint (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P) :
    TauCeti.IsGeodesicSpace (PolyPoint P W) :=
  inferInstance

/-- `(PolyPoint P W, d)` is uniquely geodesic (Theorem `\ref{basicmetric}`). -/
theorem isUniquelyGeodesicSpace_polyPoint (P : ConvexPolygonInDisk 𝒞)
    (W : WeightedBoundarySet P) :
    Metric.IsUniquelyGeodesicSpace (PolyPoint P W) :=
  inferInstance

/-- Every geodesic segment between `x` and `y` in `PolyPoint P W` has image equal to the
$\mathcal{C}$-segment $[x, y]$ (Theorem `\ref{basicmetric}` of `arXiv:2311.05968`). -/
theorem range_isGeodesicSegment_polyPoint_eq_seg {x y : PolyPoint P W}
    {γ : ℝ → PolyPoint P W} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    (fun t ↦ (γ t).val) '' Icc 0 1 = 𝒞.seg x.toDiskPt y.toDiskPt := by
  have huniq : EqOn γ (polySegment P W x y) (Icc 0 1) := fun t ht ↦
    Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ
      (isGeodesicSegment_polySegment P W x y) t ht
  rw [← range_polySegment_eq_seg P W x y]
  exact image_congr fun t ht ↦ congrArg PolyPoint.val (huniq ht)

end GeodesicSegments

/-! ### 3. Boundary Divergence, Rays, Lines, Straightness, and Completeness -/

section BoundaryAndCompleteness

variable {𝒞 : CurveSystem} {P : ConvexPolygonInDisk 𝒞} {W : WeightedBoundarySet P}

private lemma tendsto_polyDist_atTop_of_tendsto_frontier_filter {ι : Type*} {l : Filter ι}
    {y : ι → PolyPoint P W} {v : ℂ} (hv : v ∈ frontier P.carrier)
    (hy : Tendsto (fun m ↦ (y m).val) l (𝓝 v)) (x : PolyPoint P W) :
    Tendsto (fun m ↦ dist x (y m)) l atTop := by
  have hv_cl : v ∈ closure P.carrier := frontier_subset_closure hv
  rw [P.frontier_eq, mem_iUnion] at hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨k, hk⟩ := (W.side_endpoints_mem i).1
  let vPt : DiskPt := ⟨v, P.closure_subset_disk hv_cl⟩
  have hv_side : vPt.1 ∈ P.sideSeg i := by
    rw [P.sideSeg_def, P.nextIdx_def]; exact hi
  have hy' : Tendsto (fun m ↦ (y m).toDiskPt.1) l (𝓝 vPt.1) := by
    simpa only [PolyPoint.toDiskPt_val] using hy
  have htop :
      Tendsto (fun m ↦ P.thetaPseudoDist (W.theta k) x.toDiskPt (y m).toDiskPt) l atTop := by
    rw [hk]
    exact P.tendsto_thetaPseudoDist_atTop_of_tendsto_sideSeg i
      (P.sideLine i).startPt_mem_endpoints (toDiskPt_mem x) (v := vPt) hv_side
      (fun m ↦ toDiskPt_mem (y m)) hy'
  refine tendsto_atTop_mono (fun m ↦ ?_) (Filter.Tendsto.const_mul_atTop (W.weight_pos k) htop)
  rw [dist_polyPoint_eq]
  exact weight_mul_thetaPseudoDist_le_polyDist k x (y m)

/-- Lemma `\ref{rayINF}` (first part) of `arXiv:2311.05968`: for $x \in P$, $v \in \partial P$,
and any sequence $y_n \in P$ converging in $\mathbb{C}$ to $v$, $d(x, y_n) \to +\infty$. -/
theorem tendsto_polyDist_atTop_of_tendsto_frontier {y : ℕ → PolyPoint P W} {v : ℂ}
    (hv : v ∈ frontier P.carrier) (hy : Tendsto (fun n ↦ (y n).val) atTop (𝓝 v))
    (x : PolyPoint P W) :
    Tendsto (fun n ↦ dist x (y n)) atTop atTop :=
  tendsto_polyDist_atTop_of_tendsto_frontier_filter hv hy x

private lemma exists_inter_carrier_eq_image_Ioo {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    (hne : (c.diskTrace ∩ P.carrier).Nonempty) :
    ∃ a b : I, a < b ∧ c.toFun a ∈ frontier P.carrier ∧ c.toFun b ∈ frontier P.carrier ∧
      c.toFun ⁻¹' P.carrier = Ioo a b := by
  let S : Set I := c.toFun ⁻¹' P.carrier
  have hS_open : IsOpen S := P.isOpen.preimage c.continuous_toFun
  have hS_ne : S.Nonempty := by
    obtain ⟨z, ⟨⟨u, rfl⟩, _⟩, hzP⟩ := hne
    exact ⟨u, hzP⟩
  have hS_sub_Ioo : S ⊆ Ioo (0 : I) 1 := fun u hu ↦
    (c.toFun_mem_disk_iff u).mp (P.subset_disk hu)
  have hS_ord : S.OrdConnected := ⟨fun u₁ hu₁ u₂ hu₂ u hu ↦ by
    have hseg : 𝒞.seg ⟨c.toFun u₁, P.subset_disk hu₁⟩ ⟨c.toFun u₂, P.subset_disk hu₂⟩ =
        c.subsegment u₁ u₂ :=
      𝒞.seg_eq_subsegment_of_represents hc rfl rfl
    exact P.isConvex.2 ⟨c.toFun u₁, P.subset_disk hu₁⟩ ⟨c.toFun u₂, P.subset_disk hu₂⟩
      hu₁ hu₂ (hseg ▸ ⟨u, mem_uIcc.mpr (Or.inl hu), rfl⟩)⟩
  let SR : Set ℝ := Subtype.val '' S
  have hSR_ne : SR.Nonempty := hS_ne.image _
  have hSR_bddB : BddBelow SR := ⟨0, by rintro _ ⟨u, _, rfl⟩; exact u.2.1⟩
  have hSR_bddA : BddAbove SR := ⟨1, by rintro _ ⟨u, _, rfl⟩; exact u.2.2⟩
  set aR := sInf SR
  set bR := sSup SR
  have haR_mem : aR ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hSR_ne (by rintro _ ⟨u, _, rfl⟩; exact u.2.1),
     le_trans (csInf_le hSR_bddB hSR_ne.some_mem) (by
       obtain ⟨u, _, hu⟩ := hSR_ne.some_mem; rw [← hu]; exact u.2.2)⟩
  have hbR_mem : bR ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (by obtain ⟨u, _, hu⟩ := hSR_ne.some_mem; rw [← hu]; exact u.2.1)
       (le_csSup hSR_bddA hSR_ne.some_mem),
     csSup_le hSR_ne (by rintro _ ⟨u, _, rfl⟩; exact u.2.2)⟩
  let a : I := ⟨aR, haR_mem⟩
  let b : I := ⟨bR, hbR_mem⟩
  have hopen_ball : ∀ u ∈ S, ∃ δ > 0, ∀ v : I, |(v : ℝ) - (u : ℝ)| < δ → v ∈ S := by
    intro u hu
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_open u hu
    exact ⟨δ, hδ, fun v hv ↦ hball (by simpa [Subtype.dist_eq, Real.dist_eq] using hv)⟩
  have ha_lt_b : a < b := by
    obtain ⟨u₀, hu₀⟩ := hS_ne
    obtain ⟨δ, hδ, hball⟩ := hopen_ball u₀ hu₀
    have hu₀_ioo := hS_sub_Ioo hu₀
    set ε := min (δ / 2) (min ((u₀ : ℝ) / 2) ((1 - (u₀ : ℝ)) / 2))
    have hε_pos : 0 < ε :=
      lt_min (by linarith) (lt_min (by linarith [show (0 : ℝ) < u₀ from hu₀_ioo.1])
        (by linarith [show (u₀ : ℝ) < 1 from hu₀_ioo.2]))
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_l : 0 ≤ (u₀ : ℝ) - ε := by
      have : ε ≤ (u₀ : ℝ) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [show (0 : ℝ) < u₀ from hu₀_ioo.1]
    have hε_r : (u₀ : ℝ) + ε ≤ 1 := by
      have : ε ≤ (1 - (u₀ : ℝ)) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [show (u₀ : ℝ) < 1 from hu₀_ioo.2]
    let u₁ : I := ⟨(u₀ : ℝ) - ε, ⟨hε_l, by linarith [u₀.2.2]⟩⟩
    let u₂ : I := ⟨(u₀ : ℝ) + ε, ⟨by linarith [u₀.2.1], hε_r⟩⟩
    have hu₁S : u₁ ∈ S := hball u₁ (by
      change |((u₀ : ℝ) - ε) - u₀| < δ
      rw [show (u₀ : ℝ) - ε - u₀ = -ε by ring, abs_neg, abs_of_pos hε_pos]; exact hε_lt)
    have hu₂S : u₂ ∈ S := hball u₂ (by
      change |((u₀ : ℝ) + ε) - u₀| < δ
      rw [show (u₀ : ℝ) + ε - u₀ = ε by ring, abs_of_pos hε_pos]; exact hε_lt)
    have h1 : aR ≤ (u₁ : ℝ) := csInf_le hSR_bddB ⟨u₁, hu₁S, rfl⟩
    have h2 : (u₂ : ℝ) ≤ bR := le_csSup hSR_bddA ⟨u₂, hu₂S, rfl⟩
    change aR < bR
    linarith [show (u₁ : ℝ) < (u₂ : ℝ) by dsimp only [u₁, u₂]; linarith]
  have ha_cl : a ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, ⟨u, huS, rfl⟩, hur⟩ := exists_lt_of_csInf_lt hSR_ne (show aR < aR + ε by linarith)
    refine ⟨u, huS, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hle : aR ≤ (u : ℝ) := csInf_le hSR_bddB ⟨u, huS, rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  have hb_cl : b ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, ⟨u, huS, rfl⟩, hur⟩ := exists_lt_of_lt_csSup hSR_ne (show bR - ε < bR by linarith)
    refine ⟨u, huS, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hle : (u : ℝ) ≤ bR := le_csSup hSR_bddA ⟨u, huS, rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  have hca_cl : c.toFun a ∈ closure P.carrier :=
    (closure_mono (image_preimage_subset c.toFun P.carrier))
      (image_closure_subset_closure_image c.continuous_toFun ⟨a, ha_cl, rfl⟩)
  have hcb_cl : c.toFun b ∈ closure P.carrier :=
    (closure_mono (image_preimage_subset c.toFun P.carrier))
      (image_closure_subset_closure_image c.continuous_toFun ⟨b, hb_cl, rfl⟩)
  have ha_ioo : a ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff a).mp (P.closure_subset_disk hca_cl)
  have hb_ioo : b ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff b).mp (P.closure_subset_disk hcb_cl)
  have ha_notS : a ∉ S := by
    intro haS
    obtain ⟨δ, hδ, hball⟩ := hopen_ball a haS
    set ε := min (δ / 2) ((a : ℝ) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith [show (0 : ℝ) < a from ha_ioo.1])
    let u₁ : I := ⟨(a : ℝ) - ε, ⟨by linarith [min_le_right (δ / 2) ((a : ℝ) / 2)],
      by linarith [a.2.2]⟩⟩
    have hu₁S : u₁ ∈ S := hball u₁ (by
      change |((a : ℝ) - ε) - a| < δ
      rw [show (a : ℝ) - ε - a = -ε by ring, abs_neg, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hle : aR ≤ (u₁ : ℝ) := csInf_le hSR_bddB ⟨u₁, hu₁S, rfl⟩
    dsimp only [u₁, a] at hle
    linarith
  have hb_notS : b ∉ S := by
    intro hbS
    obtain ⟨δ, hδ, hball⟩ := hopen_ball b hbS
    set ε := min (δ / 2) ((1 - (b : ℝ)) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith [show (b : ℝ) < 1 from hb_ioo.2])
    let u₂ : I := ⟨(b : ℝ) + ε, ⟨by linarith [b.2.1],
      by linarith [min_le_right (δ / 2) ((1 - (b : ℝ)) / 2)]⟩⟩
    have hu₂S : u₂ ∈ S := hball u₂ (by
      change |((b : ℝ) + ε) - b| < δ
      rw [show (b : ℝ) + ε - b = ε by ring, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hle : (u₂ : ℝ) ≤ bR := le_csSup hSR_bddA ⟨u₂, hu₂S, rfl⟩
    dsimp only [u₂, b] at hle
    linarith
  have hS_eq : S = Ioo a b := by
    ext u
    constructor
    · intro hu
      have h1 : a ≤ u := csInf_le hSR_bddB ⟨u, hu, rfl⟩
      have h2 : u ≤ b := le_csSup hSR_bddA ⟨u, hu, rfl⟩
      exact ⟨lt_of_le_of_ne h1 (fun h ↦ ha_notS (h ▸ hu)),
        lt_of_le_of_ne h2 (fun h ↦ hb_notS (h ▸ hu))⟩
    · rintro ⟨hau, hub⟩
      obtain ⟨r₁, ⟨u₁, hu₁S, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hSR_ne (show aR < u from hau)
      obtain ⟨r₂, ⟨u₂, hu₂S, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hSR_ne (show (u : ℝ) < bR from hub)
      exact hS_ord.out hu₁S hu₂S ⟨h1.le, h2.le⟩
  exact ⟨a, b, ha_lt_b, ⟨hca_cl, by rwa [P.isOpen.interior_eq]⟩,
    ⟨hcb_cl, by rwa [P.isOpen.interior_eq]⟩, hS_eq⟩

private lemma not_mem_closure_beyond_frontier {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    {u_x b : I} (hx : c.toFun u_x ∈ P.carrier) (hb : c.toFun b ∈ frontier P.carrier) :
    (u_x < b → ∀ u ∈ Ioo b 1, c.toFun u ∉ closure P.carrier) ∧
    (b < u_x → ∀ u ∈ Ioo (0 : I) b, c.toFun u ∉ closure P.carrier) := by
  have hb_cl : c.toFun b ∈ closure P.carrier := frontier_subset_closure hb
  have hb_ioo : b ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff b).mp (P.closure_subset_disk hb_cl)
  have hx_ioo : u_x ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff u_x).mp (P.subset_disk hx)
  rw [P.frontier_eq, mem_iUnion] at hb
  obtain ⟨i, hi⟩ := hb
  set L := P.sideLine i
  have hb_L : c.toFun b ∈ L.image := by
    obtain ⟨s, hs⟩ := 𝒞.left_mem_curveThrough (P.verts_ne_next i)
    obtain ⟨t, ht⟩ := 𝒞.right_mem_curveThrough (P.verts_ne_next i)
    have hseg := 𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents (P.verts_ne_next i))
      hs ht
    have hi' : c.toFun b ∈ (𝒞.curveThrough (P.verts_ne_next i)).subsegment s t := hseg ▸ hi
    obtain ⟨u, _, hu⟩ := hi'
    exact ⟨u, by simpa only [L, P.sideLine_def i] using hu⟩
  have hne : c.image ≠ L.image := fun heq ↦
    disjoint_left.mp (P.sideLine_disjoint_carrier i) (heq ▸ ⟨u_x, rfl⟩) hx
  have hP_sub : P.carrier ⊆ L.cwSide ∪ L.ccwSide := fun z hz ↦ by
    rw [← L.disk_sdiff_image_eq_union]
    exact ⟨P.subset_disk hz, fun hzL ↦ disjoint_left.mp (P.sideLine_disjoint_carrier i) hzL hz⟩
  have hP_side := P.isConnected_carrier.isPreconnected.subset_or_subset L.cwSide_isOpen
    L.ccwSide_isOpen L.disjoint_cwSide_ccwSide hP_sub
  have hex_d :
      ∃ d : ProperDiskCurve, 𝒞.Represents d ∧ d.image = L.image ∧ P.carrier ⊆ d.cwSide := by
    rcases hP_side with hcw | hccw
    · exact ⟨L, P.sideLine_represents i, rfl, hcw⟩
    · exact ⟨L.reverse, (P.sideLine_represents i).reverse, L.image_reverse, by simpa using hccw⟩
  obtain ⟨d, hd_rep, hd_img, hP_cw⟩ := hex_d
  have hb_d : c.toFun b ∈ d.image := hd_img.symm ▸ hb_L
  have hne_d : c.image ≠ d.image := hd_img.symm ▸ hne
  have hsub := 𝒞.inter_subsingleton_of_image_ne hc hd_rep hne_d
  have hleft_sub : c.toFun '' Ioo (0 : I) b ⊆ d.cwSide ∪ d.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← d.disk_sdiff_image_eq_union]
    refine ⟨c.toFun_mem_disk_of_mem_Ioo ⟨hu.1, hu.2.trans hb_ioo.2⟩, fun hud ↦ ?_⟩
    exact hu.2.ne (c.injective_toFun (hsub ⟨⟨u, rfl⟩, hud⟩ ⟨⟨b, rfl⟩, hb_d⟩))
  have hright_sub : c.toFun '' Ioo b 1 ⊆ d.cwSide ∪ d.ccwSide := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← d.disk_sdiff_image_eq_union]
    refine ⟨c.toFun_mem_disk_of_mem_Ioo ⟨hb_ioo.1.trans hu.1, hu.2⟩, fun hud ↦ ?_⟩
    exact hu.1.ne' (c.injective_toFun (hsub ⟨⟨u, rfl⟩, hud⟩ ⟨⟨b, rfl⟩, hb_d⟩))
  have hleft_or := ((isConnected_Ioo hb_ioo.1).isPreconnected.image c.toFun
    c.continuous_toFun.continuousOn).subset_or_subset d.cwSide_isOpen d.ccwSide_isOpen
    d.disjoint_cwSide_ccwSide hleft_sub
  have hright_or := ((isConnected_Ioo hb_ioo.2).isPreconnected.image c.toFun
    c.continuous_toFun.continuousOn).subset_or_subset d.cwSide_isOpen d.ccwSide_isOpen
    d.disjoint_cwSide_ccwSide hright_sub
  have htr := 𝒞.property_C4 hc hd_rep hne_d
    ⟨c.toFun b, ⟨⟨b, rfl⟩, c.toFun_mem_disk_of_mem_Ioo hb_ioo⟩,
      ⟨hb_d, c.toFun_mem_disk_of_mem_Ioo hb_ioo⟩⟩
  rw [intersectsTransversely_def] at htr
  have hcl_disj : Disjoint (closure P.carrier) d.ccwSide :=
    (Disjoint.closure_left d.disjoint_cwSide_ccwSide d.ccwSide_isOpen).mono_left
      (closure_mono hP_cw)
  refine ⟨fun hxb u hu hucl ↦ ?_, fun hbx u hu hucl ↦ ?_⟩
  · have hleft_cw : c.toFun '' Ioo (0 : I) b ⊆ d.cwSide :=
      hleft_or.resolve_right fun hccw ↦
        disjoint_left.mp d.disjoint_cwSide_ccwSide (hP_cw hx) (hccw ⟨u_x, ⟨hx_ioo.1, hxb⟩, rfl⟩)
    have hright_ccw : c.toFun '' Ioo b 1 ⊆ d.ccwSide := by
      refine hright_or.resolve_left fun hcw ↦ ?_
      obtain ⟨z, hzc, hz_ccw⟩ := htr.2
      obtain ⟨v, hv, rfl⟩ := c.diskTrace_eq_image_Ioo ▸ hzc
      rcases lt_trichotomy v b with hlt | rfl | hgt
      · exact disjoint_left.mp d.disjoint_cwSide_ccwSide (hleft_cw ⟨v, ⟨hv.1, hlt⟩, rfl⟩) hz_ccw
      · exact disjoint_left.mp d.ccwSide_disjoint_image hz_ccw hb_d
      · exact disjoint_left.mp d.disjoint_cwSide_ccwSide (hcw ⟨v, ⟨hgt, hv.2⟩, rfl⟩) hz_ccw
    exact disjoint_left.mp hcl_disj hucl (hright_ccw ⟨u, hu, rfl⟩)
  · have hright_cw : c.toFun '' Ioo b 1 ⊆ d.cwSide :=
      hright_or.resolve_right fun hccw ↦
        disjoint_left.mp d.disjoint_cwSide_ccwSide (hP_cw hx) (hccw ⟨u_x, ⟨hbx, hx_ioo.2⟩, rfl⟩)
    have hleft_ccw : c.toFun '' Ioo (0 : I) b ⊆ d.ccwSide := by
      refine hleft_or.resolve_left fun hcw ↦ ?_
      obtain ⟨z, hzc, hz_ccw⟩ := htr.2
      obtain ⟨v, hv, rfl⟩ := c.diskTrace_eq_image_Ioo ▸ hzc
      rcases lt_trichotomy v b with hlt | rfl | hgt
      · exact disjoint_left.mp d.disjoint_cwSide_ccwSide (hcw ⟨v, ⟨hv.1, hlt⟩, rfl⟩) hz_ccw
      · exact disjoint_left.mp d.ccwSide_disjoint_image hz_ccw hb_d
      · exact disjoint_left.mp d.disjoint_cwSide_ccwSide (hright_cw ⟨v, ⟨hgt, hv.2⟩, rfl⟩) hz_ccw
    exact disjoint_left.mp hcl_disj hucl (hleft_ccw ⟨u, hu, rfl⟩)

private lemma exists_isIsometricLine_on_curve {c : ProperDiskCurve} (hc : 𝒞.Represents c)
    {a b u₀ : I} (hab : a < b) (ha : c.toFun a ∈ frontier P.carrier)
    (hb : c.toFun b ∈ frontier P.carrier) (hpre : c.toFun ⁻¹' P.carrier = Ioo a b)
    (hu₀ : u₀ ∈ Ioo a b) :
    ∃ γ : ℝ → PolyPoint P W,
      Metric.IsIsometricLine γ ∧
      (γ 0).val = c.toFun u₀ ∧
      (fun s ↦ (γ s).val) '' univ = c.diskTrace ∩ P.carrier ∧
      (fun s ↦ (γ s).val) '' Ici 0 = c.toFun '' Ico u₀ b ∧
      Tendsto (fun s ↦ (γ s).val) atBot (𝓝 (c.toFun a)) ∧
      Tendsto (fun s ↦ (γ s).val) atTop (𝓝 (c.toFun b)) ∧
      ∀ u ∈ Ioo a b, ∃ s : ℝ, (γ s).val = c.toFun u ∧
        (u₀ ≤ u → s = dist (γ 0) (γ s)) := by
  have hmem_of_ioo : ∀ {u : I}, u ∈ Ioo a b → c.toFun u ∈ P.carrier := fun {u} hu ↦ by
    change u ∈ c.toFun ⁻¹' P.carrier
    rwa [hpre]
  let q : Ioo a b → PolyPoint P W := fun u ↦ ⟨c.toFun u.1, hmem_of_ioo u.2⟩
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun u : Ioo a b ↦ (⟨c.toFun u.1, hmem_of_ioo u.2⟩ : ↥P.carrier)) :=
      (c.continuous_toFun.comp continuous_subtype_val).subtype_mk _
    exact ((polyPointHomeomorph P W).symm.continuous.comp h1).congr fun u ↦
      polyPointHomeomorph_symm_apply P W _
  let u₀' : Ioo a b := ⟨u₀, hu₀⟩
  let S : Ioo a b → ℝ := fun u ↦
    if u₀ ≤ u.1 then dist (q u₀') (q u) else -dist (q u₀') (q u)
  have hseg_ord : ∀ u₁ u₂ u₃ : Ioo a b, u₁.1 ≤ u₂.1 → u₂.1 ≤ u₃.1 →
      (q u₂).val ∈ 𝒞.seg (q u₁).toDiskPt (q u₃).toDiskPt := fun u₁ u₂ u₃ h12 h23 ↦ by
    rw [seg_eq_subsegment_poly hc (x := q u₁) (y := q u₃) rfl rfl]
    exact ⟨u₂.1, mem_uIcc.mpr (Or.inl ⟨h12, h23⟩), rfl⟩
  have hS_sub : ∀ u₁ u₂ : Ioo a b, u₁.1 ≤ u₂.1 → S u₂ - S u₁ = dist (q u₁) (q u₂) := by
    intro u₁ u₂ h12
    dsimp only [S]
    split_ifs with h2 h1 h1
    · have := polyDist_add_of_mem_seg (hseg_ord u₀' u₁ u₂ h1 h12); linarith
    · have := polyDist_add_of_mem_seg (hseg_ord u₁ u₀' u₂ (not_le.mp h1).le h2)
      rw [dist_comm (q u₀') (q u₁)]; linarith
    · exact (h2 (le_trans h1 h12)).elim
    · have := polyDist_add_of_mem_seg (hseg_ord u₁ u₂ u₀' h12 (not_le.mp h2).le)
      rw [dist_comm (q u₀') (q u₁), dist_comm (q u₀') (q u₂)]; linarith
  have hS_abs : ∀ u₁ u₂ : Ioo a b, |S u₁ - S u₂| = dist (q u₁) (q u₂) := by
    intro u₁ u₂
    rcases le_total u₁.1 u₂.1 with h | h
    · rw [abs_sub_comm, hS_sub u₁ u₂ h, abs_of_nonneg dist_nonneg]
    · rw [hS_sub u₂ u₁ h, abs_of_nonneg dist_nonneg, dist_comm]
  have hS_cont : Continuous S := by
    rw [Metric.continuous_iff]
    intro u₁ ε hε
    obtain ⟨δ, hδ, hqδ⟩ := Metric.continuous_iff.mp hq_cont u₁ ε hε
    refine ⟨δ, hδ, fun u₂ hu₂ ↦ ?_⟩
    rw [Real.dist_eq, hS_abs]
    exact hqδ u₂ hu₂
  have hS_strict : StrictMono S := by
    intro u₁ u₂ hlt
    have hlt' : u₁.1 < u₂.1 := hlt
    have hne : q u₁ ≠ q u₂ := fun heq ↦
      hlt'.ne (c.injective_toFun (congrArg PolyPoint.val heq))
    linarith [hS_sub u₁ u₂ hlt'.le, dist_pos.mpr hne]
  have hS_surj : Function.Surjective S := by
    have hval_tend_b : Tendsto (fun u : Ioo a b ↦ (q u).val)
        (comap Subtype.val (𝓝[<] b)) (𝓝 (c.toFun b)) :=
      ((c.continuous_toFun.continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds).comp
        tendsto_comap
    have hval_tend_a : Tendsto (fun u : Ioo a b ↦ (q u).val)
        (comap Subtype.val (𝓝[>] a)) (𝓝 (c.toFun a)) :=
      ((c.continuous_toFun.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds).comp
        tendsto_comap
    have hdist_b : Tendsto (fun u : Ioo a b ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[<] b)) atTop :=
      tendsto_polyDist_atTop_of_tendsto_frontier_filter hb hval_tend_b (q u₀')
    have hdist_a : Tendsto (fun u : Ioo a b ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[>] a)) atTop :=
      tendsto_polyDist_atTop_of_tendsto_frontier_filter ha hval_tend_a (q u₀')
    have hne_b : NeBot (comap (Subtype.val : Ioo a b → I) (𝓝[<] b)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min (((b : ℝ) - a) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith [show (a : ℝ) < b from hab]) (by linarith)
      have hδ_ab : δ ≤ ((b : ℝ) - a) / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let v : I := ⟨(b : ℝ) - δ, ⟨by linarith [a.2.1], by linarith [b.2.2]⟩⟩
      have hv_ab : v ∈ Ioo a b :=
        ⟨show (a : ℝ) < (b : ℝ) - δ by linarith [show (a : ℝ) < b from hab],
         show (b : ℝ) - δ < b by linarith⟩
      refine ⟨⟨v, hv_ab⟩, hsub ⟨?_, hv_ab.2⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |((b : ℝ) - δ) - b| < ε
      rw [show (b : ℝ) - δ - b = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have hne_a : NeBot (comap (Subtype.val : Ioo a b → I) (𝓝[>] a)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min (((b : ℝ) - a) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith [show (a : ℝ) < b from hab]) (by linarith)
      have hδ_ab : δ ≤ ((b : ℝ) - a) / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let v : I := ⟨(a : ℝ) + δ, ⟨by linarith [a.2.1], by linarith [b.2.2]⟩⟩
      have hv_ab : v ∈ Ioo a b :=
        ⟨show (a : ℝ) < (a : ℝ) + δ by linarith,
         show (a : ℝ) + δ < b by linarith [show (a : ℝ) < b from hab]⟩
      refine ⟨⟨v, hv_ab⟩, hsub ⟨?_, hv_ab.1⟩⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |((a : ℝ) + δ) - a| < ε
      rw [show (a : ℝ) + δ - a = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt
    intro s
    have hlt_b : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[<] b), s ≤ S u := by
      have h1 : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[<] b), u₀ ≤ u.1 := by
        filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT hu₀.2)] with u hu using hu.1.le
      filter_upwards [h1, hdist_b.eventually_ge_atTop s] with u h1u h2u
      simp only [S, h1u, ↓reduceIte]
      exact h2u
    have hlt_a : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[>] a), S u ≤ s := by
      have h1 : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[>] a), u.1 < u₀ := by
        filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hu₀.1)] with u hu using hu.2
      filter_upwards [h1, hdist_a.eventually_ge_atTop (-s)] with u h1u h2u
      simp only [S, not_le.mpr h1u, ↓reduceIte]
      linarith
    obtain ⟨u₁, hu₁⟩ := hlt_a.exists
    obtain ⟨u₂, hu₂⟩ := hlt_b.exists
    have : PreconnectedSpace (Ioo a b) :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_Ioo hab).isPreconnected
    have hconn : IsConnected (range S) := by
      rw [← image_univ]
      exact ⟨⟨S u₀', mem_image_of_mem S (mem_univ _)⟩,
        isPreconnected_univ.image S hS_cont.continuousOn⟩
    exact hconn.Icc_subset ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ ⟨hu₁, hu₂⟩
  let e : Ioo a b ≃ ℝ := Equiv.ofBijective S ⟨hS_strict.injective, hS_surj⟩
  have he_symm_strict : StrictMono e.symm := fun s₁ s₂ hlt ↦ by
    by_contra hnot
    rw [not_lt] at hnot
    have hle : S (e.symm s₂) ≤ S (e.symm s₁) := hS_strict.monotone hnot
    have h1 : S (e.symm s₁) = s₁ := e.apply_symm_apply s₁
    have h2 : S (e.symm s₂) = s₂ := e.apply_symm_apply s₂
    linarith
  let γ : ℝ → PolyPoint P W := fun s ↦ q (e.symm s)
  have he0 : e u₀' = 0 := by
    simp only [e, Equiv.ofBijective_apply, S, u₀', le_refl, ↓reduceIte, dist_self]
  have hγ0 : γ 0 = q u₀' := congrArg q (e.symm_apply_eq.mpr he0.symm)
  have htend_b : Tendsto (fun s : ℝ ↦ (e.symm s).1) atTop (𝓝 b) := by
    rw [tendsto_order]
    refine ⟨fun t ht ↦ ?_,
      fun t ht ↦ Filter.Eventually.of_forall fun s ↦ lt_trans (e.symm s).2.2 ht⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hab ht)
    let v' : Ioo a b := ⟨v, ⟨lt_of_le_of_lt (le_max_left _ _) hv1, hv2⟩⟩
    filter_upwards [eventually_ge_atTop (e v')] with s hs
    have hle : v' ≤ e.symm s := by
      rw [← e.symm_apply_apply v']
      exact he_symm_strict.monotone hs
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hv1) hle
  have htend_a : Tendsto (fun s : ℝ ↦ (e.symm s).1) atBot (𝓝 a) := by
    rw [tendsto_order]
    refine ⟨fun t ht ↦ Filter.Eventually.of_forall fun s ↦ lt_trans ht (e.symm s).2.1,
      fun t ht ↦ ?_⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hab ht)
    let v' : Ioo a b := ⟨v, ⟨hv1, lt_of_lt_of_le hv2 (min_le_left _ _)⟩⟩
    filter_upwards [eventually_le_atBot (e v')] with s hs
    have hle : e.symm s ≤ v' := by
      rw [← e.symm_apply_apply v']
      exact he_symm_strict.monotone hs
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hv2 (min_le_right _ _))
  refine ⟨γ, ?_, ?_, ?_, ?_, (c.continuous_toFun.continuousAt.tendsto.comp htend_a),
    (c.continuous_toFun.continuousAt.tendsto.comp htend_b), ?_⟩
  · rw [Metric.isIsometricLine_iff]
    intro s₁ s₂
    dsimp only [γ]
    rw [← hS_abs, show S (e.symm s₁) = s₁ from e.apply_symm_apply s₁,
      show S (e.symm s₂) = s₂ from e.apply_symm_apply s₂]
  · rw [hγ0]
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_inter_iff, ProperDiskCurve.diskTrace_def,
      ProperDiskCurve.image_def, mem_range]
    constructor
    · rintro ⟨s, rfl⟩
      have hmem : (γ s).val ∈ P.carrier := (γ s).mem
      exact ⟨⟨⟨(e.symm s).1, rfl⟩, P.subset_disk hmem⟩, hmem⟩
    · rintro ⟨⟨⟨u, rfl⟩, _⟩, huP⟩
      have hu : u ∈ Ioo a b := hpre ▸ huP
      exact ⟨e ⟨u, hu⟩, by dsimp only [γ]; rw [Equiv.symm_apply_apply]⟩
  · ext z
    simp only [mem_image, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(e.symm s).1, ⟨?_, (e.symm s).2.2⟩, rfl⟩
      have hle : u₀' ≤ e.symm s := by
        rw [← e.symm_apply_apply u₀', he0]
        exact he_symm_strict.monotone hs
      exact hle
    · rintro ⟨u, ⟨hu0, hub⟩, rfl⟩
      have hu : u ∈ Ioo a b := ⟨lt_of_lt_of_le hu₀.1 hu0, hub⟩
      refine ⟨e ⟨u, hu⟩, ?_, by dsimp only [γ]; rw [Equiv.symm_apply_apply]⟩
      rw [← he0]
      exact hS_strict.monotone hu0
  · intro u hu
    refine ⟨e ⟨u, hu⟩, ?_, fun hle ↦ ?_⟩
    · dsimp only [γ]; rw [Equiv.symm_apply_apply]
    · rw [hγ0]; dsimp only [γ]; rw [Equiv.symm_apply_apply]
      simp [e, S, hle]

/-- Lemma `\ref{rayINF}` (second part) of `arXiv:2311.05968`: for $x \in P$ and $v \in \partial P$,
the half-open $\mathcal{C}$-segment $[x, v)$ is realized by an isometric ray
$r : [0, \infty) \to (P, d)$ starting at $x$ and converging in $\mathbb{C}$ to $v$. -/
theorem exists_isIsometricRay_to_frontier (x : PolyPoint P W) {v : ℂ}
    (hv : v ∈ frontier P.carrier) :
    ∃ r : ℝ → PolyPoint P W,
      Metric.IsIsometricRay r ∧
      r 0 = x ∧
      (fun t ↦ (r t).val) '' Ici 0 =
        𝒞.seg x.toDiskPt ⟨v, P.mem_disk_of_mem_closure (frontier_subset_closure hv)⟩ \ {v} ∧
      Tendsto (fun t ↦ (r t).val) atTop (𝓝 v) := by
  let vPt : DiskPt := ⟨v, P.mem_disk_of_mem_closure (frontier_subset_closure hv)⟩
  have hv_notP : v ∉ P.carrier := by
    have := hv.2; rwa [P.isOpen.interior_eq] at this
  have hxv : x.toDiskPt ≠ vPt := fun h ↦
    hv_notP (by
      have hval : x.val = v := by
        simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h
      exact hval ▸ x.mem)
  obtain ⟨c, hc_rep, _, u_x, u_v, hlt_xv, hu_x, hu_v⟩ := exists_oriented_curveThrough 𝒞 hxv
  rw [PolyPoint.toDiskPt_val] at hu_x
  change c.toFun u_v = v at hu_v
  have hc_ne : (c.diskTrace ∩ P.carrier).Nonempty :=
    ⟨x.val, ⟨⟨u_x, hu_x⟩, P.subset_disk x.mem⟩, x.mem⟩
  obtain ⟨a, b, hab, ha, hb, hpre⟩ := exists_inter_carrier_eq_image_Ioo hc_rep hc_ne
  have hu_x_mem : u_x ∈ Ioo a b := by
    rw [← hpre, mem_preimage, hu_x]; exact x.mem
  have hu_v_ioo : u_v ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff u_v).mp (hu_v.symm ▸ vPt.2)
  have hu_v_eq : b = u_v := by
    have hnot : u_v ∉ Ioo a b := fun hmem ↦ by
      have hmem' : c.toFun u_v ∈ P.carrier := by change u_v ∈ c.toFun ⁻¹' P.carrier; rwa [hpre]
      exact hv_notP (hu_v ▸ hmem')
    have hle : b ≤ u_v := by
      by_contra hlt
      exact hnot ⟨lt_trans hu_x_mem.1 hlt_xv, not_le.mp hlt⟩
    rcases eq_or_lt_of_le hle with rfl | hgt
    · rfl
    · exfalso
      exact (not_mem_closure_beyond_frontier hc_rep (hu_x.symm ▸ x.mem) hb).1 hu_x_mem.2
        u_v ⟨hgt, hu_v_ioo.2⟩ (hu_v.symm ▸ frontier_subset_closure hv)
  obtain ⟨γ, hγ_line, hγ0_val, _, hγ_ray, _, htend_b, _⟩ :=
    exists_isIsometricLine_on_curve (W := W) hc_rep hab ha hb hpre hu_x_mem
  have hseg_eq : 𝒞.seg x.toDiskPt vPt = c.subsegment u_x u_v :=
    𝒞.seg_eq_subsegment_of_represents hc_rep (hu_x.trans (PolyPoint.toDiskPt_val x).symm) hu_v
  refine ⟨γ, hγ_line.isIsometricRay, PolyPoint.ext (hγ0_val.trans hu_x), ?_, ?_⟩
  · rw [hγ_ray, hseg_eq, ProperDiskCurve.subsegment_def, uIcc_of_le hlt_xv.le, hu_v_eq]
    ext z
    simp only [mem_image, mem_Ico, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨u, ⟨h1, h2.le⟩, rfl⟩, fun h ↦ h2.ne (c.injective_toFun (h.trans hu_v.symm))⟩
    · rintro ⟨⟨u, ⟨h1, h2⟩, rfl⟩, hne⟩
      refine ⟨u, ⟨h1, lt_of_le_of_ne h2 fun h ↦ hne ?_⟩, rfl⟩
      rw [h, hu_v]
  · rwa [hu_v_eq, hu_v] at htend_b

/-- Every pair of distinct points in `PolyPoint P W` lies on an isometric line whose trace in
$\mathbb{C}$ is `c_{xy} ∩ P`. -/
theorem exists_isIsometricLine_through {x y : PolyPoint P W} (hxy : x ≠ y) :
    ∃ γ : ℝ → PolyPoint P W,
      Metric.IsIsometricLine γ ∧
      γ 0 = x ∧
      γ (dist x y) = y ∧
      (fun t ↦ (γ t).val) '' univ =
        (𝒞.curveThrough (show x.toDiskPt ≠ y.toDiskPt from fun h ↦
          hxy (PolyPoint.ext (by
            simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h)))).diskTrace ∩
          P.carrier := by
  have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
  obtain ⟨c, hc_rep, hc_img, u_x, u_y, hlt_xy, hu_x, hu_y⟩ := exists_oriented_curveThrough 𝒞 hxy'
  rw [PolyPoint.toDiskPt_val] at hu_x hu_y
  have hc_ne : (c.diskTrace ∩ P.carrier).Nonempty :=
    ⟨x.val, ⟨⟨u_x, hu_x⟩, P.subset_disk x.mem⟩, x.mem⟩
  obtain ⟨a, b, hab, ha, hb, hpre⟩ := exists_inter_carrier_eq_image_Ioo hc_rep hc_ne
  have hu_x_mem : u_x ∈ Ioo a b := by rw [← hpre, mem_preimage, hu_x]; exact x.mem
  have hu_y_mem : u_y ∈ Ioo a b := by rw [← hpre, mem_preimage, hu_y]; exact y.mem
  obtain ⟨γ, hγ_line, hγ0_val, hγ_range, _, _, _, hall⟩ :=
    exists_isIsometricLine_on_curve (W := W) hc_rep hab ha hb hpre hu_x_mem
  have hγ0 : γ 0 = x := PolyPoint.ext (hγ0_val.trans hu_x)
  obtain ⟨s₁, hs₁_val, hs₁_eq⟩ := hall u_y hu_y_mem
  have hγs₁ : γ s₁ = y := PolyPoint.ext (hs₁_val.trans hu_y)
  have hs₁ : s₁ = dist x y := by rw [hs₁_eq hlt_xy.le, hγ0, hγs₁]
  refine ⟨γ, hγ_line, hγ0, hs₁ ▸ hγs₁, ?_⟩
  rw [hγ_range, ProperDiskCurve.diskTrace_eq_of_image_eq hc_img]

/-- Remark (L787–789) of `arXiv:2311.05968`: for distinct boundary points $v, w \in \partial P$
whose connecting curve $c_{v, w} \in \mathcal{C}$ meets $P$, the intersection $c_{v, w} \cap P$ is
realized by a bi-infinite isometric line converging to $v$ at $-\infty$ and $w$ at $+\infty$. -/
theorem exists_isIsometricLine_between_frontier {v w : ℂ} (hv : v ∈ frontier P.carrier)
    (hw : w ∈ frontier P.carrier) (hvw : v ≠ w)
    (hne : ((𝒞.curveThrough (show (⟨v, P.mem_disk_of_mem_closure (frontier_subset_closure hv)⟩ :
        DiskPt) ≠ ⟨w, P.mem_disk_of_mem_closure (frontier_subset_closure hw)⟩ from
        fun h ↦ hvw (congrArg Subtype.val h))).diskTrace ∩ P.carrier).Nonempty) :
    ∃ γ : ℝ → PolyPoint P W,
      Metric.IsIsometricLine γ ∧
      (fun t ↦ (γ t).val) '' univ =
        (𝒞.curveThrough (show (⟨v, P.mem_disk_of_mem_closure (frontier_subset_closure hv)⟩ :
          DiskPt) ≠ ⟨w, P.mem_disk_of_mem_closure (frontier_subset_closure hw)⟩ from
          fun h ↦ hvw (congrArg Subtype.val h))).diskTrace ∩ P.carrier ∧
      Tendsto (fun t ↦ (γ t).val) atBot (𝓝 v) ∧
      Tendsto (fun t ↦ (γ t).val) atTop (𝓝 w) := by
  let vPt : DiskPt := ⟨v, P.mem_disk_of_mem_closure (frontier_subset_closure hv)⟩
  let wPt : DiskPt := ⟨w, P.mem_disk_of_mem_closure (frontier_subset_closure hw)⟩
  have hvw' : vPt ≠ wPt := fun h ↦ hvw (congrArg Subtype.val h)
  obtain ⟨c, hc_rep, hc_img, u_v, u_w, hlt_vw, hu_v, hu_w⟩ := exists_oriented_curveThrough 𝒞 hvw'
  have hc_ne : (c.diskTrace ∩ P.carrier).Nonempty := by
    rwa [ProperDiskCurve.diskTrace_eq_of_image_eq hc_img]
  obtain ⟨a, b, hab, ha, hb, hpre⟩ := exists_inter_carrier_eq_image_Ioo hc_rep hc_ne
  obtain ⟨u₀, hu₀⟩ := exists_between hab
  have hu₀_P : c.toFun u₀ ∈ P.carrier := by change u₀ ∈ c.toFun ⁻¹' P.carrier; rwa [hpre]
  have hmem_ab : ∀ u : I, c.toFun u ∈ frontier P.carrier → u = a ∨ u = b := by
    intro u hu_fr
    have hu_ioo : u ∈ Ioo (0 : I) 1 :=
      (c.toFun_mem_disk_iff u).mp (P.closure_subset_disk (frontier_subset_closure hu_fr))
    have hnotP : c.toFun u ∉ P.carrier := by
      have := hu_fr.2; rwa [P.isOpen.interior_eq] at this
    have hu_not : u ∉ Ioo a b := fun hmem ↦ by
      have : c.toFun u ∈ P.carrier := by change u ∈ c.toFun ⁻¹' P.carrier; rwa [hpre]
      exact hnotP this
    rcases lt_trichotomy u a with hlt | rfl | hgt
    · exact ((not_mem_closure_beyond_frontier hc_rep hu₀_P ha).2 hu₀.1 u ⟨hu_ioo.1, hlt⟩
        (frontier_subset_closure hu_fr)).elim
    · exact Or.inl rfl
    · rcases lt_trichotomy u b with hlt' | rfl | hgt'
      · exact (hu_not ⟨hgt, hlt'⟩).elim
      · exact Or.inr rfl
      · exact ((not_mem_closure_beyond_frontier hc_rep hu₀_P hb).1 hu₀.2 u ⟨hgt', hu_ioo.2⟩
          (frontier_subset_closure hu_fr)).elim
  have hv_ab := hmem_ab u_v (hu_v.symm ▸ hv)
  have hw_ab := hmem_ab u_w (hu_w.symm ▸ hw)
  have huv_eq : u_v = a ∧ u_w = b := by
    rcases hv_ab with rfl | rfl <;> rcases hw_ab with rfl | rfl
    · exact (hlt_vw.false).elim
    · exact ⟨rfl, rfl⟩
    · exact (lt_asymm hab hlt_vw).elim
    · exact (hlt_vw.false).elim
  obtain ⟨γ, hγ_line, _, hγ_range, _, htend_a, htend_b, _⟩ :=
    exists_isIsometricLine_on_curve (W := W) hc_rep hab ha hb hpre hu₀
  refine ⟨γ, hγ_line, ?_, ?_, ?_⟩
  · rw [hγ_range, ProperDiskCurve.diskTrace_eq_of_image_eq hc_img]
  · rwa [← huv_eq.1, hu_v] at htend_a
  · rwa [← huv_eq.2, hu_w] at htend_b

/-- `(PolyPoint P W, d)` is a Busemann straight space (`Metric.IsStraightSpace`): every pair of
distinct points lies on a unique bi-infinite isometric line. -/
instance instIsStraightSpacePolyPoint : Metric.IsStraightSpace (PolyPoint P W) where
  exists_isIsometricLine {x y} hxy := by
    obtain ⟨γ, hγ, h0, hd, _⟩ := exists_isIsometricLine_through hxy
    exact ⟨γ, hγ, h0, hd⟩
  unique_isIsometricLine {x y γ₁ γ₂} hxy hγ₁ hγ₂ h0₁ hd₁ h0₂ hd₂ := by
    funext s
    have hxy' : x.toDiskPt ≠ y.toDiskPt := toDiskPt_ne hxy
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    set M := max (dist x y) (|s| + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le hd_pos (le_max_left _ _)
    set c₀ := 𝒞.curveThrough hxy'
    have hmem_curve : ∀ {γ : ℝ → PolyPoint P W}, Metric.IsIsometricLine γ →
        γ 0 = x → γ (dist x y) = y → (γ s).val ∈ c₀.image := by
      intro γ hγ hγ0 hγd
      have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (AffineMap.lineMap (-M) M u))
          (γ (-M)) (γ M) := hγ.isGeodesicSegment_comp_lineMap (-M) M
      have hrange := range_isGeodesicSegment_polyPoint_eq_seg hseg
      have hpt_seg : ∀ t ∈ Icc (-M) M,
          (γ t).val ∈ 𝒞.seg (γ (-M)).toDiskPt (γ M).toDiskPt := by
        intro t ht
        rw [← hrange]
        refine ⟨(t + M) / (2 * M), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
        dsimp only
        rw [AffineMap.lineMap_apply_ring']
        congr 2
        field_simp [hM_pos.ne']
        ring
      have hne_end : (γ (-M)).toDiskPt ≠ (γ M).toDiskPt := by
        intro heq
        have hpt : γ (-M) = γ M := PolyPoint.ext
          (by simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val heq)
        have hdist := Metric.isIsometricLine_iff.mp hγ (-M) M
        rw [hpt, dist_self, show -M - M = -(2 * M) by ring, abs_neg,
          abs_of_pos (by linarith)] at hdist
        linarith
      set cM := 𝒞.curveThrough hne_end
      obtain ⟨sM, hsM⟩ := 𝒞.left_mem_curveThrough hne_end
      obtain ⟨tM, htM⟩ := 𝒞.right_mem_curveThrough hne_end
      have hseg_sub : 𝒞.seg (γ (-M)).toDiskPt (γ M).toDiskPt ⊆ cM.image := by
        rw [𝒞.seg_eq_subsegment_of_represents (𝒞.curveThrough_represents hne_end) hsM htM]
        rintro _ ⟨u, _, rfl⟩
        exact ⟨u, rfl⟩
      have hx_cM : x.toDiskPt.1 ∈ cM.image := by
        rw [PolyPoint.toDiskPt_val]
        exact hseg_sub (hγ0 ▸ hpt_seg 0 ⟨by linarith, by linarith⟩)
      have hy_cM : y.toDiskPt.1 ∈ cM.image := by
        rw [PolyPoint.toDiskPt_val]
        exact hseg_sub (hγd ▸ hpt_seg (dist x y) ⟨by linarith, le_max_left _ _⟩)
      have himg : cM.image = c₀.image :=
        𝒞.unique_of_disk' (𝒞.curveThrough_represents hne_end) (𝒞.curveThrough_represents hxy')
          x.toDiskPt.2 y.toDiskPt.2 (Subtype.coe_ne_coe.mpr hxy')
          hx_cM hy_cM (𝒞.left_mem_curveThrough hxy') (𝒞.right_mem_curveThrough hxy')
      have hs_mem : s ∈ Icc (-M) M :=
        abs_le.mp (le_trans (by linarith) (le_max_right (dist x y) (|s| + 1)))
      exact himg ▸ hseg_sub (hpt_seg s hs_mem)
    obtain ⟨c, hc_rep, hc_img, u_x, u_y, hlt_xy, hu_x, hu_y⟩ := exists_oriented_curveThrough 𝒞 hxy'
    rw [PolyPoint.toDiskPt_val] at hu_x hu_y
    obtain ⟨u₁, hu₁⟩ := hc_img.symm ▸ hmem_curve hγ₁ h0₁ hd₁
    obtain ⟨u₂, hu₂⟩ := hc_img.symm ▸ hmem_curve hγ₂ h0₂ hd₂
    have hdx : dist x (γ₁ s) = dist x (γ₂ s) := by
      calc dist x (γ₁ s) = dist (γ₁ 0) (γ₁ s) := by rw [h0₁]
        _ = |0 - s| := Metric.isIsometricLine_iff.mp hγ₁ 0 s
        _ = dist (γ₂ 0) (γ₂ s) := (Metric.isIsometricLine_iff.mp hγ₂ 0 s).symm
        _ = dist x (γ₂ s) := by rw [h0₂]
    have hdy : dist y (γ₁ s) = dist y (γ₂ s) := by
      calc dist y (γ₁ s) = dist (γ₁ (dist x y)) (γ₁ s) := by rw [hd₁]
        _ = |dist x y - s| := Metric.isIsometricLine_iff.mp hγ₁ (dist x y) s
        _ = dist (γ₂ (dist x y)) (γ₂ s) := (Metric.isIsometricLine_iff.mp hγ₂ (dist x y) s).symm
        _ = dist y (γ₂ s) := by rw [hd₂]
    have hcontra : ∀ (a b : I) (pa pb : PolyPoint P W),
        c.toFun a = pa.val → c.toFun b = pb.val → a < u_x → u_x < b →
        dist x pa = dist x pb → dist y pa = dist y pb → False := by
      intro a b pa pb hpa hpb ha hb hdx' hdy'
      have hx_seg : x.val ∈ 𝒞.seg pa.toDiskPt y.toDiskPt :=
        seg_eq_subsegment_poly hc_rep hpa hu_y ▸
          ⟨u_x, mem_uIcc.mpr (Or.inl ⟨ha.le, hlt_xy.le⟩), hu_x⟩
      have hadd_a := polyDist_add_of_mem_seg (x := pa) (y := y) (z := x) hx_seg
      rw [dist_comm pa x, dist_comm pa y] at hadd_a
      rcases le_or_gt b u_y with hbu | hub
      · have hb_seg : pb.val ∈ 𝒞.seg x.toDiskPt y.toDiskPt :=
          seg_eq_subsegment_poly hc_rep hu_x hu_y ▸
            ⟨b, mem_uIcc.mpr (Or.inl ⟨hb.le, hbu⟩), hpb⟩
        have hadd_b := polyDist_add_of_mem_seg (x := x) (y := y) (z := pb) hb_seg
        rw [dist_comm pb y] at hadd_b
        have hpb_ne : x ≠ pb := fun h ↦
          hb.ne (c.injective_toFun (hu_x.trans ((congrArg PolyPoint.val h).trans hpb.symm)))
        linarith [dist_pos.mpr hpb_ne]
      · have hy_seg : y.val ∈ 𝒞.seg x.toDiskPt pb.toDiskPt :=
          seg_eq_subsegment_poly hc_rep hu_x hpb ▸
            ⟨u_y, mem_uIcc.mpr (Or.inl ⟨hlt_xy.le, hub.le⟩), hu_y⟩
        have hadd_b := polyDist_add_of_mem_seg (x := x) (y := pb) (z := y) hy_seg
        linarith
    have hside : (u_x ≤ u₁ ∧ u_x ≤ u₂) ∨ (u₁ ≤ u_x ∧ u₂ ≤ u_x) := by
      rcases lt_trichotomy u₁ u_x with h1 | h1 | h1
      · rcases lt_trichotomy u₂ u_x with h2 | h2 | h2
        · exact Or.inr ⟨h1.le, h2.le⟩
        · exact Or.inr ⟨h1.le, h2.le⟩
        · exact (hcontra u₁ u₂ (γ₁ s) (γ₂ s) hu₁ hu₂ h1 h2 hdx hdy).elim
      · rcases le_total u_x u₂ with h2 | h2
        · exact Or.inl ⟨h1.ge, h2⟩
        · exact Or.inr ⟨h1.le, h2⟩
      · rcases lt_trichotomy u₂ u_x with h2 | h2 | h2
        · exact (hcontra u₂ u₁ (γ₂ s) (γ₁ s) hu₂ hu₁ h2 h1 hdx.symm hdy.symm).elim
        · exact Or.inl ⟨h1.le, h2.ge⟩
        · exact Or.inl ⟨h1.le, h2.le⟩
    exact eq_of_mem_curve_of_dist_eq hc_rep hu_x hu₁ hu₂ hside hdx

/-- `(PolyPoint P W, d)` is a Busemann straight space (`Metric.IsStraightSpace`). -/
theorem isStraightSpace_polyPoint (P : ConvexPolygonInDisk 𝒞) (W : WeightedBoundarySet P) :
    Metric.IsStraightSpace (PolyPoint P W) :=
  inferInstance

/-- Lemma `\ref{rayINF}` (third part) of `arXiv:2311.05968`: `(PolyPoint P W, d)` is geodesically
complete (`TauCeti.IsGeodesicallyComplete`). -/
theorem isGeodesicallyComplete_polyPoint (P : ConvexPolygonInDisk 𝒞)
    (W : WeightedBoundarySet P) :
    TauCeti.IsGeodesicallyComplete (PolyPoint P W) := by
  rw [TauCeti.isGeodesicallyComplete_iff]
  intro x y γ hγ
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp P.isOpen x.val x.mem
    let y' : PolyPoint P W := ⟨x.val + (r / 2 : ℝ), hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)⟩
    have hxy' : x ≠ y' := fun h ↦ by
      have hv := congrArg PolyPoint.val h
      simp only [y'] at hv
      have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -hv
      have hr2 : r / 2 = 0 := Complex.ofReal_eq_zero.mp this
      linarith
    obtain ⟨c, hc_line, hc0, _⟩ := exists_isIsometricLine_through hxy'
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hγt : γ t = x := dist_eq_zero.mp
      (by rw [dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero])
    rw [dist_self, mul_zero, hc0, hγt]
  · obtain ⟨c, hc_line, hc0, hcd, _⟩ := exists_isIsometricLine_through hxy
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hseg : TauCeti.IsGeodesicSegment (fun u ↦ c (u * dist x y)) x y := by
      refine ⟨by rw [zero_mul, hc0], by rw [one_mul, hcd], fun u₁ _ u₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hc_line, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact Metric.IsUniquelyGeodesicSpace.unique_geodesic hseg hγ t ht

/-- Every isometric line in `PolyPoint P W` traces the intersection `c.diskTrace ∩ P.carrier` for
a curve `c` represented by `𝒞` (Theorem `\ref{basicmetric}` and Remark L787–789 of
`arXiv:2311.05968`). -/
theorem isIsometricLine_polyPoint_range_eq_curve_inter {γ : ℝ → PolyPoint P W}
    (hγ : Metric.IsIsometricLine γ) :
    ∃ c : ProperDiskCurve, 𝒞.Represents c ∧
      (fun t ↦ (γ t).val) '' univ = c.diskTrace ∩ P.carrier := by
  have hγ' := Metric.isIsometricLine_iff.mp hγ
  have h01 : γ 0 ≠ γ 1 := by
    intro h
    have := hγ' 0 1
    rw [h, dist_self] at this
    norm_num at this
  have h01' : (γ 0).toDiskPt ≠ (γ 1).toDiskPt := toDiskPt_ne h01
  obtain ⟨γ', hγ'_line, hγ'0, hγ'd, hrange⟩ := exists_isIsometricLine_through h01
  have hd1 : dist (γ 0) (γ 1) = 1 := by rw [hγ']; norm_num
  have hEq : γ = γ' :=
    Metric.IsStraightSpace.unique_isIsometricLine h01 hγ hγ'_line rfl (by rw [hd1]) hγ'0 hγ'd
  exact ⟨𝒞.curveThrough h01', 𝒞.curveThrough_represents h01', hEq ▸ hrange⟩

end BoundaryAndCompleteness

end Papers.arxiv_2311_05968
