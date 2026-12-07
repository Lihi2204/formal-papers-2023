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

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.CatZeroIsometry
public import Papers.arxiv_2311_05968.SurroundingPolygonMetric

import PaperLib.Topology.Path.Variation

/-!
# Geodesics and Completeness of the Surrounding-Polygon Metric (Subsection 4.1)

Formalizes the geodesic characterization, straightness, boundary divergence, and geodesic
completeness results of Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) of
Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the
unit disc* (`arXiv:2311.05968`), under standard Lean axioms, without assuming `(C2)` on `∂K`.

## Main declarations

- `surroundingDist_add_of_mem_geoSeg`, `surroundingDist_lt_add_of_not_mem_geoSeg`,
  `surroundingDist_add_eq_iff_mem_geoSeg`: additivity along `(X, ρ)`-geodesic segments in `P` and
  strict triangle inequality off them.
- `surroundingSegment`, `isGeodesicSegment_surroundingSegment`,
  `range_surroundingSegment_eq_geoSeg`, `instIsUniquelyGeodesicSpaceSurroundingPolyPoint`,
  `range_isGeodesicSegment_surroundingPolyPoint_eq_geoSeg`: constant-speed reparametrizations of
  `(X, ρ)`-geodesic segments are the unique geodesic segments in `(P, d)` (`Theorem 8`).
- `tendsto_surroundingDist_atTop_of_tendsto_frontier`,
  `exists_surrounding_isIsometricRay_to_frontier`, `exists_surrounding_isIsometricLine_through`,
  `exists_surrounding_isIsometricLine_of_isIsometricLine`,
  `exists_surrounding_isIsometricLine_between_frontier`,
  `instIsStraightSpaceSurroundingPolyPoint`, `isGeodesicallyComplete_surroundingPolyPoint`,
  `isIsometricLine_surroundingPolyPoint_iff_inter`: boundary divergence, rays, straightness (`G1`),
  geodesic completeness (`G2`), and exact geodesic line characterization (`Lemma 9`, Remark, and
  Subsection 4.1 lines 931–938).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

private lemma isIsometricLine_injective {X : Type*} [MetricSpace X] {l : ℝ → X}
    (hl : Metric.IsIsometricLine l) : Function.Injective l :=
  (Isometry.of_dist_eq (Metric.isIsometricLine_iff.mp hl)).injective

private lemma isIsometricLine_continuous {X : Type*} [MetricSpace X] {l : ℝ → X}
    (hl : Metric.IsIsometricLine l) : Continuous l :=
  (Isometry.of_dist_eq (Metric.isIsometricLine_iff.mp hl)).continuous

/-! ### 1. Metric Additivity and Strict Triangle Inequality -/

section Additivity

variable {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
  {W : SurroundingWeightedBoundarySet S}

theorem toK_ne {x y : SurroundingPolyPoint S W} (hxy : x ≠ y) : x.toK ≠ y.toK :=
  fun h ↦ hxy (SurroundingPolyPoint.ext (by
    simpa only [SurroundingPolyPoint.toK_val] using congrArg Subtype.val h))

theorem toK_mem_P (x : SurroundingPolyPoint S W) : x.toK.1 ∈ S.P := by
  rw [SurroundingPolyPoint.toK_val]; exact x.mem

/-- Additivity of the surrounding-polygon metric along `(X, ρ)`-geodesic segments in `P`
(Subsection 4.1 / Eq. (12) of `arXiv:2311.05968`). -/
theorem surroundingDist_add_of_mem_geoSeg {x y z : SurroundingPolyPoint S W}
    (hz : z.val ∈ S.geoSeg x.val y.val) :
    dist x z + dist z y = dist x y := by
  have hz' : z.toK.1 ∈ S.geoSeg x.toK.1 y.toK.1 := by
    simpa only [SurroundingPolyPoint.toK_val] using hz
  rw [dist_surroundingPolyPoint_eq, dist_surroundingPolyPoint_eq, dist_surroundingPolyPoint_eq,
    surroundingDist_def, surroundingDist_def, surroundingDist_def,
    ← (summable_surroundingDistTerm x z).tsum_add (summable_surroundingDistTerm z y)]
  refine tsum_congr fun k ↦ ?_
  rw [← mul_add, S.geoThetaPseudoDist_add_of_mem_geoSeg (W.theta k)
    (toK_mem_P x) (toK_mem_P y) hz']

/-- Strict triangle inequality for any point `z ∉ [x, y]` in `SurroundingPolyPoint S W`. -/
theorem surroundingDist_lt_add_of_not_mem_geoSeg {x y z : SurroundingPolyPoint S W}
    (hz : z.val ∉ S.geoSeg x.val y.val) :
    dist x y < dist x z + dist z y := by
  have := S.isStraight
  by_cases hxy : x = y
  · subst hxy
    have hzx : z ≠ x := fun h ↦ by
      rw [h] at hz; exact hz (S.left_mem_geoSeg x.val x.val)
    rw [dist_self]
    exact add_pos (dist_pos.mpr hzx.symm) (dist_pos.mpr hzx)
  · have hxy' : x.toK ≠ y.toK := toK_ne hxy
    set l := S.lineThrough hxy'
    have hspec := S.lineThrough_spec hxy'
    simp only [SurroundingPolyPoint.toK_val] at hspec
    set c := S.curveThrough hxy'
    by_cases hzc : z.val ∈ range l
    · obtain ⟨t, ht⟩ := hzc
      set d₀ := dist x.val y.val
      have hd₀ : 0 < d₀ := dist_pos.mpr (fun h ↦ hxy (SurroundingPolyPoint.ext h))
      have ht_not : t ∉ Icc 0 d₀ := by
        rintro ⟨ht0, htd⟩
        apply hz
        rw [S.mem_geoSeg_iff, ← ht, ← hspec.2.1, ← hspec.2.2,
          Metric.isIsometricLine_iff.mp hspec.1 0 t,
          Metric.isIsometricLine_iff.mp hspec.1 t d₀,
          Metric.isIsometricLine_iff.mp hspec.1 0 d₀,
          show (0 : ℝ) - t = -t by ring, abs_neg, abs_of_nonneg ht0,
          show t - d₀ = -(d₀ - t) by ring, abs_neg, abs_of_nonneg (by linarith),
          show (0 : ℝ) - d₀ = -d₀ by ring, abs_neg, abs_of_nonneg hd₀.le]
        ring
      rw [mem_Icc, not_and_or, not_le, not_le] at ht_not
      rcases ht_not with ht0 | htd
      · have hx_seg : x.val ∈ S.geoSeg z.val y.val := by
          rw [S.mem_geoSeg_iff, ← ht, ← hspec.2.1, ← hspec.2.2,
            Metric.isIsometricLine_iff.mp hspec.1 t 0,
            Metric.isIsometricLine_iff.mp hspec.1 0 d₀,
            Metric.isIsometricLine_iff.mp hspec.1 t d₀,
            sub_zero, abs_of_neg ht0, zero_sub, abs_neg, abs_of_nonneg hd₀.le,
            abs_of_neg (by linarith)]
          ring
        have hadd := surroundingDist_add_of_mem_geoSeg (x := z) (y := y) (z := x) hx_seg
        have hzx : z ≠ x := fun h ↦ by rw [h] at hz; exact hz (S.left_mem_geoSeg x.val y.val)
        rw [dist_comm z x] at hadd
        linarith [dist_pos.mpr hzx.symm]
      · have hy_seg : y.val ∈ S.geoSeg x.val z.val := by
          rw [S.mem_geoSeg_iff, ← ht, ← hspec.2.1, ← hspec.2.2,
            Metric.isIsometricLine_iff.mp hspec.1 0 d₀,
            Metric.isIsometricLine_iff.mp hspec.1 d₀ t,
            Metric.isIsometricLine_iff.mp hspec.1 0 t,
            zero_sub, abs_neg, abs_of_nonneg hd₀.le, abs_of_neg (by linarith),
            zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          ring
        have hadd := surroundingDist_add_of_mem_geoSeg (x := x) (y := z) (z := y) hy_seg
        have hyz : y ≠ z := fun h ↦ by rw [← h] at hz; exact hz (S.right_mem_geoSeg x.val y.val)
        rw [dist_comm y z] at hadd
        linarith [dist_pos.mpr hyz.symm]
    · have hxz : x ≠ z := fun h ↦ hzc ⟨0, by rw [← h]; exact hspec.2.1⟩
      have hxz' : x.toK ≠ z.toK := toK_ne hxz
      let θ : S.boundary.BoundaryPt := S.boundary.toCircle.symm c.startPt
      have hθ_circ : S.boundary.toCircle θ = c.startPt :=
        S.boundary.toCircle.apply_symm_apply c.startPt
      have hxy0 : S.geoThetaPseudoDist θ x.toK y.toK = 0 :=
        (S.geoThetaPseudoDist_eq_zero_iff_eq_or_mem_endpoints θ
          (toK_mem_P x) (toK_mem_P y)).mpr
          (Or.inr ⟨hxy', hθ_circ.symm ▸ c.startPt_mem_endpoints⟩)
      have hθ_not : S.boundary.toCircle θ ∉ (S.curveThrough hxz').endpoints := by
        intro hmem
        have hθ_on_l : θ.1 ∈ range l :=
          (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxy')
            (S.lineThrough_hne_K hxy') θ).mp
            (by rw [← S.curveThrough_eq hxy', hθ_circ]; exact c.startPt_mem_endpoints)
        have hθ_on_xz : θ.1 ∈ range (S.lineThrough hxz') :=
          (S.endpoints_curveOfLine (S.lineThrough_isIsometricLine hxz')
            (S.lineThrough_hne_K hxz') θ).mp (by rwa [← S.curveThrough_eq hxz'])
        have hspec_xz := S.lineThrough_spec hxz'
        simp only [SurroundingPolyPoint.toK_val] at hspec_xz
        have hne_range : range l ≠ range (S.lineThrough hxz') := fun hr ↦
          hzc (hr ▸ ⟨dist x.val z.val, hspec_xz.2.2⟩)
        have hne_xθ : x.val ≠ θ.1 :=
          SurroundingPolyPoint.toK_val x ▸ S.mem_K_ne_mem_frontier_K x.toK.2 θ.2
        exact hne_xθ (S.inter_subsingleton_of_isIsometricLine_ne hspec.1
          (S.lineThrough_isIsometricLine hxz') hne_range
          ⟨⟨0, hspec.2.1⟩, ⟨0, hspec_xz.2.1⟩⟩ ⟨hθ_on_l, hθ_on_xz⟩)
      have hxz_pos : 0 < S.geoThetaPseudoDist θ x.toK z.toK :=
        S.geoThetaPseudoDist_pos_of_ne_of_not_endpoint θ
          (toK_mem_P x) (toK_mem_P z) hxz' hθ_not
      let g : S.boundary.BoundaryPt → ℝ := fun η ↦
        S.geoThetaPseudoDist η x.toK z.toK +
          S.geoThetaPseudoDist η z.toK y.toK -
          S.geoThetaPseudoDist η x.toK y.toK
      have hcont_pair : ∀ a b : SurroundingPolyPoint S W,
          Continuous (fun η : S.boundary.BoundaryPt ↦ S.geoThetaPseudoDist η a.toK b.toK) := by
        intro a b
        have hcomp : Continuous (fun η : S.boundary.BoundaryPt ↦
            S.geoThetaPseudoDist η ⟨a.toCarrier.1, S.P_subset_K a.toCarrier.2⟩
              ⟨b.toCarrier.1, S.P_subset_K b.toCarrier.2⟩) :=
          Continuous.comp
            (g := fun p : S.boundary.BoundaryPt × ↥S.P × ↥S.P ↦
              S.geoThetaPseudoDist p.1 ⟨p.2.1.1, S.P_subset_K p.2.1.2⟩
                ⟨p.2.2.1, S.P_subset_K p.2.2.2⟩)
            (f := fun η : S.boundary.BoundaryPt ↦ (η, a.toCarrier, b.toCarrier))
            S.continuous_geoThetaPseudoDist
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        have ha : (⟨a.toCarrier.1, S.P_subset_K a.toCarrier.2⟩ : ↥S.K) = a.toK :=
          Subtype.ext (by simp)
        have hb : (⟨b.toCarrier.1, S.P_subset_K b.toCarrier.2⟩ : ↥S.K) = b.toK :=
          Subtype.ext (by simp)
        exact hcomp.congr fun η ↦ by rw [ha, hb]
      have hg_cont : Continuous g :=
        ((hcont_pair x z).add (hcont_pair z y)).sub (hcont_pair x y)
      have hg0 : 0 < g θ := by
        dsimp only [g]
        linarith [S.geoThetaPseudoDist_nonneg θ z.toK y.toK]
      obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open (isOpen_lt continuous_const hg_cont) ⟨θ, hg0⟩
      have hlt_k : W.weight k * S.geoThetaPseudoDist (W.theta k) x.toK y.toK <
          W.weight k * S.geoThetaPseudoDist (W.theta k) x.toK z.toK +
            W.weight k * S.geoThetaPseudoDist (W.theta k) z.toK y.toK := by
        have hk' : 0 < g (W.theta k) := hk
        dsimp only [g] at hk'
        rw [← mul_add]
        exact mul_lt_mul_of_pos_left (by linarith) (W.weight_pos k)
      rw [dist_surroundingPolyPoint_eq, dist_surroundingPolyPoint_eq, dist_surroundingPolyPoint_eq,
        surroundingDist_def, surroundingDist_def, surroundingDist_def,
        ← (summable_surroundingDistTerm x z).tsum_add (summable_surroundingDistTerm z y)]
      refine (summable_surroundingDistTerm x y).tsum_lt_tsum (fun j ↦ ?_) hlt_k
        ((summable_surroundingDistTerm x z).add (summable_surroundingDistTerm z y))
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (S.geoThetaPseudoDist_triangle (W.theta j) x.toK y.toK z.toK)
        (W.weight_pos j).le

/-- Metric betweenness in `SurroundingPolyPoint S W` holds iff `z ∈ [x, y]`. -/
theorem surroundingDist_add_eq_iff_mem_geoSeg {x y z : SurroundingPolyPoint S W} :
    dist x z + dist z y = dist x y ↔ z.val ∈ S.geoSeg x.val y.val := by
  refine ⟨fun h ↦ ?_, surroundingDist_add_of_mem_geoSeg⟩
  by_contra hnot
  linarith [surroundingDist_lt_add_of_not_mem_geoSeg hnot]

private lemma eq_of_mem_isIsometricLine_of_dist_eq {l : ℝ → X} (hl : Metric.IsIsometricLine l)
    {x p₁ p₂ : SurroundingPolyPoint S W} {u_x u₁ u₂ : ℝ}
    (hx : l u_x = x.val) (h1 : l u₁ = p₁.val) (h2 : l u₂ = p₂.val)
    (hside : (u_x ≤ u₁ ∧ u_x ≤ u₂) ∨ (u₁ ≤ u_x ∧ u₂ ≤ u_x))
    (hdist : dist x p₁ = dist x p₂) : p₁ = p₂ := by
  have hbetween : ∀ {a b : SurroundingPolyPoint S W} {ua ub : ℝ},
      l ua = a.val → l ub = b.val →
      ((u_x ≤ ua ∧ ua ≤ ub) ∨ (ub ≤ ua ∧ ua ≤ u_x)) →
      dist x a = dist x b → a = b := by
    intro a b ua ub ha hb hord heq
    have hseg : a.val ∈ S.geoSeg x.val b.val := by
      rw [S.mem_geoSeg_iff, ← hx, ← ha, ← hb,
        Metric.isIsometricLine_iff.mp hl u_x ua,
        Metric.isIsometricLine_iff.mp hl ua ub,
        Metric.isIsometricLine_iff.mp hl u_x ub]
      rcases hord with ⟨hxa, hab⟩ | ⟨hba, hax⟩
      · rw [show u_x - ua = -(ua - u_x) by ring, abs_neg, abs_of_nonneg (by linarith),
          show ua - ub = -(ub - ua) by ring, abs_neg, abs_of_nonneg (by linarith),
          show u_x - ub = -(ub - u_x) by ring, abs_neg, abs_of_nonneg (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
    have hadd := surroundingDist_add_of_mem_geoSeg (x := x) (y := b) (z := a) hseg
    have h0 : dist a b = 0 := by linarith
    exact dist_eq_zero.mp h0
  rcases hside with ⟨hx1, hx2⟩ | ⟨h1x, h2x⟩
  · rcases le_total u₁ u₂ with h12 | h21
    · exact hbetween h1 h2 (Or.inl ⟨hx1, h12⟩) hdist
    · exact (hbetween h2 h1 (Or.inl ⟨hx2, h21⟩) hdist.symm).symm
  · rcases le_total u₁ u₂ with h12 | h21
    · exact (hbetween h2 h1 (Or.inr ⟨h12, h2x⟩) hdist.symm).symm
    · exact hbetween h1 h2 (Or.inr ⟨h21, h1x⟩) hdist

end Additivity

/-! ### 2. Geodesic Segments and Unique Geodesicity (`Theorem 8`) -/

section GeodesicSegments

variable {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
  {W : SurroundingWeightedBoundarySet S}

private noncomputable def surroundingPathOfNe {x y : SurroundingPolyPoint S W} (hxy : x ≠ y) :
    Path x y :=
  let hxy' : x.toK ≠ y.toK := toK_ne hxy
  let line := S.lineThrough hxy'
  have hspec := S.lineThrough_spec hxy'
  let d₀ := dist x.val y.val
  have hmem : ∀ u : I, line ((u : ℝ) * d₀) ∈ S.P := by
    intro u
    have hseg : TauCeti.IsGeodesicSegment (fun s : ℝ ↦ line (s * d₀)) x.val y.val := by
      refine ⟨by simpa using hspec.2.1, by simpa [d₀] using hspec.2.2, fun s₁ _ s₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact (Metric.isGeodesicallyConvex_iff.mp S.isConvex_P) hseg x.mem y.mem (u : ℝ) u.2
  { toFun := fun u ↦ ⟨line ((u : ℝ) * d₀), hmem u⟩
    continuous_toFun := by
      have hX_cont : Continuous (fun u : I ↦ line ((u : ℝ) * d₀)) :=
        (isIsometricLine_continuous hspec.1).comp
          (continuous_subtype_val.mul continuous_const)
      have hP_cont : Continuous (fun u : I ↦ (⟨line ((u : ℝ) * d₀), hmem u⟩ : ↥S.P)) :=
        hX_cont.subtype_mk _
      exact ((surroundingPolyPointHomeomorph S W).symm.continuous.comp hP_cont).congr fun u ↦
        surroundingPolyPointHomeomorph_symm_apply S W _
    source' := SurroundingPolyPoint.ext (by
      simpa only [Set.Icc.coe_zero, zero_mul, SurroundingPolyPoint.toK_val] using hspec.2.1)
    target' := SurroundingPolyPoint.ext (by
      simpa only [Set.Icc.coe_one, one_mul, d₀, SurroundingPolyPoint.toK_val] using hspec.2.2) }

private lemma surroundingPathOfNe_val {x y : SurroundingPolyPoint S W} (hxy : x ≠ y) (u : I) :
    (surroundingPathOfNe hxy u).val =
      S.lineThrough (toK_ne hxy) ((u : ℝ) * dist x.val y.val) :=
  rfl

private lemma surroundingPathOfNe_mem_geoSeg_of_le {x y : SurroundingPolyPoint S W} (hxy : x ≠ y)
    {u₁ u₂ u₃ : I} (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃) :
    (surroundingPathOfNe hxy u₂).val ∈
      S.geoSeg (surroundingPathOfNe hxy u₁).val (surroundingPathOfNe hxy u₃).val := by
  have hspec := S.lineThrough_spec (toK_ne hxy)
  set d₀ := dist x.val y.val
  have hd₀ : 0 ≤ d₀ := dist_nonneg
  rw [S.mem_geoSeg_iff, surroundingPathOfNe_val, surroundingPathOfNe_val, surroundingPathOfNe_val,
    Metric.isIsometricLine_iff.mp hspec.1 ((u₁ : ℝ) * d₀) ((u₂ : ℝ) * d₀),
    Metric.isIsometricLine_iff.mp hspec.1 ((u₂ : ℝ) * d₀) ((u₃ : ℝ) * d₀),
    Metric.isIsometricLine_iff.mp hspec.1 ((u₁ : ℝ) * d₀) ((u₃ : ℝ) * d₀)]
  have h12' : (u₁ : ℝ) * d₀ ≤ (u₂ : ℝ) * d₀ := mul_le_mul_of_nonneg_right h12 hd₀
  have h23' : (u₂ : ℝ) * d₀ ≤ (u₃ : ℝ) * d₀ := mul_le_mul_of_nonneg_right h23 hd₀
  rw [show (u₁ : ℝ) * d₀ - (u₂ : ℝ) * d₀ = -((u₂ : ℝ) * d₀ - (u₁ : ℝ) * d₀) by ring, abs_neg,
    abs_of_nonneg (by linarith),
    show (u₂ : ℝ) * d₀ - (u₃ : ℝ) * d₀ = -((u₃ : ℝ) * d₀ - (u₂ : ℝ) * d₀) by ring, abs_neg,
    abs_of_nonneg (by linarith),
    show (u₁ : ℝ) * d₀ - (u₃ : ℝ) * d₀ = -((u₃ : ℝ) * d₀ - (u₁ : ℝ) * d₀) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  ring

private lemma eVariationOn_surroundingPathOfNe {x y : SurroundingPolyPoint S W} (hxy : x ≠ y) :
    eVariationOn (surroundingPathOfNe hxy) univ = edist x y := by
  apply le_antisymm _ (Path.edist_le_eVariationOn (surroundingPathOfNe hxy))
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨m, ⟨u, hu, _⟩⟩
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k,
      edist (surroundingPathOfNe hxy (u (i + 1))) (surroundingPathOfNe hxy (u i)) =
      edist (surroundingPathOfNe hxy (u 0)) (surroundingPathOfNe hxy (u k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, edist_comm (surroundingPathOfNe hxy (u (k + 1))),
        edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      congr 1
      exact surroundingDist_add_of_mem_geoSeg
        (surroundingPathOfNe_mem_geoSeg_of_le hxy (hu (Nat.zero_le k)) (hu (Nat.le_succ k)))
  rw [hsum m, edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h1 := surroundingDist_add_of_mem_geoSeg
    (surroundingPathOfNe_mem_geoSeg_of_le hxy (u₁ := 0) (u₂ := u 0) (u₃ := u m)
      (u 0).2.1 (hu (Nat.zero_le m)))
  have h2 := surroundingDist_add_of_mem_geoSeg
    (surroundingPathOfNe_mem_geoSeg_of_le hxy (u₁ := 0) (u₂ := u m) (u₃ := 1)
      (u m).2.1 (u m).2.2)
  rw [(surroundingPathOfNe hxy).source] at h1 h2
  rw [(surroundingPathOfNe hxy).target] at h2
  linarith [dist_nonneg (x := x) (y := surroundingPathOfNe hxy (u 0)),
    dist_nonneg (x := surroundingPathOfNe hxy (u m)) (y := y)]

private lemma boundedVariationOn_surroundingPathOfNe {x y : SurroundingPolyPoint S W}
    (hxy : x ≠ y) :
    BoundedVariationOn (surroundingPathOfNe hxy) univ := by
  rw [BoundedVariationOn, eVariationOn_surroundingPathOfNe]
  exact edist_ne_top x y

private lemma range_val_surroundingPathOfNe {x y : SurroundingPolyPoint S W} (hxy : x ≠ y) :
    SurroundingPolyPoint.val '' range (surroundingPathOfNe hxy) = S.geoSeg x.val y.val := by
  have hxy' : x.toK ≠ y.toK := toK_ne hxy
  have hspec := S.lineThrough_spec hxy'
  simp only [SurroundingPolyPoint.toK_val] at hspec
  set d₀ := dist x.val y.val
  have hseg : TauCeti.IsGeodesicSegment (fun s : ℝ ↦ S.lineThrough hxy' (s * d₀)) x.val y.val := by
    refine ⟨by simpa using hspec.2.1, by simpa [d₀] using hspec.2.2, fun s₁ _ s₂ _ ↦ ?_⟩
    rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  ext z
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    have hd1 : dist x.val (S.lineThrough hxy' ((u : ℝ) * d₀)) = |0 - (u : ℝ) * d₀| := by
      calc dist x.val (S.lineThrough hxy' ((u : ℝ) * d₀))
          = dist (S.lineThrough hxy' 0) (S.lineThrough hxy' ((u : ℝ) * d₀)) := by rw [hspec.2.1]
        _ = |0 - (u : ℝ) * d₀| := Metric.isIsometricLine_iff.mp hspec.1 0 ((u : ℝ) * d₀)
    have hd2 : dist (S.lineThrough hxy' ((u : ℝ) * d₀)) y.val = |(u : ℝ) * d₀ - d₀| := by
      calc dist (S.lineThrough hxy' ((u : ℝ) * d₀)) y.val
          = dist (S.lineThrough hxy' ((u : ℝ) * d₀)) (S.lineThrough hxy' d₀) := by rw [hspec.2.2]
        _ = |(u : ℝ) * d₀ - d₀| := Metric.isIsometricLine_iff.mp hspec.1 ((u : ℝ) * d₀) d₀
    have hd3 : dist x.val y.val = |0 - d₀| := by
      calc dist x.val y.val = dist (S.lineThrough hxy' 0) (S.lineThrough hxy' d₀) := by
            rw [hspec.2.1, hspec.2.2]
        _ = |0 - d₀| := Metric.isIsometricLine_iff.mp hspec.1 0 d₀
    rw [S.mem_geoSeg_iff, surroundingPathOfNe_val, hd1, hd2, hd3]
    have hd₀ : 0 ≤ d₀ := dist_nonneg
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg u.2.1 hd₀),
      show (u : ℝ) * d₀ - d₀ = -((1 - (u : ℝ)) * d₀) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith [u.2.2]), abs_of_nonneg hd₀, zero_sub, abs_neg, abs_of_nonneg hd₀]
    ring
  · intro hz
    obtain ⟨u, hu, rfl⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hz hseg
    exact ⟨surroundingPathOfNe hxy ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, surroundingPathOfNe_val hxy ⟨u, hu⟩⟩

/-- The constant-speed geodesic segment in `SurroundingPolyPoint S W` tracing the `(X, ρ)`
geodesic segment `S.geoSeg x.val y.val` via `Path.constantSpeed` (`Theorem 8`, Subsection 4.1). -/
noncomputable def surroundingSegment (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) (x y : SurroundingPolyPoint S W) :
    ℝ → SurroundingPolyPoint S W := by
  classical
  exact if hxy : x = y then fun _ ↦ x else
    IccExtend zero_le_one ((surroundingPathOfNe hxy).constantSpeed
      (boundedVariationOn_surroundingPathOfNe hxy))

/-- `surroundingSegment S W x y` is a geodesic segment from `x` to `y` in `SurroundingPolyPoint`. -/
theorem isGeodesicSegment_surroundingSegment (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) (x y : SurroundingPolyPoint S W) :
    TauCeti.IsGeodesicSegment (surroundingSegment S W x y) x y := by
  classical
  unfold surroundingSegment
  split_ifs with hxy
  · subst hxy
    exact ⟨rfl, rfl, fun _ _ _ _ ↦ by simp⟩
  · have hmem := (Path.constantSpeed_mem_geodesicPaths_iff (surroundingPathOfNe hxy)
      (boundedVariationOn_surroundingPathOfNe hxy)).mpr (eVariationOn_surroundingPathOfNe hxy)
    have hgeo := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.mp hmem
    simpa only [ContinuousMap.coe_ofClass, Path.source, Path.target] using hgeo

/-- The image of `surroundingSegment S W x y` on `[0, 1]` equals `S.geoSeg x.val y.val`. -/
theorem range_surroundingSegment_eq_geoSeg (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) (x y : SurroundingPolyPoint S W) :
    (fun t ↦ (surroundingSegment S W x y t).val) '' Icc 0 1 = S.geoSeg x.val y.val := by
  classical
  unfold surroundingSegment
  split_ifs with hxy
  · subst hxy
    ext z
    simp only [mem_image, mem_Icc, S.mem_geoSeg_iff, dist_self]
    constructor
    · rintro ⟨_, _, rfl⟩; simp
    · intro hz
      have hxz : dist x.val z = 0 := by
        rw [dist_comm z x.val] at hz
        linarith [dist_nonneg (x := x.val) (y := z)]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, dist_eq_zero.mp hxz⟩
  · have hrange : (fun t ↦ (IccExtend zero_le_one ((surroundingPathOfNe hxy).constantSpeed
        (boundedVariationOn_surroundingPathOfNe hxy)) t).val) '' Icc 0 1 =
        SurroundingPolyPoint.val '' range ((surroundingPathOfNe hxy).constantSpeed
          (boundedVariationOn_surroundingPathOfNe hxy)) := by
      ext z
      simp only [mem_image, mem_Icc, mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, by rw [Set.IccExtend_of_mem (h := zero_le_one) _ ht]⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t.1, t.2, by rw [Set.IccExtend_of_mem (h := zero_le_one) _ t.2]⟩
    rw [hrange, Path.range_constantSpeed, range_val_surroundingPathOfNe hxy]

/-- Subsection 4.1 (`Theorem 8`): `(SurroundingPolyPoint S W, d)` is uniquely geodesic (`G1`). -/
instance instIsUniquelyGeodesicSpaceSurroundingPolyPoint :
    Metric.IsUniquelyGeodesicSpace (SurroundingPolyPoint S W) where
  exists_isGeodesicSegment x y :=
    ⟨surroundingSegment S W x y, isGeodesicSegment_surroundingSegment S W x y⟩
  unique_geodesic {x y γ₁ γ₂} hγ₁ hγ₂ t ht := by
    by_cases hxy : x = y
    · subst hxy
      have h1 : dist x (γ₁ t) = 0 := by rw [hγ₁.dist_source_apply ht, dist_self, mul_zero]
      have h2 : dist x (γ₂ t) = 0 := by rw [hγ₂.dist_source_apply ht, dist_self, mul_zero]
      exact (dist_eq_zero.mp h1).symm.trans (dist_eq_zero.mp h2)
    · have hxy' : x.toK ≠ y.toK := toK_ne hxy
      set line := S.lineThrough hxy'
      have hspec := S.lineThrough_spec hxy'
      simp only [SurroundingPolyPoint.toK_val] at hspec
      set d₀ := dist x.val y.val
      have hd₀ : 0 < d₀ := dist_pos.mpr (fun h ↦ hxy (SurroundingPolyPoint.ext h))
      have hseg : TauCeti.IsGeodesicSegment (fun s : ℝ ↦ line (s * d₀)) x.val y.val := by
        refine ⟨by simpa using hspec.2.1, by simpa [d₀] using hspec.2.2, fun s₁ _ s₂ _ ↦ ?_⟩
        rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
      have hmem₁ : (γ₁ t).val ∈ S.geoSeg x.val y.val :=
        surroundingDist_add_eq_iff_mem_geoSeg.mp (by
          rw [hγ₁.dist_source_apply ht, hγ₁.dist_apply_target ht]; ring)
      have hmem₂ : (γ₂ t).val ∈ S.geoSeg x.val y.val :=
        surroundingDist_add_eq_iff_mem_geoSeg.mp (by
          rw [hγ₂.dist_source_apply ht, hγ₂.dist_apply_target ht]; ring)
      obtain ⟨s₁, hs₁, hv₁⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hmem₁ hseg
      obtain ⟨s₂, hs₂, hv₂⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hmem₂ hseg
      have hdist_eq : dist x (γ₁ t) = dist x (γ₂ t) := by
        rw [hγ₁.dist_source_apply ht, hγ₂.dist_source_apply ht]
      exact eq_of_mem_isIsometricLine_of_dist_eq hspec.1 hspec.2.1 hv₁ hv₂
        (Or.inl ⟨mul_nonneg hs₁.1 hd₀.le, mul_nonneg hs₂.1 hd₀.le⟩) hdist_eq

theorem isGeodesicSpace_surroundingPolyPoint (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) :
    TauCeti.IsGeodesicSpace (SurroundingPolyPoint S W) :=
  (@instIsUniquelyGeodesicSpaceSurroundingPolyPoint _ _ S W).toIsGeodesicSpace

theorem isUniquelyGeodesicSpace_surroundingPolyPoint (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) :
    Metric.IsUniquelyGeodesicSpace (SurroundingPolyPoint S W) :=
  inferInstanceAs (Metric.IsUniquelyGeodesicSpace (SurroundingPolyPoint S W))

/-- Every `d`-geodesic segment from `x` to `y` in `P` traces `S.geoSeg x.val y.val`. -/
theorem range_isGeodesicSegment_surroundingPolyPoint_eq_geoSeg {x y : SurroundingPolyPoint S W}
    {γ : ℝ → SurroundingPolyPoint S W} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    (fun t ↦ (γ t).val) '' Icc 0 1 = S.geoSeg x.val y.val := by
  have heq : EqOn γ (surroundingSegment S W x y) (Icc 0 1) := fun t ht ↦
    Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ
      (isGeodesicSegment_surroundingSegment S W x y) t ht
  rw [show (fun t ↦ (γ t).val) '' Icc 0 1 =
      (fun t ↦ (surroundingSegment S W x y t).val) '' Icc 0 1 from
    image_congr fun t ht ↦ congrArg SurroundingPolyPoint.val (heq ht)]
  exact range_surroundingSegment_eq_geoSeg S W x y

end GeodesicSegments

/-! ### 3. Boundary Divergence, Rays, Lines, Straightness, and Completeness -/

section BoundaryAndCompleteness

variable {X : Type*} [MetricSpace X] {S : SurroundingPolygonData X}
  {W : SurroundingWeightedBoundarySet S}

private lemma tendsto_surroundingDist_atTop_of_tendsto_frontier_filter {ι : Type*} {l : Filter ι}
    {y : ι → SurroundingPolyPoint S W} {v : X} (hv : v ∈ frontier S.P)
    (hy : Tendsto (fun m ↦ (y m).val) l (𝓝 v)) (x : SurroundingPolyPoint S W) :
    Tendsto (fun m ↦ dist x (y m)) l atTop := by
  rw [S.frontier_P_eq, mem_iUnion] at hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨k, hk⟩ := (W.side_endpoints_mem i).1
  have hv_side : v ∈ S.sideSeg i := by rw [S.sideSeg_eq i, S.mem_geoSeg_iff]; exact hi
  have htop : Tendsto (fun m ↦ S.geoThetaPseudoDist (W.theta k) x.toK (y m).toK) l atTop := by
    refine S.tendsto_geoThetaPseudoDist_atTop_of_tendsto_sideSeg i ?_ (toK_mem_P x) hv_side
      (fun m ↦ toK_mem_P (y m)) (by simpa only [SurroundingPolyPoint.toK_val] using hy)
    rw [hk, S.boundary.toCircle.apply_symm_apply]
    exact (S.sideCurve i).startPt_mem_endpoints
  exact tendsto_atTop_mono
    (fun m ↦ weight_mul_geoThetaPseudoDist_le_surroundingDist k x (y m))
    (Filter.Tendsto.const_mul_atTop (W.weight_pos k) htop)

/-- `Lemma 9` (first part) for the surrounding-polygon metric: for `x ∈ P`, `v ∈ ∂P`, and any
sequence `y_n ∈ P` converging in `(X, ρ)` to `v`, `d(x, y_n) → +∞`. -/
theorem tendsto_surroundingDist_atTop_of_tendsto_frontier {y : ℕ → SurroundingPolyPoint S W}
    {v : X} (hv : v ∈ frontier S.P) (hy : Tendsto (fun n ↦ (y n).val) atTop (𝓝 v))
    (x : SurroundingPolyPoint S W) :
    Tendsto (fun n ↦ dist x (y n)) atTop atTop :=
  tendsto_surroundingDist_atTop_of_tendsto_frontier_filter hv hy x

private lemma exists_interval_of_isIsometricLine_P (S : SurroundingPolygonData X)
    {line : ℝ → X} (hl : Metric.IsIsometricLine line) (hne : (range line ∩ S.P).Nonempty) :
    ∃ a b : ℝ, a < b ∧ line ⁻¹' S.P = Ioo a b ∧
      line a ∈ frontier S.P ∧ line b ∈ frontier S.P := by
  have := S.isStraight
  have := S.properSpace
  have hne_K : (range line ∩ S.K).Nonempty :=
    ⟨hne.choose, hne.choose_spec.1, S.P_subset_K hne.choose_spec.2⟩
  obtain ⟨aK, bK, _, hK_eq, _, _, _⟩ := S.exists_interval_of_isIsometricLine hl hne_K
  let A : Set ℝ := line ⁻¹' S.P
  have hA_ne : A.Nonempty := by
    obtain ⟨p, ⟨t, rfl⟩, hp⟩ := hne
    exact ⟨t, hp⟩
  have hA_sub_K : A ⊆ Ioo aK bK := by
    intro t ht
    rw [← hK_eq]
    exact S.P_subset_K ht
  have hA_bddBelow : BddBelow A := ⟨aK, fun _ ht ↦ (hA_sub_K ht).1.le⟩
  have hA_bddAbove : BddAbove A := ⟨bK, fun _ ht ↦ (hA_sub_K ht).2.le⟩
  have hA_open : IsOpen A :=
    S.isOpen_P.preimage (isIsometricLine_continuous hl)
  have hA_ord : OrdConnected A := by
    rw [ordConnected_iff]
    intro s hs t ht hst u hu
    by_cases heq : s = t
    · subst heq
      have hus : u = s := le_antisymm hu.2 hu.1
      rwa [hus]
    · have hseg : TauCeti.IsGeodesicSegment
          (fun w : ℝ ↦ line (s + w * (t - s))) (line s) (line t) := by
        refine ⟨by simp, by simp, fun w₁ _ w₂ _ ↦ ?_⟩
        rw [Metric.isIsometricLine_iff.mp hl, show s + w₁ * (t - s) - (s + w₂ * (t - s)) =
          (w₁ - w₂) * (t - s) by ring, abs_mul, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hst heq)),
          Metric.isIsometricLine_iff.mp hl,
          show s - t = -(t - s) by ring, abs_neg, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hst heq))]
      have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hst heq)
      let w := (u - s) / (t - s)
      have hw : w ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hts.le, (div_le_one hts).mpr (by linarith [hu.2])⟩
      have hval : line (s + w * (t - s)) = line u := by
        congr 1; dsimp only [w]; field_simp [hts.ne']; ring
      have hm := (Metric.isGeodesicallyConvex_iff.mp S.isConvex_P) hseg hs ht w hw
      rwa [hval] at hm
  set a := sInf A
  set b := sSup A
  have ⟨t₀, ht₀⟩ := hA_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA_open t₀ ht₀
  have ha_lt_t₀ : a < t₀ := by
    have hmem : t₀ - δ / 2 ∈ A := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t₀ - δ / 2 - t₀ = -(δ / 2) by ring,
        abs_neg, abs_of_pos (by linarith)]
      linarith)
    exact lt_of_le_of_lt (csInf_le hA_bddBelow hmem) (by linarith)
  have ht₀_lt_b : t₀ < b := by
    have hmem : t₀ + δ / 2 ∈ A := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t₀ + δ / 2 - t₀ = δ / 2 by ring,
        abs_of_pos (by linarith)]
      linarith)
    exact lt_of_lt_of_le (by linarith) (le_csSup hA_bddAbove hmem)
  have hab : a < b := lt_trans ha_lt_t₀ ht₀_lt_b
  have hA_eq : A = Ioo a b := by
    ext u
    constructor
    · intro hu
      obtain ⟨ε, hε, hball_u⟩ := Metric.isOpen_iff.mp hA_open u hu
      have h1 : u - ε / 2 ∈ A := hball_u (by
        rw [Metric.mem_ball, Real.dist_eq, show u - ε / 2 - u = -(ε / 2) by ring,
          abs_neg, abs_of_pos (by linarith)]
        linarith)
      have h2 : u + ε / 2 ∈ A := hball_u (by
        rw [Metric.mem_ball, Real.dist_eq, show u + ε / 2 - u = ε / 2 by ring,
          abs_of_pos (by linarith)]
        linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hA_bddBelow h1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hA_bddAbove h2)⟩
    · rintro ⟨hau, hub⟩
      obtain ⟨s, hs, hsa⟩ := exists_lt_of_csInf_lt hA_ne hau
      obtain ⟨t, ht, hbt⟩ := exists_lt_of_lt_csSup hA_ne hub
      exact hA_ord.out hs ht ⟨hsa.le, hbt.le⟩
  have hl_cont : Continuous line := isIsometricLine_continuous hl
  have ha_fr : line a ∈ frontier S.P := by
    have ha_cl : line a ∈ closure S.P := by
      rw [mem_closure_iff]
      intro U hU haU
      obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp
        (hU.preimage hl_cont) a (by simpa using haU)
      set η := min ((b - a) / 2) (r / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      have haη : a + η ∈ Ioo a b := ⟨by linarith, by linarith [min_le_left ((b - a) / 2) (r / 2)]⟩
      have har : a + η ∈ line ⁻¹' U := hball_r (by
        rw [Metric.mem_ball, Real.dist_eq, show a + η - a = η by ring, abs_of_pos hη]
        linarith [min_le_right ((b - a) / 2) (r / 2)])
      exact ⟨line (a + η), har, hA_eq.symm.subset haη⟩
    have ha_not : line a ∉ S.P := fun h ↦ by
      have ha_mem : a ∈ Ioo a b := hA_eq ▸ h
      exact ha_mem.1.ne rfl
    rw [frontier, S.isOpen_P.interior_eq]
    exact ⟨ha_cl, ha_not⟩
  have hb_fr : line b ∈ frontier S.P := by
    have hb_cl : line b ∈ closure S.P := by
      rw [mem_closure_iff]
      intro U hU hbU
      obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp
        (hU.preimage hl_cont) b (by simpa using hbU)
      set η := min ((b - a) / 2) (r / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hbη : b - η ∈ Ioo a b := ⟨by linarith [min_le_left ((b - a) / 2) (r / 2)], by linarith⟩
      have hbr : b - η ∈ line ⁻¹' U := hball_r (by
        rw [Metric.mem_ball, Real.dist_eq, show b - η - b = -η by ring, abs_neg, abs_of_pos hη]
        linarith [min_le_right ((b - a) / 2) (r / 2)])
      exact ⟨line (b - η), hbr, hA_eq.symm.subset hbη⟩
    have hb_not : line b ∉ S.P := fun h ↦ by
      have hb_mem : b ∈ Ioo a b := hA_eq ▸ h
      exact hb_mem.2.ne rfl
    rw [frontier, S.isOpen_P.interior_eq]
    exact ⟨hb_cl, hb_not⟩
  exact ⟨a, b, hab, hA_eq, ha_fr, hb_fr⟩

private lemma exists_isIsometricLine_on_isIsometricLine {line : ℝ → X}
    (hl : Metric.IsIsometricLine line) {a b u₀ : ℝ} (hab : a < b)
    (ha : line a ∈ frontier S.P) (hb : line b ∈ frontier S.P) (hpre : line ⁻¹' S.P = Ioo a b)
    (hu₀ : u₀ ∈ Ioo a b) :
    ∃ γ : ℝ → SurroundingPolyPoint S W,
      Metric.IsIsometricLine γ ∧
      (γ 0).val = line u₀ ∧
      (fun s ↦ (γ s).val) '' univ = range line ∩ S.P ∧
      (fun s ↦ (γ s).val) '' Ici 0 = line '' Ico u₀ b ∧
      Tendsto (fun s ↦ (γ s).val) atBot (𝓝 (line a)) ∧
      Tendsto (fun s ↦ (γ s).val) atTop (𝓝 (line b)) ∧
      ∀ u ∈ Ioo a b, ∃ s : ℝ, (γ s).val = line u ∧ (u₀ ≤ u → s = dist (γ 0) (γ s)) := by
  have hmem_of_ioo : ∀ {u : ℝ}, u ∈ Ioo a b → line u ∈ S.P := fun {u} hu ↦ by
    change u ∈ line ⁻¹' S.P; rwa [hpre]
  let q : Ioo a b → SurroundingPolyPoint S W := fun u ↦ ⟨line u.1, hmem_of_ioo u.2⟩
  have hl_cont : Continuous line := isIsometricLine_continuous hl
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun u : Ioo a b ↦ (⟨line u.1, hmem_of_ioo u.2⟩ : ↥S.P)) :=
      (hl_cont.comp continuous_subtype_val).subtype_mk _
    exact ((surroundingPolyPointHomeomorph S W).symm.continuous.comp h1).congr fun u ↦
      surroundingPolyPointHomeomorph_symm_apply S W _
  let u₀' : Ioo a b := ⟨u₀, hu₀⟩
  let Sfn : Ioo a b → ℝ := fun u ↦
    if u₀ ≤ u.1 then dist (q u₀') (q u) else -dist (q u₀') (q u)
  have hseg_ord : ∀ u₁ u₂ u₃ : Ioo a b, u₁.1 ≤ u₂.1 → u₂.1 ≤ u₃.1 →
      (q u₂).val ∈ S.geoSeg (q u₁).val (q u₃).val := fun u₁ u₂ u₃ h12 h23 ↦ by
    rw [S.mem_geoSeg_iff]
    change dist (line u₁.1) (line u₂.1) + dist (line u₂.1) (line u₃.1) =
      dist (line u₁.1) (line u₃.1)
    rw [Metric.isIsometricLine_iff.mp hl u₁.1 u₂.1,
      Metric.isIsometricLine_iff.mp hl u₂.1 u₃.1,
      Metric.isIsometricLine_iff.mp hl u₁.1 u₃.1,
      show u₁.1 - u₂.1 = -(u₂.1 - u₁.1) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr h12),
      show u₂.1 - u₃.1 = -(u₃.1 - u₂.1) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr h23),
      show u₁.1 - u₃.1 = -(u₃.1 - u₁.1) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (le_trans h12 h23))]
    ring
  have hS_sub : ∀ u₁ u₂ : Ioo a b, u₁.1 ≤ u₂.1 → Sfn u₂ - Sfn u₁ = dist (q u₁) (q u₂) := by
    intro u₁ u₂ h12
    dsimp only [Sfn]
    split_ifs with h2 h1 h1
    · have := surroundingDist_add_of_mem_geoSeg (hseg_ord u₀' u₁ u₂ h1 h12); linarith
    · have := surroundingDist_add_of_mem_geoSeg (hseg_ord u₁ u₀' u₂ (not_le.mp h1).le h2)
      rw [dist_comm (q u₀') (q u₁)]; linarith
    · exact (h2 (le_trans h1 h12)).elim
    · have := surroundingDist_add_of_mem_geoSeg (hseg_ord u₁ u₂ u₀' h12 (not_le.mp h2).le)
      rw [dist_comm (q u₀') (q u₁), dist_comm (q u₀') (q u₂)]; linarith
  have hS_abs : ∀ u₁ u₂ : Ioo a b, |Sfn u₁ - Sfn u₂| = dist (q u₁) (q u₂) := by
    intro u₁ u₂
    rcases le_total u₁.1 u₂.1 with h | h
    · rw [abs_sub_comm, hS_sub u₁ u₂ h, abs_of_nonneg dist_nonneg]
    · rw [hS_sub u₂ u₁ h, abs_of_nonneg dist_nonneg, dist_comm]
  have hS_cont : Continuous Sfn := by
    rw [Metric.continuous_iff]
    intro u₁ ε hε
    obtain ⟨δ, hδ, hqδ⟩ := Metric.continuous_iff.mp hq_cont u₁ ε hε
    refine ⟨δ, hδ, fun u₂ hu₂ ↦ ?_⟩
    rw [Real.dist_eq, hS_abs]
    exact hqδ u₂ hu₂
  have hS_strict : StrictMono Sfn := by
    intro u₁ u₂ hlt
    have hlt' : u₁.1 < u₂.1 := hlt
    have hne : q u₁ ≠ q u₂ := fun heq ↦
      hlt'.ne (isIsometricLine_injective hl (congrArg SurroundingPolyPoint.val heq))
    linarith [hS_sub u₁ u₂ hlt'.le, dist_pos.mpr hne]
  have hS_surj : Function.Surjective Sfn := by
    have hval_tend_b : Tendsto (fun u : Ioo a b ↦ (q u).val)
        (comap Subtype.val (𝓝[<] b)) (𝓝 (line b)) :=
      ((hl_cont.continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
    have hval_tend_a : Tendsto (fun u : Ioo a b ↦ (q u).val)
        (comap Subtype.val (𝓝[>] a)) (𝓝 (line a)) :=
      ((hl_cont.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_comap
    have hdist_b : Tendsto (fun u : Ioo a b ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[<] b)) atTop :=
      tendsto_surroundingDist_atTop_of_tendsto_frontier_filter hb hval_tend_b (q u₀')
    have hdist_a : Tendsto (fun u : Ioo a b ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[>] a)) atTop :=
      tendsto_surroundingDist_atTop_of_tendsto_frontier_filter ha hval_tend_a (q u₀')
    have hne_b : NeBot (comap (Subtype.val : Ioo a b → ℝ) (𝓝[<] b)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min ((b - a) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_ab : δ ≤ (b - a) / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hv_ab : b - δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
      refine ⟨⟨b - δ, hv_ab⟩, hsub ⟨?_, hv_ab.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    have hne_a : NeBot (comap (Subtype.val : Ioo a b → ℝ) (𝓝[>] a)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min ((b - a) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_ab : δ ≤ (b - a) / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hv_ab : a + δ ∈ Ioo a b := ⟨by linarith, by linarith⟩
      refine ⟨⟨a + δ, hv_ab⟩, hsub ⟨?_, hv_ab.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, show a + δ - a = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt
    intro s
    have hlt_b : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[<] b), s ≤ Sfn u := by
      have h1 : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[<] b), u₀ ≤ u.1 := by
        filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT hu₀.2)] with u hu using hu.1.le
      filter_upwards [h1, hdist_b.eventually_ge_atTop s] with u h1u h2u
      simp only [Sfn, h1u, ↓reduceIte]; exact h2u
    have hlt_a : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[>] a), Sfn u ≤ s := by
      have h1 : ∀ᶠ u : Ioo a b in comap Subtype.val (𝓝[>] a), u.1 < u₀ := by
        filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hu₀.1)] with u hu using hu.2
      filter_upwards [h1, hdist_a.eventually_ge_atTop (-s)] with u h1u h2u
      simp only [Sfn, not_le.mpr h1u, ↓reduceIte]; linarith
    obtain ⟨u₁, hu₁⟩ := hlt_a.exists
    obtain ⟨u₂, hu₂⟩ := hlt_b.exists
    have : PreconnectedSpace (Ioo a b) :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_Ioo hab).isPreconnected
    have hconn : IsConnected (range Sfn) := by
      rw [← image_univ]
      exact ⟨⟨Sfn u₀', mem_image_of_mem Sfn (mem_univ _)⟩,
        isPreconnected_univ.image Sfn hS_cont.continuousOn⟩
    exact hconn.Icc_subset ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ ⟨hu₁, hu₂⟩
  let e : Ioo a b ≃ ℝ := Equiv.ofBijective Sfn ⟨hS_strict.injective, hS_surj⟩
  have he_symm_strict : StrictMono e.symm := fun s₁ s₂ hlt ↦ by
    by_contra hnot
    rw [not_lt] at hnot
    have hle : Sfn (e.symm s₂) ≤ Sfn (e.symm s₁) := hS_strict.monotone hnot
    have h1 : Sfn (e.symm s₁) = s₁ := e.apply_symm_apply s₁
    have h2 : Sfn (e.symm s₂) = s₂ := e.apply_symm_apply s₂
    linarith
  let γ : ℝ → SurroundingPolyPoint S W := fun s ↦ q (e.symm s)
  have he0 : e u₀' = 0 := by
    simp only [e, Equiv.ofBijective_apply, Sfn, u₀', le_refl, ↓reduceIte, dist_self]
  have hγ0 : γ 0 = q u₀' := congrArg q (e.symm_apply_eq.mpr he0.symm)
  have htend_b : Tendsto (fun s : ℝ ↦ (e.symm s).1) atTop (𝓝 b) := by
    rw [tendsto_order]
    refine ⟨fun t ht ↦ ?_,
      fun t ht ↦ Filter.Eventually.of_forall fun s ↦ lt_trans (e.symm s).2.2 ht⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hab ht)
    let v' : Ioo a b := ⟨v, ⟨lt_of_le_of_lt (le_max_left _ _) hv1, hv2⟩⟩
    filter_upwards [eventually_ge_atTop (e v')] with s hs
    have hle : v' ≤ e.symm s := by rw [← e.symm_apply_apply v']; exact he_symm_strict.monotone hs
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hv1) hle
  have htend_a : Tendsto (fun s : ℝ ↦ (e.symm s).1) atBot (𝓝 a) := by
    rw [tendsto_order]
    refine ⟨fun t ht ↦ Filter.Eventually.of_forall fun s ↦ lt_trans ht (e.symm s).2.1,
      fun t ht ↦ ?_⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hab ht)
    let v' : Ioo a b := ⟨v, ⟨hv1, lt_of_lt_of_le hv2 (min_le_left _ _)⟩⟩
    filter_upwards [eventually_le_atBot (e v')] with s hs
    have hle : e.symm s ≤ v' := by rw [← e.symm_apply_apply v']; exact he_symm_strict.monotone hs
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hv2 (min_le_right _ _))
  refine ⟨γ, ?_, ?_, ?_, ?_, (hl_cont.continuousAt.tendsto.comp htend_a),
    (hl_cont.continuousAt.tendsto.comp htend_b), ?_⟩
  · rw [Metric.isIsometricLine_iff]
    intro s₁ s₂
    dsimp only [γ]
    rw [← hS_abs, show Sfn (e.symm s₁) = s₁ from e.apply_symm_apply s₁,
      show Sfn (e.symm s₂) = s₂ from e.apply_symm_apply s₂]
  · rw [hγ0]
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_inter_iff, mem_range]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨(e.symm s).1, rfl⟩, (γ s).mem⟩
    · rintro ⟨⟨u, rfl⟩, huP⟩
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
      simp [e, Sfn, hle]

/-- `Lemma 9` (second part) for the surrounding-polygon metric: for `x ∈ P` and `v ∈ ∂P`, the
half-open `(X, ρ)`-segment `[x, v) = S.geoSeg x.val v \ {v}` is realized by an isometric ray
`r : [0, ∞) → (P, d)` starting at `x` and converging in `(X, ρ)` to `v`. -/
theorem exists_surrounding_isIsometricRay_to_frontier (x : SurroundingPolyPoint S W) {v : X}
    (hv : v ∈ frontier S.P) :
    ∃ r : ℝ → SurroundingPolyPoint S W,
      Metric.IsIsometricRay r ∧
      r 0 = x ∧
      (fun t ↦ (r t).val) '' Ici 0 = S.geoSeg x.val v \ {v} ∧
      Tendsto (fun t ↦ (r t).val) atTop (𝓝 v) := by
  have := S.isStraight
  have := S.properSpace
  have hv_notP : v ∉ S.P := by
    have := hv.2; rwa [S.isOpen_P.interior_eq] at this
  have hxv : x.val ≠ v := fun h ↦ hv_notP (h ▸ x.mem)
  let line := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.val v hxv)
  have hspec : Metric.IsIsometricLine line ∧ line 0 = x.val ∧ line (dist x.val v) = v :=
    Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.val v hxv)
  have hne_P : (range line ∩ S.P).Nonempty := ⟨x.val, ⟨0, hspec.2.1⟩, x.mem⟩
  obtain ⟨a, b, hab, hpre, ha, hb⟩ := exists_interval_of_isIsometricLine_P S hspec.1 hne_P
  have h0_mem : (0 : ℝ) ∈ Ioo a b := by rw [← hpre, mem_preimage, hspec.2.1]; exact x.mem
  set d₀ := dist x.val v
  have hd₀ : 0 < d₀ := dist_pos.mpr hxv
  have hb_eq : b = d₀ := by
    have hd_not : d₀ ∉ Ioo a b := fun h ↦
      hv_notP (hspec.2.2 ▸ (show d₀ ∈ line ⁻¹' S.P from hpre ▸ h))
    have hle : b ≤ d₀ := by
      by_contra hlt
      exact hd_not ⟨lt_trans h0_mem.1 hd₀, not_le.mp hlt⟩
    rcases eq_or_lt_of_le hle with rfl | hgt
    · rfl
    · exfalso
      have hbw : line b ∈ S.P := by
        refine mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
          x.mem (frontier_subset_closure hv) ?_ ?_ ?_
        · have hd1 : dist v (line b) = |d₀ - b| := by
            calc dist v (line b) = dist (line d₀) (line b) := by rw [hspec.2.2]
              _ = |d₀ - b| := Metric.isIsometricLine_iff.mp hspec.1 d₀ b
          have hd2 : dist (line b) x.val = |b - 0| := by
            calc dist (line b) x.val = dist (line b) (line 0) := by rw [hspec.2.1]
              _ = |b - 0| := Metric.isIsometricLine_iff.mp hspec.1 b 0
          have hd3 : dist v x.val = |d₀ - 0| := by
            calc dist v x.val = dist (line d₀) (line 0) := by rw [hspec.2.2, hspec.2.1]
              _ = |d₀ - 0| := Metric.isIsometricLine_iff.mp hspec.1 d₀ 0
          rw [hd1, hd2, hd3, abs_of_pos (sub_pos.mpr hgt), sub_zero, abs_of_pos h0_mem.2,
            sub_zero, abs_of_pos hd₀]
          ring
        · exact fun h ↦ hgt.ne (isIsometricLine_injective hspec.1 (h.trans hspec.2.2.symm))
        · exact fun h ↦ h0_mem.2.ne' (isIsometricLine_injective hspec.1 (h.trans hspec.2.1.symm))
      have : b ∈ Ioo a b := hpre ▸ hbw
      exact this.2.ne rfl
  obtain ⟨γ, hγ_line, hγ0_val, _, hγ_ray, _, htend_b, _⟩ :=
    exists_isIsometricLine_on_isIsometricLine (W := W) hspec.1 hab ha hb hpre h0_mem
  have hseg : TauCeti.IsGeodesicSegment (fun s : ℝ ↦ line (s * d₀)) x.val v := by
    refine ⟨by simpa using hspec.2.1, by simpa [d₀] using hspec.2.2, fun s₁ _ s₂ _ ↦ ?_⟩
    rw [Metric.isIsometricLine_iff.mp hspec.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  refine ⟨γ, hγ_line.isIsometricRay, SurroundingPolyPoint.ext (hγ0_val.trans hspec.2.1), ?_, ?_⟩
  · rw [hγ_ray, hb_eq]
    ext z
    simp only [mem_image, mem_Ico, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, htd⟩, rfl⟩
      refine ⟨?_, fun h ↦ htd.ne (isIsometricLine_injective hspec.1 (h.trans hspec.2.2.symm))⟩
      have hd1 : dist x.val (line t) = |0 - t| := by
        calc dist x.val (line t) = dist (line 0) (line t) := by rw [hspec.2.1]
          _ = |0 - t| := Metric.isIsometricLine_iff.mp hspec.1 0 t
      have hd2 : dist (line t) v = |t - d₀| := by
        calc dist (line t) v = dist (line t) (line d₀) := by rw [hspec.2.2]
          _ = |t - d₀| := Metric.isIsometricLine_iff.mp hspec.1 t d₀
      have hd3 : dist x.val v = |0 - d₀| := by
        calc dist x.val v = dist (line 0) (line d₀) := by rw [hspec.2.1, hspec.2.2]
          _ = |0 - d₀| := Metric.isIsometricLine_iff.mp hspec.1 0 d₀
      rw [S.mem_geoSeg_iff, hd1, hd2, hd3, zero_sub, abs_neg, abs_of_nonneg ht0,
        show t - d₀ = -(d₀ - t) by ring, abs_neg, abs_of_nonneg (by linarith),
        zero_sub, abs_neg, abs_of_nonneg hd₀.le]
      ring
    · rintro ⟨hz, hzv⟩
      obtain ⟨s, hs, rfl⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hz hseg
      have hs1 : s < 1 :=
        lt_of_le_of_ne hs.2 fun h ↦ hzv (by dsimp only; rw [h, one_mul]; exact hspec.2.2)
      exact ⟨s * d₀, ⟨mul_nonneg hs.1 hd₀.le, (mul_lt_iff_lt_one_left hd₀).mpr hs1⟩, rfl⟩
  · rwa [hb_eq, hspec.2.2] at htend_b

/-- Every pair of distinct points in `SurroundingPolyPoint S W` lies on an isometric line whose
trace in `X` is `range (S.lineThrough hxy) ∩ S.P`. -/
theorem exists_surrounding_isIsometricLine_through {x y : SurroundingPolyPoint S W}
    (hxy : x ≠ y) :
    ∃ γ : ℝ → SurroundingPolyPoint S W,
      Metric.IsIsometricLine γ ∧
      γ 0 = x ∧
      γ (dist x y) = y ∧
      (fun t ↦ (γ t).val) '' univ = range (S.lineThrough (toK_ne hxy)) ∩ S.P := by
  have hxy' : x.toK ≠ y.toK := toK_ne hxy
  set line := S.lineThrough hxy'
  have hspec := S.lineThrough_spec hxy'
  simp only [SurroundingPolyPoint.toK_val] at hspec
  have hne_P : (range line ∩ S.P).Nonempty := ⟨x.val, ⟨0, hspec.2.1⟩, x.mem⟩
  obtain ⟨a, b, hab, hpre, ha, hb⟩ := exists_interval_of_isIsometricLine_P S hspec.1 hne_P
  have h0_mem : (0 : ℝ) ∈ Ioo a b := by rw [← hpre, mem_preimage, hspec.2.1]; exact x.mem
  set d₀ := dist x.val y.val
  have hd₀ : 0 ≤ d₀ := dist_nonneg
  have hd_mem : d₀ ∈ Ioo a b := by rw [← hpre, mem_preimage, hspec.2.2]; exact y.mem
  obtain ⟨γ, hγ_line, hγ0_val, hγ_range, _, _, _, hall⟩ :=
    exists_isIsometricLine_on_isIsometricLine (W := W) hspec.1 hab ha hb hpre h0_mem
  have hγ0 : γ 0 = x := SurroundingPolyPoint.ext (hγ0_val.trans hspec.2.1)
  obtain ⟨s₁, hs₁_val, hs₁_eq⟩ := hall d₀ hd_mem
  have hγs₁ : γ s₁ = y := SurroundingPolyPoint.ext (hs₁_val.trans hspec.2.2)
  have hs₁ : s₁ = dist x y := by rw [hs₁_eq hd₀, hγ0, hγs₁]
  exact ⟨γ, hγ_line, hγ0, hs₁ ▸ hγs₁, hγ_range⟩

/-- For any `ρ`-isometric line `l` in `X` meeting `S.P`, `range l ∩ S.P` is traced by a
bi-infinite isometric line in `SurroundingPolyPoint S W` converging to its two `∂P` exit points. -/
theorem exists_surrounding_isIsometricLine_of_isIsometricLine {line : ℝ → X}
    (hl : Metric.IsIsometricLine line)
    (hne : (range line ∩ S.P).Nonempty) :
    ∃ (γ : ℝ → SurroundingPolyPoint S W) (v w : X),
      v ∈ frontier S.P ∧ w ∈ frontier S.P ∧ v ≠ w ∧
      Metric.IsIsometricLine γ ∧
      range (fun t ↦ (γ t).val) = range line ∩ S.P ∧
      Tendsto (fun t ↦ (γ t).val) atBot (𝓝 v) ∧
      Tendsto (fun t ↦ (γ t).val) atTop (𝓝 w) := by
  obtain ⟨a, b, hab, hpre, ha, hb⟩ := exists_interval_of_isIsometricLine_P S hl hne
  obtain ⟨u₀, hu₀⟩ := exists_between hab
  obtain ⟨γ, hγ_line, _, hγ_range, _, htend_a, htend_b, _⟩ :=
    exists_isIsometricLine_on_isIsometricLine (W := W) hl hab ha hb hpre hu₀
  have hne_vw : line a ≠ line b := fun h ↦
    hab.ne (isIsometricLine_injective hl h)
  refine ⟨γ, line a, line b, ha, hb, hne_vw, hγ_line, ?_, htend_a, htend_b⟩
  simpa only [image_univ] using hγ_range

/-- Remark (`L787–789`) for the surrounding-polygon metric: for distinct boundary points
`v, w ∈ ∂P` whose connecting `(X, ρ)`-line `σ_{vw}` meets `S.P`, the intersection `range σ_{vw} ∩ P`
is realized by a bi-infinite isometric line converging to `v` at `-∞` and `w` at `+∞`. -/
theorem exists_surrounding_isIsometricLine_between_frontier {v w : X} (hv : v ∈ frontier S.P)
    (hw : w ∈ frontier S.P) (hvw : v ≠ w)
    (hne : (range (Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight v w hvw)) ∩ S.P).Nonempty) :
    ∃ γ : ℝ → SurroundingPolyPoint S W,
      Metric.IsIsometricLine γ ∧
      range (fun t ↦ (γ t).val) =
        range (Classical.choose
          (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight v w hvw)) ∩ S.P ∧
      Tendsto (fun t ↦ (γ t).val) atBot (𝓝 v) ∧
      Tendsto (fun t ↦ (γ t).val) atTop (𝓝 w) := by
  have := S.isStraight
  have := S.properSpace
  let line := Classical.choose
    (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight v w hvw)
  have hspec : Metric.IsIsometricLine line ∧ line 0 = v ∧ line (dist v w) = w :=
    Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight v w hvw)
  obtain ⟨a, b, hab, hpre, ha, hb⟩ := exists_interval_of_isIsometricLine_P S hspec.1 hne
  obtain ⟨u₀, hu₀⟩ := exists_between hab
  have hu₀_P : line u₀ ∈ S.P := by change u₀ ∈ line ⁻¹' S.P; rwa [hpre]
  set d₀ := dist v w
  have hd₀ : 0 < d₀ := dist_pos.mpr hvw
  have hnot_P : ∀ (t : ℝ), line t ∈ frontier S.P → t ∉ Ioo a b := fun t ht_fr ht_ioo ↦ by
    have htP : line t ∈ S.P := by change t ∈ line ⁻¹' S.P; rwa [hpre]
    have := ht_fr.2; rw [S.isOpen_P.interior_eq] at this; exact this htP
  have h0_not : (0 : ℝ) ∉ Ioo a b := hnot_P 0 (by rw [hspec.2.1]; exact hv)
  have hd_not : d₀ ∉ Ioo a b := hnot_P d₀ (by rw [hspec.2.2]; exact hw)
  have hzero_le : 0 ≤ a := by
    by_contra hlt; push Not at hlt
    have hb_le0 : b ≤ 0 := by
      by_contra h0b; push Not at h0b
      exact h0_not ⟨hlt, h0b⟩
    have hu_neg : u₀ < 0 := lt_of_lt_of_le hu₀.2 hb_le0
    have hv_mem : v ∈ S.P := by
      refine mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
        hu₀_P (frontier_subset_closure hw) ?_ ?_ ?_
      · have hd1 : dist w v = |d₀ - 0| := by
          calc dist w v = dist (line d₀) (line 0) := by rw [hspec.2.2, hspec.2.1]
            _ = |d₀ - 0| := Metric.isIsometricLine_iff.mp hspec.1 d₀ 0
        have hd2 : dist v (line u₀) = |0 - u₀| := by
          calc dist v (line u₀) = dist (line 0) (line u₀) := by rw [hspec.2.1]
            _ = |0 - u₀| := Metric.isIsometricLine_iff.mp hspec.1 0 u₀
        have hd3 : dist w (line u₀) = |d₀ - u₀| := by
          calc dist w (line u₀) = dist (line d₀) (line u₀) := by rw [hspec.2.2]
            _ = |d₀ - u₀| := Metric.isIsometricLine_iff.mp hspec.1 d₀ u₀
        rw [hd1, hd2, hd3, sub_zero, abs_of_pos hd₀, zero_sub, abs_neg, abs_of_neg hu_neg,
          abs_of_pos (by linarith)]
        ring
      · exact hvw
      · exact fun h ↦ hu_neg.ne' (isIsometricLine_injective hspec.1 (hspec.2.1.trans h))
    exact hv.2 (S.isOpen_P.interior_eq.symm ▸ hv_mem)
  have ha_eq : a = 0 := by
    rcases eq_or_lt_of_le hzero_le with rfl | hgt
    · rfl
    · exfalso
      have ha_mem : line a ∈ S.P := by
        refine mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
          hu₀_P (frontier_subset_closure hv) ?_ ?_ ?_
        · have hd1 : dist v (line a) = |0 - a| := by
            calc dist v (line a) = dist (line 0) (line a) := by rw [hspec.2.1]
              _ = |0 - a| := Metric.isIsometricLine_iff.mp hspec.1 0 a
          have hd2 : dist (line a) (line u₀) = |a - u₀| :=
            Metric.isIsometricLine_iff.mp hspec.1 a u₀
          have hd3 : dist v (line u₀) = |0 - u₀| := by
            calc dist v (line u₀) = dist (line 0) (line u₀) := by rw [hspec.2.1]
              _ = |0 - u₀| := Metric.isIsometricLine_iff.mp hspec.1 0 u₀
          rw [hd1, hd2, hd3, zero_sub, abs_neg, abs_of_pos hgt,
            show a - u₀ = -(u₀ - a) by ring, abs_neg, abs_of_pos (sub_pos.mpr hu₀.1),
            zero_sub, abs_neg, abs_of_pos (lt_trans hgt hu₀.1)]
          ring
        · exact fun h ↦ hgt.ne' (isIsometricLine_injective hspec.1 (h.trans hspec.2.1.symm))
        · exact fun h ↦ hu₀.1.ne (isIsometricLine_injective hspec.1 h)
      exact ha.2 (S.isOpen_P.interior_eq.symm ▸ ha_mem)
  have hle_d₀ : b ≤ d₀ := by
    by_contra hlt; push Not at hlt
    exact hd_not ⟨ha_eq ▸ hd₀, hlt⟩
  have hb_eq : b = d₀ := by
    rcases eq_or_lt_of_le hle_d₀ with rfl | hgt
    · rfl
    · exfalso
      have hb_mem : line b ∈ S.P := by
        refine mem_of_between_closure_and_interior S.planeHomeo S.isOpen_P S.isConvex_P
          hu₀_P (frontier_subset_closure hw) ?_ ?_ ?_
        · have hd1 : dist w (line b) = |d₀ - b| := by
            calc dist w (line b) = dist (line d₀) (line b) := by rw [hspec.2.2]
              _ = |d₀ - b| := Metric.isIsometricLine_iff.mp hspec.1 d₀ b
          have hd2 : dist (line b) (line u₀) = |b - u₀| :=
            Metric.isIsometricLine_iff.mp hspec.1 b u₀
          have hd3 : dist w (line u₀) = |d₀ - u₀| := by
            calc dist w (line u₀) = dist (line d₀) (line u₀) := by rw [hspec.2.2]
              _ = |d₀ - u₀| := Metric.isIsometricLine_iff.mp hspec.1 d₀ u₀
          rw [hd1, hd2, hd3, abs_of_pos (sub_pos.mpr hgt),
            abs_of_pos (sub_pos.mpr hu₀.2),
            abs_of_pos (sub_pos.mpr (lt_trans hu₀.2 hgt))]
          ring
        · exact fun h ↦ hgt.ne (isIsometricLine_injective hspec.1 (h.trans hspec.2.2.symm))
        · exact fun h ↦ hu₀.2.ne' (isIsometricLine_injective hspec.1 h)
      exact hb.2 (S.isOpen_P.interior_eq.symm ▸ hb_mem)
  obtain ⟨γ, hγ_line, _, hγ_range, _, htend_a, htend_b, _⟩ :=
    exists_isIsometricLine_on_isIsometricLine (W := W) hspec.1 hab ha hb hpre hu₀
  refine ⟨γ, hγ_line, ?_, ?_, ?_⟩
  · simpa only [image_univ] using hγ_range
  · rwa [ha_eq, hspec.2.1] at htend_a
  · rwa [hb_eq, hspec.2.2] at htend_b

/-- `(SurroundingPolyPoint S W, d)` is a Busemann straight space
(`Metric.IsStraightSpace`, `(G1)`). -/
instance instIsStraightSpaceSurroundingPolyPoint :
    Metric.IsStraightSpace (SurroundingPolyPoint S W) where
  exists_isIsometricLine {x y} hxy := by
    obtain ⟨γ, hγ, h0, hd, _⟩ := exists_surrounding_isIsometricLine_through hxy
    exact ⟨γ, hγ, h0, hd⟩
  unique_isIsometricLine {x y γ₁ γ₂} hxy hγ₁ hγ₂ h0₁ hd₁ h0₂ hd₂ := by
    funext s
    have hxy' : x.toK ≠ y.toK := toK_ne hxy
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    set l₀ := S.lineThrough hxy'
    have hspec₀ := S.lineThrough_spec hxy'
    simp only [SurroundingPolyPoint.toK_val] at hspec₀
    set M := max (dist x y) (|s| + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le hd_pos (le_max_left _ _)
    have hmem_line : ∀ {γ : ℝ → SurroundingPolyPoint S W}, Metric.IsIsometricLine γ →
        γ 0 = x → γ (dist x y) = y → (γ s).val ∈ range l₀ := by
      intro γ hγ hγ0 hγd
      have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (AffineMap.lineMap (-M) M u))
          (γ (-M)) (γ M) := hγ.isGeodesicSegment_comp_lineMap (-M) M
      have hrange := range_isGeodesicSegment_surroundingPolyPoint_eq_geoSeg hseg
      have hpt_seg : ∀ t ∈ Icc (-M) M,
          (γ t).val ∈ S.geoSeg (γ (-M)).val (γ M).val := by
        intro t ht
        rw [← hrange]
        refine ⟨(t + M) / (2 * M), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
        dsimp only
        rw [AffineMap.lineMap_apply_ring']
        congr 2
        field_simp [hM_pos.ne']
        ring
      have hne_end : (γ (-M)).toK ≠ (γ M).toK := by
        intro heq
        have hpt : γ (-M) = γ M := SurroundingPolyPoint.ext (by
          simpa only [SurroundingPolyPoint.toK_val] using congrArg Subtype.val heq)
        have hdist := Metric.isIsometricLine_iff.mp hγ (-M) M
        rw [hpt, dist_self, show -M - M = -(2 * M) by ring, abs_neg,
          abs_of_pos (by linarith)] at hdist
        linarith
      set lM := S.lineThrough hne_end
      have hspecM := S.lineThrough_spec hne_end
      simp only [SurroundingPolyPoint.toK_val] at hspecM
      have hseg_sub : S.geoSeg (γ (-M)).val (γ M).val ⊆ range lM := by
        have hdM : 0 ≤ dist (γ (-M)).val (γ M).val := dist_nonneg
        have hsegM : TauCeti.IsGeodesicSegment
            (fun u : ℝ ↦ lM (u * dist (γ (-M)).val (γ M).val)) (γ (-M)).val (γ M).val := by
          refine ⟨by simpa using hspecM.2.1, by simpa using hspecM.2.2, fun u₁ _ u₂ _ ↦ ?_⟩
          rw [Metric.isIsometricLine_iff.mp hspecM.1, ← sub_mul, abs_mul, abs_of_nonneg hdM]
        intro w hw
        obtain ⟨u, _, hu⟩ := S.mem_isGeodesicSegment_of_mem_geoSeg hw hsegM
        exact ⟨u * dist (γ (-M)).val (γ M).val, hu⟩
      have hx_lM : x.val ∈ range lM := hseg_sub (hγ0 ▸ hpt_seg 0 ⟨by linarith, by linarith⟩)
      have hy_lM : y.val ∈ range lM :=
        hseg_sub (hγd ▸ hpt_seg (dist x y) ⟨by linarith, le_max_left _ _⟩)
      have hrng : range lM = range l₀ := by
        by_contra hne_r
        exact (fun h ↦ hxy (SurroundingPolyPoint.ext h))
          (S.inter_subsingleton_of_isIsometricLine_ne hspecM.1 hspec₀.1 hne_r
            ⟨hx_lM, ⟨0, hspec₀.2.1⟩⟩ ⟨hy_lM, ⟨dist x.val y.val, hspec₀.2.2⟩⟩)
      have hs_mem : s ∈ Icc (-M) M :=
        abs_le.mp (le_trans (by linarith) (le_max_right (dist x y) (|s| + 1)))
      exact hrng ▸ hseg_sub (hpt_seg s hs_mem)
    obtain ⟨u₁, hu₁⟩ := hmem_line hγ₁ h0₁ hd₁
    obtain ⟨u₂, hu₂⟩ := hmem_line hγ₂ h0₂ hd₂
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
    set dxy := dist x.val y.val
    have hdxy_pos : 0 < dxy := dist_pos.mpr (fun h ↦ hxy (SurroundingPolyPoint.ext h))
    have hcontra : ∀ (a b : ℝ) (pa pb : SurroundingPolyPoint S W),
        l₀ a = pa.val → l₀ b = pb.val → a < 0 → 0 < b →
        dist x pa = dist x pb → dist y pa = dist y pb → False := by
      intro a b pa pb hpa hpb ha hb hdx' hdy'
      have hx_seg : x.val ∈ S.geoSeg pa.val y.val := by
        rw [S.mem_geoSeg_iff, ← hpa, ← hspec₀.2.1, ← hspec₀.2.2,
          Metric.isIsometricLine_iff.mp hspec₀.1 a 0,
          Metric.isIsometricLine_iff.mp hspec₀.1 0 dxy,
          Metric.isIsometricLine_iff.mp hspec₀.1 a dxy,
          sub_zero, abs_of_neg ha, zero_sub, abs_neg, abs_of_pos hdxy_pos,
          abs_of_neg (by linarith)]
        ring
      have hadd_a := surroundingDist_add_of_mem_geoSeg (x := pa) (y := y) (z := x) hx_seg
      rw [dist_comm pa x, dist_comm pa y] at hadd_a
      rcases le_or_gt b dxy with hbd | hdb
      · have hb_seg : pb.val ∈ S.geoSeg x.val y.val := by
          rw [S.mem_geoSeg_iff, ← hpb, ← hspec₀.2.1, ← hspec₀.2.2,
            Metric.isIsometricLine_iff.mp hspec₀.1 0 b,
            Metric.isIsometricLine_iff.mp hspec₀.1 b dxy,
            Metric.isIsometricLine_iff.mp hspec₀.1 0 dxy,
            zero_sub, abs_neg, abs_of_pos hb,
            show b - dxy = -(dxy - b) by ring, abs_neg, abs_of_nonneg (by linarith),
            zero_sub, abs_neg, abs_of_pos hdxy_pos]
          ring
        have hadd_b := surroundingDist_add_of_mem_geoSeg (x := x) (y := y) (z := pb) hb_seg
        rw [dist_comm pb y] at hadd_b
        have hpb_ne : x ≠ pb := fun h ↦
          hb.ne' (isIsometricLine_injective hspec₀.1
            (hpb.trans ((congrArg SurroundingPolyPoint.val h).symm.trans hspec₀.2.1.symm)))
        linarith [dist_pos.mpr hpb_ne]
      · have hy_seg : y.val ∈ S.geoSeg x.val pb.val := by
          rw [S.mem_geoSeg_iff, ← hpb, ← hspec₀.2.1, ← hspec₀.2.2,
            Metric.isIsometricLine_iff.mp hspec₀.1 0 dxy,
            Metric.isIsometricLine_iff.mp hspec₀.1 dxy b,
            Metric.isIsometricLine_iff.mp hspec₀.1 0 b,
            zero_sub, abs_neg, abs_of_pos hdxy_pos,
            show dxy - b = -(b - dxy) by ring, abs_neg, abs_of_pos (by linarith),
            zero_sub, abs_neg, abs_of_pos hb]
          ring
        have hadd_b := surroundingDist_add_of_mem_geoSeg (x := x) (y := pb) (z := y) hy_seg
        linarith
    have hside : (0 ≤ u₁ ∧ 0 ≤ u₂) ∨ (u₁ ≤ 0 ∧ u₂ ≤ 0) := by
      rcases lt_trichotomy u₁ 0 with h1 | h1 | h1
      · rcases lt_trichotomy u₂ 0 with h2 | h2 | h2
        · exact Or.inr ⟨h1.le, h2.le⟩
        · exact Or.inr ⟨h1.le, h2.le⟩
        · exact (hcontra u₁ u₂ (γ₁ s) (γ₂ s) hu₁ hu₂ h1 h2 hdx hdy).elim
      · rcases le_total 0 u₂ with h2 | h2
        · exact Or.inl ⟨h1.ge, h2⟩
        · exact Or.inr ⟨h1.le, h2⟩
      · rcases lt_trichotomy u₂ 0 with h2 | h2 | h2
        · exact (hcontra u₂ u₁ (γ₂ s) (γ₁ s) hu₂ hu₁ h2 h1 hdx.symm hdy.symm).elim
        · exact Or.inl ⟨h1.le, h2.ge⟩
        · exact Or.inl ⟨h1.le, h2.le⟩
    exact eq_of_mem_isIsometricLine_of_dist_eq hspec₀.1 hspec₀.2.1 hu₁ hu₂ hside hdx

theorem isStraightSpace_surroundingPolyPoint (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) :
    Metric.IsStraightSpace (SurroundingPolyPoint S W) :=
  inferInstanceAs (Metric.IsStraightSpace (SurroundingPolyPoint S W))

/-- Subsection 4.1 (`Lemma 9`, third part / `G2` at L937–938): `(SurroundingPolyPoint S W, d)`
is geodesically complete (`TauCeti.IsGeodesicallyComplete`). -/
theorem isGeodesicallyComplete_surroundingPolyPoint (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) :
    TauCeti.IsGeodesicallyComplete (SurroundingPolyPoint S W) := by
  have := S.isStraight
  rw [TauCeti.isGeodesicallyComplete_iff]
  intro x y γ hγ
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp S.isOpen_P x.val x.mem
    have hv_ne : x.val ≠ S.verts ⟨0, by have := S.three_le; omega⟩ := fun h ↦
      ((S.vert_mem_frontier_P ⟨0, by have := S.three_le; omega⟩).2
        (S.isOpen_P.interior_eq.symm ▸ (h ▸ x.mem)))
    set line := Classical.choose
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.val
        (S.verts ⟨0, by have := S.three_le; omega⟩) hv_ne)
    have hspec := Classical.choose_spec
      (@Metric.IsStraightSpace.exists_isIsometricLine X _ S.isStraight x.val
        (S.verts ⟨0, by have := S.three_le; omega⟩) hv_ne)
    let y' : SurroundingPolyPoint S W := ⟨line (r / 2), hball (by
      rw [Metric.mem_ball, ← hspec.2.1, Metric.isIsometricLine_iff.mp hspec.1 (r / 2) 0,
        sub_zero, abs_of_pos (by linarith)]
      linarith)⟩
    have hxy' : x ≠ y' := fun h ↦ by
      have hv := congrArg SurroundingPolyPoint.val h
      have h0 : r / 2 = 0 := isIsometricLine_injective hspec.1 (hspec.2.1.trans hv).symm
      linarith
    obtain ⟨c, hc_line, hc0, _, _⟩ := exists_surrounding_isIsometricLine_through hxy'
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hγt : γ t = x := dist_eq_zero.mp
      (by rw [dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero])
    rw [dist_self, mul_zero, hc0, hγt]
  · obtain ⟨c, hc_line, hc0, hcd, _⟩ := exists_surrounding_isIsometricLine_through hxy
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hseg : TauCeti.IsGeodesicSegment (fun u ↦ c (u * dist x y)) x y := by
      refine ⟨by rw [zero_mul, hc0], by rw [one_mul, hcd], fun u₁ _ u₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hc_line, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact Metric.IsUniquelyGeodesicSpace.unique_geodesic hseg hγ t ht

/-- Exact geodesic line characterization for the surrounding-polygon metric (Subsection 4.1, lines
931–938 of `arXiv:2311.05968`): the geodesic lines of `(P, d)` are precisely
`{Set.range σ ∩ P | σ isometric line in (X, ρ) meeting P}`. -/
theorem isIsometricLine_surroundingPolyPoint_iff_inter (S : SurroundingPolygonData X)
    (W : SurroundingWeightedBoundarySet S) (T : Set X) :
    (∃ γ : ℝ → SurroundingPolyPoint S W, Metric.IsIsometricLine γ ∧
        range (fun t ↦ (γ t).val) = T) ↔
      ∃ line : ℝ → X, Metric.IsIsometricLine line ∧ (range line ∩ S.P).Nonempty ∧
        T = range line ∩ S.P := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hγ' := Metric.isIsometricLine_iff.mp hγ
    have h01 : γ 0 ≠ γ 1 := by
      intro h; have := hγ' 0 1; rw [h, dist_self] at this; norm_num at this
    obtain ⟨γ', hγ'_line, hγ'0, hγ'd, hrange⟩ :=
      exists_surrounding_isIsometricLine_through h01
    have hd1 : dist (γ 0) (γ 1) = 1 := by rw [hγ']; norm_num
    have hEq : γ = γ' :=
      Metric.IsStraightSpace.unique_isIsometricLine h01 hγ hγ'_line rfl (by rw [hd1]) hγ'0 hγ'd
    set line := S.lineThrough (toK_ne h01)
    have hspec := S.lineThrough_spec (toK_ne h01)
    simp only [SurroundingPolyPoint.toK_val] at hspec
    refine ⟨line, S.lineThrough_isIsometricLine (toK_ne h01),
      ⟨(γ 0).val, ⟨0, hspec.2.1⟩, (γ 0).mem⟩, ?_⟩
    have hrange' : range (fun t ↦ (γ' t).val) = range line ∩ S.P := by
      simpa only [image_univ] using hrange
    rw [hEq, hrange']
  · rintro ⟨line, hl, hne, rfl⟩
    obtain ⟨γ, _, _, _, _, _, hγ_line, hrange, _, _⟩ :=
      exists_surrounding_isIsometricLine_of_isIsometricLine (W := W) hl hne
    exact ⟨γ, hγ_line, hrange⟩

end BoundaryAndCompleteness

end Papers.arxiv_2311_05968
