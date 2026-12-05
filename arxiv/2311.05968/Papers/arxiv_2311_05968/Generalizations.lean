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

public import Papers.arxiv_2311_05968.PrescribedGeodesics
public import Papers.arxiv_2311_05968.SurroundingPolygon
public import Papers.arxiv_2311_05968.KleinDiskPlane
public import Papers.arxiv_2311_05968.GeodesicPolygonBoundary

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-!
# Generalizations to Geodesic Planes `(G1)–(G3)` and Piecewise-Geodesic Boundaries

Formalizes Section 4 (lines 797–825) and Subsection 4.1 (lines 826–939) of Charalampos Charitos,
Ioannis Papadoperakis, and Georgios Tsapogas, *Geometries on Polygons in the unit disc*
(`arXiv:2311.05968`), under standard Lean axioms.

## Main declarations

- **Section 4 (`PlanePolyPoint`)**: given `G : GeodesicPlaneG123 X`, a convex polygon
  `P : ConvexPolygonInDisk G.toCurveSystem`, and `W : WeightedBoundarySet P`, we construct the
  transported metric space `PlanePolyPoint G P W` on `{x : X // G.diskMap x ∈ P.carrier}`, prove
  `planePolyPointHomeomorph`, `isGeodesicSpace_planePolyPoint`,
  `isUniquelyGeodesicSpace_planePolyPoint`, `isStraightSpace_planePolyPoint`,
  `isGeodesicallyComplete_planePolyPoint`, and the exact geodesic-line characterization
  `isIsometricLine_planePolyPoint_iff_inter`.
- **Subsection 4.1 (`GeodesicPolygonBoundary`, `SurroundingPolygonChart`, `SurroundingPolyPoint`)**:
  defines piecewise-geodesic boundary `ρ`-arc-length `geoCwArcLen`, `geoArcLenAvoiding`,
  `geoBoundaryCrossRatio`, `geoArcCrossRatioDist`, and the constant-speed rescaling homeomorphism
  `toCircle : ∂K ≃ₜ CirclePt`, proves exact scale-invariance
  (`geoBoundaryCrossRatio_eq_boundaryCrossRatio`, `geoArcCrossRatioDist_eq_arcCrossRatioDist`),
  and wires with `exists_surrounding_convexPolygon` and `PrescribedGeodesics` to obtain the
  uniquely geodesic, straight, geodesically complete `∂K`-arc-length metric on `P` whose geodesic
  lines are `{Set.range σ ∩ P | σ geodesic line in X}`.
- **Non-vacuity**: `kleinSquarePolygon`, `nonempty_planePolyPoint_kleinDiskPlane`,
  `squareGeodesicBoundary`, `euclideanSquarePolygon`, and `nonempty_polyPoint_euclideanSquare`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_05968

/-! ### 1. Private Isometric-Equivalence Transfer Helpers -/

section IsometryTransfer

private lemma isGeodesicSegment_comp_isometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) {γ : ℝ → A} {x y : A} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (e ∘ γ) (e x) (e y) :=
  ⟨by simp [hγ.source], by simp [hγ.target], fun s hs t ht ↦ by
    simp only [Function.comp_apply, e.dist_eq]; exact hγ.dist_eq s hs t ht⟩

private lemma isIsometricLine_comp_isometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : A ≃ᵢ B) {γ : ℝ → A} (hγ : Metric.IsIsometricLine γ) :
    Metric.IsIsometricLine (e ∘ γ) := by
  rw [Metric.isIsometricLine_iff] at hγ ⊢
  intro s t; simp only [Function.comp_apply, e.dist_eq]; exact hγ s t

private lemma isUniquelyGeodesicSpace_of_isometryEquiv {A B : Type*} [MetricSpace A]
    [MetricSpace B] [Metric.IsUniquelyGeodesicSpace B] (e : A ≃ᵢ B) :
    Metric.IsUniquelyGeodesicSpace A where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (e x) (e y)
    exact ⟨e.symm ∘ γ, by
      simpa [Function.comp_def] using isGeodesicSegment_comp_isometryEquiv e.symm hγ⟩
  unique_geodesic {x y γ₁ γ₂} hγ₁ hγ₂ t ht :=
    e.injective (Metric.IsUniquelyGeodesicSpace.unique_geodesic
      (isGeodesicSegment_comp_isometryEquiv e hγ₁)
      (isGeodesicSegment_comp_isometryEquiv e hγ₂) t ht)

private lemma isStraightSpace_of_isometryEquiv {A B : Type*} [MetricSpace A] [MetricSpace B]
    [Metric.IsStraightSpace B] (e : A ≃ᵢ B) :
    Metric.IsStraightSpace A :=
  have : Metric.IsUniquelyGeodesicSpace A := isUniquelyGeodesicSpace_of_isometryEquiv e
  { exists_isIsometricLine := fun {x y} hxy ↦ by
      obtain ⟨γ, hγ, h0, hd⟩ :=
        Metric.IsStraightSpace.exists_isIsometricLine (fun h ↦ hxy (e.injective h))
      exact ⟨e.symm ∘ γ, isIsometricLine_comp_isometryEquiv e.symm hγ,
        by simp [h0], by simpa [e.dist_eq] using congrArg e.symm hd⟩
    unique_isIsometricLine := fun {x y γ₁ γ₂} hxy hγ₁ hγ₂ h0₁ hd₁ h0₂ hd₂ ↦ by
      have heq := Metric.IsStraightSpace.unique_isIsometricLine (fun h ↦ hxy (e.injective h))
        (isIsometricLine_comp_isometryEquiv e hγ₁) (isIsometricLine_comp_isometryEquiv e hγ₂)
        (by simp [h0₁]) (by simp [e.dist_eq, hd₁]) (by simp [h0₂]) (by simp [e.dist_eq, hd₂])
      funext t; exact e.injective (congrFun heq t) }

end IsometryTransfer

/-! ### 2. Section 4: Prescribed-Geodesic Metric on a Convex Polygon in a `(G1)–(G3)` Plane -/

section GeodesicPlaneMetric

attribute [local instance] GeodesicPlaneG123.topXbar

/-- A point of the open convex polygon `P_X := {x : X | G.diskMap x ∈ P.carrier}` in a `(G1)–(G3)`
geodesic plane `(X, ρ)`, equipped with the transported prescribed-geodesic metric
(Section 4, lines 799–823 of `arXiv:2311.05968`). -/
@[ext]
structure PlanePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) where
  /-- The underlying point in `X`. -/
  val : X
  /-- Membership of the disk coordinate in the open polygon interior `P`. -/
  mem : G.diskMap val ∈ P.carrier

namespace PlanePolyPoint

variable {X : Type*} [MetricSpace X] {G : GeodesicPlaneG123 X}
  {P : ConvexPolygonInDisk G.toCurveSystem} {W : WeightedBoundarySet P}

/-- Map a `PlanePolyPoint` to its corresponding `PolyPoint P W` in the open unit disk. -/
def toPolyPoint (x : PlanePolyPoint G P W) : PolyPoint P W := ⟨G.diskMap x.val, x.mem⟩

theorem toPolyPoint_def :
    (toPolyPoint : PlanePolyPoint G P W → PolyPoint P W) = fun x ↦ ⟨G.diskMap x.val, x.mem⟩ := by
  rfl

@[simp]
theorem toPolyPoint_val (x : PlanePolyPoint G P W) : x.toPolyPoint.val = G.diskMap x.val := by rfl

/-- View a `PlanePolyPoint` as a point of the subspace `{x : X // G.diskMap x ∈ P.carrier}`. -/
def toSubtype (x : PlanePolyPoint G P W) : {p : X // G.diskMap p ∈ P.carrier} := ⟨x.val, x.mem⟩

@[simp]
theorem toSubtype_val (x : PlanePolyPoint G P W) : x.toSubtype.1 = x.val := by rfl

theorem toPolyPoint_injective : Function.Injective (toPolyPoint (G := G) (P := P) (W := W)) :=
  fun _ _ h ↦ PlanePolyPoint.ext (G.diskMap_injective (congrArg PolyPoint.val h))

theorem toPolyPoint_surjective : Function.Surjective (toPolyPoint (G := G) (P := P) (W := W)) := by
  intro z
  have hrange : Set.range G.diskMap = Disk2D := by
    rw [GeodesicPlaneG123.diskMap_def]; exact G.range_homeo_emb
  obtain ⟨x, hx⟩ : z.val ∈ Set.range G.diskMap := hrange.symm ▸ P.subset_disk z.mem
  exact ⟨⟨x, hx.symm ▸ z.mem⟩, PolyPoint.ext hx⟩

/-- Equivalence between `PlanePolyPoint G P W` and `PolyPoint P W`. -/
noncomputable def toPolyPointEquiv : PlanePolyPoint G P W ≃ PolyPoint P W :=
  Equiv.ofBijective toPolyPoint ⟨toPolyPoint_injective, toPolyPoint_surjective⟩

@[simp]
theorem toPolyPointEquiv_apply (x : PlanePolyPoint G P W) :
    toPolyPointEquiv x = x.toPolyPoint := by rfl

end PlanePolyPoint

/-- Metric space on `PlanePolyPoint G P W`, induced via `G.diskMap` from `PolyPoint P W`
(Section 4, lines 799–823 of `arXiv:2311.05968`). -/
noncomputable instance instMetricSpacePlanePolyPoint {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} : MetricSpace (PlanePolyPoint G P W) :=
  MetricSpace.induced PlanePolyPoint.toPolyPoint PlanePolyPoint.toPolyPoint_injective inferInstance

@[simp]
theorem dist_planePolyPoint_eq {X : Type*} [MetricSpace X] {G : GeodesicPlaneG123 X}
    {P : ConvexPolygonInDisk G.toCurveSystem} {W : WeightedBoundarySet P}
    (x y : PlanePolyPoint G P W) :
    dist x y = polyDist x.toPolyPoint y.toPolyPoint := by rfl

/-- Isometric equivalence `PlanePolyPoint G P W ≃ᵢ PolyPoint P W` induced by `G.diskMap`. -/
noncomputable def planePolyPointIsometry {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    PlanePolyPoint G P W ≃ᵢ PolyPoint P W where
  toEquiv := PlanePolyPoint.toPolyPointEquiv
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

@[simp]
theorem planePolyPointIsometry_apply {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P)
    (x : PlanePolyPoint G P W) :
    planePolyPointIsometry G P W x = x.toPolyPoint := by rfl

private lemma isEmbedding_diskMap {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X) :
    Topology.IsEmbedding G.diskMap := by
  rw [GeodesicPlaneG123.diskMap_def]
  exact Topology.IsEmbedding.subtypeVal.comp
    (G.homeo.isEmbedding.comp G.isOpenEmbedding_emb.isEmbedding)

private noncomputable def diskCarrierHomeomorph {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem) :
    {x : X // G.diskMap x ∈ P.carrier} ≃ₜ ↥P.carrier :=
  let f : {p : X // G.diskMap p ∈ P.carrier} → ↥P.carrier := fun x ↦ ⟨G.diskMap x.1, x.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (G.diskMap_injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := fun z ↦ by
    have hrange : Set.range G.diskMap = Disk2D := by
      rw [GeodesicPlaneG123.diskMap_def]; exact G.range_homeo_emb
    obtain ⟨x, hx⟩ : z.1 ∈ Set.range G.diskMap := hrange.symm ▸ P.subset_disk z.2
    exact ⟨⟨x, hx.symm ▸ z.2⟩, Subtype.ext hx⟩
  have hind : Topology.IsInducing f :=
    (Topology.IsInducing.subtypeVal.of_comp_iff).mp
      ((isEmbedding_diskMap G).isInducing.comp ⟨rfl⟩)
  (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind

private lemma diskCarrierHomeomorph_apply {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (x : {p : X // G.diskMap p ∈ P.carrier}) :
    (diskCarrierHomeomorph G P x).1 = G.diskMap x.1 := rfl

/-- The metric topology on `PlanePolyPoint G P W` is homeomorphic to the subspace topology of
`{x : X // G.diskMap x ∈ P.carrier}` in `(X, ρ)`. -/
noncomputable def planePolyPointHomeomorph {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    PlanePolyPoint G P W ≃ₜ {x : X // G.diskMap x ∈ P.carrier} :=
  ((planePolyPointIsometry G P W).toHomeomorph.trans (polyPointHomeomorph P W)).trans
    (diskCarrierHomeomorph G P).symm

@[simp]
theorem planePolyPointHomeomorph_apply {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P)
    (x : PlanePolyPoint G P W) :
    planePolyPointHomeomorph G P W x = x.toSubtype := by
  apply (diskCarrierHomeomorph G P).injective
  rw [planePolyPointHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [diskCarrierHomeomorph_apply]
  change (polyPointHomeomorph P W (planePolyPointIsometry G P W x)).1 = G.diskMap x.val
  rw [planePolyPointIsometry_apply, polyPointHomeomorph_apply, PolyPoint.toCarrier_val,
    PlanePolyPoint.toPolyPoint_val]

/-- `PlanePolyPoint G P W` is a uniquely geodesic metric space (Section 4 of `arXiv:2311.05968`). -/
instance instIsUniquelyGeodesicSpacePlanePolyPoint {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} : Metric.IsUniquelyGeodesicSpace (PlanePolyPoint G P W) :=
  isUniquelyGeodesicSpace_of_isometryEquiv (planePolyPointIsometry G P W)

/-- `PlanePolyPoint G P W` is a Busemann straight space (Section 4 of `arXiv:2311.05968`). -/
instance instIsStraightSpacePlanePolyPoint {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} : Metric.IsStraightSpace (PlanePolyPoint G P W) :=
  isStraightSpace_of_isometryEquiv (planePolyPointIsometry G P W)

/-- `PlanePolyPoint G P W` is a geodesic metric space. -/
theorem isGeodesicSpace_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    TauCeti.IsGeodesicSpace (PlanePolyPoint G P W) := inferInstance

/-- `PlanePolyPoint G P W` is uniquely geodesic. -/
theorem isUniquelyGeodesicSpace_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    Metric.IsUniquelyGeodesicSpace (PlanePolyPoint G P W) := inferInstance

/-- `PlanePolyPoint G P W` is a Busemann straight space. -/
theorem isStraightSpace_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    Metric.IsStraightSpace (PlanePolyPoint G P W) := inferInstance

/-- `PlanePolyPoint G P W` is geodesically complete (Section 4 of `arXiv:2311.05968`). -/
theorem isGeodesicallyComplete_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    TauCeti.IsGeodesicallyComplete (PlanePolyPoint G P W) :=
  (isGeodesicallyComplete_polyPoint P W).of_isometryEquiv (planePolyPointIsometry G P W).symm

/-- Every isometric line in `PlanePolyPoint G P W` traces `range σ ∩ P_X` for a bi-infinite
isometric line `σ` in `(X, ρ)` (Section 4 of `arXiv:2311.05968`). -/
theorem isIsometricLine_planePolyPoint_range_eq_inter {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} {γ : ℝ → PlanePolyPoint G P W} (hγ : Metric.IsIsometricLine γ) :
    ∃ σ : ℝ → X, Metric.IsIsometricLine σ ∧
      Set.range (fun t ↦ (γ t).val) = Set.range σ ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  obtain ⟨c, hc_rep, hrange⟩ := isIsometricLine_polyPoint_range_eq_curve_inter
    (isIsometricLine_comp_isometryEquiv (planePolyPointIsometry G P W) hγ)
  obtain ⟨c₀, hc₀, himg⟩ := (CurveSystem.represents_def _ _).mp hc_rep
  obtain ⟨σ, hσ, htr, _, _⟩ := (G.mem_toCurveSystem_curves_iff c₀).mp hc₀
  rw [(ProperDiskCurve.diskTrace_eq_of_image_eq himg).trans htr] at hrange
  refine ⟨σ, hσ, ?_⟩
  ext x; constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨y, hy, hxy⟩, hP⟩ :
        G.diskMap (γ t).val ∈ (G.diskMap '' Set.range σ) ∩ P.carrier := by
      rw [← hrange]; exact ⟨t, mem_univ t, rfl⟩
    have hyeq : y = (γ t).val := G.diskMap_injective hxy
    exact ⟨by dsimp only; rwa [← hyeq], hP⟩
  · rintro ⟨hxσ, hxP⟩
    obtain ⟨t, -, ht⟩ :
        G.diskMap x ∈ (fun t ↦ ((planePolyPointIsometry G P W ∘ γ) t).val) '' univ := by
      rw [hrange]; exact ⟨⟨x, hxσ, rfl⟩, hxP⟩
    exact ⟨t, G.diskMap_injective ht⟩

/-- Conversely, for every bi-infinite isometric line `σ` in `(X, ρ)` meeting `P_X`, the
intersection `range σ ∩ P_X` is traced by an isometric line in `PlanePolyPoint G P W`. -/
theorem exists_isIsometricLine_planePolyPoint_of_isIsometricLine {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} {σ : ℝ → X} (hσ : Metric.IsIsometricLine σ)
    (hne : (Set.range σ ∩ {x : X | G.diskMap x ∈ P.carrier}).Nonempty) :
    ∃ γ : ℝ → PlanePolyPoint G P W, Metric.IsIsometricLine γ ∧
      Set.range (fun t ↦ (γ t).val) = Set.range σ ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  obtain ⟨x₀, ⟨t₀, rfl⟩, hx₀P⟩ := hne
  have hcont_σ : Continuous (fun t : ℝ ↦ G.diskMap (σ t)) :=
    (isEmbedding_diskMap G).continuous.comp (Metric.isIsometricLine_iff_isometry.mp hσ).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (P.isOpen.preimage hcont_σ) t₀ hx₀P
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁P : G.diskMap (σ t₁) ∈ P.carrier := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show t₁ - t₀ = δ / 2 by simp [t₁],
      abs_of_pos (by linarith)]
    linarith)
  have hne_pts : σ t₀ ≠ σ t₁ := fun h ↦ by
    have hd := Metric.isIsometricLine_iff.mp hσ t₀ t₁
    rw [h, dist_self, show t₀ - t₁ = -(δ / 2) by simp [t₁], abs_neg,
      abs_of_pos (by linarith)] at hd
    linarith
  let p₀ : PolyPoint P W := ⟨G.diskMap (σ t₀), hx₀P⟩
  let p₁ : PolyPoint P W := ⟨G.diskMap (σ t₁), ht₁P⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ hne_pts (G.diskMap_injective (congrArg PolyPoint.val h))
  obtain ⟨γ', hγ'_line, _, _, hγ'_range⟩ := exists_isIsometricLine_through hp01
  obtain ⟨c, htr_raw, hbot_raw, htop_raw⟩ := G.line_compactifies hσ
  have htr : c.diskTrace = G.diskMap '' Set.range σ := by
    rw [GeodesicPlaneG123.diskMap_def]; exact htr_raw
  have hbot : Tendsto (fun t ↦ G.diskMap (σ t)) atBot (𝓝 c.startPt.1) := by
    simpa only [GeodesicPlaneG123.diskMap_def] using hbot_raw
  have htop : Tendsto (fun t ↦ G.diskMap (σ t)) atTop (𝓝 c.endPt.1) := by
    simpa only [GeodesicPlaneG123.diskMap_def] using htop_raw
  have hc_rep : G.toCurveSystem.Represents c :=
    CurveSystem.represents_of_mem ((G.mem_toCurveSystem_curves_iff c).mpr
      ⟨σ, hσ, htr, hbot, htop⟩)
  have hp01' : p₀.toDiskPt ≠ p₁.toDiskPt := fun h ↦
    hp01 (PolyPoint.ext (by simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h))
  have hp₀_tr : p₀.toDiskPt.1 ∈ c.diskTrace := by
    rw [htr, PolyPoint.toDiskPt_val]; exact ⟨σ t₀, ⟨t₀, rfl⟩, rfl⟩
  have hp₁_tr : p₁.toDiskPt.1 ∈ c.diskTrace := by
    rw [htr, PolyPoint.toDiskPt_val]; exact ⟨σ t₁, ⟨t₁, rfl⟩, rfl⟩
  have himg : (G.toCurveSystem.curveThrough hp01').image = c.image :=
    G.toCurveSystem.unique_of_disk' (G.toCurveSystem.curveThrough_represents hp01') hc_rep
      p₀.toDiskPt.2 p₁.toDiskPt.2 (Subtype.coe_ne_coe.mpr hp01')
      (G.toCurveSystem.left_mem_curveThrough hp01')
      (G.toCurveSystem.right_mem_curveThrough hp01') hp₀_tr.1 hp₁_tr.1
  rw [(ProperDiskCurve.diskTrace_eq_of_image_eq himg).trans htr] at hγ'_range
  let γ : ℝ → PlanePolyPoint G P W := (planePolyPointIsometry G P W).symm ∘ γ'
  have hγ_disk : ∀ t : ℝ, G.diskMap (γ t).val = (γ' t).val := fun t ↦
    congrArg PolyPoint.val ((planePolyPointIsometry G P W).apply_symm_apply (γ' t))
  refine ⟨γ, isIsometricLine_comp_isometryEquiv (planePolyPointIsometry G P W).symm hγ'_line, ?_⟩
  ext x; constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨y, hy, hxy⟩, hP⟩ :
        G.diskMap (γ t).val ∈ (G.diskMap '' Set.range σ) ∩ P.carrier := by
      rw [hγ_disk t, ← hγ'_range]; exact ⟨t, mem_univ t, rfl⟩
    have hyeq : y = (γ t).val := G.diskMap_injective hxy
    exact ⟨by dsimp only; rwa [← hyeq], hP⟩
  · rintro ⟨hxσ, hxP⟩
    obtain ⟨t, -, ht⟩ : G.diskMap x ∈ (fun t ↦ (γ' t).val) '' univ := by
      rw [hγ'_range]; exact ⟨⟨x, hxσ, rfl⟩, hxP⟩
    exact ⟨t, G.diskMap_injective ((hγ_disk t).trans ht)⟩

/-- Exact characterization of the geodesic lines of `PlanePolyPoint G P W` (Section 4 of
`arXiv:2311.05968`): they are precisely
`{Set.range σ ∩ P_X | σ isometric line in X meeting P_X}`. -/
theorem isIsometricLine_planePolyPoint_iff_inter {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem)
    (W : WeightedBoundarySet P) (S : Set X) :
    (∃ γ : ℝ → PlanePolyPoint G P W, Metric.IsIsometricLine γ ∧
        Set.range (fun t ↦ (γ t).val) = S) ↔
      ∃ σ : ℝ → X, Metric.IsIsometricLine σ ∧
        (Set.range σ ∩ {x : X | G.diskMap x ∈ P.carrier}).Nonempty ∧
        S = Set.range σ ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨σ, hσ, heq⟩ := isIsometricLine_planePolyPoint_range_eq_inter hγ
    exact ⟨σ, hσ, ⟨(γ 0).val, heq ▸ ⟨0, rfl⟩⟩, heq⟩
  · rintro ⟨σ, hσ, hne, rfl⟩
    exact exists_isIsometricLine_planePolyPoint_of_isIsometricLine hσ hne

end GeodesicPlaneMetric

/-! ### 4. Subsection 4.1: Surrounding-Polygon Metric from `∂K` `ρ`-Arc-Length -/

section SurroundingPolygonMetric

/-- Chart wiring a convex polygon `P` surrounded by a convex polygon `K` (`closure P ⊆ K`) in
`(X, ρ)` with piecewise-geodesic boundary `∂K`, a homeomorphism `Φ : closure K ≃ₜ ClosedDiskPt`
restricting on `∂K` to `toCircle`, and the induced curve system `𝒞_K` of geodesic segments of
`(X, ρ)` with endpoints on `∂K` (Subsection 4.1, lines 913–938 of `arXiv:2311.05968`). -/
structure SurroundingPolygonChart (X : Type*) [MetricSpace X] where
  /-- The open surrounding convex polygon `K ⊂ X`. -/
  K : Set X
  /-- Openness of `K`. -/
  isOpen_K : IsOpen K
  /-- Piecewise-geodesic boundary `∂K` of `K` in `(X, ρ)`. -/
  boundary : GeodesicPolygonBoundary X
  /-- The boundary carrier equals `frontier K`. -/
  boundary_carrier : boundary.carrier = frontier K
  /-- Homeomorphism `Φ : closure K ≃ₜ ClosedDiskPt`. -/
  Φ : ↥(closure K) ≃ₜ ClosedDiskPt
  /-- `Φ` maps the open interior `K` onto the open unit disk `Disk2D`. -/
  Φ_interior : ∀ x : ↥(closure K), x.1 ∈ K ↔ (Φ x).1 ∈ Disk2D
  /-- On `∂K`, `Φ` restricts to the constant-speed rescaling `boundary.toCircle`. -/
  Φ_boundary : ∀ p : boundary.BoundaryPt,
    (Φ ⟨p.1, frontier_subset_closure (boundary_carrier ▸ p.2)⟩).1 = (boundary.toCircle p).1
  /-- Curve system `𝒞_K` on `Disk2D` formed by geodesic segments of `X` with endpoints on `∂K`. -/
  curveSystem : CurveSystem
  /-- Every curve in `𝒞_K` is the `Φ`-image of `range σ ∩ K` for an isometric line `σ` in `X`. -/
  represents_imp_line : ∀ {c : ProperDiskCurve}, curveSystem.Represents c →
    ∃ σ : ℝ → X, Metric.IsIsometricLine σ ∧
      c.diskTrace = (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ Set.range σ ∩ K}
  /-- Every isometric line `σ` in `X` meeting `K` defines a curve represented by `𝒞_K`. -/
  line_imp_represents : ∀ {σ : ℝ → X}, Metric.IsIsometricLine σ → (Set.range σ ∩ K).Nonempty →
    ∃ c : ProperDiskCurve, curveSystem.Represents c ∧
      c.diskTrace = (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ Set.range σ ∩ K}
  /-- The inner convex polygon `P ⊂ X` strictly contained in `K`. -/
  P : Set X
  /-- Strict containment `closure P ⊆ K`. -/
  closure_P_subset_K : closure P ⊆ K
  /-- The image of `P` under `Φ` as a `ConvexPolygonInDisk curveSystem`. -/
  poly : ConvexPolygonInDisk curveSystem
  /-- Identification of `poly.carrier` with the `Φ`-image of `P`. -/
  poly_carrier : poly.carrier = (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ P}

namespace SurroundingPolygonChart

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonChart X)

/-- Complex disk coordinate of a point `x ∈ P`. -/
def toDiskCoord {x : X} (hx : x ∈ S.P) : ℂ :=
  (S.Φ ⟨x, subset_closure (S.closure_P_subset_K (subset_closure hx))⟩).1

theorem toDiskCoord_mem_poly {x : X} (hx : x ∈ S.P) : S.toDiskCoord hx ∈ S.poly.carrier :=
  S.poly_carrier.symm ▸ ⟨⟨x, subset_closure (S.closure_P_subset_K (subset_closure hx))⟩, hx, rfl⟩

/-- Disk interior point corresponding to `x ∈ P`. -/
def toDiskPt {x : X} (hx : x ∈ S.P) : DiskPt :=
  ⟨S.toDiskCoord hx, S.poly.subset_disk (S.toDiskCoord_mem_poly hx)⟩

/-- Directional pseudometric `d_θ(x, y)` on `P` defined directly from the piecewise-geodesic
`ρ`-arc-length cross-ratio on `∂K` (Subsection 4.1, lines 921–929 of `arXiv:2311.05968`). -/
noncomputable def geoThetaPseudoDist (θ : S.boundary.BoundaryPt) {x y : X}
    (hx : x ∈ S.P) (hy : y ∈ S.P) : ℝ :=
  S.boundary.geoArcCrossRatioDist θ
    (S.boundary.toCircle.symm (S.poly.supportLeft (S.boundary.toCircle θ)))
    (S.boundary.toCircle.symm (S.poly.supportRight (S.boundary.toCircle θ)))
    (S.boundary.toCircle.symm (S.curveSystem.projPt (S.toDiskPt hx) (S.boundary.toCircle θ)))
    (S.boundary.toCircle.symm (S.curveSystem.projPt (S.toDiskPt hy) (S.boundary.toCircle θ)))

/-- By exact scale-invariance, the `∂K` `ρ`-arc-length directional pseudometric agrees identically
with `S.poly.thetaPseudoDist` in the unit disk. -/
theorem geoThetaPseudoDist_eq_thetaPseudoDist (θ : S.boundary.BoundaryPt) {x y : X}
    (hx : x ∈ S.P) (hy : y ∈ S.P) :
    S.geoThetaPseudoDist θ hx hy =
      S.poly.thetaPseudoDist (S.boundary.toCircle θ) (S.toDiskPt hx) (S.toDiskPt hy) := by
  rw [geoThetaPseudoDist, S.boundary.geoArcCrossRatioDist_eq_arcCrossRatioDist]
  simp [ConvexPolygonInDisk.thetaPseudoDist_def]

end SurroundingPolygonChart

/-- A point of the inner polygon `P` equipped with the weighted `∂K` `ρ`-arc-length cross-ratio
metric from Subsection 4.1 (lines 913–938 of `arXiv:2311.05968`). -/
@[ext]
structure SurroundingPolyPoint {X : Type*} [MetricSpace X] (S : SurroundingPolygonChart X)
    (W : WeightedBoundarySet S.poly) where
  /-- The underlying point in `X`. -/
  val : X
  /-- Membership in `P`. -/
  mem : val ∈ S.P

namespace SurroundingPolyPoint

variable {X : Type*} [MetricSpace X] {S : SurroundingPolygonChart X}
  {W : WeightedBoundarySet S.poly}

/-- Map a `SurroundingPolyPoint` to its `PolyPoint S.poly W` image under `Φ`. -/
def toPolyPoint (x : SurroundingPolyPoint S W) : PolyPoint S.poly W :=
  ⟨S.toDiskCoord x.mem, S.toDiskCoord_mem_poly x.mem⟩

@[simp]
theorem toPolyPoint_val (x : SurroundingPolyPoint S W) :
    x.toPolyPoint.val = S.toDiskCoord x.mem := by rfl

/-- The `∂K` `ρ`-arc-length weighted metric `d(x, y) = ∑ w_i d_{θ_i}(x, y)` on `P`. -/
noncomputable def surroundingDist (x y : SurroundingPolyPoint S W) : ℝ :=
  ∑' i : ℕ, W.weight i * S.geoThetaPseudoDist (S.boundary.toCircle.symm (W.theta i)) x.mem y.mem

theorem surroundingDist_eq_polyDist (x y : SurroundingPolyPoint S W) :
    surroundingDist x y = polyDist x.toPolyPoint y.toPolyPoint := by
  have hpt : ∀ z : SurroundingPolyPoint S W, S.toDiskPt z.mem = z.toPolyPoint.toDiskPt :=
    fun _ ↦ Subtype.ext (by rw [PolyPoint.toDiskPt_val]; rfl)
  rw [surroundingDist, polyDist_def]
  refine tsum_congr fun i ↦ ?_
  rw [S.geoThetaPseudoDist_eq_thetaPseudoDist, S.boundary.toCircle.apply_symm_apply, hpt, hpt]

theorem toPolyPoint_injective : Function.Injective (toPolyPoint (S := S) (W := W)) := fun _ _ h ↦
  SurroundingPolyPoint.ext
    (congrArg (Subtype.val : ↥(closure S.K) → X)
      (S.Φ.injective (Subtype.ext (congrArg PolyPoint.val h))))

theorem toPolyPoint_surjective : Function.Surjective (toPolyPoint (S := S) (W := W)) := fun z ↦ by
  obtain ⟨u, huP, hu_eq⟩ := S.poly_carrier ▸ z.mem
  exact ⟨⟨u.1, huP⟩, PolyPoint.ext hu_eq⟩

end SurroundingPolyPoint

/-- Metric space on `SurroundingPolyPoint S W` whose distance is definitionally the `∂K`
`ρ`-arc-length weighted metric `surroundingDist` (Subsection 4.1 of `arXiv:2311.05968`). -/
noncomputable instance instMetricSpaceSurroundingPolyPoint {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonChart X} {W : WeightedBoundarySet S.poly} :
    MetricSpace (SurroundingPolyPoint S W) :=
  (MetricSpace.induced SurroundingPolyPoint.toPolyPoint
      SurroundingPolyPoint.toPolyPoint_injective inferInstance).replaceDist
    SurroundingPolyPoint.surroundingDist
    (funext fun x ↦ funext fun y ↦ SurroundingPolyPoint.surroundingDist_eq_polyDist x y)

@[simp]
theorem dist_surroundingPolyPoint_eq {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonChart X} {W : WeightedBoundarySet S.poly}
    (x y : SurroundingPolyPoint S W) :
    dist x y = SurroundingPolyPoint.surroundingDist x y := by rfl

/-- Isometric equivalence `SurroundingPolyPoint S W ≃ᵢ PolyPoint S.poly W`. -/
noncomputable def surroundingPolyPointIsometry {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonChart X) (W : WeightedBoundarySet S.poly) :
    SurroundingPolyPoint S W ≃ᵢ PolyPoint S.poly W where
  toEquiv := Equiv.ofBijective SurroundingPolyPoint.toPolyPoint
    ⟨SurroundingPolyPoint.toPolyPoint_injective, SurroundingPolyPoint.toPolyPoint_surjective⟩
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦
    (SurroundingPolyPoint.surroundingDist_eq_polyDist x y).symm

/-- `SurroundingPolyPoint S W` is uniquely geodesic (Subsection 4.1, lines 931–938 of
`arXiv:2311.05968`). -/
instance instIsUniquelyGeodesicSpaceSurroundingPolyPoint {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonChart X} {W : WeightedBoundarySet S.poly} :
    Metric.IsUniquelyGeodesicSpace (SurroundingPolyPoint S W) :=
  isUniquelyGeodesicSpace_of_isometryEquiv (surroundingPolyPointIsometry S W)

/-- `SurroundingPolyPoint S W` is a Busemann straight space (Subsection 4.1 of
`arXiv:2311.05968`). -/
instance instIsStraightSpaceSurroundingPolyPoint {X : Type*} [MetricSpace X]
    {S : SurroundingPolygonChart X} {W : WeightedBoundarySet S.poly} :
    Metric.IsStraightSpace (SurroundingPolyPoint S W) :=
  isStraightSpace_of_isometryEquiv (surroundingPolyPointIsometry S W)

/-- `SurroundingPolyPoint S W` is geodesically complete (Subsection 4.1, lines 937–938 of
`arXiv:2311.05968`). -/
theorem isGeodesicallyComplete_surroundingPolyPoint {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonChart X) (W : WeightedBoundarySet S.poly) :
    TauCeti.IsGeodesicallyComplete (SurroundingPolyPoint S W) :=
  (isGeodesicallyComplete_polyPoint S.poly W).of_isometryEquiv
    (surroundingPolyPointIsometry S W).symm

/-- The metric topology on `SurroundingPolyPoint S W` is homeomorphic to the subspace topology of
`↥S.P` in `(X, ρ)`. -/
noncomputable def surroundingPolyPointHomeomorph {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonChart X) (W : WeightedBoundarySet S.poly) :
    SurroundingPolyPoint S W ≃ₜ ↥S.P := by
  let f : ↥S.P → ↥S.poly.carrier := fun x ↦ ⟨S.toDiskCoord x.2, S.toDiskCoord_mem_poly x.2⟩
  have hinj : Function.Injective f := fun x y h ↦ by
    have h1 : (S.Φ ⟨x.1, subset_closure (S.closure_P_subset_K (subset_closure x.2))⟩).1 =
        (S.Φ ⟨y.1, subset_closure (S.closure_P_subset_K (subset_closure y.2))⟩).1 :=
      congrArg (fun w : ↥S.poly.carrier ↦ w.1) h
    have h2 : (⟨x.1, subset_closure (S.closure_P_subset_K (subset_closure x.2))⟩ :
        ↥(closure S.K)) = ⟨y.1, subset_closure (S.closure_P_subset_K (subset_closure y.2))⟩ :=
      S.Φ.injective (Subtype.ext h1)
    exact Subtype.ext (congrArg (fun w : ↥(closure S.K) ↦ w.1) h2)
  have hsurj : Function.Surjective f := fun z ↦ by
    have hz : z.1 ∈ (fun u : ↥(closure S.K) ↦ (S.Φ u).1) ''
        {u : ↥(closure S.K) | u.1 ∈ S.P} := S.poly_carrier ▸ z.2
    obtain ⟨u, huP, hu_eq⟩ := hz
    exact ⟨⟨u.1, huP⟩, Subtype.ext hu_eq⟩
  have hind : Topology.IsInducing f :=
    (Topology.IsInducing.subtypeVal.of_comp_iff).mp
      ((Topology.IsInducing.subtypeVal.comp S.Φ.isEmbedding.isInducing).comp
        ((Topology.IsInducing.subtypeVal.of_comp_iff).mp Topology.IsInducing.subtypeVal))
  exact ((surroundingPolyPointIsometry S W).toHomeomorph.trans (polyPointHomeomorph S.poly W)).trans
    ((Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind).symm

/-- Geodesic line characterization for the surrounding-polygon `∂K` `ρ`-arc-length metric
(Subsection 4.1, lines 931–938 of `arXiv:2311.05968`). -/
theorem isIsometricLine_surroundingPolyPoint_iff_inter {X : Type*} [MetricSpace X]
    (S : SurroundingPolygonChart X) (W : WeightedBoundarySet S.poly) (T : Set X) :
    (∃ γ : ℝ → SurroundingPolyPoint S W, Metric.IsIsometricLine γ ∧
        Set.range (fun t ↦ (γ t).val) = T) ↔
      ∃ σ : ℝ → X, Metric.IsIsometricLine σ ∧ (Set.range σ ∩ S.P).Nonempty ∧
        T = Set.range σ ∩ S.P := by
  have hP_sub_K : S.P ⊆ S.K := fun x hx ↦ S.closure_P_subset_K (subset_closure hx)
  have hΦ_inj : ∀ {x y : ↥(closure S.K)}, (S.Φ x).1 = (S.Φ y).1 → x.1 = y.1 := fun h ↦
    congrArg Subtype.val (S.Φ.injective (Subtype.ext h))
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨c, hc_rep, hrange⟩ := isIsometricLine_polyPoint_range_eq_curve_inter
      (isIsometricLine_comp_isometryEquiv (surroundingPolyPointIsometry S W) hγ)
    obtain ⟨σ, hσ, htr⟩ := S.represents_imp_line hc_rep
    rw [htr] at hrange
    have heq : Set.range (fun t ↦ (γ t).val) = Set.range σ ∩ S.P := by
      ext x; constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨⟨u, hu, hu_eq⟩, _⟩ : (surroundingPolyPointIsometry S W (γ t)).val ∈
            ((fun u : ↥(closure S.K) ↦ (S.Φ u).1) ''
              {u : ↥(closure S.K) | u.1 ∈ Set.range σ ∩ S.K}) ∩ S.poly.carrier := by
          rw [← hrange]; exact ⟨t, mem_univ t, rfl⟩
        have hu_eq' : u.1 = (γ t).val := hΦ_inj hu_eq
        exact ⟨by dsimp only; rw [← hu_eq']; exact hu.1, (γ t).mem⟩
      · rintro ⟨hxσ, hxP⟩
        obtain ⟨t, -, ht⟩ : S.toDiskCoord hxP ∈
            (fun t ↦ ((surroundingPolyPointIsometry S W ∘ γ) t).val) '' univ := by
          rw [hrange]
          exact ⟨⟨⟨x, subset_closure (hP_sub_K hxP)⟩, ⟨hxσ, hP_sub_K hxP⟩, rfl⟩,
            S.toDiskCoord_mem_poly hxP⟩
        exact ⟨t, hΦ_inj ht⟩
    exact ⟨σ, hσ, ⟨(γ 0).val, heq ▸ ⟨0, rfl⟩⟩, heq⟩
  · rintro ⟨σ, hσ, ⟨x₀, ⟨t₀, rfl⟩, hx₀P⟩, rfl⟩
    obtain ⟨c, hc_rep, htr⟩ := S.line_imp_represents hσ ⟨σ t₀, ⟨t₀, rfl⟩, hP_sub_K hx₀P⟩
    have hopen_P : IsOpen S.P := by
      have hpre : {u : ↥(closure S.K) | u.1 ∈ S.P} =
          (fun u : ↥(closure S.K) ↦ (S.Φ u).1) ⁻¹' S.poly.carrier := by
        ext u; simp only [mem_ofPred_eq, mem_preimage, S.poly_carrier, mem_image]
        exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨v, hv, heq⟩ ↦ (hΦ_inj heq) ▸ hv⟩
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hpre ▸
        S.poly.isOpen.preimage (continuous_subtype_val.comp S.Φ.continuous))
      have hP_eq : S.P = U ∩ S.K := by
        ext x; refine ⟨fun hxP ↦ ?_, fun ⟨hxU, hxK⟩ ↦ ?_⟩
        · have hxK := hP_sub_K hxP
          exact ⟨(show (⟨x, subset_closure hxK⟩ : ↥(closure S.K)) ∈ Subtype.val ⁻¹' U from
            hU_eq ▸ hxP), hxK⟩
        · exact show (⟨x, subset_closure hxK⟩ : ↥(closure S.K)) ∈
            {u : ↥(closure S.K) | u.1 ∈ S.P} from hU_eq ▸ hxU
      rw [hP_eq]; exact hU_open.inter S.isOpen_K
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (hopen_P.preimage (Metric.isIsometricLine_iff_isometry.mp hσ).continuous) t₀ hx₀P
    let t₁ : ℝ := t₀ + δ / 2
    have ht₁P : σ t₁ ∈ S.P := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t₁ - t₀ = δ / 2 by simp [t₁],
        abs_of_pos (by linarith)]
      linarith)
    have hne_pts : σ t₀ ≠ σ t₁ := fun h ↦ by
      have hd := Metric.isIsometricLine_iff.mp hσ t₀ t₁
      rw [h, dist_self, show t₀ - t₁ = -(δ / 2) by simp [t₁], abs_neg,
        abs_of_pos (by linarith)] at hd
      linarith
    let p₀ : PolyPoint S.poly W := ⟨S.toDiskCoord hx₀P, S.toDiskCoord_mem_poly hx₀P⟩
    let p₁ : PolyPoint S.poly W := ⟨S.toDiskCoord ht₁P, S.toDiskCoord_mem_poly ht₁P⟩
    have hp01 : p₀ ≠ p₁ := fun h ↦ hne_pts (hΦ_inj (congrArg PolyPoint.val h))
    obtain ⟨γ', hγ'_line, _, _, hγ'_range⟩ := exists_isIsometricLine_through hp01
    have hp01' : p₀.toDiskPt ≠ p₁.toDiskPt := fun h ↦
      hp01 (PolyPoint.ext (by simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h))
    have hp₀_tr : p₀.toDiskPt.1 ∈ c.diskTrace := by
      rw [htr, PolyPoint.toDiskPt_val]
      exact ⟨⟨σ t₀, subset_closure (hP_sub_K hx₀P)⟩, ⟨⟨t₀, rfl⟩, hP_sub_K hx₀P⟩, rfl⟩
    have hp₁_tr : p₁.toDiskPt.1 ∈ c.diskTrace := by
      rw [htr, PolyPoint.toDiskPt_val]
      exact ⟨⟨σ t₁, subset_closure (hP_sub_K ht₁P)⟩, ⟨⟨t₁, rfl⟩, hP_sub_K ht₁P⟩, rfl⟩
    have himg : (S.curveSystem.curveThrough hp01').image = c.image :=
      S.curveSystem.unique_of_disk' (S.curveSystem.curveThrough_represents hp01') hc_rep
        p₀.toDiskPt.2 p₁.toDiskPt.2 (Subtype.coe_ne_coe.mpr hp01')
        (S.curveSystem.left_mem_curveThrough hp01') (S.curveSystem.right_mem_curveThrough hp01')
        hp₀_tr.1 hp₁_tr.1
    rw [(ProperDiskCurve.diskTrace_eq_of_image_eq himg).trans htr] at hγ'_range
    let γ : ℝ → SurroundingPolyPoint S W := (surroundingPolyPointIsometry S W).symm ∘ γ'
    have hγ_disk : ∀ t : ℝ, S.toDiskCoord (γ t).mem = (γ' t).val := fun t ↦
      congrArg PolyPoint.val ((surroundingPolyPointIsometry S W).apply_symm_apply (γ' t))
    refine ⟨γ, isIsometricLine_comp_isometryEquiv (surroundingPolyPointIsometry S W).symm hγ'_line,
      ?_⟩
    ext x; constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨⟨u, hu, hu_eq⟩, _⟩ : S.toDiskCoord (γ t).mem ∈
          ((fun u : ↥(closure S.K) ↦ (S.Φ u).1) ''
            {u : ↥(closure S.K) | u.1 ∈ Set.range σ ∩ S.K}) ∩ S.poly.carrier := by
        rw [hγ_disk t, ← hγ'_range]; exact ⟨t, mem_univ t, rfl⟩
      have hu_eq' : u.1 = (γ t).val := hΦ_inj hu_eq
      exact ⟨by dsimp only; rw [← hu_eq']; exact hu.1, (γ t).mem⟩
    · rintro ⟨hxσ, hxP⟩
      obtain ⟨t, -, ht⟩ : S.toDiskCoord hxP ∈ (fun t ↦ (γ' t).val) '' univ := by
        rw [hγ'_range]
        exact ⟨⟨⟨x, subset_closure (hP_sub_K hxP)⟩, ⟨hxσ, hP_sub_K hxP⟩, rfl⟩,
          S.toDiskCoord_mem_poly hxP⟩
      exact ⟨t, hΦ_inj ((hγ_disk t).trans ht)⟩

/-- Wiring with `exists_surrounding_convexPolygon`: every convex polygon `P` in a `(G1)–(G3)`
geodesic plane `G` admits a surrounding convex polygon `K` with `closure P ⊆ K`
(Section 4.1 Lemma of `arXiv:2311.05968`). -/
theorem exists_surrounding_polygon_in_geodesicPlane {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem) :
    ∃ K : ConvexPolygonInDisk G.toCurveSystem, closure P.carrier ⊆ K.carrier :=
  G.exists_surrounding_convexPolygon P

end SurroundingPolygonMetric

/-! ### 5. Non-Vacuity Instantiation on `kleinDiskPlane` and Euclidean Square Boundary -/

section NonVacuity

private lemma klein_curve_image_eq_chord {c : ProperDiskCurve}
    (hc : kleinDiskPlane.toCurveSystem.Represents c) :
    c.image = (euclideanChord c.startPt c.endPt c.startPt_ne_endPt).image := by
  have heuc : euclideanCurveSystem.Represents c :=
    (kleinDiskPlane_represents_iff_euclideanCurveSystem c).mp hc
  set a := c.startPt; set b := c.endPt; have hab : a ≠ b := c.startPt_ne_endPt
  have hsub : c.image ⊆ (euclideanChord a b hab).image := by
    rintro _ ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · exact ⟨0, by rw [ht0, euclideanChord_apply]; simp [a, ProperDiskCurve.coe_startPt]⟩
    · by_cases ht1 : t = 1
      · exact ⟨1, by rw [ht1, euclideanChord_apply]; simp [b, ProperDiskCurve.coe_endPt]⟩
      · have hzD : c.toFun t ∈ Disk2D := c.interior_mem_disk t ht0 ht1
        have hproj : euclideanCurveSystem.projPt ⟨c.toFun t, hzD⟩ a = b :=
          euclideanCurveSystem.projPt_eq_of_represents heuc ⟨t, rfl⟩
            (ProperDiskCurve.endpoints_def c)
        obtain ⟨s, hs1, hs_eq⟩ := euclideanCurveSystem_projPt_collinear ⟨c.toFun t, hzD⟩ a
        rw [hproj] at hs_eq
        refine ⟨⟨1 / s, by positivity, (div_le_one (by linarith)).mpr hs1.le⟩, ?_⟩
        rw [euclideanChord_apply]
        change (1 - 1 / s) • a.1 + (1 / s) • b.1 = c.toFun t
        rw [hs_eq, smul_add, smul_smul, one_div_mul_cancel (by linarith : s ≠ 0)]
        module
  apply Subset.antisymm hsub
  rintro _ ⟨r, rfl⟩
  let f : unitInterval → ℝ :=
    fun t ↦ ((c.toFun t - a.1) * starRingEnd ℂ (b.1 - a.1)).re / ‖b.1 - a.1‖ ^ 2
  have hba : ‖b.1 - a.1‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)))).ne'
  have hfc : Continuous f := by
    refine (Complex.continuous_re.comp (((c.continuous_toFun.sub continuous_const).mul
      continuous_const))).div_const _
  have hf_eq : ∀ t : unitInterval, c.toFun t = (1 - f t) • a.1 + f t • b.1 := fun t ↦ by
    obtain ⟨u, hu⟩ := hsub ⟨t, rfl⟩
    have hcu : c.toFun t - a.1 = (u : ℝ) • (b.1 - a.1) := by
      rw [← hu, euclideanChord_apply]; module
    have hft : f t = (u : ℝ) := by
      dsimp only [f]; rw [hcu, Complex.real_smul, mul_assoc, Complex.mul_conj',
        show (((u : ℝ) : ℂ) * ((‖b.1 - a.1‖ : ℂ) ^ 2)).re = (u : ℝ) * ‖b.1 - a.1‖ ^ 2 by
          norm_cast]
      exact mul_div_cancel_right₀ _ hba
    rw [hft, ← hu, euclideanChord_apply]
  have hf0 : f 0 = 0 := by
    have h0 : c.toFun 0 = a.1 := rfl
    simp [f, h0]
  have hf1 : f 1 = 1 := by
    have h1 : c.toFun 1 = b.1 := rfl
    dsimp only [f]; rw [h1, Complex.mul_conj']
    rw [show ((‖b.1 - a.1‖ : ℂ) ^ 2).re = ‖b.1 - a.1‖ ^ 2 by norm_cast]
    exact div_self hba
  have hr_mem : (r : ℝ) ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact r.2
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
    hfc.continuousOn hr_mem
  exact ⟨t, by rw [hf_eq t, ht, euclideanChord_apply]⟩

private lemma klein_seg_eq_segment (x y : DiskPt) :
    kleinDiskPlane.toCurveSystem.seg x y = segment ℝ x.1 y.1 := by
  by_cases hxy : x = y
  · subst hxy; simp [segment_same]
  · set c := kleinDiskPlane.toCurveSystem.curveThrough hxy
    have hc_rep := kleinDiskPlane.toCurveSystem.curveThrough_represents hxy
    have himg := klein_curve_image_eq_chord hc_rep
    set e := euclideanChord c.startPt c.endPt c.startPt_ne_endPt
    have he_rep : kleinDiskPlane.toCurveSystem.Represents e := hc_rep.of_image_eq himg.symm
    obtain ⟨s, hs⟩ : x.1 ∈ e.image := himg ▸ kleinDiskPlane.toCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ : y.1 ∈ e.image := himg ▸ kleinDiskPlane.toCurveSystem.right_mem_curveThrough hxy
    rw [kleinDiskPlane.toCurveSystem.seg_eq_subsegment_of_represents he_rep hs ht,
      ProperDiskCurve.subsegment_def]
    have hst_ne : (s : ℝ) ≠ (t : ℝ) := fun h ↦
      hxy (Subtype.ext (hs.symm.trans ((congrArg e.toFun (Subtype.ext h)).trans ht)))
    ext z; simp only [mem_image, mem_uIcc, segment_eq_image, mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hα : ((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := by
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : (s : ℝ) ≤ (u : ℝ) := h1
          have h2' : (u : ℝ) ≤ (t : ℝ) := h2
          have hp : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne (h1'.trans h2') hst_ne)
          exact ⟨div_nonneg (sub_nonneg.mpr h1') hp.le, (div_le_one hp).mpr (by linarith)⟩
        · have h1' : (t : ℝ) ≤ (u : ℝ) := h1
          have h2' : (u : ℝ) ≤ (s : ℝ) := h2
          have hn : (t : ℝ) - (s : ℝ) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne (h1'.trans h2') hst_ne.symm)
          exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2') hn.le,
            (div_le_one_of_neg hn).mpr (by linarith)⟩
      refine ⟨((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)), hα, ?_⟩
      rw [← hs, ← ht]; simp only [e, euclideanChord_apply]
      set α := ((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))
      have hu_eq : (u : ℝ) = (1 - α) * (s : ℝ) + α * (t : ℝ) := by
        dsimp only [α]; field_simp [sub_ne_zero.mpr hst_ne.symm]; ring
      have h1u : 1 - (u : ℝ) = (1 - α) * (1 - (s : ℝ)) + α * (1 - (t : ℝ)) := by linarith
      rw [h1u, hu_eq]; module
    · rintro ⟨α, hα, rfl⟩
      let uR : ℝ := (1 - α) * (s : ℝ) + α * (t : ℝ)
      have hu_mem : uR ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hα.1, hα.2, s.2.1, t.2.1], by nlinarith [hα.1, hα.2, s.2.2, t.2.2]⟩
      refine ⟨⟨uR, hu_mem⟩, ?_, ?_⟩
      · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
        · exact Or.inl ⟨by change (s : ℝ) ≤ uR; nlinarith [hα.1, hα.2],
            by change uR ≤ (t : ℝ); nlinarith [hα.1, hα.2]⟩
        · exact Or.inr ⟨by change (t : ℝ) ≤ uR; nlinarith [hα.1, hα.2],
            by change uR ≤ (s : ℝ); nlinarith [hα.1, hα.2]⟩
      · rw [← hs, ← ht]; simp only [e, euclideanChord_apply]
        have h1u : 1 - uR = (1 - α) * (1 - (s : ℝ)) + α * (1 - (t : ℝ)) := by dsimp only [uR]; ring
        change (1 - uR) • c.startPt.1 + uR • c.endPt.1 = _
        rw [h1u]; dsimp only [uR]; module

private noncomputable def squareVert (i : Fin 4) : DiskPt :=
  match i with
  | ⟨0, _⟩ => ⟨⟨-1 / 2, -1 / 2⟩, by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      norm_num⟩
  | ⟨1, _⟩ => ⟨⟨1 / 2, -1 / 2⟩, by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      norm_num⟩
  | ⟨2, _⟩ => ⟨⟨1 / 2, 1 / 2⟩, by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      norm_num⟩
  | ⟨3, _⟩ => ⟨⟨-1 / 2, 1 / 2⟩, by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      norm_num⟩

private lemma square_boundary_eq_iUnion_lineMap :
    {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2)} =
      ⋃ i : Fin 4, AffineMap.lineMap (squareVert i).1
        (squareVert ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩).1 '' Icc (0 : ℝ) 1 := by
  ext z
  simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc, AffineMap.lineMap_apply_module]
  constructor
  · rintro ⟨hre, him, hbd⟩
    have hre' := abs_le.mp hre; have him' := abs_le.mp him
    rcases hbd with h | h
    · rcases eq_or_eq_neg_of_abs_eq h with hr | hr
      · refine ⟨⟨1, by omega⟩, z.im + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;> simp [squareVert, hr] <;> ring
      · refine ⟨⟨3, by omega⟩, 1 / 2 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;> simp [squareVert, hr] <;> ring
    · rcases eq_or_eq_neg_of_abs_eq h with hi | hi
      · refine ⟨⟨2, by omega⟩, 1 / 2 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;> simp [squareVert, hi] <;> ring
      · refine ⟨⟨0, by omega⟩, z.re + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext <;> simp [squareVert, hi] <;> ring
  · rintro ⟨i, u, hu, rfl⟩
    fin_cases i <;>
      simp only [squareVert, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, add_zero, abs_le]
    · exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩,
        ⟨by linarith, by linarith⟩, Or.inr (by ring_nf; norm_num)⟩
    · exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [hu.1], by linarith [hu.2]⟩, Or.inl (by ring_nf; norm_num)⟩
    · exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩,
        ⟨by linarith, by linarith⟩, Or.inr (by ring_nf; norm_num)⟩
    · exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [hu.2], by linarith [hu.1]⟩, Or.inl (by ring_nf; norm_num)⟩

/-- The open square `(-1/2, 1/2) × (-1/2, 1/2) ⊂ Disk2D` as a genuine `ConvexPolygonInDisk` in the
Klein hyperbolic plane `kleinDiskPlane`. -/
noncomputable def kleinSquarePolygon : ConvexPolygonInDisk kleinDiskPlane.toCurveSystem where
  carrier := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2}
  subset_disk z hz := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    have := abs_lt.mp hz.1; have := abs_lt.mp hz.2; nlinarith
  isOpen := (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  nonempty := ⟨0, by norm_num⟩
  isConvex := by
    refine ⟨fun z hz ↦ ?_, fun x y hx hy z hz ↦ ?_⟩
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm,
        Complex.normSq_apply]
      have := abs_lt.mp hz.1; have := abs_lt.mp hz.2; nlinarith
    · rw [klein_seg_eq_segment] at hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hxre := abs_lt.mp hx.1; have hxim := abs_lt.mp hx.2
      have hyre := abs_lt.mp hy.1; have hyim := abs_lt.mp hy.2
      simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
        Complex.mul_im, add_zero, abs_lt]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  numSides := 4
  three_le := by omega
  verts := squareVert
  verts_ne_next i := by
    fin_cases i <;> intro h <;>
      have hv := congrArg (fun p : DiskPt ↦ (p.1.re, p.1.im)) h <;>
      norm_num [squareVert] at hv
  frontier_eq := by
    have hS_open : IsOpen {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hcl : closure {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} =
        {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2} := by
      apply Subset.antisymm
      · exact closure_minimal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
          ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
            (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
      · intro z hz; rw [Metric.mem_closure_iff]; intro ε hε
        let t : ℝ := max (1 - ε / 2) (1 / 2)
        have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_right _ _)
        have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
        refine ⟨t • z, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul,
            abs_of_nonneg ht0]
          exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
        · rw [dist_eq_norm, show z - t • z = (1 - t) • z by module, norm_smul,
            Real.norm_of_nonneg (by linarith)]
          have hnz : ‖z‖ ≤ 1 := by
            rw [← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
            have := abs_le.mp hz.1; have := abs_le.mp hz.2; nlinarith
          nlinarith [le_max_left (1 - ε / 2) (1 / 2)]
    have hfr : frontier {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} =
        {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2)} := by
      ext z; simp only [frontier, hS_open.interior_eq, hcl, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        refine ⟨h1, h2, ?_⟩
        by_contra h; push Not at h
        exact hnot ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2⟩
      · rintro ⟨h1, h2, h3 | h3⟩
        · exact ⟨⟨h1, h2⟩, fun ⟨ha, _⟩ ↦ by linarith⟩
        · exact ⟨⟨h1, h2⟩, fun ⟨_, hb⟩ ↦ by linarith⟩
    rw [hfr, square_boundary_eq_iUnion_lineMap]
    refine iUnion_congr fun i ↦ ?_
    rw [klein_seg_eq_segment]
    ext w; simp [segment_eq_image, AffineMap.lineMap_apply_module]

/-- Non-vacuity of `PlanePolyPoint` on the Klein hyperbolic plane `kleinDiskPlane`. -/
theorem nonempty_planePolyPoint_kleinDiskPlane :
    ∃ W : WeightedBoundarySet kleinSquarePolygon,
      Nonempty (PlanePolyPoint kleinDiskPlane kleinSquarePolygon W) := by
  obtain ⟨W⟩ := nonempty_weightedBoundarySet kleinSquarePolygon
  refine ⟨W, ⟨⟨⟨0, by rw [unitDiskDomain_carrier]; exact Metric.mem_ball_self zero_lt_one⟩, ?_⟩⟩⟩
  rw [kleinDiskPlane_diskMap_apply]
  change |((0 : ℂ).re)| < 1 / 2 ∧ |((0 : ℂ).im)| < 1 / 2
  norm_num

/-- Non-vacuity of `GeodesicPolygonBoundary` on the Euclidean unit square boundary in `ℂ`. -/
noncomputable def squareGeodesicBoundary : GeodesicPolygonBoundary ℂ where
  carrier := {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2)}
  numSides := 4
  three_le := by omega
  vert i := (squareVert i).1
  vert_ne_next i := by
    fin_cases i <;> intro h <;>
      have hv := congrArg (fun z : ℂ ↦ (z.re, z.im)) h <;>
      norm_num [squareVert] at hv
  side i := AffineMap.lineMap (squareVert i).1
    (squareVert ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩).1
  isGeodesicSegment_side i := TauCeti.isGeodesicSegment_lineMap _ _
  carrier_eq := square_boundary_eq_iUnion_lineMap
  disjoint_halfOpenSides := by
    intro j k hjk; rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    fin_cases j <;> fin_cases k
    all_goals first
      | exact hjk rfl
      | (have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
         simp only [AffineMap.lineMap_apply_module, squareVert, Complex.add_re, Complex.real_smul,
           Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
           Complex.add_im, Complex.mul_im, add_zero] at hre him
         linarith [hu.1, hu.2, hv.1, hv.2])

private lemma euclidean_seg_eq_segment (x y : DiskPt) :
    euclideanCurveSystem.seg x y = segment ℝ x.1 y.1 := by
  rw [← klein_seg_eq_segment x y]
  by_cases hxy : x = y
  · subst hxy; simp
  · set c₁ := euclideanCurveSystem.curveThrough hxy
    set c₂ := kleinDiskPlane.toCurveSystem.curveThrough hxy
    have hc₁_rep := euclideanCurveSystem.curveThrough_represents hxy
    have hc₂_rep := (kleinDiskPlane_represents_iff_euclideanCurveSystem c₂).mp
      (kleinDiskPlane.toCurveSystem.curveThrough_represents hxy)
    have himg : c₁.image = c₂.image :=
      euclideanCurveSystem.unique_of_disk' hc₁_rep hc₂_rep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
        (euclideanCurveSystem.left_mem_curveThrough hxy)
        (euclideanCurveSystem.right_mem_curveThrough hxy)
        (kleinDiskPlane.toCurveSystem.left_mem_curveThrough hxy)
        (kleinDiskPlane.toCurveSystem.right_mem_curveThrough hxy)
    obtain ⟨s₁, hs₁⟩ := euclideanCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t₁, ht₁⟩ := euclideanCurveSystem.right_mem_curveThrough hxy
    obtain ⟨s₂, hs₂⟩ := kleinDiskPlane.toCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t₂, ht₂⟩ := kleinDiskPlane.toCurveSystem.right_mem_curveThrough hxy
    rw [euclideanCurveSystem.seg_eq_subsegment_of_represents hc₁_rep hs₁ ht₁,
      kleinDiskPlane.toCurveSystem.seg_eq_subsegment_of_represents
        (kleinDiskPlane.toCurveSystem.curveThrough_represents hxy) hs₂ ht₂]
    exact ProperDiskCurve.subsegment_eq_of_image_eq himg (hs₁.trans hs₂.symm) (ht₁.trans ht₂.symm)

/-- The open square `(-1/2, 1/2) × (-1/2, 1/2) ⊂ Disk2D` as a genuine `ConvexPolygonInDisk` for
`euclideanCurveSystem`, providing an unconditional non-vacuity witness for `PolyPoint` and
Theorem `\ref{nonisometric}` (`not_isometric_hilbertDomain`). -/
noncomputable def euclideanSquarePolygon : ConvexPolygonInDisk euclideanCurveSystem where
  carrier := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2}
  subset_disk := kleinSquarePolygon.subset_disk
  isOpen := kleinSquarePolygon.isOpen
  nonempty := kleinSquarePolygon.nonempty
  isConvex := by
    refine ⟨kleinSquarePolygon.subset_disk, fun x y hx hy z hz ↦ ?_⟩
    rw [euclidean_seg_eq_segment] at hz
    rw [← klein_seg_eq_segment x y] at hz
    exact kleinSquarePolygon.isConvex.2 x y hx hy hz
  numSides := 4
  three_le := by omega
  verts := squareVert
  verts_ne_next := kleinSquarePolygon.verts_ne_next
  frontier_eq := by
    have hfr := kleinSquarePolygon.frontier_eq
    change frontier {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} = _ at hfr
    rw [hfr]
    refine iUnion_congr fun i ↦ ?_
    rw [klein_seg_eq_segment, euclidean_seg_eq_segment]
    rfl

/-- Unconditional non-vacuity witness for `PolyPoint` on `euclideanCurveSystem`. -/
theorem nonempty_polyPoint_euclideanSquare :
    ∃ W : WeightedBoundarySet euclideanSquarePolygon,
      Nonempty (PolyPoint euclideanSquarePolygon W) := by
  obtain ⟨W⟩ := nonempty_weightedBoundarySet euclideanSquarePolygon
  refine ⟨W, ⟨⟨0, ?_⟩⟩⟩
  change |((0 : ℂ).re)| < 1 / 2 ∧ |((0 : ℂ).im)| < 1 / 2
  norm_num

end NonVacuity

end Papers.arxiv_2311_05968
