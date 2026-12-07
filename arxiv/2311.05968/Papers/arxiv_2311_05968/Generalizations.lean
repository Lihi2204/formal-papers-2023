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

public import Papers.arxiv_2311_05968.PrescribedGeodesics
public import Papers.arxiv_2311_05968.SurroundingPolygon
public import Papers.arxiv_2311_05968.KleinDiskPlane
public import Papers.arxiv_2311_05968.GeodesicPolygonBoundary
public import Papers.arxiv_2311_05968.SurroundingPolygonGeodesics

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
- **Subsection 4.1 (`GeodesicPolygonBoundary`, `SurroundingPolygonData`, `SurroundingPolyPoint`)**:
  defines piecewise-geodesic boundary `ρ`-arc-length `geoCwArcLen`, `geoArcLenAvoiding`,
  `geoBoundaryCrossRatio`, `geoArcCrossRatioDist`, and the constant-speed rescaling homeomorphism
  `toCircle : ∂K ≃ₜ CirclePt`, proves exact scale-invariance, shows via
  `isEmpty_surroundingPolygonChart` why `(C2)` on `∂K` fails in every uniquely geodesic plane, and
  wires `GeodesicPlaneG123` + `exists_surrounding_convexPolygon_disjoint_sides` into
  `SurroundingPolygonData` (`toSurroundingPolygonData`,
  `exists_surroundingPolygonMetric_of_geodesicPlane`) via
  `SurroundingPolygonGeometry`–`SurroundingPolygonGeodesics` without assuming `(C2)` on `∂K`.
- **Non-vacuity**: `kleinSquarePolygon`, `nonempty_planePolyPoint_kleinDiskPlane`,
  `squareGeodesicBoundary`, `euclideanSquarePolygon`, `nonempty_polyPoint_euclideanSquare`,
  `kleinSurroundingData`, `nonempty_surroundingPolyPoint_klein`, `euclideanSurroundingData`, and
  `nonempty_surroundingPolyPoint_euclidean`.
-/

public section

open Filter Set Topology
open scoped unitInterval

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
    (toPolyPoint : PlanePolyPoint G P W → PolyPoint P W) =
      fun x ↦ ⟨G.diskMap x.val, x.mem⟩ := by rfl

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
    TauCeti.IsGeodesicSpace (PlanePolyPoint G P W) :=
  (@instIsUniquelyGeodesicSpacePlanePolyPoint _ _ G P W).toIsGeodesicSpace

/-- `PlanePolyPoint G P W` is uniquely geodesic. -/
theorem isUniquelyGeodesicSpace_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    Metric.IsUniquelyGeodesicSpace (PlanePolyPoint G P W) :=
  inferInstanceAs (Metric.IsUniquelyGeodesicSpace (PlanePolyPoint G P W))

/-- `PlanePolyPoint G P W` is a Busemann straight space. -/
theorem isStraightSpace_planePolyPoint {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    (P : ConvexPolygonInDisk G.toCurveSystem) (W : WeightedBoundarySet P) :
    Metric.IsStraightSpace (PlanePolyPoint G P W) :=
  inferInstanceAs (Metric.IsStraightSpace (PlanePolyPoint G P W))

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
    ∃ line : ℝ → X, Metric.IsIsometricLine line ∧
      Set.range (fun t ↦ (γ t).val) =
        Set.range line ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  obtain ⟨c, hc_rep, hrange⟩ := isIsometricLine_polyPoint_range_eq_curve_inter
    (isIsometricLine_comp_isometryEquiv (planePolyPointIsometry G P W) hγ)
  obtain ⟨c₀, hc₀, himg⟩ := (CurveSystem.represents_def _ _).mp hc_rep
  obtain ⟨line, hline, htr, _, _⟩ := (G.mem_toCurveSystem_curves_iff c₀).mp hc₀
  rw [(ProperDiskCurve.diskTrace_eq_of_image_eq himg).trans htr] at hrange
  refine ⟨line, hline, ?_⟩
  ext x; constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨y, hy, hxy⟩, hP⟩ :
        G.diskMap (γ t).val ∈ (G.diskMap '' Set.range line) ∩ P.carrier := by
      rw [← hrange]; exact ⟨t, mem_univ t, rfl⟩
    have hyeq : y = (γ t).val := G.diskMap_injective hxy
    exact ⟨by dsimp only; rwa [← hyeq], hP⟩
  · rintro ⟨hxline, hxP⟩
    obtain ⟨t, -, ht⟩ :
        G.diskMap x ∈ (fun t ↦ ((planePolyPointIsometry G P W ∘ γ) t).val) '' univ := by
      rw [hrange]; exact ⟨⟨x, hxline, rfl⟩, hxP⟩
    exact ⟨t, G.diskMap_injective ht⟩

/-- Conversely, for every bi-infinite isometric line `σ` in `(X, ρ)` meeting `P_X`, the
intersection `range σ ∩ P_X` is traced by an isometric line in `PlanePolyPoint G P W`. -/
theorem exists_isIsometricLine_planePolyPoint_of_isIsometricLine {X : Type*} [MetricSpace X]
    {G : GeodesicPlaneG123 X} {P : ConvexPolygonInDisk G.toCurveSystem}
    {W : WeightedBoundarySet P} {line : ℝ → X} (hline : Metric.IsIsometricLine line)
    (hne : (Set.range line ∩ {x : X | G.diskMap x ∈ P.carrier}).Nonempty) :
    ∃ γ : ℝ → PlanePolyPoint G P W, Metric.IsIsometricLine γ ∧
      Set.range (fun t ↦ (γ t).val) =
        Set.range line ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  obtain ⟨x₀, ⟨t₀, rfl⟩, hx₀P⟩ := hne
  have hcont_line : Continuous (fun t : ℝ ↦ G.diskMap (line t)) :=
    (isEmbedding_diskMap G).continuous.comp
      (Metric.isIsometricLine_iff_isometry.mp hline).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (P.isOpen.preimage hcont_line) t₀ hx₀P
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁P : G.diskMap (line t₁) ∈ P.carrier := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show t₁ - t₀ = δ / 2 by simp [t₁],
      abs_of_pos (by linarith)]
    linarith)
  have hne_pts : line t₀ ≠ line t₁ := fun h ↦ by
    have hd := Metric.isIsometricLine_iff.mp hline t₀ t₁
    rw [h, dist_self, show t₀ - t₁ = -(δ / 2) by simp [t₁], abs_neg,
      abs_of_pos (by linarith)] at hd
    linarith
  let p₀ : PolyPoint P W := ⟨G.diskMap (line t₀), hx₀P⟩
  let p₁ : PolyPoint P W := ⟨G.diskMap (line t₁), ht₁P⟩
  have hp01 : p₀ ≠ p₁ := fun h ↦ hne_pts (G.diskMap_injective (congrArg PolyPoint.val h))
  obtain ⟨γ', hγ'_line, _, _, hγ'_range⟩ := exists_isIsometricLine_through hp01
  obtain ⟨c, htr_raw, hbot_raw, htop_raw⟩ := G.line_compactifies hline
  have htr : c.diskTrace = G.diskMap '' Set.range line := by
    rw [GeodesicPlaneG123.diskMap_def]; exact htr_raw
  have hbot : Tendsto (fun t ↦ G.diskMap (line t)) atBot (𝓝 c.startPt.1) := by
    simpa only [GeodesicPlaneG123.diskMap_def] using hbot_raw
  have htop : Tendsto (fun t ↦ G.diskMap (line t)) atTop (𝓝 c.endPt.1) := by
    simpa only [GeodesicPlaneG123.diskMap_def] using htop_raw
  have hc_rep : G.toCurveSystem.Represents c :=
    CurveSystem.represents_of_mem ((G.mem_toCurveSystem_curves_iff c).mpr
      ⟨line, hline, htr, hbot, htop⟩)
  have hp01' : p₀.toDiskPt ≠ p₁.toDiskPt := fun h ↦
    hp01 (PolyPoint.ext (by simpa only [PolyPoint.toDiskPt_val] using congrArg Subtype.val h))
  have hp₀_tr : p₀.toDiskPt.1 ∈ c.diskTrace := by
    rw [htr, PolyPoint.toDiskPt_val]; exact ⟨line t₀, ⟨t₀, rfl⟩, rfl⟩
  have hp₁_tr : p₁.toDiskPt.1 ∈ c.diskTrace := by
    rw [htr, PolyPoint.toDiskPt_val]; exact ⟨line t₁, ⟨t₁, rfl⟩, rfl⟩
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
        G.diskMap (γ t).val ∈ (G.diskMap '' Set.range line) ∩ P.carrier := by
      rw [hγ_disk t, ← hγ'_range]; exact ⟨t, mem_univ t, rfl⟩
    have hyeq : y = (γ t).val := G.diskMap_injective hxy
    exact ⟨by dsimp only; rwa [← hyeq], hP⟩
  · rintro ⟨hxline, hxP⟩
    obtain ⟨t, -, ht⟩ : G.diskMap x ∈ (fun t ↦ (γ' t).val) '' univ := by
      rw [hγ'_range]; exact ⟨⟨x, hxline, rfl⟩, hxP⟩
    exact ⟨t, G.diskMap_injective ((hγ_disk t).trans ht)⟩

/-- Exact characterization of the geodesic lines of `PlanePolyPoint G P W` (Section 4 of
`arXiv:2311.05968`): they are precisely
`{Set.range σ ∩ P_X | σ isometric line in X meeting P_X}`. -/
theorem isIsometricLine_planePolyPoint_iff_inter {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem)
    (W : WeightedBoundarySet P) (S : Set X) :
    (∃ γ : ℝ → PlanePolyPoint G P W, Metric.IsIsometricLine γ ∧
        Set.range (fun t ↦ (γ t).val) = S) ↔
      ∃ line : ℝ → X, Metric.IsIsometricLine line ∧
        (Set.range line ∩ {x : X | G.diskMap x ∈ P.carrier}).Nonempty ∧
        S = Set.range line ∩ {x : X | G.diskMap x ∈ P.carrier} := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨line, hline, heq⟩ := isIsometricLine_planePolyPoint_range_eq_inter hγ
    exact ⟨line, hline, ⟨(γ 0).val, heq ▸ ⟨0, rfl⟩⟩, heq⟩
  · rintro ⟨line, hline, hne, rfl⟩
    exact exists_isIsometricLine_planePolyPoint_of_isIsometricLine hline hne

end GeodesicPlaneMetric

/-! ### 4. Subsection 4.1: Surrounding-Polygon Metric from `∂K` `ρ`-Arc-Length -/

section SurroundingPolygonMetric

attribute [local instance] GeodesicPlaneG123.topXbar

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
    ∃ line : ℝ → X, Metric.IsIsometricLine line ∧
      c.diskTrace =
        (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ Set.range line ∩ K}
  /-- Every isometric line `σ` in `X` meeting `K` defines a curve represented by `𝒞_K`. -/
  line_imp_represents : ∀ {line : ℝ → X}, Metric.IsIsometricLine line →
    (Set.range line ∩ K).Nonempty →
    ∃ c : ProperDiskCurve, curveSystem.Represents c ∧
      c.diskTrace =
        (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ Set.range line ∩ K}
  /-- The inner convex polygon `P ⊂ X` strictly contained in `K`. -/
  P : Set X
  /-- Strict containment `closure P ⊆ K`. -/
  closure_P_subset_K : closure P ⊆ K
  /-- The image of `P` under `Φ` as a `ConvexPolygonInDisk curveSystem`. -/
  poly : ConvexPolygonInDisk curveSystem
  /-- Identification of `poly.carrier` with the `Φ`-image of `P`. -/
  poly_carrier : poly.carrier = (fun x : ↥(closure K) ↦ (Φ x).1) '' {x : ↥(closure K) | x.1 ∈ P}

/-- In every uniquely geodesic metric space `(X, ρ)`, property `(C2)` on the piecewise-geodesic
boundary `∂K` of a surrounding polygon fails: any two distinct points on the same geodesic side
of `∂K` are joined uniquely by a subsegment of that side lying in `∂K = frontier K`, never by a
chord whose interior passes through the open interior `K`. Hence `SurroundingPolygonChart X` is
empty, and Subsection 4.1 is instead formalized directly via `SurroundingPolygonData X`. -/
theorem isEmpty_surroundingPolygonChart (X : Type*) [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] : IsEmpty (SurroundingPolygonChart X) := by
  refine ⟨fun S ↦ ?_⟩
  let i₀ : Fin S.boundary.numSides := ⟨0, by have := S.boundary.three_le; omega⟩
  let p : X := S.boundary.side i₀ (1 / 3)
  let q : X := S.boundary.side i₀ (2 / 3)
  have hseg_side := S.boundary.isGeodesicSegment_side i₀
  have hp_mem_Icc : (1 / 3 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hq_mem_Icc : (2 / 3 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hpq : p ≠ q := fun h ↦ by
    have hd := hseg_side.dist_eq (1 / 3) hp_mem_Icc (2 / 3) hq_mem_Icc
    have h' : S.boundary.side i₀ (1 / 3) = S.boundary.side i₀ (2 / 3) := h
    rw [h', dist_self] at hd
    have hside_pos : 0 < dist (S.boundary.vert i₀)
        (S.boundary.vert ⟨(i₀.val + 1) % S.boundary.numSides,
          Nat.mod_lt _ (by have := S.boundary.three_le; omega)⟩) :=
      dist_pos.mpr (S.boundary.vert_ne_next i₀)
    have habs : |(1 / 3 : ℝ) - 2 / 3| = 1 / 3 := by norm_num
    rw [habs] at hd
    nlinarith
  have hp_bd : p ∈ S.boundary.carrier := by
    rw [S.boundary.carrier_eq]; exact mem_iUnion.mpr ⟨i₀, ⟨1 / 3, hp_mem_Icc, rfl⟩⟩
  have hq_bd : q ∈ S.boundary.carrier := by
    rw [S.boundary.carrier_eq]; exact mem_iUnion.mpr ⟨i₀, ⟨2 / 3, hq_mem_Icc, rfl⟩⟩
  let pB : S.boundary.BoundaryPt := ⟨p, hp_bd⟩
  let qB : S.boundary.BoundaryPt := ⟨q, hq_bd⟩
  have hpqC : S.boundary.toCircle pB ≠ S.boundary.toCircle qB := fun h ↦
    hpq (congrArg Subtype.val (S.boundary.toCircle.injective h))
  obtain ⟨c, hc_rep, hc_end⟩ := S.curveSystem.exists_of_circle hpqC
  obtain ⟨line, hline, htr⟩ := S.represents_imp_line (CurveSystem.represents_of_mem hc_rep)
  let xFun : I → X := fun t ↦ (S.Φ.symm ⟨c.toFun t, c.toFun_mem_closedDisk t⟩).1
  have hxFun_cont : Continuous xFun :=
    continuous_subtype_val.comp (S.Φ.symm.continuous.comp (c.continuous_toFun.subtype_mk _))
  have hxFun_mem_Ioo : ∀ t : I, t ∈ Ioo (0 : I) 1 → xFun t ∈ Set.range line ∩ S.K := by
    intro t ht
    have htr_mem : c.toFun t ∈ c.diskTrace := by
      rw [c.diskTrace_eq_image_Ioo]; exact ⟨t, ht, rfl⟩
    rw [htr] at htr_mem
    obtain ⟨u, hu_mem, hu_eq⟩ := htr_mem
    have hsub : S.Φ.symm ⟨c.toFun t, c.toFun_mem_closedDisk t⟩ = u := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hu_eq.symm
    change (S.Φ.symm ⟨c.toFun t, c.toFun_mem_closedDisk t⟩).1 ∈ Set.range line ∩ S.K
    rw [hsub]; exact hu_mem
  have hxFun_mem_of_tend : ∀ {t : I} {u : ℕ → I},
      (∀ n : ℕ, u n ∈ Ioo (0 : I) 1) → Tendsto u atTop (𝓝 t) → xFun t ∈ Set.range line := by
    intro t u hu_ioo hu_tend
    have hx_tend : Tendsto (fun n ↦ xFun (u n)) atTop (𝓝 (xFun t)) :=
      (hxFun_cont.continuousAt.tendsto).comp hu_tend
    let s : ℕ → ℝ := fun n ↦ Classical.choose (hxFun_mem_Ioo (u n) (hu_ioo n)).1
    have hs_eq : ∀ n : ℕ, line (s n) = xFun (u n) := fun n ↦
      Classical.choose_spec (hxFun_mem_Ioo (u n) (hu_ioo n)).1
    have hs_cauchy : CauchySeq s := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_tend.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq, ← Metric.isIsometricLine_iff.mp hline (s m) (s n), hs_eq m, hs_eq n]
      exact hN m hm n hn
    obtain ⟨s₀, hs₀⟩ := cauchySeq_tendsto_of_complete hs_cauchy
    have hline_tend : Tendsto (fun n ↦ line (s n)) atTop (𝓝 (line s₀)) :=
      ((Metric.isIsometricLine_iff_isometry.mp hline).continuous.continuousAt.tendsto).comp hs₀
    exact ⟨s₀, tendsto_nhds_unique hline_tend (by simpa only [hs_eq] using hx_tend)⟩
  have hxFun_mem_range : ∀ t : I, xFun t ∈ Set.range line := by
    let u₀ : ℕ → I := fun n ↦
      ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hu₀_ioo : ∀ n : ℕ, u₀ n ∈ Ioo (0 : I) 1 := fun n ↦
      ⟨Subtype.mk_lt_mk.mpr (by positivity),
       Subtype.mk_lt_mk.mpr ((div_lt_one (by positivity)).mpr (by linarith))⟩
    have hu₀_tend : Tendsto (fun n : ℕ ↦ (u₀ n : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, u₀, Nat.cast_add, Nat.cast_one, one_div]
        exact congrArg Inv.inv (by ring)
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      exact hxFun_mem_of_tend hu₀_ioo (tendsto_subtype_rng.mpr (by simpa using hu₀_tend))
    · by_cases ht1 : t = 1
      · subst ht1
        exact hxFun_mem_of_tend (u := fun n ↦ ⟨1 - u₀ n, sub_nonneg.mpr (u₀ n).2.2,
            sub_le_self 1 (u₀ n).2.1⟩)
          (fun n ↦ ⟨Subtype.mk_lt_mk.mpr (sub_pos.mpr (hu₀_ioo n).2),
            Subtype.mk_lt_mk.mpr (sub_lt_self 1 (hu₀_ioo n).1)⟩)
          (tendsto_subtype_rng.mpr (by
            simpa only [Set.Icc.coe_one, sub_zero] using tendsto_const_nhds.sub hu₀_tend))
      · exact (hxFun_mem_Ioo t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩).1
  let g : I → ℝ := fun t ↦ Classical.choose (hxFun_mem_range t)
  have hg_eq : ∀ t : I, line (g t) = xFun t := fun t ↦ Classical.choose_spec (hxFun_mem_range t)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro t₁ ε hε
    obtain ⟨δ, hδ, hxδ⟩ := Metric.continuous_iff.mp hxFun_cont t₁ ε hε
    refine ⟨δ, hδ, fun t₂ ht₂ ↦ ?_⟩
    rw [Real.dist_eq, ← Metric.isIsometricLine_iff.mp hline (g t₂) (g t₁), hg_eq t₂, hg_eq t₁]
    exact hxδ t₂ ht₂
  have hΦ_bd_eq : ∀ b : S.boundary.BoundaryPt,
      S.Φ.symm ⟨(S.boundary.toCircle b).1,
        Metric.sphere_subset_closedBall (S.boundary.toCircle b).2⟩ =
        ⟨b.1, frontier_subset_closure (S.boundary_carrier ▸ b.2)⟩ := fun b ↦ by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (S.Φ_boundary b).symm
  let a₀ : ℝ := if c.startPt = S.boundary.toCircle pB then 1 / 3 else 2 / 3
  let a₁ : ℝ := if c.startPt = S.boundary.toCircle pB then 2 / 3 else 1 / 3
  have ha₀_mem : a₀ ∈ Icc (0 : ℝ) 1 := by dsimp only [a₀]; split_ifs <;> norm_num
  have ha₁_mem : a₁ ∈ Icc (0 : ℝ) 1 := by dsimp only [a₁]; split_ifs <;> norm_num
  have ha_mid : (1 - (1 / 2 : ℝ)) * a₀ + (1 / 2 : ℝ) * a₁ = 1 / 2 := by
    dsimp only [a₀, a₁]; split_ifs <;> norm_num
  have hc_st : c.startPt ∈ ({S.boundary.toCircle pB, S.boundary.toCircle qB} : Set CirclePt) :=
    hc_end ▸ c.startPt_mem_endpoints
  have hc_en : c.endPt ∈ ({S.boundary.toCircle pB, S.boundary.toCircle qB} : Set CirclePt) :=
    hc_end ▸ c.endPt_mem_endpoints
  have hx_pt : ∀ (t : I) (b : S.boundary.BoundaryPt),
      c.toFun t = (S.boundary.toCircle b).1 → xFun t = b.1 := fun t b ht ↦ by
    have hsub : S.Φ.symm ⟨c.toFun t, c.toFun_mem_closedDisk t⟩ =
        ⟨b.1, frontier_subset_closure (S.boundary_carrier ▸ b.2)⟩ := by
      simpa only [ht] using hΦ_bd_eq b
    exact congrArg Subtype.val hsub
  have hx0_eq : xFun 0 = S.boundary.side i₀ a₀ := by
    rcases hc_st with h | h
    · simp only [a₀, h, ↓reduceIte]; exact hx_pt 0 pB (congrArg Subtype.val h)
    · have hne : c.startPt ≠ S.boundary.toCircle pB := h ▸ hpqC.symm
      simp only [a₀, hne, ↓reduceIte]; exact hx_pt 0 qB (congrArg Subtype.val h)
  have hx1_eq : xFun 1 = S.boundary.side i₀ a₁ := by
    rcases hc_st with h | h
    · have he := hc_en.resolve_left (fun he' ↦ c.startPt_ne_endPt (h.trans he'.symm))
      simp only [a₁, h, ↓reduceIte]; exact hx_pt 1 qB (congrArg Subtype.val he)
    · have he := hc_en.resolve_right (fun he' ↦ c.startPt_ne_endPt (h.trans he'.symm))
      have hne : c.startPt ≠ S.boundary.toCircle pB := h ▸ hpqC.symm
      simp only [a₁, hne, ↓reduceIte]; exact hx_pt 1 pB (congrArg Subtype.val he)
  have hx01 : xFun 0 ≠ xFun 1 := by
    rw [hx0_eq, hx1_eq]; dsimp only [a₀, a₁]; split_ifs <;> [exact hpq; exact hpq.symm]
  have hg01 : g 0 ≠ g 1 := fun h ↦
    hx01 ((hg_eq 0).symm.trans (congrArg line h |>.trans (hg_eq 1)))
  let m : ℝ := (g 0 + g 1) / 2
  have hm_uIcc : m ∈ uIcc (g 0) (g 1) := by
    dsimp only [m]; rw [mem_uIcc]
    rcases le_total (g 0) (g 1) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨u₀, _, hu₀⟩ := intermediate_value_uIcc hg_cont.continuousOn hm_uIcc
  have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ hg01 (by dsimp only [m] at *; linarith [h ▸ hu₀])
  have hu₀_ne1 : u₀ ≠ 1 := fun h ↦ hg01 (by dsimp only [m] at *; linarith [h ▸ hu₀])
  have hu₀_ioo : u₀ ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_ne u₀.2.1 (Ne.symm hu₀_ne0), lt_of_le_of_ne u₀.2.2 hu₀_ne1⟩
  have hm_K : line m ∈ S.K := by
    rw [← hu₀, hg_eq u₀]
    exact (hxFun_mem_Ioo u₀ hu₀_ioo).2
  have hseg_line : TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ line ((1 - s) * g 0 + s * g 1)) (xFun 0) (xFun 1) := by
    refine ⟨by simpa using hg_eq 0, by simpa using hg_eq 1, fun s₁ _ s₂ _ ↦ ?_⟩
    rw [Metric.isIsometricLine_iff.mp hline, ← hg_eq 0, ← hg_eq 1,
      Metric.isIsometricLine_iff.mp hline (g 0) (g 1),
      show (1 - s₁) * g 0 + s₁ * g 1 - ((1 - s₂) * g 0 + s₂ * g 1) =
        (s₁ - s₂) * (g 1 - g 0) by ring,
      abs_mul, abs_sub_comm (g 0) (g 1)]
  have hseg_side_reparam : TauCeti.IsGeodesicSegment
      (fun s : ℝ ↦ S.boundary.side i₀ ((1 - s) * a₀ + s * a₁)) (xFun 0) (xFun 1) := by
    refine ⟨by simpa using hx0_eq.symm, by simpa using hx1_eq.symm, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hu₁ : (1 - s₁) * a₀ + s₁ * a₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs₁.1, hs₁.2, ha₀_mem.1, ha₁_mem.1],
        by nlinarith [hs₁.1, hs₁.2, ha₀_mem.2, ha₁_mem.2]⟩
    have hu₂ : (1 - s₂) * a₀ + s₂ * a₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs₂.1, hs₂.2, ha₀_mem.1, ha₁_mem.1],
        by nlinarith [hs₂.1, hs₂.2, ha₀_mem.2, ha₁_mem.2]⟩
    rw [hseg_side.dist_eq _ hu₁ _ hu₂, hx0_eq, hx1_eq, hseg_side.dist_eq _ ha₀_mem _ ha₁_mem,
      show (1 - s₁) * a₀ + s₁ * a₁ - ((1 - s₂) * a₀ + s₂ * a₁) = (s₁ - s₂) * (a₁ - a₀) by ring,
      abs_mul, abs_sub_comm a₀ a₁, mul_assoc]
  have hmid_eq := Metric.IsUniquelyGeodesicSpace.unique_geodesic hseg_line hseg_side_reparam
    (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
  have hm_eq_side : line m = S.boundary.side i₀ (1 / 2) := by
    simpa only [m, show (1 - (1 / 2 : ℝ)) * g 0 + (1 / 2 : ℝ) * g 1 = (g 0 + g 1) / 2 by ring,
      ha_mid] using hmid_eq
  have hmid_fr : S.boundary.side i₀ (1 / 2) ∈ frontier S.K := by
    rw [← S.boundary_carrier, S.boundary.carrier_eq]
    exact mem_iUnion.mpr ⟨i₀, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hmid_not : S.boundary.side i₀ (1 / 2) ∉ S.K := by
    have := hmid_fr.2; rwa [S.isOpen_K.interior_eq] at this
  exact hmid_not (hm_eq_side ▸ hm_K)

private noncomputable def diskHomeo {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) : X ≃ₜ DiskPt :=
  let f : X → DiskPt := fun x ↦ ⟨G.diskMap x, G.diskMap_mem_disk x⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    G.diskMap_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := fun z ↦ by
    have hrange : Set.range G.diskMap = Disk2D := by
      rw [GeodesicPlaneG123.diskMap_def]; exact G.range_homeo_emb
    obtain ⟨x, hx⟩ : z.1 ∈ Set.range G.diskMap := hrange.symm ▸ z.2
    exact ⟨x, Subtype.ext hx⟩
  have hind : Topology.IsInducing f :=
    Topology.IsInducing.subtypeVal.of_comp_iff.mp (by
      change Topology.IsInducing G.diskMap
      exact (isEmbedding_diskMap G).isInducing)
  (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hind

private lemma diskHomeo_val {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X) (x : X) :
    (diskHomeo G x).1 = G.diskMap x := by
  dsimp only [diskHomeo]; rfl

private noncomputable def diskToPlaneHomeo : DiskPt ≃ₜ ℂ where
  toFun z := (1 - ‖z.1‖)⁻¹ • z.1
  invFun w := ⟨(1 + ‖w‖)⁻¹ • w, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_one₀ (by positivity)).mpr (by linarith)⟩
  left_inv z := by
    apply Subtype.ext
    have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    have h1r : 0 < 1 - ‖z.1‖ := sub_pos.mpr hz
    have hnorm : ‖(1 - ‖z.1‖)⁻¹ • z.1‖ = (1 - ‖z.1‖)⁻¹ * ‖z.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    have hden : 1 + ‖(1 - ‖z.1‖)⁻¹ • z.1‖ = (1 - ‖z.1‖)⁻¹ := by
      rw [hnorm]; field_simp [h1r.ne']; ring
    dsimp only
    rw [hden, inv_inv, smul_smul, mul_inv_cancel₀ h1r.ne', one_smul]
  right_inv w := by
    have h1r : 0 < 1 + ‖w‖ := by positivity
    have hnorm : ‖(1 + ‖w‖)⁻¹ • w‖ = (1 + ‖w‖)⁻¹ * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    have hden : 1 - ‖(1 + ‖w‖)⁻¹ • w‖ = (1 + ‖w‖)⁻¹ := by
      rw [hnorm]; field_simp [h1r.ne']; ring
    dsimp only
    rw [hden, inv_inv, smul_smul, mul_inv_cancel₀ h1r.ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul (Continuous.inv₀ (continuous_const.sub (continuous_norm.comp
      continuous_subtype_val)) fun z ↦ ?_) continuous_subtype_val
    exact (sub_pos.mpr (mem_ball_zero_iff.mp z.2)).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀
      (continuous_const.add continuous_norm)
      fun w ↦ (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg w)).ne') continuous_id) _

private noncomputable def planeHomeoOfGeodesicPlane {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) : X ≃ₜ ℂ :=
  (diskHomeo G).trans diskToPlaneHomeo

private lemma closure_preimage_diskMap {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    {U : Set ℂ} (hU : U ⊆ Disk2D) :
    closure (G.diskMap ⁻¹' U) = G.diskMap ⁻¹' closure U := by
  have heq : G.diskMap ⁻¹' U = (diskHomeo G) ⁻¹' ((Subtype.val : DiskPt → ℂ) ⁻¹' U) := by
    ext x; simp only [mem_preimage, diskHomeo_val]
  have heq' : G.diskMap ⁻¹' closure U =
      (diskHomeo G) ⁻¹' ((Subtype.val : DiskPt → ℂ) ⁻¹' closure U) := by
    ext x; simp only [mem_preimage, diskHomeo_val]
  have hcl_disk : closure ((Subtype.val : DiskPt → ℂ) ⁻¹' U) =
      (Subtype.val : DiskPt → ℂ) ⁻¹' closure U := by
    apply Subset.antisymm
    · exact closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_subtype_val)
    · intro z hz
      rw [mem_closure_iff]
      intro V hV hzV
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV
      have hWz : z.1 ∈ W := by rw [← hW_eq] at hzV; exact hzV
      obtain ⟨w, hwW, hwU⟩ := mem_closure_iff.mp hz W hW_open hWz
      have hwD : w ∈ Disk2D := hU hwU
      exact ⟨⟨w, hwD⟩, by rw [← hW_eq]; exact hwW, hwU⟩
  rw [heq, ← (diskHomeo G).preimage_closure, hcl_disk, heq']

private lemma frontier_preimage_diskMap {X : Type*} [MetricSpace X] (G : GeodesicPlaneG123 X)
    {U : Set ℂ} (hU_sub : U ⊆ Disk2D) (hU_open : IsOpen U) :
    frontier (G.diskMap ⁻¹' U) = G.diskMap ⁻¹' frontier U := by
  have hopen_X : IsOpen (G.diskMap ⁻¹' U) := hU_open.preimage (isEmbedding_diskMap G).continuous
  rw [frontier, frontier, hopen_X.interior_eq, hU_open.interior_eq,
    closure_preimage_diskMap G hU_sub]
  rfl

private lemma mem_geoSeg_iff_diskMap_mem_seg {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (x y z : X) :
    dist x z + dist z y = dist x y ↔
      G.diskMap z ∈ G.toCurveSystem.seg
        ⟨G.diskMap x, G.diskMap_mem_disk x⟩ ⟨G.diskMap y, G.diskMap_mem_disk y⟩ := by
  classical
  have := G.isStraight
  let x' : DiskPt := ⟨G.diskMap x, G.diskMap_mem_disk x⟩
  let y' : DiskPt := ⟨G.diskMap y, G.diskMap_mem_disk y⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, CurveSystem.seg_self, mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [G.diskMap_injective hz, dist_self, add_zero]⟩
    have hzx : x = z := dist_eq_zero.mp (by
      have : 0 ≤ dist x z := dist_nonneg; rw [dist_comm z x] at hz; linarith)
    rw [hzx]
  · have hx'y' : x' ≠ y' := fun h ↦ hxy (G.diskMap_injective (congrArg Subtype.val h))
    set d₀ := dist x y
    have hd₀ : 0 < d₀ := dist_pos.mpr hxy
    let l := Metric.IsStraightSpace.geodesicLine x y hxy
    have hl : Metric.IsIsometricLine l :=
      Metric.IsStraightSpace.isIsometricLine_geodesicLine x y hxy
    have hl0 : l 0 = x := Metric.IsStraightSpace.geodesicLine_zero x y hxy
    have hld : l d₀ = y := Metric.IsStraightSpace.geodesicLine_dist x y hxy
    obtain ⟨c, htr_raw, hbot, htop⟩ := G.line_compactifies hl
    have htr : c.diskTrace = G.diskMap '' Set.range l := by
      rw [GeodesicPlaneG123.diskMap_def]; exact htr_raw
    have hc_rep : G.toCurveSystem.Represents c :=
      CurveSystem.represents_of_mem ((G.mem_toCurveSystem_curves_iff c).mpr
        ⟨l, hl, htr, by simpa only [GeodesicPlaneG123.diskMap_def] using hbot,
          by simpa only [GeodesicPlaneG123.diskMap_def] using htop⟩)
    have hx_tr : x'.1 ∈ c.diskTrace := by rw [htr]; exact ⟨x, ⟨0, hl0⟩, rfl⟩
    have hy_tr : y'.1 ∈ c.diskTrace := by rw [htr]; exact ⟨y, ⟨d₀, hld⟩, rfl⟩
    obtain ⟨s₀, hs₀⟩ : x'.1 ∈ c.image := hx_tr.1
    obtain ⟨s₁, hs₁⟩ : y'.1 ∈ c.image := hy_tr.1
    rw [G.toCurveSystem.seg_eq_subsegment_of_represents hc_rep hs₀ hs₁,
      ProperDiskCurve.subsegment_def]
    have hs₀_ioo : s₀ ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff s₀).mp (hs₀.symm ▸ x'.2)
    have hs₁_ioo : s₁ ∈ Ioo (0 : I) 1 := (c.toFun_mem_disk_iff s₁).mp (hs₁.symm ▸ y'.2)
    have hs01 : s₀ ≠ s₁ := fun h ↦
      hx'y' (Subtype.ext (hs₀.symm.trans (congrArg c.toFun h |>.trans hs₁)))
    have hw_ioo : ∀ w ∈ uIcc s₀ s₁, w ∈ Ioo (0 : I) 1 := fun w hw ↦ by
      rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hs₀_ioo.1 h1, lt_of_le_of_lt h2 hs₁_ioo.2⟩
      · exact ⟨lt_of_lt_of_le hs₁_ioo.1 h1, lt_of_le_of_lt h2 hs₀_ioo.2⟩
    have hmem_trace : ∀ w ∈ uIcc s₀ s₁, ∃ r : ℝ, G.diskMap (l r) = c.toFun w := fun w hw ↦ by
      have hc_mem : c.toFun w ∈ c.diskTrace := by
        rw [c.diskTrace_eq_image_Ioo]; exact ⟨w, hw_ioo w hw, rfl⟩
      rw [htr] at hc_mem
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hc_mem
      exact ⟨r, hr⟩
    let A := uIcc s₀ s₁
    let g : I → ℝ := fun w ↦ if hw : w ∈ A then Classical.choose (hmem_trace w hw) else 0
    have hg_eq : ∀ {w : I}, w ∈ A → G.diskMap (l (g w)) = c.toFun w := fun {w} hw ↦ by
      dsimp only [g]; split_ifs
      exact Classical.choose_spec (hmem_trace w hw)
    let fA : ↥A → X := fun w ↦
      (diskHomeo G).symm ⟨c.toFun w.1, (c.toFun_mem_disk_iff w.1).mpr (hw_ioo w.1 w.2)⟩
    have hl_g : ∀ w : ↥A, l (g w.1) = fA w := fun w ↦
      (diskHomeo G).injective (Subtype.ext (by
        rw [diskHomeo_val, hg_eq w.2]
        exact (congrArg Subtype.val ((diskHomeo G).apply_symm_apply
          ⟨c.toFun w.1, (c.toFun_mem_disk_iff w.1).mpr (hw_ioo w.1 w.2)⟩)).symm))
    have hg_cont : ContinuousOn g A := by
      rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
      intro w₁ ε hε
      have hf_cont : Continuous fA := (diskHomeo G).symm.continuous.comp
        ((c.continuous_toFun.comp continuous_subtype_val).subtype_mk _)
      obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hf_cont w₁ ε hε
      refine ⟨δ, hδ, fun w₂ hw₂ ↦ ?_⟩
      change dist (g w₂.1) (g w₁.1) < ε
      rw [Real.dist_eq, ← Metric.isIsometricLine_iff.mp hl (g w₂.1) (g w₁.1), hl_g w₂, hl_g w₁]
      exact h w₂ hw₂
    have hg0 : g s₀ = 0 := by
      have hinj := (Metric.isIsometricLine_iff_isometry.mp hl).injective
      exact hinj (G.diskMap_injective (by rw [hg_eq left_mem_uIcc, hs₀, hl0]))
    have hg1 : g s₁ = d₀ := by
      have hinj := (Metric.isIsometricLine_iff_isometry.mp hl).injective
      exact hinj (G.diskMap_injective (by rw [hg_eq right_mem_uIcc, hs₁, hld]))
    constructor
    · intro hz
      have hseg_l : TauCeti.IsGeodesicSegment (fun u : ℝ ↦ l (u * d₀)) x y := by
        refine ⟨by simpa using hl0, by simpa [d₀] using hld, fun t₁ _ t₂ _ ↦ ?_⟩
        rw [Metric.isIsometricLine_iff.mp hl, ← sub_mul, abs_mul, abs_of_nonneg hd₀.le]
      obtain ⟨u, hu, rfl⟩ := mem_isGeodesicSegment_of_between hz hseg_l
      have hu_mem : u * d₀ ∈ uIcc (g s₀) (g s₁) := by
        rw [hg0, hg1, mem_uIcc]
        exact Or.inl ⟨mul_nonneg hu.1 hd₀.le, mul_le_of_le_one_left hd₀.le hu.2⟩
      obtain ⟨w, hw, hgw⟩ := intermediate_value_uIcc hg_cont hu_mem
      refine ⟨w, hw, ?_⟩
      rw [← hg_eq hw, hgw]
    · rintro ⟨w, hw, hzw⟩
      have h_no_hit : ∀ {t₀ a b : I}, t₀ ∈ A → a ∈ A → b ∈ A →
          t₀ ∉ uIcc a b → g t₀ ∉ uIcc (g a) (g b) := fun {t₀ a b} ht₀ ha hb hnot hmem ↦ by
        obtain ⟨t, ht, htg⟩ :=
          intermediate_value_uIcc (hg_cont.mono (uIcc_subset_uIcc ha hb)) hmem
        have hteq : c.toFun t = c.toFun t₀ := by
          rw [← hg_eq (uIcc_subset_uIcc ha hb ht), ← hg_eq ht₀, htg]
        exact hnot ((c.injective_toFun hteq) ▸ ht)
      have hgw : g w ∈ Icc 0 d₀ := by
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt0 | hgtd
        · have hw_ne0 : w ≠ s₀ := fun h ↦ by subst h; linarith [hg0]
          apply h_no_hit left_mem_uIcc hw right_mem_uIcc (fun h ↦ ?_)
            (mem_uIcc.mpr (Or.inl ⟨by rw [hg0]; exact hlt0.le, by rw [hg0, hg1]; exact hd₀.le⟩))
          rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases mem_uIcc.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hw_ne0 (le_antisymm h3 h1)
          · exact hs01 (le_antisymm (h1.trans h2) h3)
          · exact hs01 (le_antisymm h4 (h1.trans h2))
          · exact hw_ne0 (le_antisymm h2 h4)
        · have hw_ne1 : w ≠ s₁ := fun h ↦ by subst h; linarith [hg1]
          apply h_no_hit right_mem_uIcc left_mem_uIcc hw (fun h ↦ ?_)
            (mem_uIcc.mpr (Or.inl ⟨by rw [hg0, hg1]; exact hd₀.le, by rw [hg1]; exact hgtd.le⟩))
          rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases mem_uIcc.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hw_ne1 (le_antisymm h2 h4)
          · exact hs01 (le_antisymm (h1.trans h2) h4)
          · exact hs01 (le_antisymm h3 (h1.trans h2))
          · exact hw_ne1 (le_antisymm h3 h1)
      have hz_eq : z = l (g w) := G.diskMap_injective (hzw.symm.trans (hg_eq hw).symm)
      calc dist x z + dist z y
          = dist (l 0) (l (g w)) + dist (l (g w)) (l d₀) := by rw [hl0, hld, hz_eq]
        _ = |0 - g w| + |g w - d₀| := by
            rw [Metric.isIsometricLine_iff.mp hl 0 (g w), Metric.isIsometricLine_iff.mp hl (g w) d₀]
        _ = dist x y := by
            rw [zero_sub, abs_neg, abs_of_nonneg hgw.1,
              show g w - d₀ = -(d₀ - g w) by ring, abs_neg, abs_of_nonneg (by linarith [hgw.2])]
            change g w + (d₀ - g w) = d₀; ring

/-- Construct a complete `SurroundingPolygonData X` directly from any `(G1)–(G3)` geodesic plane
`G : GeodesicPlaneG123 X` and any convex polygon `P : ConvexPolygonInDisk G.toCurveSystem` via the
Section 4.1 surrounding-polygon lemma (`G.exists_surrounding_convexPolygon_disjoint_sides`), without
assuming `(C2)` on `∂K` (resolving Subsection 4.1, lines 913–938 of `arXiv:2311.05968`). -/
noncomputable def toSurroundingPolygonData {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem) :
    SurroundingPolygonData X :=
  let hK_ex := G.exists_surrounding_convexPolygon_disjoint_sides P
  let K_disk := Classical.choose hK_ex
  let hK_spec := Classical.choose_spec hK_ex
  have hcl_K_sub_disk : closure K_disk.carrier ⊆ Disk2D := by
    have hcl_eq : closure K_disk.carrier = K_disk.carrier ∪ frontier K_disk.carrier := by
      ext z; constructor
      · intro hz
        by_cases hz_in : z ∈ K_disk.carrier
        · exact Or.inl hz_in
        · exact Or.inr ⟨hz, by rwa [K_disk.isOpen.interior_eq]⟩
      · rintro (hz | hz)
        · exact subset_closure hz
        · exact frontier_subset_closure hz
    rw [hcl_eq, K_disk.frontier_eq]
    exact union_subset K_disk.subset_disk
      (iUnion_subset fun _ ↦ G.toCurveSystem.seg_subset_disk _ _)
  have hK_bd_side : ∀ j : Fin K_disk.numSides,
      G.diskMap ⁻¹' (K_disk.sideSeg j) =
        {z : X | dist ((diskHomeo G).symm (K_disk.verts j)) z +
          dist z ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) =
          dist ((diskHomeo G).symm (K_disk.verts j))
            ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j)))} := fun j ↦ by
    ext z
    have hx : (⟨G.diskMap ((diskHomeo G).symm (K_disk.verts j)),
        G.diskMap_mem_disk _⟩ : DiskPt) = K_disk.verts j :=
      (diskHomeo G).apply_symm_apply _
    have hy : (⟨G.diskMap ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))),
        G.diskMap_mem_disk _⟩ : DiskPt) = K_disk.verts (K_disk.nextIdx j) :=
      (diskHomeo G).apply_symm_apply _
    have h1 := mem_geoSeg_iff_diskMap_mem_seg G ((diskHomeo G).symm (K_disk.verts j))
      ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) z
    rw [hx, hy] at h1
    rw [mem_preimage, K_disk.sideSeg_def, mem_ofPred_eq]
    exact h1.symm
  have hK_vert_ne : ∀ j : Fin K_disk.numSides,
      (diskHomeo G).symm (K_disk.verts j) ≠
        (diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j)) := fun j h ↦
    K_disk.verts_ne_next j (by rw [← K_disk.nextIdx_def j]; exact (diskHomeo G).symm.injective h)
  let sideFn : Fin K_disk.numSides → ℝ → X := fun j t ↦
    have := G.isStraight
    Metric.IsStraightSpace.geodesicLine ((diskHomeo G).symm (K_disk.verts j))
      ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) (hK_vert_ne j)
      (t * dist ((diskHomeo G).symm (K_disk.verts j))
        ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))))
  have hside_geo : ∀ j : Fin K_disk.numSides,
      TauCeti.IsGeodesicSegment (sideFn j) ((diskHomeo G).symm (K_disk.verts j))
        ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) := fun j ↦ by
    have := G.isStraight
    refine ⟨by simp [sideFn, Metric.IsStraightSpace.geodesicLine_zero],
      by simp [sideFn, Metric.IsStraightSpace.geodesicLine_dist], fun s₁ _ s₂ _ ↦ ?_⟩
    simp only [sideFn, Metric.IsStraightSpace.dist_geodesicLine, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg]
  have hside_img : ∀ j : Fin K_disk.numSides,
      sideFn j '' Icc 0 1 = G.diskMap ⁻¹' K_disk.sideSeg j := fun j ↦ by
    have := G.isStraight
    rw [hK_bd_side j]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      have hd1 := (hside_geo j).dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
      have hd2 := (hside_geo j).dist_eq t ht 1 (right_mem_Icc.mpr zero_le_one)
      rw [(hside_geo j).source, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd1
      rw [(hside_geo j).target, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd2
      rw [mem_ofPred_eq, hd1, hd2]; ring
    · intro hz
      exact mem_isGeodesicSegment_of_between hz (hside_geo j)
  have hside_half : ∀ j : Fin K_disk.numSides,
      sideFn j '' Ico 0 1 =
        G.diskMap ⁻¹' (K_disk.sideSeg j \ {(K_disk.verts (K_disk.nextIdx j)).1}) := fun j ↦ by
    have hsub : sideFn j '' Ico 0 1 =
        (sideFn j '' Icc 0 1) \ {(diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))} := by
      ext z; simp only [mem_image, mem_Ico, mem_Icc, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨⟨t, ⟨ht0, ht1.le⟩, rfl⟩, fun heq ↦ ?_⟩
        have hd := (hside_geo j).dist_eq t ⟨ht0, ht1.le⟩ 1 (right_mem_Icc.mpr zero_le_one)
        rw [(hside_geo j).target] at hd
        change dist (sideFn j t) ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) = _ at hd
        rw [heq, dist_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1.le)] at hd
        have hpos : 0 < dist ((diskHomeo G).symm (K_disk.verts j))
            ((diskHomeo G).symm (K_disk.verts (K_disk.nextIdx j))) :=
          dist_pos.mpr (hK_vert_ne j)
        nlinarith
      · rintro ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne⟩
        refine ⟨t, ⟨ht0, lt_of_le_of_ne ht1 fun heq ↦ hne ?_⟩, rfl⟩
        rw [heq]; exact (hside_geo j).target
    rw [hsub, hside_img j]
    ext z; simp only [Set.mem_sdiff, mem_preimage, mem_singleton_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    constructor
    · rintro rfl
      rw [← diskHomeo_val]; exact congrArg Subtype.val ((diskHomeo G).apply_symm_apply _)
    · intro h
      exact (diskHomeo G).eq_symm_apply.mpr (Subtype.ext (by rw [diskHomeo_val]; exact h))
  let B : GeodesicPolygonBoundary X :=
    { carrier := frontier (G.diskMap ⁻¹' K_disk.carrier)
      numSides := K_disk.numSides
      three_le := K_disk.three_le
      vert := fun j ↦ (diskHomeo G).symm (K_disk.verts j)
      vert_ne_next := fun j ↦ by rw [← K_disk.nextIdx_def j]; exact hK_vert_ne j
      side := sideFn
      isGeodesicSegment_side := fun j ↦ by rw [← K_disk.nextIdx_def j]; exact hside_geo j
      carrier_eq := by
        rw [frontier_preimage_diskMap G K_disk.subset_disk K_disk.isOpen, K_disk.frontier_eq,
          preimage_iUnion]
        refine iUnion_congr fun j ↦ ?_
        rw [← K_disk.nextIdx_def j, ← K_disk.sideSeg_def j, (hside_img j).symm]
      disjoint_halfOpenSides := by
        intro j k hjk
        rw [hside_half j, hside_half k]
        exact (hK_spec.2 hjk).preimage G.diskMap }
  have hconv : ∀ (Q : ConvexPolygonInDisk G.toCurveSystem),
      Metric.IsGeodesicallyConvex (G.diskMap ⁻¹' Q.carrier) := fun Q ↦
    Metric.isGeodesicallyConvex_iff.mpr fun γ x y hγ hx hy t ht ↦ by
      have hbetween : dist x (γ t) + dist (γ t) y = dist x y := by
        calc dist x (γ t) + dist (γ t) y
            = dist (γ 0) (γ t) + dist (γ t) (γ 1) := by rw [hγ.source, hγ.target]
          _ = |0 - t| * dist x y + |t - 1| * dist x y := by
              rw [hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht,
                hγ.dist_eq t ht 1 (right_mem_Icc.mpr zero_le_one)]
          _ = dist x y := by
              rw [zero_sub, abs_neg, abs_of_nonneg ht.1, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr ht.2)]
              ring
      rw [mem_geoSeg_iff_diskMap_mem_seg] at hbetween
      exact Q.isConvex.2 ⟨G.diskMap x, G.diskMap_mem_disk x⟩
        ⟨G.diskMap y, G.diskMap_mem_disk y⟩ hx hy hbetween
  { properSpace := G.properSpace
    isStraight := G.isStraight
    isGeodesicallyComplete := G.isGeodesicallyComplete
    planeHomeo := planeHomeoOfGeodesicPlane G
    K := G.diskMap ⁻¹' K_disk.carrier
    isOpen_K := K_disk.isOpen.preimage (isEmbedding_diskMap G).continuous
    isBounded_K := by
      have hK_cl_cpt : IsCompact (closure K_disk.carrier) :=
        (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
          (closure_minimal (K_disk.subset_disk.trans Metric.ball_subset_closedBall)
            Metric.isClosed_closedBall)
      have h_img_cl : (Subtype.val : DiskPt → ℂ) ''
          ((Subtype.val : DiskPt → ℂ) ⁻¹' closure K_disk.carrier) = closure K_disk.carrier :=
        Set.image_preimage_eq_iff.mpr (hcl_K_sub_disk.trans fun _ hz ↦ ⟨⟨_, hz⟩, rfl⟩)
      have h_cpt_disk : IsCompact ((Subtype.val : DiskPt → ℂ) ⁻¹' closure K_disk.carrier) :=
        Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (h_img_cl.symm ▸ hK_cl_cpt)
      have h_eq_X : closure (G.diskMap ⁻¹' K_disk.carrier) =
          (diskHomeo G).symm '' ((Subtype.val : DiskPt → ℂ) ⁻¹' closure K_disk.carrier) := by
        rw [closure_preimage_diskMap G K_disk.subset_disk]
        ext x; simp only [mem_image, mem_preimage]
        refine ⟨fun hx ↦ ⟨⟨G.diskMap x, G.diskMap_mem_disk x⟩, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
        · exact (diskHomeo G).symm_apply_apply x
        · rw [← hyx, ← diskHomeo_val]; simpa only [Homeomorph.apply_symm_apply] using hy
      have h_cpt_X : IsCompact (closure (G.diskMap ⁻¹' K_disk.carrier)) := by
        rw [h_eq_X]; exact h_cpt_disk.image (diskHomeo G).symm.continuous
      exact h_cpt_X.isBounded.subset subset_closure
    nonempty_K :=
      let ⟨z, hz⟩ := K_disk.nonempty
      have hrange : Disk2D ⊆ Set.range G.diskMap := by
        rw [GeodesicPlaneG123.diskMap_def, G.range_homeo_emb]
      let ⟨x, hx⟩ := hrange (K_disk.subset_disk hz)
      ⟨x, by simpa only [mem_preimage, hx] using hz⟩
    isConvex_K := hconv K_disk
    boundary := B
    boundary_carrier := rfl
    P := G.diskMap ⁻¹' P.carrier
    isOpen_P := P.isOpen.preimage (isEmbedding_diskMap G).continuous
    nonempty_P :=
      let ⟨z, hz⟩ := P.nonempty
      have hrange : Disk2D ⊆ Set.range G.diskMap := by
        rw [GeodesicPlaneG123.diskMap_def, G.range_homeo_emb]
      let ⟨x, hx⟩ := hrange (P.subset_disk hz)
      ⟨x, by simpa only [mem_preimage, hx] using hz⟩
    closure_P_subset_K := by
      rw [closure_preimage_diskMap G P.subset_disk]
      exact preimage_mono hK_spec.1
    isConvex_P := hconv P
    numSides := P.numSides
    three_le := P.three_le
    verts := fun i ↦ (diskHomeo G).symm (P.verts i)
    verts_ne_next := fun i h ↦ P.verts_ne_next i ((diskHomeo G).symm.injective h)
    frontier_P_eq := by
      rw [frontier_preimage_diskMap G P.subset_disk P.isOpen, P.frontier_eq, preimage_iUnion]
      refine iUnion_congr fun i ↦ ?_
      ext z
      have hx : (⟨G.diskMap ((diskHomeo G).symm (P.verts i)),
          G.diskMap_mem_disk _⟩ : DiskPt) = P.verts i :=
        (diskHomeo G).apply_symm_apply _
      have hy : (⟨G.diskMap ((diskHomeo G).symm
          (P.verts ⟨(i.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩)),
          G.diskMap_mem_disk _⟩ : DiskPt) =
          P.verts ⟨(i.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩ :=
        (diskHomeo G).apply_symm_apply _
      have h1 := mem_geoSeg_iff_diskMap_mem_seg G ((diskHomeo G).symm (P.verts i))
        ((diskHomeo G).symm (P.verts
          ⟨(i.val + 1) % P.numSides, Nat.mod_lt _ (by have := P.three_le; omega)⟩)) z
      rw [hx, hy] at h1
      rw [mem_preimage, mem_ofPred_eq]
      exact h1.symm }

@[simp]
theorem toSurroundingPolygonData_P {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem) :
    (toSurroundingPolygonData G P).P = G.diskMap ⁻¹' P.carrier := by rfl

/-- Subsection 4.1 metric existence theorem on any `(G1)–(G3)` geodesic plane `G` for any convex
polygon `P : ConvexPolygonInDisk G.toCurveSystem`: constructs `S := toSurroundingPolygonData G P`
and a weighted boundary set `W` on `∂K`, yielding the uniquely geodesic, straight, geodesically
complete `∂K`-arc-length metric `(SurroundingPolyPoint S W, d)` homeomorphic to `P_X` whose
geodesic lines are `{Set.range σ ∩ P_X | σ isometric line in (X, ρ) meeting P_X}`. -/
theorem exists_surroundingPolygonMetric_of_geodesicPlane {X : Type*} [MetricSpace X]
    (G : GeodesicPlaneG123 X) (P : ConvexPolygonInDisk G.toCurveSystem) :
    let S := toSurroundingPolygonData G P
    ∃ W : SurroundingWeightedBoundarySet S,
      Nonempty (SurroundingPolyPoint S W ≃ₜ ↥S.P) ∧
      Metric.IsUniquelyGeodesicSpace (SurroundingPolyPoint S W) ∧
      Metric.IsStraightSpace (SurroundingPolyPoint S W) ∧
      TauCeti.IsGeodesicallyComplete (SurroundingPolyPoint S W) ∧
      ∀ T : Set X,
        (∃ γ : ℝ → SurroundingPolyPoint S W, Metric.IsIsometricLine γ ∧
          Set.range (fun t ↦ (γ t).val) = T) ↔
          ∃ line : ℝ → X, Metric.IsIsometricLine line ∧ (Set.range line ∩ S.P).Nonempty ∧
            T = Set.range line ∩ S.P := by
  intro S
  obtain ⟨W⟩ := nonempty_surroundingWeightedBoundarySet S
  exact ⟨W, ⟨surroundingPolyPointHomeomorph S W⟩,
    instIsUniquelyGeodesicSpaceSurroundingPolyPoint,
    isStraightSpace_surroundingPolyPoint S W,
    isGeodesicallyComplete_surroundingPolyPoint S W,
    isIsometricLine_surroundingPolyPoint_iff_inter S W⟩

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

private lemma euclidean_seg_eq_segment (x y : DiskPt) :
    euclideanCurveSystem.seg x y = segment ℝ x.1 y.1 := by
  by_cases hxy : x = y
  · subst hxy; simp [segment_same]
  · obtain ⟨e, he_mem, himg⟩ :=
      (CurveSystem.represents_def _ _).mp (euclideanCurveSystem.curveThrough_represents hxy)
    obtain ⟨ξ, η, hne, rfl⟩ := (mem_euclideanCurveSystem_curves_iff e).mp he_mem
    have he_rep : euclideanCurveSystem.Represents (euclideanChord ξ η hne) :=
      (euclideanCurveSystem.curveThrough_represents hxy).of_image_eq himg.symm
    obtain ⟨s, hs⟩ : x.1 ∈ (euclideanChord ξ η hne).image :=
      himg ▸ euclideanCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t, ht⟩ : y.1 ∈ (euclideanChord ξ η hne).image :=
      himg ▸ euclideanCurveSystem.right_mem_curveThrough hxy
    rw [euclideanCurveSystem.seg_eq_subsegment_of_represents he_rep hs ht,
      ProperDiskCurve.subsegment_def]
    have hst_ne : (s : ℝ) ≠ (t : ℝ) := fun h ↦
      hxy (Subtype.ext (hs.symm.trans ((congrArg (euclideanChord ξ η hne).toFun
        (Subtype.ext h)).trans ht)))
    ext z; simp only [mem_image, mem_uIcc, segment_eq_image, mem_Icc]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hα : ((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Icc (0 : ℝ) 1 := by
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp : 0 < (t : ℝ) - (s : ℝ) :=
            sub_pos.mpr (lt_of_le_of_ne ((h1 : (s : ℝ) ≤ u).trans h2) hst_ne)
          exact ⟨div_nonneg (sub_nonneg.mpr h1) hp.le,
            (div_le_one hp).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr h2) _)⟩
        · have hn : (t : ℝ) - (s : ℝ) < 0 :=
            sub_neg.mpr (lt_of_le_of_ne ((h1 : (t : ℝ) ≤ u).trans h2) hst_ne.symm)
          exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h2) hn.le,
            (div_le_one_of_neg hn).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr h1) _)⟩
      refine ⟨((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)), hα, ?_⟩
      rw [← hs, ← ht]; simp only [euclideanChord_apply]
      set α := ((u : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ))
      have hu_eq : (u : ℝ) = (1 - α) * (s : ℝ) + α * (t : ℝ) := by
        dsimp only [α]; field_simp [sub_ne_zero.mpr hst_ne.symm]; ring
      rw [show 1 - (u : ℝ) = (1 - α) * (1 - (s : ℝ)) + α * (1 - (t : ℝ)) by linarith, hu_eq]
      module
    · rintro ⟨α, hα, rfl⟩
      let uR : ℝ := (1 - α) * (s : ℝ) + α * (t : ℝ)
      refine ⟨⟨uR, by nlinarith [hα.1, hα.2, s.2.1, t.2.1],
        by nlinarith [hα.1, hα.2, s.2.2, t.2.2]⟩, ?_, ?_⟩
      · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
        · exact Or.inl ⟨by change (s : ℝ) ≤ uR; nlinarith [hα.1, hα.2],
            by change uR ≤ (t : ℝ); nlinarith [hα.1, hα.2]⟩
        · exact Or.inr ⟨by change (t : ℝ) ≤ uR; nlinarith [hα.1, hα.2],
            by change uR ≤ (s : ℝ); nlinarith [hα.1, hα.2]⟩
      · rw [← hs, ← ht]; simp only [euclideanChord_apply]
        have h1u : 1 - uR = (1 - α) * (1 - (s : ℝ)) + α * (1 - (t : ℝ)) := by dsimp only [uR]; ring
        change (1 - uR) • ξ.1 + uR • η.1 = _
        rw [h1u]; dsimp only [uR]; module

private lemma klein_seg_eq_segment (x y : DiskPt) :
    kleinDiskPlane.toCurveSystem.seg x y = segment ℝ x.1 y.1 := by
  rw [← euclidean_seg_eq_segment x y]
  by_cases hxy : x = y
  · subst hxy; simp
  · set c₁ := kleinDiskPlane.toCurveSystem.curveThrough hxy
    set c₂ := euclideanCurveSystem.curveThrough hxy
    have hc₁_rep := (kleinDiskPlane_represents_iff_euclideanCurveSystem c₁).mp
      (kleinDiskPlane.toCurveSystem.curveThrough_represents hxy)
    have hc₂_rep := euclideanCurveSystem.curveThrough_represents hxy
    have himg : c₁.image = c₂.image :=
      euclideanCurveSystem.unique_of_disk' hc₁_rep hc₂_rep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
        (kleinDiskPlane.toCurveSystem.left_mem_curveThrough hxy)
        (kleinDiskPlane.toCurveSystem.right_mem_curveThrough hxy)
        (euclideanCurveSystem.left_mem_curveThrough hxy)
        (euclideanCurveSystem.right_mem_curveThrough hxy)
    obtain ⟨s₁, hs₁⟩ := kleinDiskPlane.toCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t₁, ht₁⟩ := kleinDiskPlane.toCurveSystem.right_mem_curveThrough hxy
    obtain ⟨s₂, hs₂⟩ := euclideanCurveSystem.left_mem_curveThrough hxy
    obtain ⟨t₂, ht₂⟩ := euclideanCurveSystem.right_mem_curveThrough hxy
    rw [kleinDiskPlane.toCurveSystem.seg_eq_subsegment_of_represents
        (kleinDiskPlane.toCurveSystem.curveThrough_represents hxy) hs₁ ht₁,
      euclideanCurveSystem.seg_eq_subsegment_of_represents hc₂_rep hs₂ ht₂]
    exact ProperDiskCurve.subsegment_eq_of_image_eq himg (hs₁.trans hs₂.symm) (ht₁.trans ht₂.symm)

private noncomputable def halfPt (a b : ℝ) (ha : |a| = 1 / 2) (hb : |b| = 1 / 2) : DiskPt :=
  ⟨⟨a, b⟩, by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    have ha2 : a ^ 2 = 1 / 4 := by rw [← sq_abs a, ha]; norm_num
    have hb2 : b ^ 2 = 1 / 4 := by rw [← sq_abs b, hb]; norm_num
    linarith⟩

@[simp]
private lemma halfPt_val (a b : ℝ) (ha : |a| = 1 / 2) (hb : |b| = 1 / 2) :
    (halfPt a b ha hb).1 = ⟨a, b⟩ := rfl

private noncomputable def squareVert (i : Fin 4) : DiskPt :=
  match i with
  | ⟨0, _⟩ => halfPt (-1 / 2) (-1 / 2) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => halfPt (1 / 2) (-1 / 2) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => halfPt (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  | ⟨3, _⟩ => halfPt (-1 / 2) (1 / 2) (by norm_num) (by norm_num)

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
      simp only [squareVert, halfPt_val, Complex.add_re, Complex.real_smul, Complex.mul_re,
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

private def openBox (r : ℝ) : Set ℂ := {z : ℂ | |z.re| < r ∧ |z.im| < r}

private lemma isOpen_openBox (r : ℝ) : IsOpen (openBox r) :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private lemma closure_openBox {r : ℝ} (hr : 0 < r) :
    closure (openBox r) = {z : ℂ | |z.re| ≤ r ∧ |z.im| ≤ r} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  · intro z hz; rw [Metric.mem_closure_iff]; intro ε hε
    let t : ℝ := max (1 - ε / (2 * (‖z‖ + 1))) (1 / 2)
    have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_right _ _)
    have ht1 : t < 1 := max_lt (by rw [sub_lt_self_iff]; positivity) (by norm_num)
    refine ⟨t • z, ?_, ?_⟩
    · simp only [openBox, mem_ofPred_eq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul, abs_of_nonneg ht0]
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    · rw [dist_eq_norm, show z - t • z = (1 - t) • z by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
      have ht_ge : 1 - t ≤ ε / (2 * (‖z‖ + 1)) := by
        linarith [le_max_left (1 - ε / (2 * (‖z‖ + 1))) (1 / 2)]
      calc (1 - t) * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * ‖z‖ :=
            mul_le_mul_of_nonneg_right ht_ge (norm_nonneg z)
        _ < (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one ‖z‖) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith

private lemma frontier_openBox {r : ℝ} (hr : 0 < r) :
    frontier (openBox r) = {z : ℂ | |z.re| ≤ r ∧ |z.im| ≤ r ∧ (|z.re| = r ∨ |z.im| = r)} := by
  rw [frontier, (isOpen_openBox r).interior_eq, closure_openBox hr]
  ext z; simp only [Set.mem_sdiff, openBox, mem_ofPred_eq, not_and]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ha hb ↦ ?_⟩⟩
  · by_contra h; push Not at h
    exact absurd (lt_of_le_of_ne h2 h.2) (hnot (lt_of_le_of_ne h1 h.1))
  · rcases h3 with h3 | h3 <;> linarith

private lemma affineCombo_mem_openBox {r : ℝ} {x y : ℂ} (hx : x ∈ openBox r) (hy : y ∈ openBox r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • x + b • y ∈ openBox r := by
  have hxre := abs_lt.mp hx.1; have hxim := abs_lt.mp hx.2
  have hyre := abs_lt.mp hy.1; have hyim := abs_lt.mp hy.2
  simp only [openBox, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, add_zero, abs_lt]
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb1 : b = 1 := by linarith
    subst hb1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- The open square `(-1/2, 1/2) × (-1/2, 1/2) ⊂ Disk2D` as a genuine `ConvexPolygonInDisk` in the
Klein hyperbolic plane `kleinDiskPlane`. -/
noncomputable def kleinSquarePolygon : ConvexPolygonInDisk kleinDiskPlane.toCurveSystem where
  carrier := openBox (1 / 2)
  subset_disk z hz := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    have := abs_lt.mp hz.1; have := abs_lt.mp hz.2; nlinarith
  isOpen := isOpen_openBox (1 / 2)
  nonempty := ⟨0, by simp [openBox]⟩
  isConvex := ⟨fun z hz ↦ by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
    have := abs_lt.mp hz.1; have := abs_lt.mp hz.2; nlinarith,
    fun x y hx hy z hz ↦ by
      rw [klein_seg_eq_segment] at hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      exact affineCombo_mem_openBox hx hy ha hb hab⟩
  numSides := 4
  three_le := by omega
  verts := squareVert
  verts_ne_next i := by
    fin_cases i <;> intro h <;>
      have hv := congrArg (fun p : DiskPt ↦ (p.1.re, p.1.im)) h <;>
      norm_num [squareVert, halfPt_val] at hv
  frontier_eq := by
    rw [frontier_openBox (by norm_num), square_boundary_eq_iUnion_lineMap]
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
  simp [kleinSquarePolygon, openBox]

/-- Non-vacuity witness for `SurroundingPolygonData` on `kleinDiskPlane`. -/
noncomputable def kleinSurroundingData : SurroundingPolygonData (HilbertPoint unitDiskDomain) :=
  toSurroundingPolygonData kleinDiskPlane kleinSquarePolygon

/-- Unconditional non-vacuity of `SurroundingPolyPoint` on `kleinDiskPlane`. -/
theorem nonempty_surroundingPolyPoint_klein :
    ∃ W : SurroundingWeightedBoundarySet kleinSurroundingData,
      Nonempty (SurroundingPolyPoint kleinSurroundingData W) := by
  obtain ⟨W⟩ := nonempty_surroundingWeightedBoundarySet kleinSurroundingData
  obtain ⟨x, hx⟩ := kleinSurroundingData.nonempty_P
  exact ⟨W, ⟨⟨x, hx⟩⟩⟩

/-- Non-vacuity of `GeodesicPolygonBoundary` on the Euclidean unit square boundary in `ℂ`. -/
noncomputable def squareGeodesicBoundary : GeodesicPolygonBoundary ℂ where
  carrier := {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2)}
  numSides := 4
  three_le := by omega
  vert i := (squareVert i).1
  vert_ne_next i := by
    fin_cases i <;> intro h <;>
      have hv := congrArg (fun z : ℂ ↦ (z.re, z.im)) h <;>
      norm_num [squareVert, halfPt_val] at hv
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
         simp only [AffineMap.lineMap_apply_module, squareVert, halfPt_val, Complex.add_re,
           Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
           sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hre him
         linarith [hu.1, hu.2, hv.1, hv.2])

/-- The open square `(-1/2, 1/2) × (-1/2, 1/2) ⊂ Disk2D` as a genuine `ConvexPolygonInDisk` for
`euclideanCurveSystem`, providing an unconditional non-vacuity witness for `PolyPoint` and
Theorem 11 (`not_isometric_hilbertDomain`). -/
noncomputable def euclideanSquarePolygon : ConvexPolygonInDisk euclideanCurveSystem where
  carrier := openBox (1 / 2)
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
    change frontier (openBox (1 / 2)) = _ at hfr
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
  simp [euclideanSquarePolygon, openBox]

private lemma strictConvexSpace_complex : StrictConvexSpace ℝ ℂ :=
  StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne h2 ↦ hne (by
    have hsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hx1 := hsq x; have hy1 := hsq y; have hxy := hsq (x + y)
    rw [hx, one_pow] at hx1; rw [hy, one_pow] at hy1; rw [h2] at hxy
    simp only [Complex.add_re, Complex.add_im] at hxy
    exact Complex.ext (by nlinarith) (by nlinarith))

private lemma isStraightSpace_complex : Metric.IsStraightSpace ℂ :=
  have := strictConvexSpace_complex
  Metric.instIsStraightSpaceOfStrictConvex

private lemma isGeodesicallyComplete_complex : TauCeti.IsGeodesicallyComplete ℂ := by
  have := isStraightSpace_complex
  rw [TauCeti.isGeodesicallyComplete_iff]
  intro x y γ hγ
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun t ↦ x + (t : ℂ), Metric.isIsometricLine_iff.mpr fun s t ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub,
        show (s : ℂ) - (t : ℂ) = ((s - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]; rfl,
      fun t ht ↦ ?_⟩
    have h0 : dist x (γ t) = 0 := by
      simpa [hγ.source] using hγ.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
    simpa [dist_self] using dist_eq_zero.mp h0
  · let c := Metric.IsStraightSpace.geodesicLine x y hxy
    refine ⟨c, Metric.IsStraightSpace.isIsometricLine_geodesicLine x y hxy, fun t ht ↦ ?_⟩
    have hc_seg : TauCeti.IsGeodesicSegment (fun u ↦ c (u * dist x y)) x y :=
      ⟨by simp [c], by simp [c], fun u _ v _ ↦ by
        rw [Metric.IsStraightSpace.dist_geodesicLine, ← sub_mul, abs_mul,
          abs_of_nonneg dist_nonneg]⟩
    exact Metric.IsUniquelyGeodesicSpace.unique_geodesic hc_seg hγ t ht

private lemma isGeodesicallyConvex_openBox (r : ℝ) :
    Metric.IsGeodesicallyConvex (openBox r) := by
  have := strictConvexSpace_complex
  refine Metric.isGeodesicallyConvex_iff.mpr fun γ x y hγ hx hy t ht ↦ ?_
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
  exact affineCombo_mem_openBox hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Explicit Euclidean surrounding-polygon witness for `SurroundingPolygonData ℂ`: the open
square `(-1/4, 1/4)²` strictly surrounded by `(-1/2, 1/2)²` with `squareGeodesicBoundary`. -/
noncomputable def euclideanSurroundingData : SurroundingPolygonData ℂ where
  properSpace := inferInstance
  isStraight := isStraightSpace_complex
  isGeodesicallyComplete := isGeodesicallyComplete_complex
  planeHomeo := Homeomorph.refl ℂ
  K := openBox (1 / 2)
  isOpen_K := isOpen_openBox (1 / 2)
  isBounded_K := Metric.isBounded_ball.subset kleinSquarePolygon.subset_disk
  nonempty_K := ⟨0, by simp [openBox]⟩
  isConvex_K := isGeodesicallyConvex_openBox (1 / 2)
  boundary := squareGeodesicBoundary
  boundary_carrier := frontier_openBox (by norm_num) |>.symm
  P := openBox (1 / 4)
  isOpen_P := isOpen_openBox (1 / 4)
  nonempty_P := ⟨0, by simp [openBox]⟩
  closure_P_subset_K := by
    rw [closure_openBox (by norm_num)]
    intro z hz; exact ⟨by linarith [abs_nonneg z.re, hz.1], by linarith [abs_nonneg z.im, hz.2]⟩
  isConvex_P := isGeodesicallyConvex_openBox (1 / 4)
  numSides := 4
  three_le := by omega
  verts i := (1 / 2 : ℝ) • (squareVert i).1
  verts_ne_next i := by
    fin_cases i <;> intro h <;>
      have hv := congrArg (fun z : ℂ ↦ (z.re, z.im)) h <;>
      norm_num [squareVert, halfPt_val] at hv
  frontier_P_eq := by
    have := isStraightSpace_complex
    rw [frontier_openBox (by norm_num)]
    have hfr_sub : {z : ℂ | |z.re| ≤ 1 / 4 ∧ |z.im| ≤ 1 / 4 ∧ (|z.re| = 1 / 4 ∨ |z.im| = 1 / 4)} =
        (fun w : ℂ ↦ (1 / 2 : ℝ) • w) ''
          {w : ℂ | |w.re| ≤ 1 / 2 ∧ |w.im| ≤ 1 / 2 ∧ (|w.re| = 1 / 2 ∨ |w.im| = 1 / 2)} := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨(2 : ℝ) • z, ?_, by dsimp only; rw [smul_smul]; norm_num⟩
        simp only [mem_ofPred_eq, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact ⟨by linarith, by linarith, by rcases h3 with h | h <;> [left; right] <;> linarith⟩
      · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        simp only [mem_ofPred_eq, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact ⟨by linarith, by linarith, by rcases h3 with h | h <;> [left; right] <;> linarith⟩
    rw [hfr_sub, square_boundary_eq_iUnion_lineMap, image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    let a := (squareVert i).1
    let b := (squareVert ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩).1
    ext z; simp only [mem_image, mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      have hseg := TauCeti.isGeodesicSegment_lineMap ((1 / 2 : ℝ) • a) ((1 / 2 : ℝ) • b)
      have hz_eq : (1 / 2 : ℝ) • AffineMap.lineMap a b u =
          AffineMap.lineMap ((1 / 2 : ℝ) • a) ((1 / 2 : ℝ) • b) u := by
        simp only [AffineMap.lineMap_apply_module]; module
      rw [hz_eq]
      have hd1 := hseg.dist_eq 0 (left_mem_Icc.mpr zero_le_one) u hu
      have hd2 := hseg.dist_eq u hu 1 (right_mem_Icc.mpr zero_le_one)
      rw [hseg.source, zero_sub, abs_neg, abs_of_nonneg hu.1] at hd1
      rw [hseg.target, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hd2
      rw [hd1, hd2]; ring
    · intro hz
      obtain ⟨u, hu, hu_eq⟩ := mem_isGeodesicSegment_of_between hz
        (TauCeti.isGeodesicSegment_lineMap ((1 / 2 : ℝ) • a) ((1 / 2 : ℝ) • b))
      refine ⟨AffineMap.lineMap a b u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hu_eq, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module

/-- Unconditional non-vacuity of `SurroundingPolyPoint` on `ℂ`. -/
theorem nonempty_surroundingPolyPoint_euclidean :
    ∃ W : SurroundingWeightedBoundarySet euclideanSurroundingData,
      Nonempty (SurroundingPolyPoint euclideanSurroundingData W) := by
  obtain ⟨W⟩ := nonempty_surroundingWeightedBoundarySet euclideanSurroundingData
  exact ⟨W, ⟨⟨0, by simp [euclideanSurroundingData, openBox]⟩⟩⟩

end NonVacuity

end Papers.arxiv_2311_05968
