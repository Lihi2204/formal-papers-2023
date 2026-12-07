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
public import Papers.arxiv_2311_05968.CircleOrder
public import Papers.arxiv_2311_05968.CurveSeparation
public import Papers.arxiv_2311_05968.CurveSystem
public import Papers.arxiv_2311_05968.CurveTransversality
public import Papers.arxiv_2311_05968.GeodesicPolygonBoundary

import Mathlib.Topology.Compactness.Compact
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Surrounding-Polygon Geometry in `(G1)` Geodesic Planes

Develops the disk-chart, boundary-projection, transversality, and supporting-boundary geometry for
Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`) of `arXiv:2311.05968` on any
`(G1)` geodesic plane `(X, ρ)` containing an open convex polygon `P` surrounded by a bounded open
convex polygon `K` with piecewise-geodesic boundary `∂K`. Crucially, property `(C2)` on `∂K` is not
assumed (as it fails whenever two points of `∂K` share a geodesic side of `∂K`).
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

/-- Any point `z` satisfying metric betweenness `dist x z + dist z y = dist x y` in a uniquely
geodesic space lies on every geodesic segment from `x` to `y`. -/
theorem mem_isGeodesicSegment_of_between {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {x y z : X} (hz : dist x z + dist z y = dist x y)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    z ∈ γ '' Icc 0 1 := by
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := by
      have : dist x z = 0 := by
        linarith [dist_nonneg (x := x) (y := z), dist_comm z x, dist_self x]
      exact (dist_eq_zero.mp this).symm
    exact ⟨0, left_mem_Icc.mpr zero_le_one, hzx ▸ hγ.source⟩
  · have hxy_pos : 0 < dist x y := dist_pos.mpr hxy
    by_cases hzx : z = x
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, hzx ▸ hγ.source⟩
    · by_cases hzy_eq : z = y
      · exact ⟨1, right_mem_Icc.mpr zero_le_one, hzy_eq ▸ hγ.target⟩
      · have hzx_pos : 0 < dist x z := dist_pos.mpr (Ne.symm hzx)
        have hzy_pos : 0 < dist z y := dist_pos.mpr hzy_eq
        let r : ℝ := dist x z / dist x y
        have hr0 : 0 < r := div_pos hzx_pos hxy_pos
        have hr1 : r < 1 := (div_lt_one hxy_pos).mpr (by linarith)
        obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x z
        obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z y
        let γ' : ℝ → X := fun t ↦ if t ≤ r then γ₁ (t / r) else γ₂ ((t - r) / (1 - r))
        have hγ' : TauCeti.IsGeodesicSegment γ' x y := by
          refine ⟨by simp [γ', hr0.le, hγ₁.source],
            by simp [γ', hr1.not_ge, div_self (sub_ne_zero.mpr hr1.ne'), hγ₂.target], ?_⟩
          intro s hs t ht
          have hzy_eq' : dist z y = dist x y - dist x z := by linarith
          have h1mr : 1 - r = dist z y / dist x y := by
            dsimp only [r]; rw [hzy_eq']; field_simp [hxy_pos.ne']
          have hsub : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
              dist (γ' a) (γ' b) = |a - b| * dist x y := by
            intro a b ha hb hab
            rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
            rcases le_or_gt b r with hbr | hrb
            · have har : a ≤ r := hab.trans hbr
              simp only [γ', har, ↓reduceIte, hbr]
              have ha1 : a / r ∈ Icc 0 1 := ⟨div_nonneg ha.1 hr0.le, (div_le_one hr0).mpr har⟩
              have hb1 : b / r ∈ Icc 0 1 := ⟨div_nonneg hb.1 hr0.le, (div_le_one hr0).mpr hbr⟩
              rw [hγ₁.dist_eq _ ha1 _ hb1,
                abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hab hr0.le))]
              dsimp only [r]; field_simp [hxy_pos.ne', hr0.ne']; ring
            · rcases le_or_gt a r with har | hra
              · simp only [γ', har, ↓reduceIte, hrb.not_ge]
                have ha1 : a / r ∈ Icc 0 1 := ⟨div_nonneg ha.1 hr0.le, (div_le_one hr0).mpr har⟩
                have hb2 : (b - r) / (1 - r) ∈ Icc 0 1 :=
                  ⟨div_nonneg (sub_nonneg.mpr hrb.le) (sub_nonneg.mpr hr1.le),
                    (div_le_one (sub_pos.mpr hr1)).mpr (by linarith [hb.2])⟩
                have h1 : dist (γ₁ (a / r)) z = (r - a) / r * dist x z := by
                  have := hγ₁.dist_eq (a / r) ha1 1 (right_mem_Icc.mpr zero_le_one)
                  rw [hγ₁.target, abs_of_nonpos (sub_nonpos.mpr ha1.2)] at this
                  rw [this]; field_simp [hr0.ne']; ring
                have h2 : dist z (γ₂ ((b - r) / (1 - r))) = (b - r) / (1 - r) * dist z y := by
                  have := hγ₂.dist_eq 0 (left_mem_Icc.mpr zero_le_one) ((b - r) / (1 - r)) hb2
                  rw [hγ₂.source, abs_of_nonpos (sub_nonpos.mpr hb2.1)] at this
                  rw [this]; ring
                have htri : dist (γ₁ (a / r)) (γ₂ ((b - r) / (1 - r))) ≤
                    dist (γ₁ (a / r)) z + dist z (γ₂ ((b - r) / (1 - r))) := dist_triangle _ _ _
                have hsum : dist (γ₁ (a / r)) z + dist z (γ₂ ((b - r) / (1 - r))) =
                    (b - a) * dist x y := by
                  rw [h1, h2, h1mr]
                  have hr_eq : r = dist x z / dist x y := rfl
                  rw [hr_eq]; field_simp [hxy_pos.ne', hzx_pos.ne', hzy_pos.ne']; linarith
                have hlow : (b - a) * dist x y ≤ dist (γ₁ (a / r)) (γ₂ ((b - r) / (1 - r))) := by
                  have h0a : dist x (γ₁ (a / r)) = a / r * dist x z := by
                    have := hγ₁.dist_eq 0 (left_mem_Icc.mpr zero_le_one) (a / r) ha1
                    rw [hγ₁.source, abs_of_nonpos (sub_nonpos.mpr ha1.1)] at this
                    rw [this]; ring
                  have hb1' : dist (γ₂ ((b - r) / (1 - r))) y =
                      (1 - (b - r) / (1 - r)) * dist z y := by
                    have := hγ₂.dist_eq ((b - r) / (1 - r)) hb2 1 (right_mem_Icc.mpr zero_le_one)
                    rw [hγ₂.target, abs_of_nonpos (sub_nonpos.mpr hb2.2)] at this
                    rw [this]; ring
                  have htri2 := dist_triangle4 x (γ₁ (a / r)) (γ₂ ((b - r) / (1 - r))) y
                  have hsum2 : dist x (γ₁ (a / r)) + dist (γ₂ ((b - r) / (1 - r))) y =
                      (1 - (b - a)) * dist x y := by
                    rw [h0a, hb1', h1mr]
                    have hr_eq : r = dist x z / dist x y := rfl
                    rw [hr_eq]; field_simp [hxy_pos.ne', hzx_pos.ne', hzy_pos.ne']; linarith
                  linarith
                exact le_antisymm (htri.trans_eq hsum) hlow
              · simp only [γ', hra.not_ge, ↓reduceIte, hrb.not_ge]
                have ha2 : (a - r) / (1 - r) ∈ Icc 0 1 :=
                  ⟨div_nonneg (sub_nonneg.mpr hra.le) (sub_nonneg.mpr hr1.le),
                    (div_le_one (sub_pos.mpr hr1)).mpr (by linarith [ha.2])⟩
                have hb2 : (b - r) / (1 - r) ∈ Icc 0 1 :=
                  ⟨div_nonneg (sub_nonneg.mpr hrb.le) (sub_nonneg.mpr hr1.le),
                    (div_le_one (sub_pos.mpr hr1)).mpr (by linarith [hb.2])⟩
                rw [hγ₂.dist_eq _ ha2 _ hb2,
                  abs_of_nonpos (sub_nonpos.mpr
                    (div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr1).le)),
                  h1mr]
                field_simp [hxy_pos.ne', hzy_pos.ne']; ring
          rcases le_total s t with hst | hts
          · exact hsub s t hs ht hst
          · rw [dist_comm, abs_sub_comm]; exact hsub t s ht hs hts
        refine ⟨r, ⟨hr0.le, hr1.le⟩, ?_⟩
        rw [← Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ' hγ r ⟨hr0.le, hr1.le⟩]
        simp only [γ', le_refl, ↓reduceIte, div_self hr0.ne', hγ₁.target]

/-! ### 1. Surrounding-Polygon Data and Planar Schoenflies Chart -/

section SurroundingPolygonSetup

/-- Setup for Subsection 4.1 (`polygon_metic_charitos_etal_final.tex:913-938`): an open convex
polygon `P` strictly contained in a surrounding open bounded convex polygon `K` (`closure P ⊆ K`)
with piecewise-geodesic boundary `boundary : GeodesicPolygonBoundary X` inside a `(G1)` geodesic
plane `(X, ρ)`. -/
structure SurroundingPolygonData (X : Type*) [MetricSpace X] where
  /-- Properness of `(X, ρ)`. -/
  properSpace : ProperSpace X
  /-- `(G1)`: unique geodesic segments and unique bi-infinite isometric lines. -/
  isStraight : Metric.IsStraightSpace X
  /-- Geodesic completeness of `(X, ρ)`. -/
  isGeodesicallyComplete : TauCeti.IsGeodesicallyComplete X
  /-- Planar homeomorphism `X ≃ₜ ℂ`. -/
  planeHomeo : X ≃ₜ ℂ
  /-- The open surrounding convex polygon `K ⊂ X`. -/
  K : Set X
  /-- Openness of `K`. -/
  isOpen_K : IsOpen K
  /-- Boundedness of `K` in `(X, ρ)`. -/
  isBounded_K : Bornology.IsBounded K
  /-- Nonemptiness of `K`. -/
  nonempty_K : K.Nonempty
  /-- Geodesic convexity of `K` in `(X, ρ)`. -/
  isConvex_K : Metric.IsGeodesicallyConvex K
  /-- Piecewise-geodesic boundary `∂K` of `K` in `(X, ρ)`. -/
  boundary : GeodesicPolygonBoundary X
  /-- Identification of `boundary.carrier` with `frontier K`. -/
  boundary_carrier : boundary.carrier = frontier K
  /-- The inner open convex polygon `P ⊂ X`. -/
  P : Set X
  /-- Openness of `P`. -/
  isOpen_P : IsOpen P
  /-- Nonemptiness of `P`. -/
  nonempty_P : P.Nonempty
  /-- Strict containment `closure P ⊆ K`. -/
  closure_P_subset_K : closure P ⊆ K
  /-- Geodesic convexity of `P` in `(X, ρ)`. -/
  isConvex_P : Metric.IsGeodesicallyConvex P
  /-- Number of sides of `P`. -/
  numSides : ℕ
  /-- At least three sides. -/
  three_le : 3 ≤ numSides
  /-- Cyclic vertices of `P`. -/
  verts : Fin numSides → X
  /-- Consecutive vertices of `P` are distinct. -/
  verts_ne_next : ∀ i : Fin numSides,
    verts i ≠ verts ⟨(i.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩
  /-- Frontier of `P` as the finite cyclic union of minimizing geodesic segments. -/
  frontier_P_eq : frontier P =
    ⋃ i : Fin numSides,
      {z : X | dist (verts i) z +
        dist z (verts ⟨(i.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩) =
        dist (verts i) (verts ⟨(i.val + 1) % numSides, Nat.mod_lt _ (by omega)⟩)}

namespace SurroundingPolygonData

variable {X : Type*} [MetricSpace X] (S : SurroundingPolygonData X)

/-- Cyclic successor index for the vertices of `S.P`. -/
def nextIdx (i : Fin S.numSides) : Fin S.numSides :=
  ⟨(i.val + 1) % S.numSides, Nat.mod_lt _ (by have := S.three_le; omega)⟩

/-- Geodesic segment between two points in `(X, ρ)` via metric betweenness. -/
def geoSeg (_S : SurroundingPolygonData X) (x y : X) : Set X :=
  {z : X | dist x z + dist z y = dist x y}

theorem mem_geoSeg_iff {x y z : X} : z ∈ S.geoSeg x y ↔ dist x z + dist z y = dist x y :=
  Iff.rfl

theorem left_mem_geoSeg (x y : X) : x ∈ S.geoSeg x y := by simp [geoSeg]

theorem right_mem_geoSeg (x y : X) : y ∈ S.geoSeg x y := by simp [geoSeg]

theorem geoSeg_symm (x y : X) : S.geoSeg x y = S.geoSeg y x := by
  ext z; simp only [geoSeg, mem_ofPred_eq, dist_comm, add_comm]

theorem P_subset_K : S.P ⊆ S.K := subset_closure.trans S.closure_P_subset_K

theorem mem_K_ne_mem_frontier_K {x θ : X} (hx : x ∈ S.K) (hθ : θ ∈ S.boundary.carrier) :
    x ≠ θ := by
  intro h; subst h
  rw [S.boundary_carrier, frontier, S.isOpen_K.interior_eq] at hθ
  exact hθ.2 hx

/-- Any point `z ∈ geoSeg x y` lies on every geodesic segment from `x` to `y`. -/
theorem mem_isGeodesicSegment_of_mem_geoSeg {x y z : X} (hz : z ∈ S.geoSeg x y)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    z ∈ γ '' Icc 0 1 := by
  have := S.isStraight
  exact mem_isGeodesicSegment_of_between hz hγ

theorem isPathConnected_K : IsPathConnected S.K := by
  have := S.isStraight
  obtain ⟨x₀, hx₀⟩ := S.nonempty_K
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ y
  refine ⟨⟨⟨γ ∘ Subtype.val, hγ.continuousOn.comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩,
    hγ.source, hγ.target⟩,
    fun t ↦ (Metric.isGeodesicallyConvex_iff.mp S.isConvex_K) hγ hx₀ hy t.1 t.2⟩

theorem isConnected_K : IsConnected S.K := S.isPathConnected_K.isConnected

theorem isCompact_closure_K : IsCompact (closure S.K) := by
  have := S.properSpace
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure S.isBounded_K.closure

theorem isCompact_boundary : IsCompact S.boundary.carrier := by
  rw [S.boundary_carrier]
  exact S.isCompact_closure_K.of_isClosed_subset isClosed_frontier frontier_subset_closure

private lemma plane_image_K_eq_jordanInside :
    S.planeHomeo '' S.K = TauCeti.jordanInside (S.planeHomeo '' S.boundary.carrier) := by
  set J := S.planeHomeo '' S.boundary.carrier
  set U := S.planeHomeo '' S.K
  have he_J : J ≃ₜ Circle :=
    (S.planeHomeo.image S.boundary.carrier).symm.trans
      (S.boundary.toCircle.trans Circle.homeomorphSphere.symm)
  have hJ : TauCeti.IsJordanCurve J := TauCeti.isJordanCurve_iff.mpr ⟨he_J⟩
  have hU_open : IsOpen U := S.planeHomeo.isOpenMap _ S.isOpen_K
  have hU_conn : IsConnected U := S.isConnected_K.image _ S.planeHomeo.continuous.continuousOn
  have hU_bdd : Bornology.IsBounded U :=
    (S.isCompact_closure_K.image S.planeHomeo.continuous).isBounded.subset
      (Set.image_mono subset_closure)
  have hU_front : frontier U = J := by
    change frontier (S.planeHomeo '' S.K) = S.planeHomeo '' S.boundary.carrier
    rw [S.boundary_carrier, ← S.planeHomeo.image_frontier S.K]
  have hU_disj : Disjoint U J := by
    rw [← hU_front, Set.disjoint_left]
    intro z hzU hzF
    rw [frontier, hU_open.interior_eq] at hzF
    exact hzF.2 hzU
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  have hU_sub_cc : U ⊆ connectedComponentIn Jᶜ z₀ :=
    hU_conn.isPreconnected.subset_connectedComponentIn hz₀ (Set.disjoint_left.mp hU_disj)
  have hU_sub_side : U ⊆ TauCeti.jordanInside J ∨ U ⊆ TauCeti.jordanOutside J :=
    hJ.subset_jordanInside_or_jordanOutside hU_conn.isPreconnected hU_disj
  have hcc_sub_of : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Jᶜ → (C ∩ U).Nonempty → C ⊆ U := by
    intro C hC_conn hCJ hmeet
    have hcl_C : C ⊆ U ∪ (closure U)ᶜ := fun w hw ↦ by
      by_cases hwU : w ∈ U
      · exact Or.inl hwU
      · refine Or.inr fun hwcl ↦ ?_
        have hfr_sub : closure U ⊆ U ∪ J := by
          rw [← hU_front]
          intro y hy
          by_cases hyU : y ∈ U
          · exact Or.inl hyU
          · exact Or.inr ⟨hy, by rwa [hU_open.interior_eq]⟩
        rcases hfr_sub hwcl with hwU' | hwJ
        · exact hwU hwU'
        · exact hCJ hw hwJ
    have hC_empty : (C ∩ (closure U)ᶜ) = ∅ := by
      by_contra hne
      have hne' := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨w, _, hwU, hwcl⟩ := hC_conn U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl
        hcl_C hmeet hne'
      exact hwcl (subset_closure hwU)
    intro w hw
    rcases hcl_C hw with hwU | hwcl
    · exact hwU
    · exfalso; exact Set.eq_empty_iff_forall_notMem.mp hC_empty w ⟨hw, hwcl⟩
  have hz₀_in : z₀ ∈ TauCeti.jordanInside J := by
    rcases hU_sub_side with hIn | hOut
    · exact hIn hz₀
    · exfalso
      have hcc_eq : connectedComponentIn Jᶜ z₀ = TauCeti.jordanOutside J :=
        hJ.connectedComponentIn_compl_eq_jordanOutside (hOut hz₀)
      have hcc_sub_U : connectedComponentIn Jᶜ z₀ ⊆ U :=
        hcc_sub_of isPreconnected_connectedComponentIn (connectedComponentIn_subset Jᶜ z₀)
          ⟨z₀, mem_connectedComponentIn (Set.disjoint_left.mp hU_disj hz₀), hz₀⟩
      rw [hcc_eq] at hcc_sub_U
      exact hJ.not_isBounded_jordanOutside (hU_bdd.subset hcc_sub_U)
  have hcc_eq : connectedComponentIn Jᶜ z₀ = TauCeti.jordanInside J :=
    hJ.connectedComponentIn_compl_eq_jordanInside hz₀_in
  have h1 : U ⊆ TauCeti.jordanInside J := hU_sub_cc.trans hcc_eq.le
  have h2 : TauCeti.jordanInside J ⊆ U := by
    rw [← hcc_eq]
    exact hcc_sub_of isPreconnected_connectedComponentIn (connectedComponentIn_subset Jᶜ z₀)
      ⟨z₀, mem_connectedComponentIn (Set.disjoint_left.mp hU_disj hz₀), hz₀⟩
  exact Set.Subset.antisymm h1 h2

/-- Planar Schoenflies chart `Φ : closure K ≃ₜ ClosedDiskPt` restricting on `∂K` to
`boundary.toCircle` and mapping `K` onto `Disk2D`. -/
private noncomputable def ΦSpec :
    {e : ↥(closure S.K) ≃ₜ ClosedDiskPt //
      (∀ x : ↥(closure S.K), x.1 ∈ S.K ↔ (e x).1 ∈ Disk2D) ∧
      (∀ p : S.boundary.BoundaryPt,
        (e ⟨p.1, frontier_subset_closure (S.boundary_carrier ▸ p.2)⟩).1 =
          (S.boundary.toCircle p).1)} := by
  classical
  let J := S.planeHomeo '' S.boundary.carrier
  let ψ : Metric.sphere (0 : ℂ) 1 ≃ₜ J :=
    S.boundary.toCircle.symm.trans (S.planeHomeo.image S.boundary.carrier)
  have he_J : J ≃ₜ Circle := ψ.symm.trans Circle.homeomorphSphere.symm
  have hJ : TauCeti.IsJordanCurve J := TauCeti.isJordanCurve_iff.mpr ⟨he_J⟩
  have h_raw := TauCeti.exists_homeomorph_closedBall_filledHull_of_boundary hJ ψ
  let eJ := h_raw.choose
  have heJ_bd := h_raw.choose_spec.1
  have heJ_int := h_raw.choose_spec.2
  have hcl_eq : S.planeHomeo '' closure S.K = TauCeti.filledHull J := by
    rw [S.planeHomeo.image_closure S.K, S.plane_image_K_eq_jordanInside, hJ.closure_jordanInside]
  let e_cl : ↥(closure S.K) ≃ₜ ↥(TauCeti.filledHull J) :=
    (S.planeHomeo.image (closure S.K)).trans (Homeomorph.setCongr hcl_eq)
  let e : ↥(closure S.K) ≃ₜ ClosedDiskPt := e_cl.trans eJ.symm
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hx_eq : eJ (e x) = e_cl x := eJ.apply_symm_apply _
    have hmem_iff : S.planeHomeo x.1 ∈ TauCeti.jordanInside J ↔ x.1 ∈ S.K := by
      rw [← S.plane_image_K_eq_jordanInside]
      exact ⟨fun ⟨y, hy, heq⟩ ↦ S.planeHomeo.injective heq ▸ hy, fun hxK ↦ ⟨x.1, hxK, rfl⟩⟩
    have hcl_sub : (e_cl x : ℂ) = S.planeHomeo x.1 := rfl
    have heJ_iff : (e x).1 ∈ Disk2D ↔ (eJ (e x) : ℂ) ∈ TauCeti.jordanInside J := by
      rw [TauCeti.jordanInside_def]; exact heJ_int (e x)
    rw [heJ_iff, hx_eq, hcl_sub, hmem_iff]
  · intro p
    let q : ClosedDiskPt := ⟨(S.boundary.toCircle p).1,
      Metric.sphere_subset_closedBall (S.boundary.toCircle p).2⟩
    have hq_eq : eJ q = e_cl ⟨p.1, frontier_subset_closure (S.boundary_carrier ▸ p.2)⟩ := by
      apply Subtype.ext
      have h1 : (eJ q : ℂ) = ψ (S.boundary.toCircle p) := heJ_bd (S.boundary.toCircle p)
      have h2 : (ψ (S.boundary.toCircle p) : ℂ) = S.planeHomeo p.1 := by
        change ((S.planeHomeo.image S.boundary.carrier)
          (S.boundary.toCircle.symm (S.boundary.toCircle p)) : ℂ) = _
        rw [S.boundary.toCircle.symm_apply_apply]
        rfl
      exact h1.trans h2
    have heq := congrArg eJ.symm hq_eq.symm
    rw [eJ.symm_apply_apply] at heq
    exact congrArg Subtype.val heq

/-- The canonical planar chart `Φ : ↥(closure S.K) ≃ₜ ClosedDiskPt`. -/
noncomputable def Φ : ↥(closure S.K) ≃ₜ ClosedDiskPt := S.ΦSpec.1

theorem Φ_interior (x : ↥(closure S.K)) : x.1 ∈ S.K ↔ (S.Φ x).1 ∈ Disk2D :=
  S.ΦSpec.2.1 x

theorem Φ_boundary (p : S.boundary.BoundaryPt) :
    (S.Φ ⟨p.1, frontier_subset_closure (S.boundary_carrier ▸ p.2)⟩).1 =
      (S.boundary.toCircle p).1 :=
  S.ΦSpec.2.2 p

/-- Disk coordinate of any point `x ∈ closure S.K`. -/
noncomputable def closureDiskCoord {x : X} (hx : x ∈ closure S.K) : ℂ :=
  (S.Φ ⟨x, hx⟩).1

/-- Disk interior point of any `x ∈ S.K`. -/
noncomputable def KDiskPt (x : ↥S.K) : DiskPt :=
  ⟨(S.Φ ⟨x.1, subset_closure x.2⟩).1, (S.Φ_interior ⟨x.1, subset_closure x.2⟩).mp x.2⟩

theorem KDiskPt_continuous : Continuous S.KDiskPt :=
  (continuous_subtype_val.comp (S.Φ.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _))).subtype_mk _

theorem KDiskPt_injective : Function.Injective S.KDiskPt := fun x y h ↦ by
  have h1 : (S.Φ ⟨x.1, subset_closure x.2⟩).1 = (S.Φ ⟨y.1, subset_closure y.2⟩).1 :=
    congrArg (fun p : DiskPt ↦ p.1) h
  exact Subtype.ext
    (congrArg (fun p : ↥(closure S.K) ↦ p.1) (S.Φ.injective (Subtype.ext h1)))

@[simp]
theorem KDiskPt_val (x : ↥S.K) :
    (S.KDiskPt x).1 = (S.Φ ⟨x.1, subset_closure x.2⟩).1 := by
  unfold KDiskPt; rfl

theorem Φ_val_injective {x y : ↥(closure S.K)} (h : (S.Φ x).1 = (S.Φ y).1) : x.1 = y.1 :=
  congrArg Subtype.val (S.Φ.injective (Subtype.ext h))

/-- Homeomorphism between `S.K` and the open unit disk `DiskPt` induced by `S.Φ`. -/
noncomputable def KHomeoDisk : ↥S.K ≃ₜ DiskPt where
  toFun x := ⟨(S.Φ ⟨x.1, subset_closure x.2⟩).1, (S.Φ_interior ⟨x.1, subset_closure x.2⟩).mp x.2⟩
  invFun z := ⟨(S.Φ.symm ⟨z.1, Metric.ball_subset_closedBall z.2⟩).1,
    (S.Φ_interior _).mpr (by simp only [Homeomorph.apply_symm_apply]; exact z.2)⟩
  left_inv x := Subtype.ext (congrArg (fun p : ↥(closure S.K) ↦ p.1)
    (S.Φ.symm_apply_apply ⟨x.1, subset_closure x.2⟩))
  right_inv z := Subtype.ext (congrArg (fun p : ClosedDiskPt ↦ p.1)
    (S.Φ.apply_symm_apply ⟨z.1, Metric.ball_subset_closedBall z.2⟩))
  continuous_toFun := by
    change Continuous S.KDiskPt
    exact S.KDiskPt_continuous
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (S.Φ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))) _

@[simp]
theorem KHomeoDisk_apply (x : ↥S.K) : S.KHomeoDisk x = S.KDiskPt x := by
  apply Subtype.ext
  unfold KHomeoDisk KDiskPt
  rfl

/-- Complex disk coordinate of a point `x ∈ S.P` under the Schoenflies chart `S.Φ`. -/
noncomputable def toDiskCoord {x : X} (hx : x ∈ S.P) : ℂ :=
  (S.Φ ⟨x, subset_closure (S.P_subset_K hx)⟩).1

/-- Image of the inner polygon `S.P` inside `Disk2D` under the Schoenflies chart `S.Φ`. -/
noncomputable def polyDisk : Set ℂ :=
  (fun u : ↥(closure S.K) ↦ (S.Φ u).1) '' {u : ↥(closure S.K) | u.1 ∈ S.P}

/-- Every point `x ∈ S.P` maps into the disk-coordinate image `S.polyDisk` of `S.P`. -/
theorem toDiskCoord_mem_poly {x : X} (hx : x ∈ S.P) : S.toDiskCoord hx ∈ S.polyDisk :=
  ⟨⟨x, subset_closure (S.P_subset_K hx)⟩, hx, rfl⟩

end SurroundingPolygonData

end SurroundingPolygonSetup

/-! ### 2. Open Accessibility, Geodesic Lines in `K`, and Boundary Projections -/

section OpenAccessibility

private noncomputable def segPoint {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (a b : X) (t : ℝ) : X := by
  classical
  exact if a = b then a else
    (Classical.choose (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b)) t

private lemma segPoint_isGeodesicSegment {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {a b : X} (hab : a ≠ b) :
    TauCeti.IsGeodesicSegment (segPoint a b) a b := by
  have hspec := Classical.choose_spec (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b)
  refine ⟨?_, ?_, ?_⟩
  · simpa [segPoint, hab] using hspec.source
  · simpa [segPoint, hab] using hspec.target
  · intro s hs t ht; simpa [segPoint, hab] using hspec.dist_eq s hs t ht

private lemma dist_left_segPoint {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {a b : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist a (segPoint a b t) = t * dist a b := by
  by_cases hab : a = b
  · subst hab; simp [segPoint]
  · have h := (segPoint_isGeodesicSegment hab).dist_source_apply ht
    simpa [abs_of_nonneg ht.1] using h

private lemma dist_segPoint_right {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {a b : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (segPoint a b t) b = (1 - t) * dist a b := by
  by_cases hab : a = b
  · subst hab; simp [segPoint]
  · exact (segPoint_isGeodesicSegment hab).dist_apply_target ht

private lemma segPoint_mem_geoSeg {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {a b : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist a (segPoint a b t) + dist (segPoint a b t) b = dist a b := by
  rw [dist_left_segPoint ht, dist_segPoint_right ht]; ring


private lemma segPoint_eq_of_mem_geoSeg {X : Type*} [MetricSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {a b w : X} (hab : a ≠ b)
    (hw : dist a w + dist w b = dist a b) :
    segPoint a b (dist a w / dist a b) = w := by
  have hpos : 0 < dist a b := dist_pos.mpr hab
  have hγ := segPoint_isGeodesicSegment hab
  obtain ⟨r, hr, hr_eq⟩ := mem_isGeodesicSegment_of_between hw hγ
  have hdr : dist a w = r * dist a b := by
    rw [← hr_eq]
    have := hγ.dist_source_apply hr
    simpa [abs_of_nonneg hr.1] using this
  have hr_val : r = dist a w / dist a b := by rw [hdr]; field_simp [hpos.ne']
  rw [← hr_val, hr_eq]

private lemma continuousOn_segPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    [Metric.IsUniquelyGeodesicSpace X] {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : X × X ↦ segPoint p.1 p.2 t₀) {p : X × X | p.1 ≠ p.2} := by
  rw [Metric.continuousOn_iff]
  rintro ⟨a₀, b₀⟩ (hab₀ : a₀ ≠ b₀) ε hε
  by_contra hnot
  push Not at hnot
  choose p hp_ne hp_dist hp_err using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have ha_tend : Tendsto (fun n ↦ (p n).1) atTop (𝓝 a₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
    have h1 : dist (p n).1 a₀ ≤ dist (p n) (a₀, b₀) := le_max_left _ _
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    linarith
  have hb_tend : Tendsto (fun n ↦ (p n).2) atTop (𝓝 b₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
    have h1 : dist (p n).2 b₀ ≤ dist (p n) (a₀, b₀) := le_max_right _ _
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    linarith
  let q : ℕ → X := fun n ↦ segPoint (p n).1 (p n).2 t₀
  have hq_bdd : ∀ n : ℕ, q n ∈ Metric.closedBall a₀ (1 + t₀ * (dist a₀ b₀ + 2)) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_comm]
    have h1 : dist a₀ (p n).1 ≤ 1 := by
      have : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
      have hle : dist (p n).1 a₀ ≤ dist (p n) (a₀, b₀) := le_max_left _ _
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [dist_comm]; linarith
    have h2 : dist (p n).2 b₀ ≤ 1 := by
      have : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
      have hle : dist (p n).2 b₀ ≤ dist (p n) (a₀, b₀) := le_max_right _ _
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have h3 : dist (p n).1 (p n).2 ≤ dist a₀ b₀ + 2 := by
      calc dist (p n).1 (p n).2
          ≤ dist (p n).1 a₀ + dist a₀ b₀ + dist b₀ (p n).2 := dist_triangle4 _ _ _ _
        _ = dist a₀ (p n).1 + dist a₀ b₀ + dist (p n).2 b₀ := by
            rw [dist_comm (p n).1 a₀, dist_comm b₀ (p n).2]
        _ ≤ 1 + dist a₀ b₀ + 1 := by linarith
        _ = dist a₀ b₀ + 2 := by ring
    have hq1 : dist (p n).1 (q n) = t₀ * dist (p n).1 (p n).2 := dist_left_segPoint ht₀
    calc dist a₀ (q n) ≤ dist a₀ (p n).1 + dist (p n).1 (q n) := dist_triangle _ _ _
      _ ≤ 1 + t₀ * (dist a₀ b₀ + 2) := by
          rw [hq1]; nlinarith [ht₀.1]
  have hcomp : IsCompact (Metric.closedBall a₀ (1 + t₀ * (dist a₀ b₀ + 2))) :=
    isCompact_closedBall _ _
  obtain ⟨z, _, φ, hφ_mono, hz_tend⟩ := hcomp.tendsto_subseq hq_bdd
  have ha_sub : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 a₀) :=
    ha_tend.comp hφ_mono.tendsto_atTop
  have hb_sub : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 b₀) :=
    hb_tend.comp hφ_mono.tendsto_atTop
  have hd_left : dist a₀ z = t₀ * dist a₀ b₀ := by
    have hlim₁ : Tendsto (fun k ↦ dist (p (φ k)).1 (q (φ k))) atTop (𝓝 (dist a₀ z)) :=
      ha_sub.dist hz_tend
    have hlim₂ : Tendsto (fun k ↦ t₀ * dist (p (φ k)).1 (p (φ k)).2) atTop
        (𝓝 (t₀ * dist a₀ b₀)) :=
      tendsto_const_nhds.mul (ha_sub.dist hb_sub)
    have heq : (fun k ↦ dist (p (φ k)).1 (q (φ k))) =
        (fun k ↦ t₀ * dist (p (φ k)).1 (p (φ k)).2) :=
      funext fun k ↦ dist_left_segPoint ht₀
    exact tendsto_nhds_unique hlim₁ (heq ▸ hlim₂)
  have hd_right : dist z b₀ = (1 - t₀) * dist a₀ b₀ := by
    have hlim₁ : Tendsto (fun k ↦ dist (q (φ k)) (p (φ k)).2) atTop (𝓝 (dist z b₀)) :=
      hz_tend.dist hb_sub
    have hlim₂ : Tendsto (fun k ↦ (1 - t₀) * dist (p (φ k)).1 (p (φ k)).2) atTop
        (𝓝 ((1 - t₀) * dist a₀ b₀)) :=
      tendsto_const_nhds.mul (ha_sub.dist hb_sub)
    have heq : (fun k ↦ dist (q (φ k)) (p (φ k)).2) =
        (fun k ↦ (1 - t₀) * dist (p (φ k)).1 (p (φ k)).2) :=
      funext fun k ↦ dist_segPoint_right ht₀
    exact tendsto_nhds_unique hlim₁ (heq ▸ hlim₂)
  have hz_eq : z = segPoint a₀ b₀ t₀ := by
    have hbet : dist a₀ z + dist z b₀ = dist a₀ b₀ := by rw [hd_left, hd_right]; ring
    have hr_eq : dist a₀ z / dist a₀ b₀ = t₀ := by
      rw [hd_left]; field_simp [(dist_pos.mpr hab₀).ne']
    rw [← hr_eq]
    exact (segPoint_eq_of_mem_geoSeg hab₀ hbet).symm
  rw [hz_eq] at hz_tend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz_tend ε hε
  exact absurd (hK K le_rfl) (not_lt.mpr (hp_err (φ K)))

private lemma injOn_segPoint {X : Type*} [MetricSpace X] [Metric.IsStraightSpace X]
    (z : X) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    InjOn (fun p : X ↦ segPoint z p t₀) {p : X | p ≠ z} := by
  intro p₁ (hp₁ : p₁ ≠ z) p₂ (hp₂ : p₂ ≠ z) heq
  set q := segPoint z p₁ t₀
  have h1 : dist z q = t₀ * dist z p₁ := dist_left_segPoint ⟨ht₀.1.le, ht₀.2.le⟩
  have h2 : dist z q = t₀ * dist z p₂ := by
    dsimp only [q] at *; rw [heq]; exact dist_left_segPoint ⟨ht₀.1.le, ht₀.2.le⟩
  have hL : dist z p₁ = dist z p₂ := mul_left_cancel₀ ht₀.1.ne' (h1.symm.trans h2)
  have hL_pos : 0 < dist z p₁ := dist_pos.mpr hp₁.symm
  have hL₂_pos : 0 < dist z p₂ := hL ▸ hL_pos
  have hq_pos : 0 < dist z q := by rw [h1]; exact mul_pos ht₀.1 hL_pos
  have hzq : z ≠ q := fun h ↦ by rw [← h, dist_self] at hq_pos; exact hq_pos.false
  obtain ⟨σ₁, hσ₁, hσ₁0, hσ₁L⟩ := Metric.IsStraightSpace.exists_isIsometricLine hp₁.symm
  obtain ⟨σ₂, hσ₂, hσ₂0, hσ₂L⟩ := Metric.IsStraightSpace.exists_isIsometricLine hp₂.symm
  let γ₁ : ℝ → X := fun u ↦ σ₁ (u * dist z p₁)
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ z p₁ := by
    refine ⟨by simpa [γ₁] using hσ₁0, by simpa [γ₁] using hσ₁L, fun s _ t _ ↦ ?_⟩
    dsimp only [γ₁]
    rw [Metric.isIsometricLine_iff.mp hσ₁, show s * dist z p₁ - t * dist z p₁ =
      (s - t) * dist z p₁ by ring, abs_mul, abs_of_pos hL_pos]
  let γ₂ : ℝ → X := fun u ↦ σ₂ (u * dist z p₂)
  have hγ₂ : TauCeti.IsGeodesicSegment γ₂ z p₂ := by
    refine ⟨by simpa [γ₂] using hσ₂0, by simpa [γ₂] using hσ₂L, fun s _ t _ ↦ ?_⟩
    dsimp only [γ₂]
    rw [Metric.isIsometricLine_iff.mp hσ₂, show s * dist z p₂ - t * dist z p₂ =
      (s - t) * dist z p₂ by ring, abs_mul, abs_of_pos hL₂_pos]
  have hq1 : σ₁ (dist z q) = q := by
    have huniq := Metric.IsUniquelyGeodesicSpace.unique_geodesic
      (segPoint_isGeodesicSegment hp₁.symm) hγ₁ t₀ ⟨ht₀.1.le, ht₀.2.le⟩
    dsimp only [γ₁] at huniq
    rw [h1, ← huniq]
  have hq2 : σ₂ (dist z q) = q := by
    have huniq := Metric.IsUniquelyGeodesicSpace.unique_geodesic
      (segPoint_isGeodesicSegment hp₂.symm) hγ₂ t₀ ⟨ht₀.1.le, ht₀.2.le⟩
    dsimp only [γ₂] at huniq
    dsimp only [q] at heq ⊢
    rw [h2, ← huniq]; exact heq.symm
  have hline : σ₁ = σ₂ :=
    Metric.IsStraightSpace.unique_isIsometricLine hzq hσ₁ hσ₂ hσ₁0 hq1 hσ₂0 hq2
  calc p₁ = σ₁ (dist z p₁) := hσ₁L.symm
    _ = σ₂ (dist z p₂) := by rw [hline, hL]
    _ = p₂ := hσ₂L

/-- Open accessibility lemma in a planar straight geodesic space `(X, ρ)`: if `U ⊆ X` is open
and geodesically convex, `x ∈ U`, `z ∈ closure U`, and `w` lies strictly between `z` and `x`, then
`w ∈ U`. -/
theorem mem_of_between_closure_and_interior {X : Type*} [MetricSpace X] [ProperSpace X]
    [Metric.IsStraightSpace X] (e : X ≃ₜ ℂ) {U : Set X} (hU_open : IsOpen U)
    (hU_conv : Metric.IsGeodesicallyConvex U) {x z w : X} (hx : x ∈ U) (hz : z ∈ closure U)
    (hw : dist z w + dist w x = dist z x) (hwz : w ≠ z) (hwx : w ≠ x) :
    w ∈ U := by
  have hzx : z ≠ x := by
    intro h; subst h
    have h1 : dist z w = 0 := by
      linarith [dist_nonneg (x := z) (y := w), dist_comm w z, dist_self z]
    exact hwz (dist_eq_zero.mp h1).symm
  have hzx_pos : 0 < dist z x := dist_pos.mpr hzx
  have hzw_pos : 0 < dist z w := dist_pos.mpr hwz.symm
  have hwx_pos : 0 < dist w x := dist_pos.mpr hwx
  let t₀ : ℝ := dist z w / dist z x
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hzw_pos hzx_pos, (div_lt_one hzx_pos).mpr (by linarith)⟩
  have hw_eq : segPoint z x t₀ = w := segPoint_eq_of_mem_geoSeg hzx hw
  by_cases hzU : z ∈ U
  · rw [← hw_eq]
    exact (Metric.isGeodesicallyConvex_iff.mp hU_conv)
      (segPoint_isGeodesicSegment hzx) hzU hx t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  · have hneU : ∀ p ∈ U, z ≠ p := fun p hp he ↦ hzU (he ▸ hp)
    let f : X → X := fun p ↦ segPoint z p t₀
    let g : ℂ → ℂ := fun u ↦ e (f (e.symm u))
    have hV_open : IsOpen (e '' U) := e.isOpenMap U hU_open
    have hf_cont : ContinuousOn f U := by
      have hcont := continuousOn_segPoint (X := X) ⟨ht₀.1.le, ht₀.2.le⟩
      have hmap : ContinuousOn (fun p : X ↦ (z, p)) U :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact hcont.comp hmap (fun p hp ↦ hneU p hp)
    have hg_cont : ContinuousOn g (e '' U) := by
      have hsymm : MapsTo e.symm (e '' U) U := fun u ⟨p, hp, hpe⟩ ↦ by
        rw [← hpe, e.symm_apply_apply]; exact hp
      exact e.continuous.comp_continuousOn (hf_cont.comp e.symm.continuous.continuousOn hsymm)
    have hg_inj : InjOn g (e '' U) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : e.symm u₁ ∈ U := by obtain ⟨p, hp, rfl⟩ := hu₁; simpa using hp
      have h2 : e.symm u₂ ∈ U := by obtain ⟨p, hp, rfl⟩ := hu₂; simpa using hp
      have hfeq : f (e.symm u₁) = f (e.symm u₂) := e.injective heq
      have hpeq : e.symm u₁ = e.symm u₂ :=
        injOn_segPoint z ht₀ (hneU _ h1).symm (hneU _ h2).symm hfeq
      exact e.symm.injective hpeq
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open (e x) ⟨x, hx, rfl⟩
    have hδ_half : 0 < δ / 2 := half_pos hδ_pos
    let C : Set ℂ := Metric.closedBall (e x) (δ / 2)
    have hC_sub : C ⊆ e '' U := (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
    have hB_open : IsOpen (g '' Metric.ball (e x) (δ / 2)) :=
      (Metric.isOpen_ball (x := e x) (ε := δ / 2)).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        (hg_cont.mono (Metric.ball_subset_closedBall.trans hC_sub))
        (hg_inj.mono (Metric.ball_subset_closedBall.trans hC_sub)) rfl
    have hew : e w ∈ g '' Metric.ball (e x) (δ / 2) :=
      ⟨e x, Metric.mem_ball_self hδ_half, by simp [g, f, hw_eq]⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hB_open (e w) hew
    let B : Set ℂ := Metric.closedBall (e w) (ε / 2)
    have hB_sub : B ⊆ g '' C :=
      (Metric.closedBall_subset_ball (by linarith)).trans
        (hε_sub.trans (Set.image_mono Metric.ball_subset_closedBall))
    have hC_comp : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let gC : C → ↥(g '' C) := fun u ↦ ⟨g u.1, u.1, u.2, rfl⟩
    let eqC : C ≃ ↥(g '' C) := Equiv.ofBijective gC
      ⟨fun u v h ↦ Subtype.ext (hg_inj (hC_sub u.2) (hC_sub v.2) (congrArg Subtype.val h)),
       fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨u, hu⟩, rfl⟩⟩
    have hgC_cont : Continuous gC :=
      (hg_cont.comp_continuous continuous_subtype_val (fun u ↦ hC_sub u.2)).subtype_mk _
    let e_g : C ≃ₜ ↥(g '' C) := hgC_cont.homeoOfEquivCompactToT2 (f := eqC)
    let h_inv : B → C := fun v ↦ e_g.symm ⟨v.1, hB_sub v.2⟩
    have hh_cont : Continuous h_inv :=
      e_g.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hh_spec : ∀ v : B, g (h_inv v).1 = v.1 := fun v ↦
      congrArg Subtype.val (e_g.apply_symm_apply ⟨v.1, hB_sub v.2⟩)
    let D₀ : Set X := e.symm '' C
    have hD₀_sub : D₀ ⊆ U := by
      rintro p ⟨u, hu, rfl⟩
      obtain ⟨q, hq, hqe⟩ := hC_sub hu
      simpa [← hqe] using hq
    have hzD₀ : z ∉ D₀ := fun hz' ↦ hzU (hD₀_sub hz')
    have hD₀_closed : IsClosed D₀ :=
      e.symm.isClosedEmbedding.isClosed_iff_image_isClosed.mp Metric.isClosed_closedBall
    let W₀ : Set X := D₀ᶜ
    have hW₀_open : IsOpen W₀ := hD₀_closed.isOpen_compl
    have hErr_cont : Continuous (fun p : ↥W₀ × C ↦
        dist (e (segPoint p.1.1 (e.symm p.2.1) t₀)) (g p.2.1)) := by
      have hseg_map : MapsTo (fun p : ↥W₀ × C ↦ (p.1.1, e.symm p.2.1)) univ
          {q : X × X | q.1 ≠ q.2} := by
        rintro ⟨⟨y, hy⟩, ⟨u, hu⟩⟩ _ hye
        exact hy ⟨u, hu, hye.symm⟩
      have hpair_cont : ContinuousOn (fun p : ↥W₀ × C ↦ (p.1.1, e.symm p.2.1)) univ :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
      have hc1 : Continuous (fun p : ↥W₀ × C ↦ e (segPoint p.1.1 (e.symm p.2.1) t₀)) :=
        continuousOn_univ.mp (e.continuous.comp_continuousOn
          ((continuousOn_segPoint ⟨ht₀.1.le, ht₀.2.le⟩).comp hpair_cont hseg_map))
      have hc2 : Continuous (fun p : ↥W₀ × C ↦ g p.2.1) :=
        continuousOn_univ.mp ((hg_cont.mono hC_sub).comp
          (continuous_subtype_val.comp continuous_snd).continuousOn (fun p _ ↦ p.2.2))
      exact hc1.dist hc2
    have hErr_open : IsOpen {p : ↥W₀ × C |
        dist (e (segPoint p.1.1 (e.symm p.2.1) t₀)) (g p.2.1) < ε / 2} :=
      isOpen_lt hErr_cont continuous_const
    have hcover : ∀ u : C, ∃ (Nu : Set ↥W₀) (Vu : Set C),
        IsOpen Nu ∧ IsOpen Vu ∧ (⟨z, hzD₀⟩ : ↥W₀) ∈ Nu ∧ u ∈ Vu ∧
        ∀ y ∈ Nu, ∀ v ∈ Vu, dist (e (segPoint y.1 (e.symm v.1) t₀)) (g v.1) < ε / 2 := by
      intro u
      have h0 : dist (e (segPoint z (e.symm u.1) t₀)) (g u.1) < ε / 2 := by
        simp only [g, f, dist_self]; positivity
      rw [isOpen_prod_iff] at hErr_open
      obtain ⟨Nu, Vu, hNu, hVu, hzNu, huVu, hsub⟩ := hErr_open ⟨z, hzD₀⟩ u h0
      exact ⟨Nu, Vu, hNu, hVu, hzNu, huVu, fun y hy v hv ↦ @hsub (y, v) ⟨hy, hv⟩⟩
    choose Nu Vu hNu_open hVu_open hzNu huVu hsub_uv using hcover
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Vu hVu_open
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, huVu u⟩)
    let N' : Set ↥W₀ := ⋂ u ∈ s, Nu u
    have hN'_open : IsOpen N' := isOpen_biInter_finset fun u _ ↦ hNu_open u
    have hzN' : (⟨z, hzD₀⟩ : ↥W₀) ∈ N' := mem_iInter₂.mpr fun u _ ↦ hzNu u
    let N : Set X := Subtype.val '' N'
    have hN_open : IsOpen N := hW₀_open.isOpenEmbedding_subtypeVal.isOpenMap N' hN'_open
    have hzN : z ∈ N := ⟨⟨z, hzD₀⟩, hzN', rfl⟩
    obtain ⟨y, hyN, hyU⟩ := Metric.mem_closure_iff.mp hz |> fun _ ↦
      mem_closure_iff_nhds.mp hz N (hN_open.mem_nhds hzN)
    obtain ⟨⟨y', hy'W⟩, hy'N', rfl⟩ := hyN
    have hy_err : ∀ u : C, dist (e (segPoint y' (e.symm u.1) t₀)) (g u.1) < ε / 2 := fun u ↦ by
      have hu_cov : u ∈ ⋃ i ∈ s, Vu i := hs (mem_univ u)
      rw [mem_iUnion₂] at hu_cov
      obtain ⟨i, his, hui⟩ := hu_cov
      exact hsub_uv i ⟨y', hy'W⟩ (mem_iInter₂.mp hy'N' i his) u hui
    let T : C(B, B) :=
      { toFun := fun v ↦ ⟨v.1 + (e w - e (segPoint y' (e.symm (h_inv v).1) t₀)), by
          rw [Metric.mem_closedBall, dist_eq_norm,
            show v.1 + (e w - e (segPoint y' (e.symm (h_inv v).1) t₀)) - e w =
              v.1 - e (segPoint y' (e.symm (h_inv v).1) t₀) by ring,
            ← dist_eq_norm, dist_comm, ← hh_spec v]
          exact (hy_err (h_inv v)).le⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_subtype_val.add (continuous_const.sub ?_)) _
          have hpair : Continuous (fun v : B ↦ (y', e.symm (h_inv v).1)) :=
            continuous_const.prodMk (e.symm.continuous.comp (continuous_subtype_val.comp hh_cont))
          have hmaps : MapsTo (fun v : B ↦ (y', e.symm (h_inv v).1)) univ
              {q : X × X | q.1 ≠ q.2} := by
            rintro v _ he
            exact hy'W ⟨(h_inv v).1, (h_inv v).2, he.symm⟩
          exact e.continuous.comp (continuousOn_univ.mp
            ((continuousOn_segPoint ⟨ht₀.1.le, ht₀.2.le⟩).comp hpair.continuousOn hmaps)) }
    obtain ⟨v, hv_fix⟩ := TauCeti.brouwerFixedPoint_closedBall (e w) (by positivity) T
    have hv_eq : v.1 + (e w - e (segPoint y' (e.symm (h_inv v).1) t₀)) = v.1 :=
      congrArg Subtype.val hv_fix
    have hew_eq : e (segPoint y' (e.symm (h_inv v).1) t₀) = e w :=
      (sub_eq_zero.mp (add_eq_left.mp hv_eq)).symm
    have hw_seg : segPoint y' (e.symm (h_inv v).1) t₀ = w := e.injective hew_eq
    have hmem_p : e.symm (h_inv v).1 ∈ U := hD₀_sub ⟨(h_inv v).1, (h_inv v).2, rfl⟩
    have hne_yp : y' ≠ e.symm (h_inv v).1 := fun h ↦ hy'W ⟨(h_inv v).1, (h_inv v).2, h.symm⟩
    rw [← hw_seg]
    exact (Metric.isGeodesicallyConvex_iff.mp hU_conv)
      (segPoint_isGeodesicSegment hne_yp) hyU hmem_p t₀ ⟨ht₀.1.le, ht₀.2.le⟩

/-- Point at signed distance `d` along the unique isometric line from `a` through `b`. -/
noncomputable def extendPoint {X : Type*} [MetricSpace X]
    [Metric.IsStraightSpace X] (a b : X) (d : ℝ) : X := by
  classical
  exact if h : a = b then a else
    (Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine h)) d

theorem extendPoint_eq_choose {X : Type*} [MetricSpace X]
    [Metric.IsStraightSpace X] {a b : X} (hab : a ≠ b) (d : ℝ) :
    extendPoint a b d =
      (Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hab)) d := by
  unfold extendPoint; simp [hab]

theorem dist_left_extendPoint {X : Type*} [MetricSpace X]
    [Metric.IsStraightSpace X] {a b : X} (hab : a ≠ b) (d : ℝ) :
    dist a (extendPoint a b d) = |d| := by
  have hspec := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hab)
  simp only [extendPoint, hab, ↓reduceDIte]
  conv_lhs => arg 1; rw [← hspec.2.1]
  rw [Metric.isIsometricLine_iff.mp hspec.1]
  simp [abs_neg]

theorem dist_right_extendPoint {X : Type*} [MetricSpace X]
    [Metric.IsStraightSpace X] {a b : X} (hab : a ≠ b) (d : ℝ) :
    dist b (extendPoint a b d) = |dist a b - d| := by
  have hspec := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hab)
  simp only [extendPoint, hab, ↓reduceDIte]
  conv_lhs => arg 1; rw [← hspec.2.2]
  rw [Metric.isIsometricLine_iff.mp hspec.1]

theorem continuousOn_extendPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    [Metric.IsStraightSpace X] {d : ℝ} (hd_pos : 0 < d) :
    ContinuousOn (fun p : X × X ↦ extendPoint p.1 p.2 d)
      {p : X × X | p.1 ≠ p.2 ∧ dist p.1 p.2 < d} := by
  rw [Metric.continuousOn_iff]
  rintro ⟨a₀, b₀⟩ ⟨hab₀ : a₀ ≠ b₀, hlt₀ : dist a₀ b₀ < d⟩ ε hε
  by_contra hnot
  push Not at hnot
  choose p hp_mem hp_dist hp_err using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have ha_tend : Tendsto (fun n ↦ (p n).1) atTop (𝓝 a₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
    have h1 : dist (p n).1 a₀ ≤ dist (p n) (a₀, b₀) := le_max_left _ _
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith
  have hb_tend : Tendsto (fun n ↦ (p n).2) atTop (𝓝 b₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
    have h1 : dist (p n).2 b₀ ≤ dist (p n) (a₀, b₀) := le_max_right _ _
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith
  let q : ℕ → X := fun n ↦ extendPoint (p n).1 (p n).2 d
  have hq_bdd : ∀ n : ℕ, q n ∈ Metric.closedBall a₀ (1 + d) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_comm]
    have h1 : dist a₀ (p n).1 ≤ 1 := by
      have : dist (p n) (a₀, b₀) < 1 / ((n : ℝ) + 1) := hp_dist n
      have hle : dist (p n).1 a₀ ≤ dist (p n) (a₀, b₀) := le_max_left _ _
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [dist_comm]; linarith
    have hq1 : dist (p n).1 (q n) = d := by
      rw [dist_left_extendPoint (hp_mem n).1 d, abs_of_pos hd_pos]
    calc dist a₀ (q n) ≤ dist a₀ (p n).1 + dist (p n).1 (q n) := dist_triangle _ _ _
      _ ≤ 1 + d := by linarith
  have hcomp : IsCompact (Metric.closedBall a₀ (1 + d)) := isCompact_closedBall _ _
  obtain ⟨z, _, φ, hφ_mono, hz_tend⟩ := hcomp.tendsto_subseq hq_bdd
  have ha_sub : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 a₀) := ha_tend.comp hφ_mono.tendsto_atTop
  have hb_sub : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 b₀) := hb_tend.comp hφ_mono.tendsto_atTop
  have hd_a : dist a₀ z = d := by
    have hlim₁ : Tendsto (fun k ↦ dist (p (φ k)).1 (q (φ k))) atTop (𝓝 (dist a₀ z)) :=
      ha_sub.dist hz_tend
    have heq : (fun k ↦ dist (p (φ k)).1 (q (φ k))) = fun _ ↦ d := funext fun k ↦ by
      rw [dist_left_extendPoint (hp_mem (φ k)).1 d, abs_of_pos hd_pos]
    exact tendsto_nhds_unique hlim₁ (heq ▸ tendsto_const_nhds)
  have hd_b : dist b₀ z = d - dist a₀ b₀ := by
    have hlim₁ : Tendsto (fun k ↦ dist (p (φ k)).2 (q (φ k))) atTop (𝓝 (dist b₀ z)) :=
      hb_sub.dist hz_tend
    have hlim₂ : Tendsto (fun k ↦ d - dist (p (φ k)).1 (p (φ k)).2) atTop
        (𝓝 (d - dist a₀ b₀)) :=
      tendsto_const_nhds.sub (ha_sub.dist hb_sub)
    have heq : (fun k ↦ dist (p (φ k)).2 (q (φ k))) =
        (fun k ↦ d - dist (p (φ k)).1 (p (φ k)).2) := funext fun k ↦ by
      rw [dist_right_extendPoint (hp_mem (φ k)).1 d,
        abs_of_nonpos (sub_nonpos.mpr (hp_mem (φ k)).2.le)]
      ring
    exact tendsto_nhds_unique hlim₁ (heq ▸ hlim₂)
  have hz_ne : a₀ ≠ z := by
    intro h; rw [← h, dist_self] at hd_a; linarith
  have hbet : dist a₀ b₀ + dist b₀ z = dist a₀ z := by rw [hd_a, hd_b]; ring
  have hspec₀ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hab₀)
  let σ₀ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hab₀)
  have hspec₁ := Classical.choose_spec (Metric.IsStraightSpace.exists_isIsometricLine hz_ne)
  let σ₁ := Classical.choose (Metric.IsStraightSpace.exists_isIsometricLine hz_ne)
  let γ₁ : ℝ → X := fun t ↦ σ₁ (t * d)
  have hγ₁ : TauCeti.IsGeodesicSegment γ₁ a₀ z := by
    refine ⟨by simpa [γ₁] using hspec₁.2.1,
      by simpa [γ₁, hd_a] using hspec₁.2.2, fun s _ t _ ↦ ?_⟩
    dsimp only [γ₁]
    rw [Metric.isIsometricLine_iff.mp hspec₁.1, hd_a,
      show s * d - t * d = (s - t) * d by ring, abs_mul, abs_of_pos hd_pos]
  obtain ⟨r, hr, hrb⟩ := mem_isGeodesicSegment_of_between hbet hγ₁
  have hdr : dist a₀ b₀ = r * d := by
    rw [← hrb]
    simpa [hd_a, abs_of_nonneg hr.1] using hγ₁.dist_source_apply hr
  have hσ₁b : σ₁ (dist a₀ b₀) = b₀ := by rw [hdr]; exact hrb
  have hline : σ₁ = σ₀ :=
    Metric.IsStraightSpace.unique_isIsometricLine hab₀ hspec₁.1 hspec₀.1
      hspec₁.2.1 hσ₁b hspec₀.2.1 hspec₀.2.2
  have hz_eq : z = extendPoint a₀ b₀ d := by
    simp only [extendPoint, hab₀, ↓reduceDIte]
    change z = σ₀ d
    rw [← hline, ← hd_a]
    exact hspec₁.2.2.symm
  rw [hz_eq] at hz_tend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz_tend ε hε
  exact absurd (hK K le_rfl) (not_lt.mpr (hp_err (φ K)))

end OpenAccessibility

end Papers.arxiv_2311_05968

