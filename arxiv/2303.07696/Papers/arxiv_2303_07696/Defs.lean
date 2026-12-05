module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, "Convex Covering
   Using Collections of Convex Polygons and Set Cover", arXiv:2303.07696,
   https://arxiv.org/abs/2303.07696, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Convex Covering and Set Cover (`arXiv:2303.07696`)

This module defines the foundational planar geometric and combinatorial objects from
*Convex Covering Using Collections of Convex Polygons and Set Cover* (`arXiv:2303.07696`,
Sections 1–3, `main.tex` lines 77–236):

## Main definitions

* `Papers.arxiv_2303_07696.IsConvexPolygon`: convex hulls of finite point sets in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2303_07696.SimplePolygon` and
  `Papers.arxiv_2303_07696.PolygonWithHoles`: simple polygons (using `Mathlib`'s
  `Polygon` and `TauCeti.filledHull`) and polygons with polygonal holes.
* `Papers.arxiv_2303_07696.IsConvexCover`: collections and solutions covering a planar
  region `P` by finitely many convex polygons inside `P`.
* `Papers.arxiv_2303_07696.IsSMaximalConvexPolygon`: `S`-maximal convex polygons in `P`
  (`main.tex`, Section 2, line 116).
* `Papers.arxiv_2303_07696.visibilityGraph`: visibility graph of a finite point set `S`
  on a planar region `P` (`main.tex`, Section 2, lines 121 and 146).
* `Papers.arxiv_2303_07696.IsExactWitnessSet`: exact witness sets for `(P, 𝒞)`
  (`main.tex`, Section 3, line 217).

## Main results

* `Papers.arxiv_2303_07696.filledHull_filledHull_eq`: idempotence of `TauCeti.filledHull`
  on any topological bornology.
* `Papers.arxiv_2303_07696.SimplePolygon.filledHull_region`: simple polygons have no holes
  (`TauCeti.filledHull P.region = P.region`).
* `Papers.arxiv_2303_07696.PolygonWithHoles.card_edgeIndex_eq_card_vertexFinset`: the
  boundary edge count equals the vertex count `|V|` for any polygon with holes.
* `Papers.arxiv_2303_07696.isSMaximalConvexPolygon_iff_maximal`: equivalence between
  `S`-maximality and order-theoretic maximality among convex polygons with vertices in `S`.
* `Papers.arxiv_2303_07696.maximalConvexSubsetEquivSMaximal`: canonical bijection between
  maximal subsets `R ⊆ S` with `convexHull ℝ R ⊆ P` and `S`-maximal convex polygons in `P`.
-/

public section

namespace Papers.arxiv_2303_07696

open Bornology Set Topology

/-! ### Idempotence of `TauCeti.filledHull` -/

/-- In any topological space with a bornology, for every `K` and `z ∉ TauCeti.filledHull K`,
the connected component of `z` in `(TauCeti.filledHull K)ᶜ` equals its connected component
in `Kᶜ`. -/
theorem connectedComponentIn_compl_filledHull_eq {E : Type*} [TopologicalSpace E] [Bornology E]
    {K : Set E} {z : E} (hz : z ∉ TauCeti.filledHull K) :
    connectedComponentIn (TauCeti.filledHull K)ᶜ z = connectedComponentIn Kᶜ z := by
  refine Subset.antisymm
    (connectedComponentIn_mono z (compl_subset_compl.mpr TauCeti.subset_filledHull)) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn fun h ↦ hz (TauCeti.subset_filledHull h))
    fun _ hw hwH ↦ hz ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hw).mp hwH)

/-- Idempotence of `TauCeti.filledHull`: filling a filled hull adds no new points. -/
@[simp]
theorem filledHull_filledHull_eq {E : Type*} [TopologicalSpace E] [Bornology E] (K : Set E) :
    TauCeti.filledHull (TauCeti.filledHull K) = TauCeti.filledHull K := by
  refine Subset.antisymm (fun z hz ↦ by_contra fun hzK ↦ ?_) TauCeti.subset_filledHull
  rw [TauCeti.mem_filledHull_iff, connectedComponentIn_compl_filledHull_eq hzK] at hz
  exact hzK (TauCeti.mem_filledHull_iff.mpr hz)

/-- For any sets `A` and `B`, `A ⊆ TauCeti.filledHull B` iff
`TauCeti.filledHull A ⊆ TauCeti.filledHull B`. -/
theorem subset_filledHull_iff_filledHull_subset {E : Type*} [TopologicalSpace E] [Bornology E]
    {A B : Set E} :
    A ⊆ TauCeti.filledHull B ↔ TauCeti.filledHull A ⊆ TauCeti.filledHull B :=
  ⟨fun h ↦ filledHull_filledHull_eq B ▸ TauCeti.filledHull_mono h,
    TauCeti.subset_filledHull.trans⟩

/-! ### Convex Polygons in `EuclideanSpace ℝ (Fin 2)` -/

/-- A subset `C ⊆ ℝ²` is a **convex polygon** if it is the convex hull of finitely many
points in `EuclideanSpace ℝ (Fin 2)`. -/
def IsConvexPolygon (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ R : Finset (EuclideanSpace ℝ (Fin 2)), convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C

/-- Characterization of `IsConvexPolygon`. -/
theorem isConvexPolygon_iff {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConvexPolygon C ↔
      ∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
        convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C :=
  Iff.rfl

/-- The convex hull of any finite planar point set is a convex polygon. -/
theorem isConvexPolygon_convexHull (R : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConvexPolygon (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨R, rfl⟩

/-- Every convex polygon is a convex subset of `ℝ²`. -/
theorem IsConvexPolygon.convex {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConvexPolygon C) :
    Convex ℝ C := by
  rcases hC with ⟨R, rfl⟩
  exact convex_convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))

/-- Every convex polygon is compact. -/
theorem IsConvexPolygon.isCompact {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConvexPolygon C) :
    IsCompact C := by
  rcases hC with ⟨R, rfl⟩
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) R.finite_toSet

/-- Every convex polygon is closed. -/
theorem IsConvexPolygon.isClosed {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConvexPolygon C) :
    IsClosed C :=
  hC.isCompact.isClosed

/-- Every convex polygon is bounded. -/
theorem IsConvexPolygon.isBounded {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConvexPolygon C) :
    IsBounded C :=
  hC.isCompact.isBounded

/-- The empty set is a (degenerate) convex polygon. -/
theorem isConvexPolygon_empty : IsConvexPolygon (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨∅, by simp⟩

/-- Every singleton is a (degenerate) convex polygon. -/
theorem isConvexPolygon_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPolygon ({p} : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨{p}, by simp⟩

/-- Every closed line segment is a convex polygon. -/
theorem isConvexPolygon_segment (a b : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPolygon (segment ℝ a b) := by
  classical
  refine ⟨{a, b}, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]

/-- The convex hull of the union of two convex polygons is a convex polygon. -/
theorem IsConvexPolygon.convexHull_union {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexPolygon A) (hB : IsConvexPolygon B) :
    IsConvexPolygon (convexHull ℝ (A ∪ B)) := by
  classical
  rcases hA with ⟨RA, rfl⟩
  rcases hB with ⟨RB, rfl⟩
  refine ⟨RA ∪ RB, ?_⟩
  rw [Finset.coe_union]
  apply Subset.antisymm
  · exact convexHull_mono (union_subset_union (subset_convexHull ℝ _) (subset_convexHull ℝ _))
  · exact convexHull_min
      (union_subset
        (convexHull_mono subset_union_left)
        (convexHull_mono subset_union_right))
      (convex_convexHull ℝ _)

/-- The convex hull of inserting a point into a convex polygon is a convex polygon. -/
theorem IsConvexPolygon.convexHull_insert {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsConvexPolygon C) (p : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPolygon (convexHull ℝ (insert p C)) := by
  have h1 : insert p C = {p} ∪ C := rfl
  rw [h1]
  exact (isConvexPolygon_singleton p).convexHull_union hC

/-- Helper constructor for points in `EuclideanSpace ℝ (Fin 2)`. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem pt_zero (x y : ℝ) : pt x y 0 = x := by rfl

@[simp]
theorem pt_one (x y : ℝ) : pt x y 1 = y := by rfl

/-- Coordinate-wise extensionality for `EuclideanSpace ℝ (Fin 2)`. -/
theorem plane_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The 2D signed cross product (2×2 determinant) of two planar vectors. -/
def planarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Coordinate formula for `planarDet`. -/
theorem planarDet_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Axis-aligned closed rectangle `[x₀, x₁] × [y₀, y₁]` in `EuclideanSpace ℝ (Fin 2)`. -/
def axisRect (x₀ x₁ y₀ y₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc x₀ x₁ ∧ p 1 ∈ Icc y₀ y₁}

/-- Membership characterization for `axisRect`. -/
theorem mem_axisRect_iff {x₀ x₁ y₀ y₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ axisRect x₀ x₁ y₀ y₁ ↔ x₀ ≤ p 0 ∧ p 0 ≤ x₁ ∧ y₀ ≤ p 1 ∧ p 1 ≤ y₁ := by
  simp [axisRect, mem_Icc, and_assoc]

/-- Any non-empty axis-aligned closed rectangle `[x₀, x₁] × [y₀, y₁]` is a convex polygon
(the convex hull of its four corners). -/
theorem isConvexPolygon_axisRect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    IsConvexPolygon (axisRect x₀ x₁ y₀ y₁) := by
  classical
  refine ⟨{pt x₀ y₀, pt x₁ y₀, pt x₀ y₁, pt x₁ y₁}, Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [mem_axisRect_iff, hx, hy]
    · intro p hp q hq a b ha hb hab
      rw [mem_axisRect_iff] at hp hq ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← add_mul, hab] using this
      · have := add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha)
          (mul_le_mul_of_nonneg_left hq.2.1 hb)
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← add_mul, hab] using this
      · have := add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 ha)
          (mul_le_mul_of_nonneg_left hq.2.2.1 hb)
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← add_mul, hab] using this
      · have := add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha)
          (mul_le_mul_of_nonneg_left hq.2.2.2 hb)
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← add_mul, hab] using this
  · intro p hp
    rw [mem_axisRect_iff] at hp
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      ({pt x₀ y₀, pt x₁ y₀, pt x₀ y₁, pt x₁ y₁} : Finset (EuclideanSpace ℝ (Fin 2)))
    have h00 : pt x₀ y₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have h10 : pt x₁ y₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have h01 : pt x₀ y₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have h11 : pt x₁ y₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have hbot : pt (p 0) y₀ ∈ convexHull ℝ S := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · have hp0 : p 0 = x₀ := le_antisymm hp.2.1 hp.1
        rw [hp0]; exact h00
      · let t : ℝ := (p 0 - x₀) / (x₁ - x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hp.2.1 x₀)
        have hcomb := hconv h00 h10 (sub_nonneg.mpr ht1) ht0 (by ring)
        convert hcomb using 1
        apply plane_ext
        · simp only [pt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          field_simp [(sub_pos.mpr hlt).ne']
          ring
        · simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
    have htop : pt (p 0) y₁ ∈ convexHull ℝ S := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · have hp0 : p 0 = x₀ := le_antisymm hp.2.1 hp.1
        rw [hp0]; exact h01
      · let t : ℝ := (p 0 - x₀) / (x₁ - x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hp.2.1 x₀)
        have hcomb := hconv h01 h11 (sub_nonneg.mpr ht1) ht0 (by ring)
        convert hcomb using 1
        apply plane_ext
        · simp only [pt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          field_simp [(sub_pos.mpr hlt).ne']
          ring
        · simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
    rcases eq_or_lt_of_le hy with rfl | hlt
    · have hp1 : p 1 = y₀ := le_antisymm hp.2.2.2 hp.2.2.1
      have : p = pt (p 0) y₀ := plane_ext rfl hp1
      rw [this]; exact hbot
    · let s : ℝ := (p 1 - y₀) / (y₁ - y₀)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hp.2.2.1) (sub_pos.mpr hlt).le
      have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hp.2.2.2 y₀)
      have hcomb := hconv hbot htop (sub_nonneg.mpr hs1) hs0 (by ring)
      convert hcomb using 1
      apply plane_ext
      · simp only [pt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
        field_simp [(sub_pos.mpr hlt).ne']
        ring

/-! ### Simple Polygons and Polygons with Holes -/

/-- A **simple polygon** with `n` vertices in `EuclideanSpace ℝ (Fin 2)`, built on
`Mathlib.Geometry.Polygon` with nondegenerate consecutive vertices and pairwise distinct
vertices. Its planar region is defined via `TauCeti.filledHull` of its polygonal boundary. -/
@[ext]
structure SimplePolygon (n : ℕ) where
  /-- The underlying `Mathlib` `n`-vertex polygon. -/
  toPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) n
  /-- Positivity of vertex count. -/
  neZero : NeZero n
  /-- Any three consecutive vertices are affinely independent (implies `3 ≤ n`). -/
  hasNondegenerateVertices : ∀ [NeZero n], toPolygon.HasNondegenerateVertices ℝ
  /-- All `n` vertices are pairwise distinct. -/
  vertices_injective : Function.Injective toPolygon.vertices

namespace SimplePolygon

variable {n : ℕ}

/-- The polygonal boundary of a `SimplePolygon`, using `Mathlib`'s `Polygon.boundary`. -/
noncomputable def boundary (P : SimplePolygon n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  P.toPolygon.boundary ℝ

/-- Membership characterization for `SimplePolygon.boundary`. -/
theorem mem_boundary_iff (P : SimplePolygon n) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.boundary ↔ ∃ i : Fin n, p ∈ segment ℝ (P.toPolygon i) (P.toPolygon (finRotate n i)) := by
  simp [boundary, Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]

/-- The closed planar region enclosed by a `SimplePolygon` (without holes), defined as the
`TauCeti.filledHull` of its boundary. -/
noncomputable def region (P : SimplePolygon n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull P.boundary

/-- Membership characterization for `SimplePolygon.region`. -/
theorem mem_region_iff (P : SimplePolygon n) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.region ↔ p ∈ TauCeti.filledHull P.boundary :=
  Iff.rfl

/-- Set equality `P.region = TauCeti.filledHull P.boundary`. -/
theorem region_eq_filledHull (P : SimplePolygon n) :
    P.region = TauCeti.filledHull P.boundary := by
  rfl

/-- The finite set of vertices of a `SimplePolygon`. -/
noncomputable def vertexFinset (P : SimplePolygon n) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Finset.univ.image P.toPolygon.vertices

/-- Membership characterization for `SimplePolygon.vertexFinset`. -/
theorem mem_vertexFinset_iff (P : SimplePolygon n) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.vertexFinset ↔ ∃ i : Fin n, P.toPolygon i = p := by
  classical
  simp [vertexFinset]

/-- Every simple polygon has at least 3 vertices. -/
theorem three_le_vertices (P : SimplePolygon n) : 3 ≤ n := by
  let _ := P.neZero
  exact P.hasNondegenerateVertices.three_le

/-- The vertex set of a simple `n`-gon has cardinality `n`. -/
theorem card_vertexFinset (P : SimplePolygon n) : P.vertexFinset.card = n := by
  classical
  simp [vertexFinset, Finset.card_image_of_injective _ P.vertices_injective]

/-- Every boundary point of a simple polygon lies in its filled region. -/
theorem boundary_subset_region (P : SimplePolygon n) : P.boundary ⊆ P.region :=
  TauCeti.subset_filledHull

/-- Every vertex lies on the boundary of the simple polygon. -/
theorem vertex_mem_boundary (P : SimplePolygon n) (i : Fin n) :
    P.toPolygon i ∈ P.boundary := by
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [Polygon.edgePath]⟩

/-- Every vertex lies in the region of the simple polygon. -/
theorem vertex_mem_region (P : SimplePolygon n) (i : Fin n) :
    P.toPolygon i ∈ P.region :=
  P.boundary_subset_region (P.vertex_mem_boundary i)

/-- The boundary of a simple polygon is compact. -/
theorem isCompact_boundary (P : SimplePolygon n) : IsCompact P.boundary := by
  refine isCompact_iUnion fun i ↦ ?_
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact isCompact_Icc.image (P.toPolygon.edgePath ℝ i).continuous_of_finiteDimensional

/-- The boundary of a simple polygon is closed. -/
theorem isClosed_boundary (P : SimplePolygon n) : IsClosed P.boundary :=
  P.isCompact_boundary.isClosed

/-- The region of a simple polygon is closed. -/
theorem isClosed_region (P : SimplePolygon n) : IsClosed P.region :=
  P.isClosed_boundary.isClosed_filledHull

/-- The region of a simple polygon is bounded (in fact, compact). -/
theorem isCompact_region (P : SimplePolygon n) : IsCompact P.region := by
  have hX : ∀ x : EuclideanSpace ℝ (Fin 2), ¬ IsCompact (connectedComponent x) := by
    intro x hcomp
    have huniv : connectedComponent x = univ :=
      eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ x))
    rw [huniv] at hcomp
    have hbdd : IsBounded (univ : Set (EuclideanSpace ℝ (Fin 2))) := hcomp.isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mp
      hbdd
    have hmem : pt (max C 0 + 1) 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) C :=
      hC (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hnorm : max C 0 + 1 ≤ ‖pt (max C 0 + 1) 0‖ := by
      have h0 := PiLp.norm_apply_le (pt (max C 0 + 1) 0) 0
      simp only [pt_zero, Real.norm_eq_abs] at h0
      exact le_trans (le_abs_self _) h0
    linarith [le_max_left C 0]
  have hcomp_set :=
    P.isCompact_boundary.isCompact_setOf_isCompact_closure_connectedComponentIn_compl hX
  have hsub : P.region ⊆ {x | IsCompact (closure (connectedComponentIn P.boundaryᶜ x))} := by
    intro x hx
    exact (TauCeti.mem_filledHull_iff.mp hx).isCompact_closure
  exact hcomp_set.of_isClosed_subset P.isClosed_region hsub

/-- A simple polygon has **no holes**: taking `TauCeti.filledHull` of its region returns the
region unchanged. -/
@[simp]
theorem filledHull_region (P : SimplePolygon n) : TauCeti.filledHull P.region = P.region :=
  filledHull_filledHull_eq P.boundary

end SimplePolygon

/-- A **polygon with holes** (`main.tex`, Sections 1–2, lines 77 and 113): an outer simple
polygon together with `holeCount` polygonal holes whose open interiors are removed from the
outer region. -/
structure PolygonWithHoles where
  /-- Number of vertices on the outer boundary. -/
  outerCount : ℕ
  /-- Outer simple polygon. -/
  outer : SimplePolygon outerCount
  /-- Number of holes. -/
  holeCount : ℕ
  /-- Vertex count of each hole boundary. -/
  holeSize : Fin holeCount → ℕ
  /-- Each hole as a simple polygon. -/
  hole : ∀ j : Fin holeCount, SimplePolygon (holeSize j)
  /-- Each hole region is contained in the outer region. -/
  hole_subset_outer : ∀ j : Fin holeCount, (hole j).region ⊆ outer.region
  /-- Distinct hole interiors are disjoint. -/
  holes_disjoint_interior :
    ∀ j₁ j₂ : Fin holeCount, j₁ ≠ j₂ →
      Disjoint (interior (hole j₁).region) (interior (hole j₂).region)
  /-- The outer boundary does not meet any hole interior. -/
  outer_boundary_disjoint_hole_interior :
    ∀ j : Fin holeCount, Disjoint outer.boundary (interior (hole j).region)
  /-- No hole boundary meets any hole interior. -/
  hole_boundary_disjoint_hole_interior :
    ∀ j₁ j₂ : Fin holeCount, Disjoint (hole j₁).boundary (interior (hole j₂).region)
  /-- Outer and hole vertex sets are disjoint. -/
  outer_hole_vertices_disjoint :
    ∀ j : Fin holeCount, Disjoint outer.vertexFinset (hole j).vertexFinset
  /-- Distinct holes have disjoint vertex sets. -/
  hole_vertices_disjoint :
    ∀ j₁ j₂ : Fin holeCount, j₁ ≠ j₂ →
      Disjoint (hole j₁).vertexFinset (hole j₂).vertexFinset

namespace PolygonWithHoles

/-- Construct a `PolygonWithHoles` with zero holes from any `SimplePolygon`. -/
def ofSimplePolygon {n : ℕ} (P : SimplePolygon n) : PolygonWithHoles where
  outerCount := n
  outer := P
  holeCount := 0
  holeSize := Fin.elim0
  hole := fun j ↦ Fin.elim0 j
  hole_subset_outer := fun j ↦ Fin.elim0 j
  holes_disjoint_interior := fun j ↦ Fin.elim0 j
  outer_boundary_disjoint_hole_interior := fun j ↦ Fin.elim0 j
  hole_boundary_disjoint_hole_interior := fun j ↦ Fin.elim0 j
  outer_hole_vertices_disjoint := fun j ↦ Fin.elim0 j
  hole_vertices_disjoint := fun j ↦ Fin.elim0 j

/-- The planar point set of a polygon with holes: outer region minus open hole interiors. -/
noncomputable def region (P : PolygonWithHoles) : Set (EuclideanSpace ℝ (Fin 2)) :=
  P.outer.region \ ⋃ j : Fin P.holeCount, interior (P.hole j).region

/-- Membership characterization for `PolygonWithHoles.region`. -/
theorem mem_region_iff (P : PolygonWithHoles) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.region ↔ p ∈ P.outer.region ∧ ∀ j : Fin P.holeCount, p ∉ interior (P.hole j).region := by
  simp [region]

/-- The boundary of a polygon with holes (outer boundary plus all hole boundaries). -/
noncomputable def boundary (P : PolygonWithHoles) : Set (EuclideanSpace ℝ (Fin 2)) :=
  P.outer.boundary ∪ ⋃ j : Fin P.holeCount, (P.hole j).boundary

/-- Membership characterization for `PolygonWithHoles.boundary`. -/
theorem mem_boundary_iff (P : PolygonWithHoles) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.boundary ↔ p ∈ P.outer.boundary ∨ ∃ j : Fin P.holeCount, p ∈ (P.hole j).boundary := by
  simp [boundary]

/-- The finite set of all vertices `V` (outer vertices union all hole vertices). -/
noncomputable def vertexFinset (P : PolygonWithHoles) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact P.outer.vertexFinset ∪ Finset.univ.biUnion fun j : Fin P.holeCount ↦ (P.hole j).vertexFinset

/-- Index type for all boundary edges of `P` (outer edges plus hole edges). -/
abbrev EdgeIndex (P : PolygonWithHoles) : Type :=
  Fin P.outerCount ⊕ Σ j : Fin P.holeCount, Fin (P.holeSize j)

/-- Edge count formula for `PolygonWithHoles.EdgeIndex`. -/
theorem card_edgeIndex_eq (P : PolygonWithHoles) :
    Fintype.card P.EdgeIndex = P.outerCount + ∑ j : Fin P.holeCount, P.holeSize j := by
  simp [EdgeIndex]

/-- The ordered endpoint pair `(u, v)` of a boundary edge of `P`. -/
def edgeEndpoints (P : PolygonWithHoles) :
    P.EdgeIndex → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | Sum.inl i => (P.outer.toPolygon i, P.outer.toPolygon (finRotate P.outerCount i))
  | Sum.inr ⟨j, i⟩ =>
      ((P.hole j).toPolygon i, (P.hole j).toPolygon (finRotate (P.holeSize j) i))

/-- Endpoints of an outer boundary edge. -/
@[simp]
theorem edgeEndpoints_inl (P : PolygonWithHoles) (i : Fin P.outerCount) :
    P.edgeEndpoints (Sum.inl i) =
      (P.outer.toPolygon i, P.outer.toPolygon (finRotate P.outerCount i)) := by rfl

/-- Endpoints of a hole boundary edge. -/
@[simp]
theorem edgeEndpoints_inr (P : PolygonWithHoles) (j : Fin P.holeCount) (i : Fin (P.holeSize j)) :
    P.edgeEndpoints (Sum.inr ⟨j, i⟩) =
      ((P.hole j).toPolygon i, (P.hole j).toPolygon (finRotate (P.holeSize j) i)) := by rfl

/-- The closed line segment corresponding to a boundary edge of `P`. -/
noncomputable def edgeSegment (P : PolygonWithHoles) (e : P.EdgeIndex) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (P.edgeEndpoints e).1 (P.edgeEndpoints e).2

/-- Equality expressing `P.edgeSegment e` as the closed segment of its endpoints. -/
theorem edgeSegment_eq (P : PolygonWithHoles) (e : P.EdgeIndex) :
    P.edgeSegment e = segment ℝ (P.edgeEndpoints e).1 (P.edgeEndpoints e).2 := by
  rfl

/-- Segment of an outer boundary edge. -/
@[simp]
theorem edgeSegment_inl (P : PolygonWithHoles) (i : Fin P.outerCount) :
    P.edgeSegment (Sum.inl i) =
      segment ℝ (P.outer.toPolygon i) (P.outer.toPolygon (finRotate P.outerCount i)) := by rfl

/-- Segment of a hole boundary edge. -/
@[simp]
theorem edgeSegment_inr (P : PolygonWithHoles) (j : Fin P.holeCount) (i : Fin (P.holeSize j)) :
    P.edgeSegment (Sum.inr ⟨j, i⟩) =
      segment ℝ ((P.hole j).toPolygon i) ((P.hole j).toPolygon (finRotate (P.holeSize j) i)) := by
  rfl

/-- The endpoints of every boundary edge are distinct. -/
theorem edgeEndpoints_ne (P : PolygonWithHoles) (e : P.EdgeIndex) :
    (P.edgeEndpoints e).1 ≠ (P.edgeEndpoints e).2 := by
  cases e with
  | inl i =>
      let _ := P.outer.neZero
      simpa [edgeEndpoints_inl] using P.outer.hasNondegenerateVertices.hasNondegenerateEdges i
  | inr ji =>
      rcases ji with ⟨j, i⟩
      let _ := (P.hole j).neZero
      simpa [edgeEndpoints_inr] using
        (P.hole j).hasNondegenerateVertices.hasNondegenerateEdges i

/-- Every boundary edge segment is contained in the boundary of `P`. -/
theorem edgeSegment_subset_boundary (P : PolygonWithHoles) (e : P.EdgeIndex) :
    P.edgeSegment e ⊆ P.boundary := by
  cases e with
  | inl i =>
      refine Subset.trans ?_ subset_union_left
      intro p hp
      exact SimplePolygon.mem_boundary_iff P.outer |>.mpr ⟨i, by simpa [edgeSegment_inl] using hp⟩
  | inr ji =>
      rcases ji with ⟨j, i⟩
      refine Subset.trans ?_ subset_union_right
      intro p hp
      refine mem_iUnion.mpr ⟨j, ?_⟩
      exact SimplePolygon.mem_boundary_iff (P.hole j) |>.mpr
        ⟨i, by simpa [edgeSegment_inr] using hp⟩

/-- The boundary of `P` is contained in `P.region`. -/
theorem boundary_subset_region (P : PolygonWithHoles) : P.boundary ⊆ P.region := by
  intro x hx
  rcases hx with hxO | hxH
  · refine ⟨P.outer.boundary_subset_region hxO, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj
    exact disjoint_left.mp (P.outer_boundary_disjoint_hole_interior j) hxO hj
  · rcases mem_iUnion.mp hxH with ⟨j, hj⟩
    refine ⟨P.hole_subset_outer j ((P.hole j).boundary_subset_region hj), ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k hk
    exact disjoint_left.mp (P.hole_boundary_disjoint_hole_interior j k) hj hk

/-- Every boundary edge segment lies in `P.region`. -/
theorem edgeSegment_subset_region (P : PolygonWithHoles) (e : P.EdgeIndex) :
    P.edgeSegment e ⊆ P.region :=
  (P.edgeSegment_subset_boundary e).trans P.boundary_subset_region

/-- Every polygon with holes has a compact region. -/
theorem isCompact_region (P : PolygonWithHoles) : IsCompact P.region := by
  have hopen : IsOpen (⋃ j : Fin P.holeCount, interior (P.hole j).region) :=
    isOpen_iUnion fun _ ↦ isOpen_interior
  exact P.outer.isCompact_region.diff hopen

/-- Every polygon with holes has a closed region. -/
theorem isClosed_region (P : PolygonWithHoles) : IsClosed P.region :=
  P.isCompact_region.isClosed

/-- Every polygon with holes has a bounded region. -/
theorem isBounded_region (P : PolygonWithHoles) : IsBounded P.region :=
  P.isCompact_region.isBounded

/-- The number of boundary edges of a polygon with holes equals its number of vertices `|V|`. -/
theorem card_edgeIndex_eq_card_vertexFinset (P : PolygonWithHoles) :
    Fintype.card P.EdgeIndex = P.vertexFinset.card := by
  classical
  have hdisj_outer : Disjoint P.outer.vertexFinset
      (Finset.univ.biUnion fun j : Fin P.holeCount ↦ (P.hole j).vertexFinset) := by
    rw [Finset.disjoint_biUnion_right]
    intro j _
    exact P.outer_hole_vertices_disjoint j
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.holeCount))
      (fun j ↦ (P.hole j).vertexFinset) := by
    intro j₁ _ j₂ _ hne
    exact P.hole_vertices_disjoint j₁ j₂ hne
  rw [vertexFinset, Finset.card_union_of_disjoint hdisj_outer, Finset.card_biUnion hpw,
    P.outer.card_vertexFinset]
  have hhole : ∀ j : Fin P.holeCount, (P.hole j).vertexFinset.card = P.holeSize j := fun j ↦
    (P.hole j).card_vertexFinset
  simp [EdgeIndex, Fintype.card_sum, Fintype.card_sigma, hhole]

/-- A polygon with zero holes has region equal to its outer simple polygon's region. -/
theorem region_eq_outer_of_holeCount_zero (P : PolygonWithHoles) (h0 : P.holeCount = 0) :
    P.region = P.outer.region := by
  have hempty : IsEmpty (Fin P.holeCount) := by
    rw [h0]; infer_instance
  simp [region]

/-- A polygon with zero holes satisfies `TauCeti.filledHull P.region = P.region`. -/
theorem filledHull_region_of_holeCount_zero (P : PolygonWithHoles) (h0 : P.holeCount = 0) :
    TauCeti.filledHull P.region = P.region := by
  rw [P.region_eq_outer_of_holeCount_zero h0]
  exact P.outer.filledHull_region

/-- Converting a `SimplePolygon` to a `PolygonWithHoles` preserves its region. -/
@[simp]
theorem ofSimplePolygon_region {n : ℕ} (P : SimplePolygon n) :
    (ofSimplePolygon P).region = P.region :=
  (ofSimplePolygon P).region_eq_outer_of_holeCount_zero rfl

end PolygonWithHoles

/-! ### Convex Covers (Collections and Solutions) -/

/-- A finite family `𝒞` of subsets of `ℝ²` is a **convex cover** (equivalently a *collection*
or *solution*, `main.tex`, Section 2, line 113) of `P` if every `C ∈ 𝒞` is a convex polygon
contained in `P` and their union equals `P`. -/
def IsConvexCover (P : Set (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (∀ C ∈ 𝒞, IsConvexPolygon C ∧ C ⊆ P) ∧ (⋃ C ∈ 𝒞, C) = P

/-- Characterization of `IsConvexCover`. -/
theorem isConvexCover_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsConvexCover P 𝒞 ↔ (∀ C ∈ 𝒞, IsConvexPolygon C ∧ C ⊆ P) ∧ P ⊆ ⋃ C ∈ 𝒞, C := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm.subset⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  refine Subset.antisymm ?_ h2
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨C, hC, hxC⟩
  exact (h1 C hC).2 hxC

/-- A subcollection `𝒮 ⊆ 𝒞` of a convex cover `𝒞` is a valid solution iff `P ⊆ ⋃ C ∈ 𝒮, C`. -/
theorem isConvexCover_of_subset {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒞 : IsConvexCover P 𝒞) (h𝒮 : 𝒮 ⊆ 𝒞) (hcov : P ⊆ ⋃ C ∈ 𝒮, C) :
    IsConvexCover P 𝒮 :=
  isConvexCover_iff.mpr ⟨fun C hC ↦ h𝒞.1 C (h𝒮 hC), hcov⟩

/-! ### `S`-Maximal Convex Polygons -/

/-- Given a planar region `P` and point set `S`, a set `C ⊆ ℝ²` is an **`S`-maximal convex
polygon** in `P` (`main.tex`, Section 2, line 116) if `C = convexHull ℝ R` for some finite
`R ⊆ S`, `C ⊆ P`, and no point `s ∈ S \ C` satisfies `convexHull ℝ (insert s C) ⊆ P`. -/
def IsSMaximalConvexPolygon (P S C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
    (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
      convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C) ∧
  C ⊆ P ∧
  ∀ s ∈ S, convexHull ℝ (insert s C) ⊆ P → s ∈ C

/-- Unpacked characterization of `IsSMaximalConvexPolygon`. -/
theorem isSMaximalConvexPolygon_iff {P S C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSMaximalConvexPolygon P S C ↔
      (∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
        (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
          convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = C) ∧
      C ⊆ P ∧
      ∀ s ∈ S, convexHull ℝ (insert s C) ⊆ P → s ∈ C := by
  rfl

/-- Every `S`-maximal convex polygon is a convex polygon contained in `P`. -/
theorem IsSMaximalConvexPolygon.isConvexPolygon {P S C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSMaximalConvexPolygon P S C) : IsConvexPolygon C := by
  rcases h.1 with ⟨R, _, rfl⟩
  exact isConvexPolygon_convexHull R

/-- Every `S`-maximal convex polygon is contained in `P`. -/
theorem IsSMaximalConvexPolygon.subset {P S C : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSMaximalConvexPolygon P S C) : C ⊆ P :=
  h.2.1

/-- Equivalence between `IsSMaximalConvexPolygon P S C` and order-theoretic maximality among
convex polygons with vertices in `S` lying inside `P`. -/
theorem isSMaximalConvexPolygon_iff_maximal {P S C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsSMaximalConvexPolygon P S C ↔
      Maximal
        (fun D : Set (EuclideanSpace ℝ (Fin 2)) ↦
          (∃ R : Finset (EuclideanSpace ℝ (Fin 2)),
            (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
              convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = D) ∧ D ⊆ P)
        C := by
  classical
  constructor
  · intro ⟨hCpoly, hCP, hmax⟩
    refine ⟨⟨hCpoly, hCP⟩, fun D ⟨⟨RD, hRDS, hRD⟩, hDP⟩ hCD ↦ ?_⟩
    rw [← hRD]
    refine convexHull_min ?_ (IsSMaximalConvexPolygon.isConvexPolygon ⟨hCpoly, hCP, hmax⟩).convex
    intro s hs
    apply hmax s (hRDS hs)
    have hsub : insert s C ⊆ D := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hxC
      · rw [← hRD]; exact subset_convexHull ℝ _ hs
      · exact hCD hxC
    exact (convexHull_min hsub (hRD ▸ convex_convexHull ℝ _)).trans hDP
  · intro ⟨⟨⟨R, hRS, hR⟩, hCP⟩, hmax⟩
    refine ⟨⟨R, hRS, hR⟩, hCP, fun s hsS hins ↦ ?_⟩
    have hRins : convexHull ℝ ((insert s R : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ (insert s C) := by
      rw [Finset.coe_insert, ← hR]
      apply Subset.antisymm
      · exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro x hx
        rcases mem_insert_iff.mp hx with rfl | hxC
        · exact subset_convexHull ℝ _ (mem_insert _ _)
        · exact convexHull_mono (subset_insert s _) hxC
    have hvalid :
        (∃ R' : Finset (EuclideanSpace ℝ (Fin 2)),
          (R' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
            convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ (insert s C)) ∧
        convexHull ℝ (insert s C) ⊆ P :=
      ⟨⟨insert s R, by
        rw [Finset.coe_insert]
        exact insert_subset hsS hRS, hRins⟩, hins⟩
    have hCsub : C ⊆ convexHull ℝ (insert s C) :=
      (subset_insert s C).trans (subset_convexHull ℝ _)
    have hback := hmax hvalid hCsub
    exact hback (subset_convexHull ℝ _ (mem_insert s C))

/-- For a finite point set `S`, `R ⊆ S` is maximal with respect to `convexHull ℝ R ⊆ P` iff
`convexHull ℝ R` is an `S`-maximal convex polygon and `R` contains all points of `S` lying
in `convexHull ℝ R`. -/
theorem maximal_convexSubset_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {S R : Finset (EuclideanSpace ℝ (Fin 2))} :
    Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        T ⊆ S ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) R ↔
      R ⊆ S ∧ IsSMaximalConvexPolygon P (S : Set (EuclideanSpace ℝ (Fin 2)))
        (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ s ∈ S, s ∈ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) → s ∈ R := by
  classical
  constructor
  · intro ⟨⟨hRS, hRP⟩, hmax⟩
    have hstep : ∀ s ∈ S,
        convexHull ℝ (insert s (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))))) ⊆ P →
        s ∈ R := by
      intro s hs hins
      have hinsR : convexHull ℝ ((insert s R : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
        refine Subset.trans ?_ hins
        rw [Finset.coe_insert]
        exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
      have hsub : insert s R ⊆ R :=
        hmax ⟨Finset.insert_subset hs hRS, hinsR⟩ (Finset.subset_insert _ _)
      exact hsub (Finset.mem_insert_self s R)
    refine ⟨hRS, ⟨⟨R, by exact_mod_cast hRS, rfl⟩, hRP, fun s hs hins ↦
      subset_convexHull ℝ _ (hstep s hs hins)⟩, fun s hs hmem ↦ hstep s hs ?_⟩
    have heq : insert s (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2)))) =
        convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) := insert_eq_of_mem hmem
    rw [heq, (convex_convexHull ℝ _).convexHull_eq]
    exact hRP
  · intro ⟨hRS, ⟨_, hRP, hmaxC⟩, hfull⟩
    refine ⟨⟨hRS, hRP⟩, fun T ⟨hTS, hTP⟩ hRT s hsT ↦ ?_⟩
    have hins :
        convexHull ℝ (insert s (convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))))) ⊆ P := by
      refine Subset.trans ?_ hTP
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hxR
      · exact subset_convexHull ℝ _ hsT
      · exact convexHull_mono (by exact_mod_cast hRT) hxR
    exact hfull s (hTS hsT) (hmaxC s (hTS hsT) hins)

/-- Canonical bijection between maximal `P`-convex subsets `R ⊆ S` and `S`-maximal convex
polygons in `P`. -/
noncomputable def maximalConvexSubsetEquivSMaximal (P : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    {R : Finset (EuclideanSpace ℝ (Fin 2)) //
        Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
          T ⊆ S ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) R} ≃
      {C : Set (EuclideanSpace ℝ (Fin 2)) //
        IsSMaximalConvexPolygon P (S : Set (EuclideanSpace ℝ (Fin 2))) C} where
  toFun R := ⟨convexHull ℝ (R.1 : Set _), (maximal_convexSubset_iff.mp R.2).2.1⟩
  invFun C := by
    classical
    refine ⟨S.filter (fun s ↦ s ∈ C.1), maximal_convexSubset_iff.mpr ?_⟩
    have hfilt_sub : S.filter (fun s ↦ s ∈ C.1) ⊆ S := Finset.filter_subset _ _
    have hconv_eq :
        convexHull ℝ ((S.filter (fun s ↦ s ∈ C.1) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
          C.1 := by
      rcases C.2.1 with ⟨R₀, hR₀S, hR₀eq⟩
      refine Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ C.2.isConvexPolygon.convex
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      · refine Subset.trans ?_ (convexHull_mono (s := (R₀ : Set (EuclideanSpace ℝ (Fin 2)))) ?_)
        · rw [hR₀eq]
        · intro x hx
          have hxS : x ∈ S := by exact_mod_cast hR₀S hx
          have hxC : x ∈ C.1 := hR₀eq ▸ subset_convexHull ℝ _ hx
          exact_mod_cast Finset.mem_filter.mpr ⟨hxS, hxC⟩
    refine ⟨hfilt_sub, hconv_eq.symm ▸ C.2, fun s hs hmem ↦ ?_⟩
    rw [hconv_eq] at hmem
    exact Finset.mem_filter.mpr ⟨hs, hmem⟩
  left_inv R := by
    classical
    ext s
    have hR := maximal_convexSubset_iff.mp R.2
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hsS, hmem⟩ ↦ hR.2.2 s hsS hmem, fun hsR ↦ ⟨hR.1 hsR, subset_convexHull ℝ _ hsR⟩⟩
  right_inv C := by
    classical
    apply Subtype.ext
    rcases C.2.1 with ⟨R₀, hR₀S, hR₀eq⟩
    refine Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ C.2.isConvexPolygon.convex
      intro y hy
      exact (Finset.mem_filter.mp (by exact_mod_cast hy)).2
    · refine Subset.trans ?_ (convexHull_mono (s := (R₀ : Set (EuclideanSpace ℝ (Fin 2)))) ?_)
      · rw [hR₀eq]
      · intro y hy
        have hyS : y ∈ S := by exact_mod_cast hR₀S hy
        have hyC : y ∈ C.1 := hR₀eq ▸ subset_convexHull ℝ _ hy
        exact_mod_cast Finset.mem_filter.mpr ⟨hyS, hyC⟩

/-- Forward map of `maximalConvexSubsetEquivSMaximal` evaluates to the convex hull. -/
theorem maximalConvexSubsetEquivSMaximal_apply (P : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (R : {R : Finset (EuclideanSpace ℝ (Fin 2)) //
      Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2)) ↦
        T ⊆ S ∧ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P) R}) :
    (maximalConvexSubsetEquivSMaximal P S R).1 =
      convexHull ℝ (R.1 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-! ### Visibility Graph -/

/-- The **visibility graph** of a finite point set `S` on a planar region `P`
(`main.tex`, Section 2, lines 121 and 146): two distinct points `u, v ∈ S` are adjacent iff
the closed line segment `[u, v]` lies entirely inside `P`. -/
def visibilityGraph (P : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph {p // p ∈ S} where
  Adj u v := u ≠ v ∧ segment ℝ u.1 v.1 ⊆ P
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `visibilityGraph`. -/
theorem visibilityGraph_adj_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {u v : {p // p ∈ S}} :
    (visibilityGraph P S).Adj u v ↔ u ≠ v ∧ segment ℝ u.1 v.1 ⊆ P :=
  Iff.rfl

/-! ### Witness Sets -/

/-- A finite point set `W ⊆ P` is an **exact witness set** for `(P, 𝒞)`
(`main.tex`, Section 3, line 217) if a subcollection `𝒮 ⊆ 𝒞` covers `W` if and only if
`𝒮` covers all of `P`. -/
def IsExactWitnessSet (P : Set (EuclideanSpace ℝ (Fin 2)))
    (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (W : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P ∧
  ∀ 𝒮 ⊆ 𝒞, ((W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C ↔ P ⊆ ⋃ C ∈ 𝒮, C)

/-- Simplified characterization of `IsExactWitnessSet`: the backward direction holds
automatically whenever `W ⊆ P`. -/
theorem isExactWitnessSet_iff {P : Set (EuclideanSpace ℝ (Fin 2))}
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    {W : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsExactWitnessSet P 𝒞 W ↔
      (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P ∧
      ∀ 𝒮 ⊆ 𝒞, (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ C ∈ 𝒮, C → P ⊆ ⋃ C ∈ 𝒮, C := by
  constructor
  · intro ⟨hW, hiff⟩
    exact ⟨hW, fun 𝒮 h𝒮 hcov ↦ (hiff 𝒮 h𝒮).mp hcov⟩
  · intro ⟨hW, himp⟩
    exact ⟨hW, fun 𝒮 h𝒮 ↦ ⟨himp 𝒮 h𝒮, fun hP ↦ hW.trans hP⟩⟩

end Papers.arxiv_2303_07696

end
