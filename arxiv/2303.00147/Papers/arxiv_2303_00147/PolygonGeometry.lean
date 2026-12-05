module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Polygon.Basic

/-!
# Polygon Topology, Rotation/Reversal Invariance, and Triangle Barycentric Coordinates

Develops core planar polygon topology and barycentric coordinate primitives for David Eppstein's
*"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"* (`arXiv:2303.00147`):

* `IsSimplePolygonList` and `polygonInterior` topology via `TauCeti`'s Jordan-curve separation.
* Rotation and reversal invariance of `polyOfList` boundary, `polygonFilledHull`, and simplicity.
* `baryWeight` and characterization of `convexHull ℝ {a, b, c}`, its interior, its frontier, and
  `polygonFilledHull [a, b, c] = convexHull ℝ {a, b, c}`.

## Main definitions

* `IsSimplePolygonList`: simple planar polygon vertex list without an ambient point set.
* `polygonInterior`: the open Jordan interior `polygonFilledHull l \ (polyOfList l).boundary ℝ`.
* `baryWeight`: affine barycentric weight in a non-degenerate planar triangle.

## Main results

* `polygonFilledHull_subset_convexHull_vertices`, `polygonFilledHull_subset_convexHull`.
* `polygonFilledHull_rotate`, `polygonFilledHull_reverse`, `isSimplePolygonList_rotate_iff`,
  `isSimplePolygonList_reverse_iff`.
* `isSimplePolygonList_of_segmentsNoncrossing`, `IsSimplePolygonList.segmentsNoncrossing`,
  `IsSimplePolygonList.orient2D_ne_zero_of_length_three`.
* `polygonFilledHull_triple_eq_convexHull`, `openSegment_interior_subset_interior`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. General Segment, `finRotate`, and Hull Helpers -/

/-- A point lies in the closed segment `[u, v]` iff it lies in `openSegment ℝ u v` or equals an
endpoint. -/
theorem mem_segment_iff_open_or_end {u v x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ segment ℝ u v ↔ x ∈ openSegment ℝ u v ∨ x = u ∨ x = v := by
  constructor
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (Or.inl (by simp [h0]))
    · by_cases h1 : t = 1
      · exact Or.inr (Or.inr (by simp [h1]))
      · refine Or.inl ?_
        rw [openSegment_eq_image_lineMap]
        exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, rfl⟩
  · rintro (h | rfl | rfl)
    · exact openSegment_subset_segment ℝ u v h
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Explicit `.val` formula for `finRotate n i`. -/
theorem finRotate_val_eq {n : ℕ} (i : Fin n) : (finRotate n i).1 = (i.1 + 1) % n := by
  have hne : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have : NeZero n := ⟨hne⟩
  rw [finRotate_apply]
  change (i + 1).1 = (i.1 + 1) % n
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- If `n ≥ 2`, `finRotate n i ≠ i`. -/
theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [finRotate_val_eq] at hv
  have hi := i.isLt
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have hlast : i.1 + 1 = n := by omega
    rw [hlast, Nat.mod_self] at hv; omega

/-- If `x ∈ interior K`, `y ∈ K`, and `K` is convex, then `openSegment ℝ x y ⊆ interior K`. -/
theorem openSegment_interior_subset_interior {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior K) (hy : y ∈ K) :
    openSegment ℝ x y ⊆ interior K := by
  intro z hz
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have har : 0 < a * r := mul_pos ha hr
  have hsub : Metric.ball (a • x + b • y) (a * r) ⊆ K := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    let x' := x + a⁻¹ • (w - (a • x + b • y))
    have hx' : x' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub' : x' - x = a⁻¹ • (w - (a • x + b • y)) := by simp [x']
      rw [hsub', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_lt_iff₀ ha]
      linarith
    have hw_eq : a • x' + b • y = w := by
      simp only [x', smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      abel
    rw [← hw_eq]
    exact hK (interior_subset (hball hx')) hy ha.le hb.le hab
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self har)

/-- Every extreme point of `convexHull ℝ S` lies on `frontier (convexHull ℝ S)`. -/
theorem hullVertices_subset_hullBoundaryPoints (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    hullVertices S ⊆ hullBoundaryPoints S := by
  intro p hp
  rw [mem_hullVertices_iff] at hp
  rw [mem_hullBoundaryPoints_iff]
  refine ⟨hp.1, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp.1)), ?_⟩
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hint
  let e : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e, Fin.sum_univ_two]
  have hx1 : p + (r / 2) • e ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), he_norm, mul_one]; linarith
  have hx2 : p - (r / 2) • e ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply interior_subset; apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), he_norm, mul_one]; linarith
  have hmid : p ∈ openSegment ℝ (p - (r / 2) • e) (p + (r / 2) • e) := by
    refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by ring, ?_⟩
    apply eq_of_coord_eq <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have heq := hp.2.2 hx2 hx1 hmid
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero] at h0
  linarith

/-! ### 2. Simple Polygon Lists, `polygonInterior`, and Basic Topology -/

/-- A cyclic vertex list `l` defines a simple planar polygon (without referencing an ambient
finite point set) when it has at least `3` distinct vertices and `(polyOfList l).IsSimple ℝ`. -/
def IsSimplePolygonList (l : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  3 ≤ l.length ∧ l.Nodup ∧ (polyOfList l).IsSimple ℝ

/-- Characterization of `IsSimplePolygonList`. -/
theorem isSimplePolygonList_iff {l : List (EuclideanSpace ℝ (Fin 2))} :
    IsSimplePolygonList l ↔ 3 ≤ l.length ∧ l.Nodup ∧ (polyOfList l).IsSimple ℝ := Iff.rfl

/-- Every simple polygon sequence on `S` is a simple polygon list. -/
theorem IsSimplePolygonSeq.toSimplePolygonList {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSimplePolygonSeq S l) :
    IsSimplePolygonList l := by
  rcases isSimplePolygonSeq_iff.mp hl with ⟨h1, h2, _, h4, _⟩
  exact ⟨h1, h2, h4⟩

/-- The open Jordan interior of `polyOfList l`. -/
noncomputable def polygonInterior (l : List (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  polygonFilledHull l \ (polyOfList l).boundary ℝ

/-- Characterization of membership in `polygonInterior`. -/
theorem mem_polygonInterior_iff {l : List (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polygonInterior l ↔ p ∈ polygonFilledHull l ∧ p ∉ (polyOfList l).boundary ℝ := Iff.rfl

/-- `polygonInterior l` is contained in `polygonFilledHull l`. -/
theorem polygonInterior_subset_polygonFilledHull (l : List (EuclideanSpace ℝ (Fin 2))) :
    polygonInterior l ⊆ polygonFilledHull l :=
  Set.sdiff_subset

/-- `polygonInterior l` is disjoint from `(polyOfList l).boundary ℝ`. -/
theorem disjoint_polygonInterior_boundary (l : List (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (polygonInterior l) ((polyOfList l).boundary ℝ) :=
  disjoint_sdiff_self_left

/-- `polygonInterior l` transported by `toComplex` equals `filledHull C \ C`. -/
theorem image_toComplex_polygonInterior (l : List (EuclideanSpace ℝ (Fin 2))) :
    toComplex '' polygonInterior l =
      TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) \
        (toComplex '' (polyOfList l).boundary ℝ) := by
  ext z
  simp only [Set.mem_image, mem_polygonInterior_iff, mem_polygonFilledHull_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨hp1, ?_⟩
    rintro ⟨q, hq, heq⟩
    exact hp2 (toComplex.injective heq ▸ hq)
  · rintro ⟨hz1, hz2⟩
    refine ⟨toComplex.symm z, ⟨?_, ?_⟩, toComplex.apply_symm_apply z⟩
    · simpa only [toComplex.apply_symm_apply] using hz1
    · intro hmem
      exact hz2 ⟨toComplex.symm z, hmem, toComplex.apply_symm_apply z⟩

/-- `polygonFilledHull l` transported by `toComplex` equals `filledHull (toComplex '' boundary)`. -/
theorem image_toComplex_polygonFilledHull (l : List (EuclideanSpace ℝ (Fin 2))) :
    toComplex '' polygonFilledHull l =
      TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) := by
  ext z
  simp only [Set.mem_image, mem_polygonFilledHull_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro hz; exact ⟨toComplex.symm z, by simpa using hz, toComplex.apply_symm_apply z⟩

/-- Every `IsSimplePolygonList` has a Jordan-curve boundary in `ℂ`. -/
theorem IsSimplePolygonList.isJordanCurve_boundary {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) :
    TauCeti.IsJordanCurve (toComplex '' (polyOfList l).boundary ℝ) := by
  have : NeZero l.length := ⟨by have := hl.1; omega⟩
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℂ := toComplex.toLinearEquiv.toAffineEquiv.toAffineMap
  let polyC : Polygon ℂ l.length := (polyOfList l).map f
  have hsimpC : polyC.IsSimple ℝ := hl.2.2.map toComplex.injective
  have hbd : polyC.boundary ℝ = toComplex '' (polyOfList l).boundary ℝ :=
    Polygon.boundary_map (f := f) (poly := polyOfList l)
  rw [← hbd]
  exact hsimpC.isJordanCurve_boundary

/-- For a simple polygon `l`, `polygonInterior l` is open. -/
theorem IsSimplePolygonList.isOpen_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : IsOpen (polygonInterior l) := by
  have hJ := hl.isJordanCurve_boundary
  have ho : IsOpen (TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) \
      (toComplex '' (polyOfList l).boundary ℝ)) :=
    hJ.isClosed.isOpen_filledHull_sdiff
  have heq : polygonInterior l =
      toComplex ⁻¹' (TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) \
        (toComplex '' (polyOfList l).boundary ℝ)) := by
    rw [← image_toComplex_polygonInterior, Set.preimage_image_eq _ toComplex.injective]
  rw [heq]
  exact ho.preimage toComplex.continuous

/-- For a simple polygon `l`, `polygonInterior l` is connected. -/
theorem IsSimplePolygonList.isConnected_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : IsConnected (polygonInterior l) := by
  have hJ := hl.isJordanCurve_boundary
  have hc := hJ.isConnected_filledHull_sdiff
  have heq : polygonInterior l =
      toComplex.symm '' (TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) \
        (toComplex '' (polyOfList l).boundary ℝ)) := by
    rw [← image_toComplex_polygonInterior, Set.image_image]
    simp
  rw [heq]
  exact hc.image _ toComplex.symm.continuous.continuousOn

/-- For a simple polygon `l`, `polygonInterior l` is nonempty. -/
theorem IsSimplePolygonList.nonempty_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : (polygonInterior l).Nonempty :=
  hl.isConnected_polygonInterior.nonempty

/-- For a simple polygon `l`, `polygonFilledHull l` is closed. -/
theorem IsSimplePolygonList.isClosed_polygonFilledHull {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : IsClosed (polygonFilledHull l) := by
  have heq : polygonFilledHull l =
      toComplex ⁻¹' TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) := by
    ext p; exact mem_polygonFilledHull_iff
  rw [heq]
  exact hl.isJordanCurve_boundary.isClosed.isClosed_filledHull.preimage toComplex.continuous

private theorem toComplex_image_closure (s : Set (EuclideanSpace ℝ (Fin 2))) :
    toComplex '' closure s = closure (toComplex '' s) :=
  toComplex.toHomeomorph.image_closure s

private theorem toComplex_image_frontier (s : Set (EuclideanSpace ℝ (Fin 2))) :
    toComplex '' frontier s = frontier (toComplex '' s) :=
  toComplex.toHomeomorph.image_frontier s

private theorem toComplex_image_interior (s : Set (EuclideanSpace ℝ (Fin 2))) :
    toComplex '' interior s = interior (toComplex '' s) :=
  toComplex.toHomeomorph.image_interior s

/-- For a simple polygon `l`, `closure (polygonInterior l) = polygonFilledHull l`. -/
theorem IsSimplePolygonList.closure_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : closure (polygonInterior l) = polygonFilledHull l := by
  apply toComplex.injective.image_injective
  rw [toComplex_image_closure, image_toComplex_polygonInterior, image_toComplex_polygonFilledHull]
  exact hl.isJordanCurve_boundary.closure_filledHull_sdiff

/-- For a simple polygon `l`, `frontier (polygonInterior l) = (polyOfList l).boundary ℝ`. -/
theorem IsSimplePolygonList.frontier_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : frontier (polygonInterior l) = (polyOfList l).boundary ℝ := by
  apply toComplex.injective.image_injective
  rw [toComplex_image_frontier, image_toComplex_polygonInterior]
  exact hl.isJordanCurve_boundary.frontier_filledHull_sdiff

/-- For a simple polygon `l`, `interior (polygonFilledHull l) = polygonInterior l`. -/
theorem IsSimplePolygonList.interior_polygonFilledHull {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) : interior (polygonFilledHull l) = polygonInterior l := by
  apply toComplex.injective.image_injective
  rw [toComplex_image_interior, image_toComplex_polygonFilledHull, image_toComplex_polygonInterior]
  exact hl.isJordanCurve_boundary.interior_filledHull

/-- Every edge of `polyOfList l` equals `segment ℝ l[i] l[(i + 1) % l.length]`. -/
theorem polyOfList_edgeSet_eq_segment (l : List (EuclideanSpace ℝ (Fin 2))) (i : Fin l.length) :
    (polyOfList l).edgeSet ℝ i =
      segment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)) := by
  change affineSegment ℝ _ _ = segment ℝ _ _
  exact affineSegment_eq_segment ℝ _ _

/-- The boundary of `polyOfList l` is contained in the convex hull of its vertices. -/
theorem boundary_subset_convexHull_vertices {l : List (EuclideanSpace ℝ (Fin 2))} :
    (polyOfList l).boundary ℝ ⊆ convexHull ℝ {p | p ∈ l} := by
  intro x hx
  simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hx
  rcases hx with ⟨i, hx⟩
  have hseg : segment ℝ (polyOfList l i) (polyOfList l (finRotate l.length i)) ⊆
      convexHull ℝ {p | p ∈ l} := by
    refine (convex_convexHull ℝ _).segment_subset ?_ ?_
    · rw [polyOfList_apply]; exact subset_convexHull ℝ _ (List.getElem_mem i.isLt)
    · rw [polyOfList_apply]
      exact subset_convexHull ℝ _ (List.getElem_mem (finRotate l.length i).isLt)
  exact hseg hx

/-- The filled hull of any nonempty polygon is contained in the convex hull of its vertices. -/
theorem polygonFilledHull_subset_convexHull_vertices {l : List (EuclideanSpace ℝ (Fin 2))}
    (hne : l ≠ []) :
    polygonFilledHull l ⊆ convexHull ℝ {p | p ∈ l} := by
  classical
  have hK : ({p | p ∈ l} : Set (EuclideanSpace ℝ (Fin 2))) = (l.toFinset : Set _) := by
    ext p; simp
  have hcomp : IsCompact (convexHull ℝ {p | p ∈ l}) := by
    rw [hK]; exact isCompact_convexHull_finset l.toFinset
  have hneB : (toComplex '' (polyOfList l).boundary ℝ).Nonempty := by
    have hpos : 0 < l.length := List.length_pos_iff.mpr hne
    refine ⟨toComplex (polyOfList l ⟨0, hpos⟩),
      ⟨polyOfList l ⟨0, hpos⟩, Polygon.apply_mem_boundary ℝ (polyOfList l) ⟨0, hpos⟩, rfl⟩⟩
  have hsub : TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) ⊆
      closedConvexHull ℝ (toComplex '' (polyOfList l).boundary ℝ) :=
    TauCeti.filledHull_subset_closedConvexHull hneB
  have hconvC : Convex ℝ (toComplex '' convexHull ℝ {p | p ∈ l}) :=
    (convex_convexHull ℝ _).linear_image toComplex.toLinearMap
  have hclosedC : IsClosed (toComplex '' convexHull ℝ {p | p ∈ l}) :=
    (hcomp.image toComplex.continuous).isClosed
  have hcl : closedConvexHull ℝ (toComplex '' (polyOfList l).boundary ℝ) ⊆
      toComplex '' convexHull ℝ {p | p ∈ l} := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact closure_minimal
      (convexHull_min (Set.image_mono boundary_subset_convexHull_vertices) hconvC)
      hclosedC
  intro p hp
  have hpC : toComplex p ∈ toComplex '' convexHull ℝ {p | p ∈ l} :=
    hcl (hsub (mem_polygonFilledHull_iff.mp hp))
  rcases hpC with ⟨q, hq, heq⟩
  exact toComplex.injective heq ▸ hq

/-- If all vertices of `l` lie in `S`, then `polygonFilledHull l ⊆ convexHull ℝ S`. -/
theorem polygonFilledHull_subset_convexHull {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hne : l ≠ []) (hmem : ∀ p ∈ l, p ∈ S) :
    polygonFilledHull l ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
  (polygonFilledHull_subset_convexHull_vertices hne).trans
    (convexHull_mono fun p hp ↦ Finset.mem_coe.mpr (hmem p hp))

/-! ### 3. Rotation, Reversal, and Simplicity Characterization -/

private def polyCast {P : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (p : Polygon P n₁) : Polygon P n₂ :=
  ⟨fun i ↦ p (i.cast h.symm)⟩

private theorem polyCast_boundary {P : Type*} [AddCommGroup P] [Module ℝ P]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (p : Polygon P n₁) :
    (polyCast h p).boundary ℝ = p.boundary ℝ := by
  subst h; rfl

private theorem polyCast_isSimple_iff {P : Type*} [AddCommGroup P] [Module ℝ P]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (p : Polygon P n₁) :
    (polyCast h p).IsSimple ℝ ↔ p.IsSimple ℝ := by
  subst h; rfl

private theorem polyOfList_rotate_one (m : List (EuclideanSpace ℝ (Fin 2))) :
    polyOfList (m.rotate 1) = polyCast (List.length_rotate (l := m) (n := 1)).symm
      (polyOfList m).rotate := by
  have hmk : ∀ a b : Polygon (EuclideanSpace ℝ (Fin 2)) (m.rotate 1).length,
      (∀ i, a i = b i) → a = b := by
    rintro ⟨fa⟩ ⟨fb⟩ h; congr 1; funext i; exact h i
  refine hmk _ _ fun i ↦ ?_
  have hpos : 0 < m.length := by
    have h1 := i.isLt
    have h2 : (m.rotate 1).length = m.length := List.length_rotate m 1
    omega
  rw [polyOfList_apply, List.getElem_rotate]
  change m[(i.1 + 1) % m.length]'(Nat.mod_lt _ hpos) =
    (polyOfList m).rotate (i.cast (List.length_rotate (l := m) (n := 1)))
  rw [Polygon.rotate_apply, polyOfList_apply]
  congr 1
  exact (finRotate_val_eq (i.cast (List.length_rotate (l := m) (n := 1)))).symm

/-- Rotating a list leaves `(polyOfList l).boundary ℝ` unchanged. -/
theorem boundary_polyOfList_rotate (l : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (polyOfList (l.rotate k)).boundary ℝ = (polyOfList l).boundary ℝ := by
  induction k with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
    rw [← List.rotate_rotate, polyOfList_rotate_one, polyCast_boundary, Polygon.boundary_rotate, ih]

/-- Rotating a list preserves `polygonFilledHull`. -/
theorem polygonFilledHull_rotate (l : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    polygonFilledHull (l.rotate k) = polygonFilledHull l := by
  ext p
  simp only [mem_polygonFilledHull_iff, boundary_polyOfList_rotate]

/-- Rotating a list preserves `polygonInterior`. -/
theorem polygonInterior_rotate (l : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    polygonInterior (l.rotate k) = polygonInterior l := by
  ext p
  simp only [mem_polygonInterior_iff, polygonFilledHull_rotate, boundary_polyOfList_rotate]

/-- Rotating a list preserves `IsSimplePolygonList`. -/
theorem isSimplePolygonList_rotate_iff (l : List (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    IsSimplePolygonList (l.rotate k) ↔ IsSimplePolygonList l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    have hstep : ∀ m : List (EuclideanSpace ℝ (Fin 2)),
        IsSimplePolygonList (m.rotate 1) ↔ IsSimplePolygonList m := by
      intro m
      simp only [isSimplePolygonList_iff, List.length_rotate, List.nodup_rotate]
      rw [polyOfList_rotate_one, polyCast_isSimple_iff, Polygon.isSimple_rotate_iff]
    rw [hstep, ih]

private theorem polyOfList_reverse (l : List (EuclideanSpace ℝ (Fin 2))) :
    polyOfList l.reverse = polyCast (List.length_reverse (as := l)).symm
      (polyOfList l).reverse.rotate := by
  by_cases hl : l.length = 0
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    have h1 : ∀ a b : Polygon (EuclideanSpace ℝ (Fin 2)) 0, a = b := by
      rintro ⟨fa⟩ ⟨fb⟩; congr 1; funext i; exact i.elim0
    exact h1 _ _
  · have hpos : 0 < l.length := Nat.pos_of_ne_zero hl
    have : NeZero l.length := ⟨hl⟩
    have hmk : ∀ a b : Polygon (EuclideanSpace ℝ (Fin 2)) l.reverse.length,
        (∀ i, a i = b i) → a = b := by
      rintro ⟨fa⟩ ⟨fb⟩ h; congr 1; funext i; exact h i
    refine hmk _ _ fun i ↦ ?_
    let i' : Fin l.length := i.cast (List.length_reverse (as := l))
    rw [polyOfList_apply, List.getElem_reverse]
    change l[l.length - 1 - i.1] = (polyOfList l).reverse.rotate i'
    rw [Polygon.rotate_apply, Polygon.reverse_apply, polyOfList_apply]
    congr 1
    have hrot : (finRotate l.length i').1 = (i.1 + 1) % l.length := finRotate_val_eq i'
    have hneg : (-(finRotate l.length i')).1 =
        (l.length - (finRotate l.length i').1) % l.length :=
      Fin.val_neg' _
    have hi : i.1 < l.length := i'.isLt
    rw [hneg, hrot]
    by_cases hlast : i.1 = l.length - 1
    · rw [hlast, Nat.sub_add_cancel hpos, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]
    · have hlt : i.1 + 1 < l.length := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : l.length - (i.1 + 1) < l.length)]
      omega

/-- Reversing a list leaves `(polyOfList l).boundary ℝ` unchanged. -/
theorem boundary_polyOfList_reverse (l : List (EuclideanSpace ℝ (Fin 2))) :
    (polyOfList l.reverse).boundary ℝ = (polyOfList l).boundary ℝ := by
  rw [polyOfList_reverse, polyCast_boundary, Polygon.boundary_rotate, Polygon.boundary_reverse]

/-- Reversing a list preserves `polygonFilledHull`. -/
theorem polygonFilledHull_reverse (l : List (EuclideanSpace ℝ (Fin 2))) :
    polygonFilledHull l.reverse = polygonFilledHull l := by
  ext p
  simp only [mem_polygonFilledHull_iff, boundary_polyOfList_reverse]

/-- Reversing a list preserves `IsSimplePolygonList`. -/
theorem isSimplePolygonList_reverse_iff (l : List (EuclideanSpace ℝ (Fin 2))) :
    IsSimplePolygonList l.reverse ↔ IsSimplePolygonList l := by
  simp only [isSimplePolygonList_iff, List.length_reverse, List.nodup_reverse]
  rw [polyOfList_reverse, polyCast_isSimple_iff, Polygon.isSimple_rotate_iff,
    Polygon.isSimple_reverse_iff]

/-- Constructing `IsSimplePolygonList` from `3 ≤ l.length`, `l.Nodup`, and pairwise
`SegmentsNoncrossing` on distinct edges. -/
theorem isSimplePolygonList_of_segmentsNoncrossing {l : List (EuclideanSpace ℝ (Fin 2))}
    (hlen : 3 ≤ l.length) (hnodup : l.Nodup)
    (hnc : ∀ i j : Fin l.length, i ≠ j →
      SegmentsNoncrossing (polyOfList l i) (polyOfList l (finRotate l.length i))
        (polyOfList l j) (polyOfList l (finRotate l.length j))) :
    IsSimplePolygonList l := by
  refine ⟨hlen, hnodup, ?_, ?_⟩
  · intro i heq
    rw [polyOfList_apply, polyOfList_apply] at heq
    exact finRotate_ne_self (by omega) i (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq).symm)
  · intro i j x hij hxi hxj
    rw [polyOfList_edgeSet_eq_segment] at hxi hxj
    have hx := (segmentsNoncrossing_iff.mp (hnc i j hij)) ⟨hxi, hxj⟩
    rcases hx with ⟨h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with hj1 | hj2
    · rw [polyOfList_apply, polyOfList_apply] at hj1
      exact False.elim (hij (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hj1)))
    · rw [polyOfList_apply, polyOfList_apply] at hj2
      exact Or.inr ⟨Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hj2), rfl⟩
    · have hj1' := hj1
      rw [polyOfList_apply, polyOfList_apply] at hj1
      exact Or.inl ⟨Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hj1).symm, hj1'⟩
    · rw [polyOfList_apply, polyOfList_apply] at hj2
      exact False.elim (hij ((finRotate l.length).injective
        (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hj2))))

/-- Distinct edges of a simple polygon list are `SegmentsNoncrossing`. -/
theorem IsSimplePolygonList.segmentsNoncrossing {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) {i j : Fin l.length} (hij : i ≠ j) :
    SegmentsNoncrossing (polyOfList l i) (polyOfList l (finRotate l.length i))
      (polyOfList l j) (polyOfList l (finRotate l.length j)) := by
  rw [segmentsNoncrossing_iff]
  intro x ⟨hxi, hxj⟩
  rw [← polyOfList_edgeSet_eq_segment] at hxi hxj
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hl.2.2.eq_vertex_of_mem_edgeSet hij hxi hxj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨Or.inr (by rw [h1]), Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr (by rw [h1])⟩

/-- Every simple 3-gon has non-collinear vertices (`orient2D a b c ≠ 0`). -/
theorem IsSimplePolygonList.orient2D_ne_zero_of_length_three
    {a b c : EuclideanSpace ℝ (Fin 2)} (hl : IsSimplePolygonList [a, b, c]) :
    orient2D a b c ≠ 0 := by
  intro h0
  have hne_ab : a ≠ b := by
    have hnd := hl.2.1
    rw [List.nodup_cons] at hnd
    exact fun h ↦ hnd.1 (by simp [h])
  have hne_ac : a ≠ c := by
    have hnd := hl.2.1
    rw [List.nodup_cons] at hnd
    exact fun h ↦ hnd.1 (by simp [h])
  have hlin : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases h0x : b 0 - a 0 ≠ 0
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0x]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq] at h0; field_simp [h0x]; linarith
    · push Not at h0x
      have h1y : b 1 - a 1 ≠ 0 := fun h1y ↦
        hne_ab (eq_of_coord_eq (by linarith) (by linarith)).symm
      refine ⟨(c 1 - a 1) / (b 1 - a 1), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq] at h0
        have hc0 : c 0 - a 0 = 0 := by
          rw [h0x, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left h1y
        rw [hc0, h0x, mul_zero]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1y]
  obtain ⟨t, ht⟩ := hlin
  have ht0_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
  have ht1_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at ht0_eq ht1_eq
  have hmem_seg : ∀ u v w : EuclideanSpace ℝ (Fin 2), ∀ s : ℝ,
      0 ≤ s → s ≤ 1 → w 0 - u 0 = s * (v 0 - u 0) → w 1 - u 1 = s * (v 1 - u 1) →
      w ∈ segment ℝ u v := by
    intro u v w s hs0 hs1 hw0 hw1
    refine ⟨1 - s, s, by linarith, hs0, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hnot_c_ab : c ∉ segment ℝ a b := by
    have h := hl.2.2.apply_notMem_edgeSet (k := ⟨2, by simp⟩) (j := ⟨0, by simp⟩)
      (by intro heq; have := congrArg Fin.val heq; simp at this)
      (by intro heq; have := congrArg Fin.val heq; rw [finRotate_val_eq] at this; simp at this)
    rw [polyOfList_edgeSet_eq_segment] at h
    simpa [polyOfList_apply, finRotate_apply] using h
  have hnot_b_ca : b ∉ segment ℝ c a := by
    have h := hl.2.2.apply_notMem_edgeSet (k := ⟨1, by simp⟩) (j := ⟨2, by simp⟩)
      (by intro heq; have := congrArg Fin.val heq; simp at this)
      (by intro heq; have := congrArg Fin.val heq; rw [finRotate_val_eq] at this; simp at this)
    rw [polyOfList_edgeSet_eq_segment] at h
    simpa [polyOfList_apply, finRotate_apply] using h
  have hnot_a_bc : a ∉ segment ℝ b c := by
    have h := hl.2.2.apply_notMem_edgeSet (k := ⟨0, by simp⟩) (j := ⟨1, by simp⟩)
      (by intro heq; have := congrArg Fin.val heq; simp at this)
      (by intro heq; have := congrArg Fin.val heq; rw [finRotate_val_eq] at this; simp at this)
    rw [polyOfList_edgeSet_eq_segment] at h
    simpa [polyOfList_apply, finRotate_apply] using h
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · apply hnot_a_bc
    refine hmem_seg b c a (1 / (1 - t)) (div_nonneg zero_le_one (by linarith))
      (by rw [div_le_one (by linarith)]; linarith) ?_ ?_
    · field_simp [show (1 : ℝ) - t ≠ 0 by linarith]; linarith
    · field_simp [show (1 : ℝ) - t ≠ 0 by linarith]; linarith
  · exact hne_ac (sub_eq_zero.mp (by simpa using ht)).symm
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact hnot_c_ab (hmem_seg a b c t ht0.le ht1 ht0_eq ht1_eq)
    · apply hnot_b_ca
      rw [segment_symm]
      refine hmem_seg a c b (1 / t) (by positivity)
        (by rw [div_le_one ht0]; exact ht1.le) ?_ ?_
      · field_simp [ht0.ne']; linarith
      · field_simp [ht0.ne']; linarith

/-! ### 4. Barycentric Coordinates and Triangles -/

/-- The affine barycentric weight of vertex `a` in triangle `(a, b, c)` (equals `1` at `a`, `0` on
line `b c`). Requires `orient2D a b c ≠ 0`. -/
noncomputable def baryWeight (a b c p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  orient2D b c p / orient2D a b c

/-- Evaluation of `baryWeight` at the first vertex. -/
theorem baryWeight_self {a b c : EuclideanSpace ℝ (Fin 2)} (h : orient2D a b c ≠ 0) :
    baryWeight a b c a = 1 := by
  unfold baryWeight
  rw [orient2D_cyclic, div_self h]

/-- `baryWeight a b c b = 0`. -/
theorem baryWeight_second (a b c : EuclideanSpace ℝ (Fin 2)) : baryWeight a b c b = 0 := by
  unfold baryWeight
  rw [orient2D_self_outer, zero_div]

/-- `baryWeight a b c c = 0`. -/
theorem baryWeight_third (a b c : EuclideanSpace ℝ (Fin 2)) : baryWeight a b c c = 0 := by
  unfold baryWeight
  rw [orient2D_self_right, zero_div]

/-- The three barycentric weights sum to `1`. -/
theorem baryWeight_sum {a b c : EuclideanSpace ℝ (Fin 2)} (h : orient2D a b c ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    baryWeight a b c p + baryWeight b c a p + baryWeight c a b p = 1 := by
  unfold baryWeight
  have h1 : orient2D b c a = orient2D a b c := orient2D_cyclic a b c
  have h2 : orient2D c a b = orient2D a b c := by rw [orient2D_cyclic, orient2D_cyclic]
  rw [h1, h2, ← add_div, ← add_div, div_eq_one_iff_eq h]
  simp only [orient2D_eq]
  ring

/-- Barycentric reconstruction identity for any planar point `p`. -/
theorem baryWeight_reconstruct {a b c : EuclideanSpace ℝ (Fin 2)} (h : orient2D a b c ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    baryWeight a b c p • a + baryWeight b c a p • b + baryWeight c a b p • c = p := by
  unfold baryWeight
  have h1 : orient2D b c a = orient2D a b c := orient2D_cyclic a b c
  have h2 : orient2D c a b = orient2D a b c := by rw [orient2D_cyclic, orient2D_cyclic]
  rw [h1, h2]
  apply eq_of_coord_eq <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orient2D_eq]
    rw [orient2D_eq] at h
    field_simp [h]
    ring

/-- Barycentric weight is affine along `AffineMap.lineMap`. -/
theorem baryWeight_lineMap (a b c p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    baryWeight a b c (AffineMap.lineMap p q t) =
      (1 - t) * baryWeight a b c p + t * baryWeight a b c q := by
  unfold baryWeight
  rw [orient2D_lineMap_right]
  ring

/-- Explicit coordinate formula for `baryWeight`. -/
theorem baryWeight_eq (a b c p : EuclideanSpace ℝ (Fin 2)) :
    baryWeight a b c p =
      ((c 0 - b 0) * (p 1 - b 1) - (c 1 - b 1) * (p 0 - b 0)) / orient2D a b c := by
  unfold baryWeight; rw [orient2D_eq]

/-- Continuity of `baryWeight a b c`. -/
theorem continuous_baryWeight (a b c : EuclideanSpace ℝ (Fin 2)) :
    Continuous (baryWeight a b c) := by
  have heq : baryWeight a b c = fun p ↦
      ((c 0 - b 0) * (p 1 - b 1) - (c 1 - b 1) * (p 0 - b 0)) / orient2D a b c :=
    funext (baryWeight_eq a b c)
  rw [heq]
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  fun_prop

/-- Membership in `convexHull ℝ {a, b, c}` is characterized by nonnegativity of the three
barycentric weights. -/
theorem mem_convexHull_triple_iff {a b c p : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) :
    p ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ baryWeight a b c p ∧ 0 ≤ baryWeight b c a p ∧ 0 ≤ baryWeight c a b p := by
  constructor
  · intro hp
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | 0 ≤ baryWeight a b c q ∧ 0 ≤ baryWeight b c a q ∧ 0 ≤ baryWeight c a b q}
    have hKconv : Convex ℝ K := by
      intro x hx y hy s t hs ht hst
      have hlm : s • x + t • y = AffineMap.lineMap y x s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      rw [hlm]
      refine ⟨?_, ?_, ?_⟩
      · rw [baryWeight_lineMap]; nlinarith [hx.1, hy.1]
      · rw [baryWeight_lineMap]; nlinarith [hx.2.1, hy.2.1]
      · rw [baryWeight_lineMap]; nlinarith [hx.2.2, hy.2.2]
    have hsub : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨by rw [baryWeight_self h]; positivity,
          by rw [baryWeight_third], by rw [baryWeight_second]⟩
      · exact ⟨by rw [baryWeight_second],
          by rw [baryWeight_self (by rwa [orient2D_cyclic])]; positivity,
          by rw [baryWeight_third]⟩
      · exact ⟨by rw [baryWeight_third], by rw [baryWeight_second],
          by rw [baryWeight_self (by rw [orient2D_cyclic, orient2D_cyclic]; exact h)]; positivity⟩
    exact convexHull_min hsub hKconv hp
  · rintro ⟨ha, hb, hc⟩
    have hsum := baryWeight_sum h p
    have hrec := baryWeight_reconstruct h p
    by_cases h1 : baryWeight a b c p + baryWeight b c a p = 0
    · have ha0 : baryWeight a b c p = 0 := by linarith
      have hb0 : baryWeight b c a p = 0 := by linarith
      have hc1 : baryWeight c a b p = 1 := by linarith
      rw [ha0, hb0, hc1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hrec
      rw [← hrec]
      exact subset_convexHull ℝ _ (by simp)
    · have hpos : 0 < baryWeight a b c p + baryWeight b c a p :=
        lt_of_le_of_ne (by linarith) (Ne.symm h1)
      let s := baryWeight a b c p + baryWeight b c a p
      let q := (baryWeight a b c p / s) • a + (baryWeight b c a p / s) • b
      have hq : q ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
        refine (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp : a ∈ ({a, b, c} : Set _)))
          (subset_convexHull ℝ _ (by simp : b ∈ ({a, b, c} : Set _)))
          (div_nonneg ha hpos.le) (div_nonneg hb hpos.le) ?_
        rw [← add_div, div_self hpos.ne']
      have hp_eq : s • q + baryWeight c a b p • c = p := by
        have hsq : s • q = baryWeight a b c p • a + baryWeight b c a p • b := by
          simp only [q, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
        rw [hsq, hrec]
      rw [← hp_eq]
      exact (convex_convexHull ℝ _) hq
        (subset_convexHull ℝ _ (by simp : c ∈ ({a, b, c} : Set _)))
        hpos.le hc (by dsimp only [s]; linarith)

/-- Strictly positive barycentric weights give an interior point of `convexHull ℝ {a, b, c}`. -/
theorem mem_interior_convexHull_triple_iff {a b c p : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) :
    p ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      0 < baryWeight a b c p ∧ 0 < baryWeight b c a p ∧ 0 < baryWeight c a b p := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 0 < baryWeight a b c q} ∩ ({q | 0 < baryWeight b c a q} ∩ {q | 0 < baryWeight c a b q})
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (continuous_baryWeight a b c)).inter
      ((isOpen_lt continuous_const (continuous_baryWeight b c a)).inter
        (isOpen_lt continuous_const (continuous_baryWeight c a b)))
  have hUsub : U ⊆ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := fun q hq ↦
    (mem_convexHull_triple_iff h).mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  constructor
  · intro hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hpos_of : ∀ {x y z : EuclideanSpace ℝ (Fin 2)}, orient2D x y z ≠ 0 →
        (∀ q ∈ Metric.ball p ε, 0 ≤ baryWeight x y z q) → 0 < baryWeight x y z p := by
      intro x y z hxyz hball_ge
      by_contra hle
      push Not at hle
      have h0 : baryWeight x y z p = 0 := le_antisymm hle (hball_ge p (Metric.mem_ball_self hε))
      have hv_ne : x - y ≠ 0 := by
        intro hxy; apply hxyz
        have : x = y := sub_eq_zero.mp hxy; subst this; simp
      let d := x - y
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hv_ne
      let t := ε / (2 * ‖d‖)
      have ht : 0 < t := by positivity
      let q := p - t • d
      have hqball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hqp : q - p = -(t • d) := by dsimp only [q]; abel
        rw [hqp, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
        have heq : t * ‖d‖ = ε / 2 := by dsimp only [t]; field_simp [hd_pos.ne']
        rw [heq]; linarith
      have hq_val : baryWeight x y z q = baryWeight x y z p - t := by
        have hlin : baryWeight x y z (p - t • d) =
            baryWeight x y z p - t * (baryWeight x y z x - baryWeight x y z y) := by
          simp only [baryWeight_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, d]; ring
        rw [show q = p - t • d from rfl, hlin, baryWeight_self hxyz, baryWeight_second,
          sub_zero, mul_one]
      have := hball_ge q hqball
      linarith
    refine ⟨hpos_of h fun q hq ↦ ((mem_convexHull_triple_iff h).mp (interior_subset (hball hq))).1,
      hpos_of (by rwa [orient2D_cyclic])
        fun q hq ↦ ((mem_convexHull_triple_iff h).mp (interior_subset (hball hq))).2.1,
      hpos_of (by rw [orient2D_cyclic, orient2D_cyclic]; exact h)
        fun q hq ↦ ((mem_convexHull_triple_iff h).mp (interior_subset (hball hq))).2.2⟩
  · intro hp
    exact interior_maximal hUsub hUopen hp

/-- If `a, b, c` are non-collinear, `[a, b, c]` is a simple polygon list. -/
theorem isSimplePolygonList_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) : IsSimplePolygonList [a, b, c] := by
  have hne_ab : a ≠ b := fun heq ↦ h (by subst heq; simp)
  have hne_ac : a ≠ c := fun heq ↦ h (by subst heq; simp)
  have hne_bc : b ≠ c := fun heq ↦ h (by subst heq; simp)
  have hnodup : ([a, b, c] : List _).Nodup := by simp [hne_ab, hne_ac, hne_bc]
  refine isSimplePolygonList_of_segmentsNoncrossing (by simp) hnodup ?_
  intro i j hij
  rw [segmentsNoncrossing_iff]
  intro x ⟨hxi, hxj⟩
  have hseg_inter : ∀ u v w : EuclideanSpace ℝ (Fin 2), orient2D u v w ≠ 0 →
      x ∈ segment ℝ u v → x ∈ segment ℝ v w → x = v := by
    intro u v w huvw h1 h2
    have hbw1 : baryWeight w u v x = 0 := by
      rcases h1 with ⟨s, t, _, _, hst, rfl⟩
      have heq : s • u + t • v = AffineMap.lineMap u v t := by
        rw [AffineMap.lineMap_apply_module, show 1 - t = s by linarith]
      rw [heq, baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
    have hbw2 : baryWeight u v w x = 0 := by
      rcases h2 with ⟨s, t, _, _, hst, rfl⟩
      have heq : s • v + t • w = AffineMap.lineMap v w t := by
        rw [AffineMap.lineMap_apply_module, show 1 - t = s by linarith]
      rw [heq, baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
    have hbw3 : baryWeight v w u x = 1 := by
      have hsum := baryWeight_sum huvw x
      linarith
    have hrec := baryWeight_reconstruct huvw x
    rw [hbw2, hbw3, hbw1, zero_smul, one_smul, zero_smul, zero_add, add_zero] at hrec
    exact hrec.symm
  fin_cases i <;> fin_cases j <;>
    simp_all only [ne_eq, not_true_eq_false, polyOfList_apply, List.length_cons, List.length_nil,
      Fin.reduceFinMk, finRotate_apply]
  · have hxv := hseg_inter a b c h hxi hxj
    exact ⟨Or.inr hxv, Or.inl hxv⟩
  · have hxv := hseg_inter c a b (by rw [orient2D_cyclic, orient2D_cyclic]; exact h) hxj hxi
    exact ⟨Or.inl hxv, Or.inr hxv⟩
  · have hxv := hseg_inter a b c h hxj hxi
    exact ⟨Or.inl hxv, Or.inr hxv⟩
  · have hxv := hseg_inter b c a (by rw [orient2D_cyclic]; exact h) hxi hxj
    exact ⟨Or.inr hxv, Or.inl hxv⟩
  · have hxv := hseg_inter c a b (by rw [orient2D_cyclic, orient2D_cyclic]; exact h) hxi hxj
    exact ⟨Or.inr hxv, Or.inl hxv⟩
  · have hxv := hseg_inter b c a (by rw [orient2D_cyclic]; exact h) hxj hxi
    exact ⟨Or.inl hxv, Or.inr hxv⟩

/-- For non-collinear `a, b, c`, the boundary of `[a, b, c]` equals
`frontier (convexHull ℝ {a, b, c})`. -/
theorem boundary_triple_eq_frontier {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) :
    (polyOfList [a, b, c]).boundary ℝ =
      frontier (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcomp : IsCompact (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have heq : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = ({a, b, c} : Finset _) := by simp
    rw [heq]; exact isCompact_convexHull_finset _
  rw [frontier, hcomp.isClosed.closure_eq]
  ext p
  rw [Set.mem_sdiff, mem_convexHull_triple_iff h, mem_interior_convexHull_triple_iff h]
  constructor
  · intro hp
    simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hp
    rcases hp with ⟨i, hi⟩
    have hset : ({q | q ∈ ([a, b, c] : List _)} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
      ext q; simp
    have hK : p ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hset]
      exact boundary_subset_convexHull_vertices (by
        simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]; exact ⟨i, hi⟩)
    refine ⟨(mem_convexHull_triple_iff h).mp hK, ?_⟩
    rintro ⟨ha, hb, hc⟩
    fin_cases i
    · have hi' : p ∈ segment ℝ a b := by simpa [polyOfList_apply, finRotate_apply] using hi
      rcases hi' with ⟨s, t, _, _, hst, rfl⟩
      have heq : s • a + t • b = AffineMap.lineMap a b t := by
        rw [AffineMap.lineMap_apply_module, show 1 - t = s by linarith]
      rw [heq, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hc; linarith
    · have hi' : p ∈ segment ℝ b c := by simpa [polyOfList_apply, finRotate_apply] using hi
      rcases hi' with ⟨s, t, _, _, hst, rfl⟩
      have heq : s • b + t • c = AffineMap.lineMap b c t := by
        rw [AffineMap.lineMap_apply_module, show 1 - t = s by linarith]
      rw [heq, baryWeight_lineMap, baryWeight_second, baryWeight_third] at ha; linarith
    · have hi' : p ∈ segment ℝ c a := by simpa [polyOfList_apply, finRotate_apply] using hi
      rcases hi' with ⟨s, t, _, _, hst, rfl⟩
      have heq : s • c + t • a = AffineMap.lineMap c a t := by
        rw [AffineMap.lineMap_apply_module, show 1 - t = s by linarith]
      rw [heq, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hb; linarith
  · rintro ⟨⟨ha, hb, hc⟩, hnot⟩
    have hzero : baryWeight a b c p = 0 ∨ baryWeight b c a p = 0 ∨ baryWeight c a b p = 0 := by
      by_contra hall
      push Not at hall
      exact hnot ⟨lt_of_le_of_ne ha (Ne.symm hall.1),
        lt_of_le_of_ne hb (Ne.symm hall.2.1),
        lt_of_le_of_ne hc (Ne.symm hall.2.2)⟩
    have hsum := baryWeight_sum h p
    have hrec := baryWeight_reconstruct h p
    simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
    rcases hzero with h0 | h0 | h0
    · refine ⟨⟨1, by simp⟩, ?_⟩
      suffices p ∈ segment ℝ b c by simpa [polyOfList_apply, finRotate_apply] using this
      refine ⟨baryWeight b c a p, baryWeight c a b p, hb, hc, by linarith, ?_⟩
      rw [h0, zero_smul, zero_add] at hrec; exact hrec
    · refine ⟨⟨2, by simp⟩, ?_⟩
      suffices p ∈ segment ℝ c a by simpa [polyOfList_apply, finRotate_apply] using this
      refine ⟨baryWeight c a b p, baryWeight a b c p, hc, ha, by linarith, ?_⟩
      rw [h0, zero_smul, add_zero] at hrec; rw [add_comm]; exact hrec
    · refine ⟨⟨0, by simp⟩, ?_⟩
      suffices p ∈ segment ℝ a b by simpa [polyOfList_apply, finRotate_apply] using this
      refine ⟨baryWeight a b c p, baryWeight b c a p, ha, hb, by linarith, ?_⟩
      rw [h0, zero_smul, add_zero] at hrec; exact hrec

/-- For non-collinear `a, b, c`, `polygonFilledHull [a, b, c] = convexHull ℝ {a, b, c}`. -/
theorem polygonFilledHull_triple_eq_convexHull {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : orient2D a b c ≠ 0) :
    polygonFilledHull [a, b, c] = convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsimp := isSimplePolygonList_triple h
  have hcomp : IsCompact (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have heq : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = ({a, b, c} : Finset _) := by simp
    rw [heq]; exact isCompact_convexHull_finset _
  have hfr : frontier (toComplex '' convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) =
      toComplex '' (polyOfList [a, b, c]).boundary ℝ := by
    rw [boundary_triple_eq_frontier h, toComplex_image_frontier]
  have hint : (interior (toComplex ''
      convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
    rw [← toComplex_image_interior]
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hm : m ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [mem_interior_convexHull_triple_iff h]
      have hwa : baryWeight a b c m = 1 / 3 := by
        simp only [baryWeight_eq, orient2D_eq, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq] at h
        field_simp [h]; ring
      have hwb : baryWeight b c a m = 1 / 3 := by
        simp only [baryWeight_eq, orient2D_eq, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h' : orient2D b c a ≠ 0 := by rwa [orient2D_cyclic]
        rw [orient2D_eq] at h'
        field_simp [h']; ring
      have hwc : baryWeight c a b m = 1 / 3 := by
        have hsum := baryWeight_sum h m
        linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    exact ⟨toComplex m, ⟨m, hm, rfl⟩⟩
  have hfilled := TauCeti.IsJordanCurve.filledHull_frontier_eq
    (D := toComplex '' convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (by rw [hfr]; exact hsimp.isJordanCurve_boundary)
    (hcomp.image toComplex.continuous) hint
  rw [hfr] at hfilled
  apply toComplex.injective.image_injective
  rw [image_toComplex_polygonFilledHull, hfilled]

end Papers.arxiv_2303_00147
