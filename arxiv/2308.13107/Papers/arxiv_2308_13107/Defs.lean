module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyvindur A. Palsson, Edward Yu, "On Optimal
   Point Sets Determining Distinct Triangles", arXiv:2308.13107 (v1),
   https://arxiv.org/abs/2308.13107v1, DOI: https://doi.org/10.37236/12360. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DistinctTriangles
public import PaperLib.Geometry.Euclidean.TriangleCongruence
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Data.Finset.Powerset

/-!
# Shared Definitions for Distinct Triangles in the Plane and Square Grid

Foundational carriers, geometric predicates, lattice-grid constructions, origin-shift triangle
reduction, bounding-box vertex counts, minimal congruency sets, and lattice-point rotatability
predicates for the formalization of Palsson and Yu, *On Optimal Point Sets Determining Distinct
Triangles* (`arXiv:2308.13107v1`).

## Main declarations

* `Papers.arxiv_2308_13107.Plane`, `Papers.arxiv_2308_13107.pt`,
  `Papers.arxiv_2308_13107.swapCoords`: planar coordinate helpers and diagonal reflection.
* `Papers.arxiv_2308_13107.IsDiameter`,
  `Papers.arxiv_2308_13107.IsDiameter.segments_inter_nonempty`,
  `Papers.arxiv_2308_13107.IsWeaklyConvexPolygon`: diameter segments and weakly convex polygons.
* `Papers.arxiv_2308_13107.latticePt`, `Papers.arxiv_2308_13107.IsLatticePoint`,
  `Papers.arxiv_2308_13107.gridPoints`, `Papers.arxiv_2308_13107.gridSet`,
  `Papers.arxiv_2308_13107.originGridTriangles`,
  `Papers.arxiv_2308_13107.exists_originGridTriangle_areCongruent`,
  `Papers.arxiv_2308_13107.distinctTriangleNatCard_gridSet_eq`: `[N] × [N]` lattice grid,
  compatibility with `EuclideanGeometry.squareLatticePatch`, and origin-shift reduction.
* `Papers.arxiv_2308_13107.IsScaleneTriangle`, `Papers.arxiv_2308_13107.IsRightTriangle`,
  `Papers.arxiv_2308_13107.HasNoAxisParallelSides`, `Papers.arxiv_2308_13107.OnBoundingBox`,
  `Papers.arxiv_2308_13107.boundingBoxVertexCount`,
  `Papers.arxiv_2308_13107.minimalCongruencySet`,
  `Papers.arxiv_2308_13107.originCongruencyClass`,
  `Papers.arxiv_2308_13107.IsMinimalCongruencyClass`: triangle shape predicates, bounding-box
  boundary vertex counts, and Type 1 / Type 2 minimal congruency classes.
* `Papers.arxiv_2308_13107.rotateOrigin`, `Papers.arxiv_2308_13107.IsNonQuadrantalAngle`,
  `Papers.arxiv_2308_13107.IsPointRotatableBy`, `Papers.arxiv_2308_13107.IsPointRotatable`,
  `Papers.arxiv_2308_13107.IsTriRotatableBy`, `Papers.arxiv_2308_13107.IsTriRotatable`,
  `Papers.arxiv_2308_13107.pythagoreanAngle`: planar rotation, rotatability, and Pythagorean
  angles.

## Source correspondence

`DistinctTriangles.tex` (`arXiv:2308.13107v1`):
* Section 2 Notation and `\label{lem.hexagon-regularizer}`: `IsDiameter`,
  `IsDiameter.segments_inter_nonempty`, `IsWeaklyConvexPolygon`.
* Section 3: `gridPoints`, `gridSet`, `originGridTriangles`,
  `exists_originGridTriangle_areCongruent`, `boundingBoxVertexCount`, `minimalCongruencySet`,
  `IsMinimalCongruencyClass`, `IsPointRotatableBy`, `IsPointRotatable`, `IsTriRotatableBy`,
  `IsTriRotatable`, `pythagoreanAngle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_13107

open scoped Real InnerProductSpace EuclideanGeometry

/-- Classical predicate decidability scoped to `Papers.arxiv_2308_13107` for `Finset.filter` on
geometric predicates over `Plane`. -/
noncomputable scoped instance instDecidablePredClassical {α : Type*} (p : α → Prop) :
    DecidablePred p := Classical.decPred p

/-! ### Section 1: Planar Coordinate Helpers -/

/-- The Euclidean plane `ℝ²`, modeled on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Coordinate constructor `(x, y) ↦ !₂[x, y]` in `Plane`. -/
noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

theorem pt_def (x y : ℝ) : pt x y = !₂[x, y] := by rfl

@[simp] theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]

@[simp] theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

@[simp] theorem pt_zero_zero : pt 0 0 = 0 := by ext i; fin_cases i <;> simp

/-- Coordinate `η`-expansion for points of `Plane`. -/
theorem pt_eta (P : Plane) : pt (P 0) (P 1) = P := by ext i; fin_cases i <;> simp

/-- Coordinate extensionality principle for `Plane`. -/
theorem plane_ext {P Q : Plane} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  rw [← pt_eta P, ← pt_eta Q, h0, h1]

/-- Two coordinate pairs determine the same point of `Plane` iff both coordinates agree. -/
theorem pt_ext_iff {x₁ y₁ x₂ y₂ : ℝ} : pt x₁ y₁ = pt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun P : Plane ↦ P 0) h,
    by simpa using congrArg (fun P : Plane ↦ P 1) h⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp] theorem pt_add (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ + pt x₂ y₂ = pt (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

@[simp] theorem pt_sub (x₁ y₁ x₂ y₂ : ℝ) : pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp

@[simp] theorem pt_neg (x y : ℝ) : -pt x y = pt (-x) (-y) := by ext i; fin_cases i <;> simp

@[simp] theorem pt_smul (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean distance between `pt x₁ y₁` and `pt x₂ y₂`. -/
theorem dist_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq]

/-- Squared Euclidean norm of `pt x y`. -/
theorem norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by simpa using dist_pt_sq x y 0 0

/-- Euclidean inner product of `pt x₁ y₁` and `pt x₂ y₂`. -/
theorem inner_pt (x₁ y₁ x₂ y₂ : ℝ) : ⟪pt x₁ y₁, pt x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Standard oriented area form evaluated on `pt x₁ y₁` and `pt x₂ y₂`. -/
theorem areaForm_pt (x₁ y₁ x₂ y₂ : ℝ) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (pt x₁ y₁) (pt x₂ y₂) =
      x₁ * y₂ - y₁ * x₂ := by simp

/-- Reflection `(x, y) ↦ (y, x)` across the diagonal `y = x` in `Plane`. -/
noncomputable def swapCoords (P : Plane) : Plane := pt (P 1) (P 0)

theorem swapCoords_def (P : Plane) : swapCoords P = pt (P 1) (P 0) := by rfl

@[simp] theorem swapCoords_apply_zero (P : Plane) : swapCoords P 0 = P 1 := by simp [swapCoords]

@[simp] theorem swapCoords_apply_one (P : Plane) : swapCoords P 1 = P 0 := by simp [swapCoords]

@[simp] theorem swapCoords_pt (x y : ℝ) : swapCoords (pt x y) = pt y x := by simp [swapCoords]

@[simp] theorem swapCoords_swapCoords (P : Plane) : swapCoords (swapCoords P) = P := by
  ext i; fin_cases i <;> simp

@[simp] theorem swapCoords_zero : swapCoords 0 = 0 := by simp [swapCoords]

@[simp] theorem swapCoords_add (P Q : Plane) : swapCoords (P + Q) = swapCoords P + swapCoords Q :=
  by ext i; fin_cases i <;> simp

@[simp] theorem swapCoords_sub (P Q : Plane) : swapCoords (P - Q) = swapCoords P - swapCoords Q :=
  by ext i; fin_cases i <;> simp

@[simp] theorem swapCoords_neg (P : Plane) : swapCoords (-P) = -swapCoords P := by
  ext i; fin_cases i <;> simp

/-- `swapCoords` is an involutive Euclidean isometry of `Plane`. -/
theorem isometry_swapCoords : Isometry swapCoords := by
  refine Isometry.of_dist_eq fun P Q ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
  simp only [swapCoords_pt, dist_pt_sq]; ring

/-- `swapCoords` is injective on `Plane`. -/
theorem swapCoords_injective : Function.Injective swapCoords := isometry_swapCoords.injective

@[simp] theorem dist_swapCoords (P Q : Plane) : dist (swapCoords P) (swapCoords Q) = dist P Q :=
  isometry_swapCoords.dist_eq P Q

@[simp] theorem norm_swapCoords (P : Plane) : ‖swapCoords P‖ = ‖P‖ := by
  simpa using dist_swapCoords P 0

/-! ### Section 2: Diameter Segments and Weakly Convex Polygons -/

/-- A pair `(A, B)` of points in `P ⊆ Plane` is a diameter of `P` if `A, B ∈ P` and every pair of
points in `P` has distance at most `dist A B`. -/
def IsDiameter (P : Set Plane) (A B : Plane) : Prop :=
  A ∈ P ∧ B ∈ P ∧ ∀ X ∈ P, ∀ Y ∈ P, dist X Y ≤ dist A B

theorem isDiameter_def (P : Set Plane) (A B : Plane) :
    IsDiameter P A B = (A ∈ P ∧ B ∈ P ∧ ∀ X ∈ P, ∀ Y ∈ P, dist X Y ≤ dist A B) := by rfl

@[simp] theorem isDiameter_iff {P : Set Plane} {A B : Plane} :
    IsDiameter P A B ↔ A ∈ P ∧ B ∈ P ∧ ∀ X ∈ P, ∀ Y ∈ P, dist X Y ≤ dist A B := by rfl

/-- Symmetry of diameter endpoints. -/
theorem IsDiameter.symm {P : Set Plane} {A B : Plane} (h : IsDiameter P A B) : IsDiameter P B A :=
  ⟨h.2.1, h.1, fun X hX Y hY ↦ by rw [dist_comm B A]; exact h.2.2 X hX Y hY⟩

/-- Any two diameters of the same point set have equal length. -/
theorem IsDiameter.dist_eq {P : Set Plane} {A B C D : Plane}
    (hAB : IsDiameter P A B) (hCD : IsDiameter P C D) : dist A B = dist C D :=
  le_antisymm (hCD.2.2 A hAB.1 B hAB.2.1) (hAB.2.2 C hCD.1 D hCD.2.1)

/-- Endpoints of a diameter are distinct whenever `P` contains two distinct points. -/
theorem IsDiameter.ne_of_exists_ne {P : Set Plane} {A B X Y : Plane}
    (h : IsDiameter P A B) (hX : X ∈ P) (hY : Y ∈ P) (hne : X ≠ Y) : A ≠ B := by
  intro hab
  linarith [dist_pos.mpr hne, show dist X Y ≤ 0 by simpa [hab] using h.2.2 X hX Y hY]

/-- Every finite nonempty planar point set admits a diameter pair. -/
theorem exists_isDiameter_of_finite {P : Set Plane} (hP : P.Finite) (hne : P.Nonempty) :
    ∃ A B : Plane, IsDiameter P A B := by
  let S := hP.toFinset ×ˢ hP.toFinset
  have hS : S.Nonempty := let ⟨x, hx⟩ := hne
    ⟨(x, x), Finset.mem_product.mpr ⟨hP.mem_toFinset.mpr hx, hP.mem_toFinset.mpr hx⟩⟩
  obtain ⟨⟨A, B⟩, hmem, hmax⟩ := Finset.exists_max_image S (fun p ↦ dist p.1 p.2) hS
  rcases Finset.mem_product.mp hmem with ⟨hA, hB⟩
  exact ⟨A, B, hP.mem_toFinset.mp hA, hP.mem_toFinset.mp hB, fun X hX Y hY ↦
    hmax (X, Y) (Finset.mem_product.mpr ⟨hP.mem_toFinset.mpr hX, hP.mem_toFinset.mpr hY⟩)⟩

private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    ⟪v, u⟫_ℝ ^ 2 + (EuclideanGeometry.stdPlaneOrientation.areaForm u v) ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← pt_eta u, ← pt_eta v]; simp only [inner_pt, areaForm_pt, norm_pt_sq]; ring

private lemma eq_smul_of_areaForm_eq_zero {u v : Plane} (hu : ‖u‖ ^ 2 ≠ 0)
    (hω : EuclideanGeometry.stdPlaneOrientation.areaForm u v = 0) :
    v = (⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u := by
  rw [← pt_eta u] at hu hω ⊢; rw [← pt_eta v] at hω ⊢
  simp only [areaForm_pt, inner_pt, norm_pt_sq, pt_smul, pt_ext_iff] at hu hω ⊢
  have h0 := congrArg (u 1 * ·) hω
  have h1 := congrArg (u 0 * ·) hω
  constructor <;> { field_simp [hu]; linarith }

private lemma diam_endpoint_proj_bounds {A B X : Plane}
    (hAX : dist A X ≤ dist A B) (hBX : dist B X ≤ dist A B) :
    let u := B - A; let S := ‖u‖ ^ 2
    let x := ⟪X - A, u⟫_ℝ; let y := EuclideanGeometry.stdPlaneOrientation.areaForm u (X - A)
    x ^ 2 + y ^ 2 ≤ S ^ 2 ∧ (x - S) ^ 2 + y ^ 2 ≤ S ^ 2 ∧ 0 ≤ x ∧ x ≤ S := by
  intro u S x y
  have hdAB : dist A B ^ 2 = S := by rw [dist_comm, dist_eq_norm]
  have h1 : x ^ 2 + y ^ 2 ≤ S ^ 2 := by
    rw [inner_sq_add_areaForm_sq]
    have hle : ‖X - A‖ ^ 2 ≤ S := by
      rw [← dist_eq_norm, dist_comm, ← hdAB]; exact pow_le_pow_left₀ dist_nonneg hAX 2
    nlinarith [sq_nonneg ‖u‖]
  have h2 : (x - S) ^ 2 + y ^ 2 ≤ S ^ 2 := by
    have hsub : X - B = (X - A) - u := (sub_sub_sub_cancel_right X B A).symm
    have hinner : ⟪X - B, u⟫_ℝ = x - S := by
      rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq]
    have harea : EuclideanGeometry.stdPlaneOrientation.areaForm u (X - B) = y := by
      rw [hsub, map_sub, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, sub_zero]
    rw [← hinner, ← harea, inner_sq_add_areaForm_sq]
    have hle : ‖X - B‖ ^ 2 ≤ S := by
      rw [← dist_eq_norm, dist_comm, ← hdAB]; exact pow_le_pow_left₀ dist_nonneg hBX 2
    nlinarith [sq_nonneg ‖u‖]
  exact ⟨h1, h2, by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩

private lemma diam_areaForm_mul_nonpos {A B C D : Plane} (hAB : A ≠ B)
    (hCD : dist C D = dist A B) (hAC : dist A C ≤ dist A B) (hBC : dist B C ≤ dist A B)
    (hAD : dist A D ≤ dist A B) (hBD : dist B D ≤ dist A B) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (C - A) *
      EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (D - A) ≤ 0 := by
  set u := B - A; set S := ‖u‖ ^ 2
  have hS_pos : 0 < S := sq_pos_of_pos (norm_sub_pos_iff.mpr hAB.symm)
  rcases diam_endpoint_proj_bounds hAC hBC with ⟨hCA_sq, hCB_sq, hxC0, hxCS⟩
  rcases diam_endpoint_proj_bounds hAD hBD with ⟨hDA_sq, hDB_sq, hxD0, hxDS⟩
  set xC := ⟪C - A, u⟫_ℝ; set yC := EuclideanGeometry.stdPlaneOrientation.areaForm u (C - A)
  set xD := ⟪D - A, u⟫_ℝ; set yD := EuclideanGeometry.stdPlaneOrientation.areaForm u (D - A)
  have hCD_sq : (xD - xC) ^ 2 + (yD - yC) ^ 2 = S ^ 2 := by
    have hsub : D - C = (D - A) - (C - A) := (sub_sub_sub_cancel_right D C A).symm
    have hinner : ⟪D - C, u⟫_ℝ = xD - xC := by rw [hsub, inner_sub_left]
    have harea : EuclideanGeometry.stdPlaneOrientation.areaForm u (D - C) = yD - yC := by
      rw [hsub, map_sub]
    have hdDC : ‖D - C‖ ^ 2 = S := by
      rw [← dist_eq_norm, dist_comm, hCD, dist_comm, dist_eq_norm]
    rw [← hinner, ← harea, inner_sq_add_areaForm_sq, hdDC]
    dsimp only [S]; ring
  by_contra hpos; push Not at hpos
  rcases le_total (yD ^ 2) (yC ^ 2) with hyle | hyle
  · have hprod : 0 ≤ yD ^ 2 * (yC ^ 2 - yD ^ 2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hyle)
    have hy_lt : (yD - yC) ^ 2 < yC ^ 2 := by nlinarith
    rcases le_total (2 * xC) S with hx2 | hx2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hxDS) (show 0 ≤ S + xD - 2 * xC by linarith)]
    · nlinarith [mul_nonneg hxD0 (show 0 ≤ 2 * xC - xD by linarith)]
  · have hprod : 0 ≤ yC ^ 2 * (yD ^ 2 - yC ^ 2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hyle)
    have hy_lt : (yD - yC) ^ 2 < yD ^ 2 := by nlinarith
    rcases le_total (2 * xD) S with hx2 | hx2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hxCS) (show 0 ≤ S + xC - 2 * xD by linarith)]
    · nlinarith [mul_nonneg hxC0 (show 0 ≤ 2 * xD - xC by linarith)]

/-- Any two diameter segments of a planar point set intersect. -/
theorem IsDiameter.segments_inter_nonempty {P : Set Plane} {A B C D : Plane}
    (hAB : IsDiameter P A B) (hCD : IsDiameter P C D) :
    (segment ℝ A B ∩ segment ℝ C D).Nonempty := by
  have hd_eq : dist C D = dist A B := (hAB.dist_eq hCD).symm
  by_cases hEq : A = B
  · have hAC : A = C := dist_le_zero.mp (by simpa [hEq] using hAB.2.2 A hAB.1 C hCD.1)
    exact ⟨A, left_mem_segment ℝ A B, hAC ▸ left_mem_segment ℝ C D⟩
  · have hCD_ne : C ≠ D := fun h' ↦ hEq (dist_eq_zero.mp (by simpa [h'] using hd_eq.symm))
    have hce := diam_areaForm_mul_nonpos hEq hd_eq (hAB.2.2 A hAB.1 C hCD.1)
      (hAB.2.2 B hAB.2.1 C hCD.1) (hAB.2.2 A hAB.1 D hCD.2.1) (hAB.2.2 B hAB.2.1 D hCD.2.1)
    have hab := diam_areaForm_mul_nonpos hCD_ne hd_eq.symm (hCD.2.2 C hCD.1 A hAB.1)
      (hCD.2.2 D hCD.2.1 A hAB.1) (hCD.2.2 C hCD.1 B hAB.2.1) (hCD.2.2 D hCD.2.1 B hAB.2.1)
    set c := EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (C - A)
    set e := EuclideanGeometry.stdPlaneOrientation.areaForm (B - A) (D - A)
    set a := EuclideanGeometry.stdPlaneOrientation.areaForm (D - C) (A - C)
    set b := EuclideanGeometry.stdPlaneOrientation.areaForm (D - C) (B - C)
    by_cases hpar : c = e
    · have hc0 : c = 0 := by nlinarith [hce, hpar]
      have hS_pos : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hEq))
      rcases diam_endpoint_proj_bounds (hAB.2.2 A hAB.1 C hCD.1) (hAB.2.2 B hAB.2.1 C hCD.1) with
        ⟨_, _, hx0, hxS⟩
      set s := ⟪C - A, B - A⟫_ℝ / ‖B - A‖ ^ 2
      have hs0 : 0 ≤ s := div_nonneg hx0 hS_pos.le
      have hs1 : s ≤ 1 := (div_le_one hS_pos).mpr hxS
      have hC_eq : (1 - s) • A + s • B = C := by
        rw [show (1 - s) • A + s • B = A + s • (B - A) by module,
          ← eq_smul_of_areaForm_eq_zero hS_pos.ne' hc0, add_sub_cancel]
      exact ⟨C, ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, hC_eq⟩,
        left_mem_segment ℝ C D⟩
    · have hsub_ce : c - e ≠ 0 := sub_ne_zero.mpr hpar
      have hab_eq : a - b = -(c - e) := by
        simp only [a, b, c, e]; rw [← pt_eta A, ← pt_eta B, ← pt_eta C, ← pt_eta D]
        simp only [pt_sub, areaForm_pt]; ring
      have hsub_ab : a - b ≠ 0 := by rw [hab_eq]; exact neg_ne_zero.mpr hsub_ce
      set s := a / (a - b); set t := c / (c - e)
      have hs_prod : 0 ≤ s * (1 - s) := by
        have h : s * (1 - s) = -(a * b) / (a - b) ^ 2 := by dsimp only [s]; field_simp; ring
        rw [h]; exact div_nonneg (by linarith) (sq_nonneg _)
      have ht_prod : 0 ≤ t * (1 - t) := by
        have h : t * (1 - t) = -(c * e) / (c - e) ^ 2 := by dsimp only [t]; field_simp; ring
        rw [h]; exact div_nonneg (by linarith) (sq_nonneg _)
      have hinter : (1 - s) • A + s • B = (1 - t) • C + t • D := by
        simp only [s, t, a, b, c, e] at hsub_ab hsub_ce ⊢
        rw [← pt_eta A, ← pt_eta B, ← pt_eta C, ← pt_eta D] at hsub_ab hsub_ce ⊢
        simp only [pt_sub, pt_smul, pt_add, areaForm_pt, pt_ext_iff] at hsub_ab hsub_ce ⊢
        constructor <;> { field_simp [hsub_ab, hsub_ce]; ring }
      exact ⟨(1 - s) • A + s • B,
        ⟨1 - s, s, sub_nonneg.mpr (by nlinarith), by nlinarith, sub_add_cancel 1 s, rfl⟩,
        ⟨1 - t, t, sub_nonneg.mpr (by nlinarith), by nlinarith, sub_add_cancel 1 t, hinter.symm⟩⟩

/-- A planar `n`-gon is weakly convex (allowing collinear consecutive vertices) if its vertex map
is injective and it is weakly positively convex under either planar orientation. -/
def IsWeaklyConvexPolygon {n : ℕ} (poly : Polygon Plane n) : Prop :=
  Function.Injective poly ∧
    (poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
      poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation))

theorem isWeaklyConvexPolygon_def {n : ℕ} (poly : Polygon Plane n) :
    IsWeaklyConvexPolygon poly =
      (Function.Injective poly ∧
        (poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
          poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation))) := by rfl

@[simp] theorem isWeaklyConvexPolygon_iff {n : ℕ} {poly : Polygon Plane n} :
    IsWeaklyConvexPolygon poly ↔
      Function.Injective poly ∧
        (poly.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
          poly.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation)) := by rfl

/-- Every weakly convex polygon has nondegenerate edges. -/
theorem IsWeaklyConvexPolygon.hasNondegenerateEdges {n : ℕ} {poly : Polygon Plane n}
    (h : IsWeaklyConvexPolygon poly) : poly.HasNondegenerateEdges :=
  h.2.elim (fun hp ↦ hp.hasNondegenerateEdges) (fun hn ↦ hn.hasNondegenerateEdges)

/-- Reversing vertex order preserves `IsWeaklyConvexPolygon`. -/
theorem IsWeaklyConvexPolygon.reverse {n : ℕ} {poly : Polygon Plane n}
    (h : IsWeaklyConvexPolygon poly) : IsWeaklyConvexPolygon poly.reverse := by
  refine ⟨fun i j hij ↦ neg_injective (h.1 (by simpa only [Polygon.reverse_apply] using hij)), ?_⟩
  rcases h.2 with hpos | hneg
  · exact Or.inr ((poly.isWeaklyPosConvex_reverse_neg_orientation_iff _).mpr hpos)
  · exact Or.inl (by simpa using (poly.isWeaklyPosConvex_reverse_neg_orientation_iff
      (-EuclideanGeometry.stdPlaneOrientation)).mpr hneg)

/-! ### Section 3: Lattice Grid and Origin-Shift Triangle Reduction -/

/-- Embedding `ℤ × ℤ → Plane` of integer lattice coordinates. -/
noncomputable def latticePt (z : ℤ × ℤ) : Plane := pt (z.1 : ℝ) (z.2 : ℝ)

theorem latticePt_def (z : ℤ × ℤ) : latticePt z = pt (z.1 : ℝ) (z.2 : ℝ) := by rfl

@[simp] theorem latticePt_apply_zero (z : ℤ × ℤ) : latticePt z 0 = (z.1 : ℝ) := by
  simp [latticePt]

@[simp] theorem latticePt_apply_one (z : ℤ × ℤ) : latticePt z 1 = (z.2 : ℝ) := by simp [latticePt]

@[simp] theorem latticePt_zero : latticePt 0 = 0 := by simp [latticePt]

/-- `latticePt` is injective. -/
theorem latticePt_injective : Function.Injective latticePt := fun z w h ↦ by
  rw [latticePt_def, latticePt_def, pt_ext_iff] at h
  exact Prod.ext (Int.cast_injective h.1) (Int.cast_injective h.2)

@[simp] theorem latticePt_inj {z w : ℤ × ℤ} : latticePt z = latticePt w ↔ z = w :=
  latticePt_injective.eq_iff

@[simp] theorem latticePt_add (z w : ℤ × ℤ) : latticePt (z + w) = latticePt z + latticePt w := by
  simp [latticePt]

@[simp] theorem latticePt_sub (z w : ℤ × ℤ) : latticePt (z - w) = latticePt z - latticePt w := by
  simp [latticePt]

@[simp] theorem latticePt_neg (z : ℤ × ℤ) : latticePt (-z) = -latticePt z := by simp [latticePt]

@[simp] theorem swapCoords_latticePt (z : ℤ × ℤ) : swapCoords (latticePt z) = latticePt z.swap :=
  by simp [latticePt]

/-- A point `P : Plane` is an integer lattice point if `P = latticePt z` for some `z : ℤ × ℤ`. -/
def IsLatticePoint (P : Plane) : Prop := ∃ z : ℤ × ℤ, P = latticePt z

theorem isLatticePoint_def (P : Plane) : IsLatticePoint P = ∃ z : ℤ × ℤ, P = latticePt z := by rfl

theorem isLatticePoint_iff {P : Plane} :
    IsLatticePoint P ↔ ∃ z : ℤ × ℤ, P = latticePt z := by rfl

@[simp] theorem isLatticePoint_latticePt (z : ℤ × ℤ) : IsLatticePoint (latticePt z) := ⟨z, rfl⟩

@[simp] theorem isLatticePoint_pt_intCast (a b : ℤ) : IsLatticePoint (pt (a : ℝ) (b : ℝ)) :=
  ⟨(a, b), rfl⟩

@[simp] theorem isLatticePoint_zero : IsLatticePoint 0 := ⟨0, latticePt_zero.symm⟩

/-- Integer lattice points are closed under addition. -/
theorem IsLatticePoint.add {P Q : Plane} (hP : IsLatticePoint P) (hQ : IsLatticePoint Q) :
    IsLatticePoint (P + Q) := by
  rcases hP with ⟨z, rfl⟩; rcases hQ with ⟨w, rfl⟩; exact ⟨z + w, (latticePt_add z w).symm⟩

/-- Integer lattice points are closed under subtraction. -/
theorem IsLatticePoint.sub {P Q : Plane} (hP : IsLatticePoint P) (hQ : IsLatticePoint Q) :
    IsLatticePoint (P - Q) := by
  rcases hP with ⟨z, rfl⟩; rcases hQ with ⟨w, rfl⟩; exact ⟨z - w, (latticePt_sub z w).symm⟩

/-- Integer lattice points are closed under negation. -/
theorem IsLatticePoint.neg {P : Plane} (hP : IsLatticePoint P) : IsLatticePoint (-P) := by
  rcases hP with ⟨z, rfl⟩; exact ⟨-z, (latticePt_neg z).symm⟩

/-- Integer lattice points are closed under `swapCoords`. -/
theorem IsLatticePoint.swapCoords {P : Plane} (hP : IsLatticePoint P) :
    IsLatticePoint (swapCoords P) := by rcases hP with ⟨z, rfl⟩; exact ⟨z.swap, by simp⟩

/-- Integer coordinate box `{0, …, N - 1} × {0, …, N - 1}` in `ℤ × ℤ`. -/
def gridIntFinset (N : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N

theorem gridIntFinset_def (N : ℕ) :
    gridIntFinset N = Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N := by rfl

@[simp] theorem mem_gridIntFinset_iff {N : ℕ} {z : ℤ × ℤ} :
    z ∈ gridIntFinset N ↔ 0 ≤ z.1 ∧ z.1 < N ∧ 0 ≤ z.2 ∧ z.2 < N := by
  simp [gridIntFinset, and_assoc]

@[simp] theorem card_gridIntFinset (N : ℕ) : (gridIntFinset N).card = N ^ 2 := by
  simp [gridIntFinset, sq]

/-- Finite `[N] × [N]` planar square grid as a `Finset Plane`. -/
noncomputable def gridPoints (N : ℕ) : Finset Plane := (gridIntFinset N).image latticePt

theorem gridPoints_def (N : ℕ) : gridPoints N = (gridIntFinset N).image latticePt := by rfl

@[simp] theorem card_gridPoints (N : ℕ) : (gridPoints N).card = N ^ 2 := by
  rw [gridPoints_def, Finset.card_image_of_injective _ latticePt_injective, card_gridIntFinset]

@[simp] theorem mem_gridPoints_iff {N : ℕ} {P : Plane} :
    P ∈ gridPoints N ↔
      ∃ a b : ℤ, 0 ≤ a ∧ a < N ∧ 0 ≤ b ∧ b < N ∧ P = pt (a : ℝ) (b : ℝ) := by
  rw [gridPoints_def, Finset.mem_image]
  exact ⟨fun ⟨⟨a, b⟩, h, hP⟩ ↦ ⟨a, b, (mem_gridIntFinset_iff.mp h).1,
    (mem_gridIntFinset_iff.mp h).2.1, (mem_gridIntFinset_iff.mp h).2.2.1,
    (mem_gridIntFinset_iff.mp h).2.2.2, hP.symm⟩,
    fun ⟨a, b, h1, h2, h3, h4, hP⟩ ↦
      ⟨(a, b), mem_gridIntFinset_iff.mpr ⟨h1, h2, h3, h4⟩, hP.symm⟩⟩

/-- Every point of `gridPoints N` is a lattice point. -/
theorem isLatticePoint_of_mem_gridPoints {N : ℕ} {P : Plane} (hP : P ∈ gridPoints N) :
    IsLatticePoint P := by
  rcases mem_gridPoints_iff.mp hP with ⟨a, b, _, _, _, _, rfl⟩
  exact isLatticePoint_pt_intCast a b

/-- Underlying planar set of the `[N] × [N]` square grid. -/
noncomputable def gridSet (N : ℕ) : Set Plane := (gridPoints N : Set Plane)

theorem gridSet_def (N : ℕ) : gridSet N = (gridPoints N : Set Plane) := by rfl

@[simp] theorem mem_gridSet_iff {N : ℕ} {P : Plane} :
    P ∈ gridSet N ↔ ∃ a b : ℤ, 0 ≤ a ∧ a < N ∧ 0 ≤ b ∧ b < N ∧ P = pt (a : ℝ) (b : ℝ) := by
  rw [gridSet_def, Finset.mem_coe, mem_gridPoints_iff]

/-- Finiteness of `gridSet N`. -/
theorem finite_gridSet (N : ℕ) : (gridSet N).Finite := (gridPoints N).finite_toSet

@[simp] theorem ncard_gridSet (N : ℕ) : (gridSet N).ncard = N ^ 2 := by
  rw [gridSet_def, Set.ncard_coe_finset, card_gridPoints]

/-- Non-origin points of the `[N] × [N]` square grid. -/
noncomputable def gridNonOriginPoints (N : ℕ) : Finset Plane := (gridPoints N).erase 0

theorem gridNonOriginPoints_def (N : ℕ) : gridNonOriginPoints N = (gridPoints N).erase 0 := by rfl

@[simp] theorem mem_gridNonOriginPoints_iff {N : ℕ} {P : Plane} :
    P ∈ gridNonOriginPoints N ↔ P ≠ 0 ∧ P ∈ gridPoints N := Finset.mem_erase

@[simp] theorem card_gridNonOriginPoints (N : ℕ) : (gridNonOriginPoints N).card = N ^ 2 - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : gridPoints 0 = ∅ := by
      ext P; simp only [mem_gridPoints_iff, Finset.notMem_empty, iff_false]
      rintro ⟨a, b, ha0, haN, _⟩; omega
    simp [gridNonOriginPoints_def, hemp]
  · have h0 : (0 : Plane) ∈ gridPoints N := mem_gridPoints_iff.mpr
      ⟨0, 0, le_rfl, by exact_mod_cast hN, le_rfl, by exact_mod_cast hN, by simp⟩
    rw [gridNonOriginPoints_def, Finset.card_erase_of_mem h0, card_gridPoints]

/-- Exact identification `EuclideanGeometry.squareLatticePatch n = gridSet ⌈Real.sqrt n⌉₊`. -/
theorem squareLatticePatch_eq_gridSet (n : ℕ) :
    EuclideanGeometry.squareLatticePatch n = gridSet ⌈Real.sqrt n⌉₊ := by
  ext P; rw [EuclideanGeometry.mem_squareLatticePatch_iff, mem_gridSet_iff]
  refine ⟨fun ⟨u, v, hu0, hun, hv0, hvn, hP⟩ ↦ ?_, fun ⟨u, v, hu0, hun, hv0, hvn, hP⟩ ↦ ?_⟩
  · lift u to ℕ using hu0; lift v to ℕ using hv0
    refine ⟨u, v, by omega, by exact_mod_cast Nat.lt_ceil.mpr (by simpa using hun),
      by omega, by exact_mod_cast Nat.lt_ceil.mpr (by simpa using hvn), ?_⟩
    subst hP; ext i; fin_cases i <;> simp
  · lift u to ℕ using hu0; lift v to ℕ using hv0
    refine ⟨u, v, by omega, by simpa using Nat.lt_ceil.mp (by exact_mod_cast hun),
      by omega, by simpa using Nat.lt_ceil.mp (by exact_mod_cast hvn), ?_⟩
    subst hP; ext i; fin_cases i <;> simp

/-- Specialization `EuclideanGeometry.squareLatticePatch (N ^ 2) = gridSet N`. -/
theorem squareLatticePatch_sq_eq_gridSet (N : ℕ) :
    EuclideanGeometry.squareLatticePatch (N ^ 2) = gridSet N := by
  rw [squareLatticePatch_eq_gridSet, show Real.sqrt ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg N)], Nat.ceil_natCast]

/-- All 3-element subsets of `gridPoints N` that contain the origin `0`. -/
noncomputable def originGridTriangles (N : ℕ) : Finset (Finset Plane) :=
  ((gridPoints N).powersetCard 3).filter fun T ↦ (0 : Plane) ∈ T

theorem originGridTriangles_def (N : ℕ) :
    originGridTriangles N = ((gridPoints N).powersetCard 3).filter fun T ↦ (0 : Plane) ∈ T := by
  rfl

@[simp] theorem mem_originGridTriangles_iff {N : ℕ} {T : Finset Plane} :
    T ∈ originGridTriangles N ↔ (T : Set Plane) ⊆ gridSet N ∧ (0 : Plane) ∈ T ∧ T.card = 3 := by
  rw [originGridTriangles_def, Finset.mem_filter, Finset.mem_powersetCard, gridSet_def,
    Finset.coe_subset]; tauto

/-- Parameterization of `originGridTriangles N` by unordered pairs in `gridNonOriginPoints N`. -/
theorem originGridTriangles_eq_image_powersetCard (N : ℕ) :
    originGridTriangles N = ((gridNonOriginPoints N).powersetCard 2).image (insert 0) := by
  ext T; simp only [mem_originGridTriangles_iff, Finset.mem_image, Finset.mem_powersetCard,
    gridSet_def, Finset.coe_subset]
  refine ⟨fun ⟨hsub, h0, hcard⟩ ↦ ⟨T.erase 0, ⟨fun x hx ↦ mem_gridNonOriginPoints_iff.mpr
    ⟨(Finset.mem_erase.mp hx).1, hsub (Finset.mem_erase.mp hx).2⟩, by
    rw [Finset.card_erase_of_mem h0, hcard]⟩, Finset.insert_erase h0⟩, ?_⟩
  rintro ⟨S, ⟨hS_sub, hS_card⟩, rfl⟩
  have h0S : (0 : Plane) ∉ S := fun h0 ↦ (mem_gridNonOriginPoints_iff.mp (hS_sub h0)).1 rfl
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases mem_gridPoints_iff.mp (mem_gridNonOriginPoints_iff.mp (hS_sub hx)).2 with
    ⟨a, b, ha0, haN, _⟩
  have h0_mem : (0 : Plane) ∈ gridPoints N := mem_gridPoints_iff.mpr
    ⟨0, 0, le_rfl, lt_of_le_of_lt ha0 haN, le_rfl, lt_of_le_of_lt ha0 haN, by simp⟩
  exact ⟨Finset.insert_subset h0_mem fun y hy ↦ (mem_gridNonOriginPoints_iff.mp (hS_sub hy)).2,
    Finset.mem_insert_self 0 S, by rw [Finset.card_insert_of_notMem h0S, hS_card]⟩

/-- Exact cardinality `(originGridTriangles N).card = (N ^ 2 - 1).choose 2`. -/
theorem card_originGridTriangles (N : ℕ) :
    (originGridTriangles N).card = (N ^ 2 - 1).choose 2 := by
  rw [originGridTriangles_eq_image_powersetCard, Finset.card_image_of_injOn,
    Finset.card_powersetCard, card_gridNonOriginPoints]
  intro S₁ hS₁ S₂ hS₂ hEq
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
  have h0₁ : (0 : Plane) ∉ S₁ := fun h ↦ (mem_gridNonOriginPoints_iff.mp (hS₁.1 h)).1 rfl
  have h0₂ : (0 : Plane) ∉ S₂ := fun h ↦ (mem_gridNonOriginPoints_iff.mp (hS₂.1 h)).1 rfl
  simpa [Finset.erase_insert h0₁, Finset.erase_insert h0₂] using
    congrArg (fun T : Finset Plane ↦ T.erase 0) hEq

private lemma exists_corner_of_three (a₁ a₂ b₁ b₂ c₁ c₂ : ℤ) :
    let x₀ := min a₁ (min b₁ c₁); let x₁ := max a₁ (max b₁ c₁)
    let y₀ := min a₂ (min b₂ c₂); let y₁ := max a₂ (max b₂ c₂)
    ((a₁ = x₀ ∨ a₁ = x₁) ∧ (a₂ = y₀ ∨ a₂ = y₁)) ∨
    ((b₁ = x₀ ∨ b₁ = x₁) ∧ (b₂ = y₀ ∨ b₂ = y₁)) ∨
    ((c₁ = x₀ ∨ c₁ = x₁) ∧ (c₂ = y₀ ∨ c₂ = y₁)) := by dsimp only; omega

/-- **Origin-shift lemma**: every 3-point subset `T ⊆ gridSet N` is congruent to some
origin-anchored grid triangle `T₀ ∈ originGridTriangles N`. -/
theorem exists_originGridTriangle_areCongruent {N : ℕ} {T : Set Plane}
    (hT : T ⊆ gridSet N) (hcard : T.ncard = 3) :
    ∃ T₀ ∈ originGridTriangles N, T.AreCongruent (T₀ : Set Plane) := by
  have hfin : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let S := hfin.toFinset
  have hS_coe : (S : Set Plane) = T := hfin.coe_toFinset
  obtain ⟨A, B, C, _, _, _, hS_eq⟩ :=
    Finset.card_eq_three.mp (show S.card = 3 by rw [← Set.ncard_coe_finset, hS_coe, hcard])
  have hA : A ∈ gridSet N := hT (by rw [← hS_coe, hS_eq]; simp)
  have hB : B ∈ gridSet N := hT (by rw [← hS_coe, hS_eq]; simp)
  have hC : C ∈ gridSet N := hT (by rw [← hS_coe, hS_eq]; simp)
  rcases mem_gridSet_iff.mp hA with ⟨a₁, a₂, ha₁0, ha₁N, ha₂0, ha₂N, rfl⟩
  rcases mem_gridSet_iff.mp hB with ⟨b₁, b₂, hb₁0, hb₁N, hb₂0, hb₂N, rfl⟩
  rcases mem_gridSet_iff.mp hC with ⟨c₁, c₂, hc₁0, hc₁N, hc₂0, hc₂N, rfl⟩
  set x₀ := min a₁ (min b₁ c₁); set x₁ := max a₁ (max b₁ c₁)
  set y₀ := min a₂ (min b₂ c₂); set y₁ := max a₂ (max b₂ c₂)
  have hcorner : ∃ p ∈ ({(a₁, a₂), (b₁, b₂), (c₁, c₂)} : Finset (ℤ × ℤ)),
      (p.1 = x₀ ∨ p.1 = x₁) ∧ (p.2 = y₀ ∨ p.2 = y₁) := by
    rcases exists_corner_of_three a₁ a₂ b₁ b₂ c₁ c₂ with hA' | hB' | hC'
    · exact ⟨(a₁, a₂), by simp, hA'⟩
    · exact ⟨(b₁, b₂), by simp, hB'⟩
    · exact ⟨(c₁, c₂), by simp, hC'⟩
  rcases hcorner with ⟨⟨p₁, p₂⟩, hp_mem, hp₁, hp₂⟩
  dsimp only at hp₁ hp₂
  let fx : ℝ → ℝ := if p₁ = x₀ then fun x ↦ x - (x₀ : ℝ) else fun x ↦ (x₁ : ℝ) - x
  let fy : ℝ → ℝ := if p₂ = y₀ then fun y ↦ y - (y₀ : ℝ) else fun y ↦ (y₁ : ℝ) - y
  let f : Plane → Plane := fun P ↦ pt (fx (P 0)) (fy (P 1))
  have hf_iso : Isometry f := Isometry.of_dist_eq fun P Q ↦ by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pt_eta P, ← pt_eta Q]
    simp only [f, pt_apply_zero, pt_apply_one, dist_pt_sq, fx, fy]; split_ifs <;> ring
  have hf_img_mem : ∀ u v : ℤ, x₀ ≤ u → u ≤ x₁ → y₀ ≤ v → v ≤ y₁ →
      f (pt (u : ℝ) (v : ℝ)) ∈ gridPoints N := by
    intro u v hu₀ hu₁ hv₀ hv₁
    have hx₀0 : 0 ≤ x₀ := by simp only [x₀]; omega
    have hx₁N : x₁ < N := by simp only [x₁]; omega
    have hy₀0 : 0 ≤ y₀ := by simp only [y₀]; omega
    have hy₁N : y₁ < N := by simp only [y₁]; omega
    let u' : ℤ := if p₁ = x₀ then u - x₀ else x₁ - u
    let v' : ℤ := if p₂ = y₀ then v - y₀ else y₁ - v
    refine mem_gridPoints_iff.mpr ⟨u', v', by simp only [u']; split_ifs <;> omega,
      by simp only [u']; split_ifs <;> omega, by simp only [v']; split_ifs <;> omega,
      by simp only [v']; split_ifs <;> omega, ?_⟩
    simp only [f, fx, fy, u', v', pt_apply_zero, pt_apply_one]
    congr 1 <;> { split_ifs <;> push_cast <;> ring }
  refine ⟨S.image f, mem_originGridTriangles_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Q hQ
    rw [Finset.mem_coe, Finset.mem_image, hS_eq] at hQ; rcases hQ with ⟨R, hR, rfl⟩
    rw [gridSet_def, Finset.mem_coe]; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl <;>
      exact hf_img_mem _ _ (by simp only [x₀]; omega) (by simp only [x₁]; omega)
        (by simp only [y₀]; omega) (by simp only [y₁]; omega)
  · refine Finset.mem_image.mpr ⟨pt (p₁ : ℝ) (p₂ : ℝ), ?_, ?_⟩
    · rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp_mem ⊢
      rcases hp_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hfx0 : fx (p₁ : ℝ) = 0 := by
        simp only [fx]; split_ifs with h1; · simp [h1]
        rcases hp₁ with rfl | rfl; · exact absurd rfl h1
        simp
      have hfy0 : fy (p₂ : ℝ) = 0 := by
        simp only [fy]; split_ifs with h2; · simp [h2]
        rcases hp₂ with rfl | rfl; · exact absurd rfl h2
        simp
      simp [f, hfx0, hfy0]
  · rw [Finset.card_image_of_injective _ hf_iso.injective, ← Set.ncard_coe_finset, hS_coe, hcard]
  · rw [Finset.coe_image, hS_coe]; exact Set.AreCongruent.of_isometry hf_iso hf_iso.injective

/-- Congruence setoid on `originGridTriangles N`. -/
def originGridTriangleSetoid (N : ℕ) : Setoid (originGridTriangles N) where
  r T₁ T₂ := Set.AreCongruent (T₁.1 : Set Plane) (T₂.1 : Set Plane)
  iseqv := ⟨fun _ ↦ Set.AreCongruent.refl _, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem originGridTriangleSetoid_rel {N : ℕ} (T₁ T₂ : originGridTriangles N) :
    (originGridTriangleSetoid N).r T₁ T₂ ↔
      Set.AreCongruent (T₁.1 : Set Plane) (T₂.1 : Set Plane) := by rfl

/-- `(gridSet N).distinctTriangleNatCard` equals the number of congruence classes on
`originGridTriangles N`. -/
theorem distinctTriangleNatCard_gridSet_eq (N : ℕ) :
    (gridSet N).distinctTriangleNatCard = Nat.card (Quotient (originGridTriangleSetoid N)) := by
  rw [Set.distinctTriangleNatCard_def]
  let φ : originGridTriangles N → Set.PointTriple (gridSet N) := fun T ↦
    ⟨(T.1 : Set Plane), (mem_originGridTriangles_iff.mp T.2).1, by
      rw [Set.ncard_coe_finset]; exact (mem_originGridTriangles_iff.mp T.2).2.2⟩
  let Φ : Quotient (originGridTriangleSetoid N) →
      Quotient (Set.distinctTriangleSetoid (gridSet N)) :=
    Quotient.lift (fun T ↦ Quotient.mk _ (φ T)) fun T₁ T₂ h ↦
      Quotient.sound ((Set.distinctTriangleSetoid_rel _ _).mpr h)
  refine (Nat.card_congr (Equiv.ofBijective Φ ⟨?_, ?_⟩)).symm
  · rintro ⟨T₁⟩ ⟨T₂⟩ hEq
    exact Quotient.sound ((Set.distinctTriangleSetoid_rel _ _).mp (Quotient.exact hEq))
  · rintro ⟨⟨T, hT_sub, hT_card⟩⟩
    obtain ⟨T₀, hT₀, hcong⟩ := exists_originGridTriangle_areCongruent hT_sub hT_card
    exact ⟨Quotient.mk _ ⟨T₀, hT₀⟩,
      Quotient.sound ((Set.distinctTriangleSetoid_rel _ _).mpr hcong.symm)⟩

/-- Finset of congruence equivalence classes partitioning `originGridTriangles N`. -/
noncomputable def originCongruencyClasses (N : ℕ) : Finset (Finset (Finset Plane)) :=
  (originGridTriangles N).image fun T : Finset Plane ↦
    (originGridTriangles N).filter fun T' : Finset Plane ↦
      Set.AreCongruent (T' : Set Plane) (T : Set Plane)

theorem originCongruencyClasses_def (N : ℕ) :
    originCongruencyClasses N = (originGridTriangles N).image fun T : Finset Plane ↦
      (originGridTriangles N).filter fun T' : Finset Plane ↦
        Set.AreCongruent (T' : Set Plane) (T : Set Plane) := by rfl

/-- `(gridSet N).distinctTriangleNatCard` equals `(originCongruencyClasses N).card`. -/
theorem distinctTriangleNatCard_gridSet_eq_card_classes (N : ℕ) :
    (gridSet N).distinctTriangleNatCard = (originCongruencyClasses N).card := by
  rw [distinctTriangleNatCard_gridSet_eq]
  let fiber : originGridTriangles N → Finset (Finset Plane) := fun T ↦
    (originGridTriangles N).filter fun T' : Finset Plane ↦
      Set.AreCongruent (T' : Set Plane) (T.1 : Set Plane)
  let Ψ : Quotient (originGridTriangleSetoid N) → originCongruencyClasses N :=
    Quotient.lift (fun T ↦ ⟨fiber T, Finset.mem_image.mpr ⟨T.1, T.2, rfl⟩⟩)
      fun T₁ T₂ h ↦ Subtype.ext <| by
        ext T'; simp only [fiber, Finset.mem_filter]
        exact ⟨fun ⟨hT', hc⟩ ↦ ⟨hT', hc.trans h⟩, fun ⟨hT', hc⟩ ↦ ⟨hT', hc.trans h.symm⟩⟩
  have hbij : Function.Bijective Ψ := by
    constructor
    · rintro ⟨T₁⟩ ⟨T₂⟩ hEq
      have hfib : fiber T₁ = fiber T₂ := congrArg Subtype.val hEq
      have hmem : T₁.1 ∈ fiber T₂ := by
        rw [← hfib]; exact Finset.mem_filter.mpr ⟨T₁.2, Set.AreCongruent.refl _⟩
      exact Quotient.sound (Finset.mem_filter.mp hmem).2
    · rintro ⟨C, hC⟩
      rcases Finset.mem_image.mp hC with ⟨T, hT, rfl⟩
      exact ⟨Quotient.mk _ ⟨T, hT⟩, rfl⟩
  simpa using Nat.card_congr (Equiv.ofBijective Ψ hbij)

/-! ### Section 4: Triangle Predicates, Bounding Box, and Minimal Congruency Set -/

/-- Three points `A, B, C : Plane` form a scalene triangle if they are pairwise distinct and have
pairwise distinct side lengths. -/
def IsScaleneTriangle (A B C : Plane) : Prop :=
  A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B

theorem isScaleneTriangle_def (A B C : Plane) :
    IsScaleneTriangle A B C =
      (A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B) :=
  by rfl

@[simp] theorem isScaleneTriangle_iff {A B C : Plane} :
    IsScaleneTriangle A B C ↔
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ dist A B ≠ dist B C ∧ dist B C ≠ dist C A ∧ dist C A ≠ dist A B :=
  by rfl

/-- Three points `A, B, C : Plane` form a right triangle if they are pairwise distinct and two
edges at some vertex are orthogonal. -/
def IsRightTriangle (A B C : Plane) : Prop :=
  A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
    (⟪B - A, C - A⟫_ℝ = 0 ∨ ⟪A - B, C - B⟫_ℝ = 0 ∨ ⟪A - C, B - C⟫_ℝ = 0)

theorem isRightTriangle_def (A B C : Plane) :
    IsRightTriangle A B C = (A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
      (⟪B - A, C - A⟫_ℝ = 0 ∨ ⟪A - B, C - B⟫_ℝ = 0 ∨ ⟪A - C, B - C⟫_ℝ = 0)) := by rfl

@[simp] theorem isRightTriangle_iff {A B C : Plane} :
    IsRightTriangle A B C ↔ A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
      (⟪B - A, C - A⟫_ℝ = 0 ∨ ⟪A - B, C - B⟫_ℝ = 0 ∨ ⟪A - C, B - C⟫_ℝ = 0) := by rfl

/-- Three points `A, B, C : Plane` have no axis-parallel sides if no two share a coordinate. -/
def HasNoAxisParallelSides (A B C : Plane) : Prop :=
  A 0 ≠ B 0 ∧ A 1 ≠ B 1 ∧ B 0 ≠ C 0 ∧ B 1 ≠ C 1 ∧ C 0 ≠ A 0 ∧ C 1 ≠ A 1

theorem hasNoAxisParallelSides_def (A B C : Plane) :
    HasNoAxisParallelSides A B C =
      (A 0 ≠ B 0 ∧ A 1 ≠ B 1 ∧ B 0 ≠ C 0 ∧ B 1 ≠ C 1 ∧ C 0 ≠ A 0 ∧ C 1 ≠ A 1) := by rfl

@[simp] theorem hasNoAxisParallelSides_iff {A B C : Plane} :
    HasNoAxisParallelSides A B C ↔
      A 0 ≠ B 0 ∧ A 1 ≠ B 1 ∧ B 0 ≠ C 0 ∧ B 1 ≠ C 1 ∧ C 0 ≠ A 0 ∧ C 1 ≠ A 1 := by rfl

/-- Point `P` lies on the boundary of the axis-aligned bounding rectangle of `S`. -/
def OnBoundingBox (S : Finset Plane) (P : Plane) : Prop :=
  ∃ h : S.Nonempty,
    P 0 = (S.image (· 0)).min' (h.image _) ∨
    P 0 = (S.image (· 0)).max' (h.image _) ∨
    P 1 = (S.image (· 1)).min' (h.image _) ∨
    P 1 = (S.image (· 1)).max' (h.image _)

theorem onBoundingBox_def (S : Finset Plane) (P : Plane) :
    OnBoundingBox S P = (∃ h : S.Nonempty,
      P 0 = (S.image (· 0)).min' (h.image _) ∨ P 0 = (S.image (· 0)).max' (h.image _) ∨
      P 1 = (S.image (· 1)).min' (h.image _) ∨ P 1 = (S.image (· 1)).max' (h.image _)) := by rfl

@[simp] theorem onBoundingBox_iff {S : Finset Plane} {P : Plane} :
    OnBoundingBox S P ↔ ∃ h : S.Nonempty,
      P 0 = (S.image (· 0)).min' (h.image _) ∨ P 0 = (S.image (· 0)).max' (h.image _) ∨
      P 1 = (S.image (· 1)).min' (h.image _) ∨ P 1 = (S.image (· 1)).max' (h.image _) := by rfl

/-- Number of points of `S` on the boundary of the axis-aligned bounding rectangle of `S`. -/
noncomputable def boundingBoxVertexCount (S : Finset Plane) : ℕ :=
  (S.filter (OnBoundingBox S)).card

theorem boundingBoxVertexCount_def (S : Finset Plane) :
    boundingBoxVertexCount S = (S.filter (OnBoundingBox S)).card := by rfl

private lemma min'_image_triple_coord {A B : Plane} (i : Fin 2)
    (hA : 0 ≤ A i) (hB : 0 ≤ B i) (h : ({0, A, B} : Finset Plane).Nonempty) :
    (({0, A, B} : Finset Plane).image (· i)).min' (h.image _) = 0 := by
  refine le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨0, by simp, by simp⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl <;> simp [hA, hB]

private lemma max'_image_triple_coord {A B : Plane} (i : Fin 2)
    (hA : 0 ≤ A i) (hB : 0 ≤ B i) (h : ({0, A, B} : Finset Plane).Nonempty) :
    (({0, A, B} : Finset Plane).image (· i)).max' (h.image _) = max (A i) (B i) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
    (max_le (Finset.le_max' _ (A i) (Finset.mem_image.mpr ⟨A, by simp, rfl⟩))
      (Finset.le_max' _ (B i) (Finset.mem_image.mpr ⟨B, by simp, rfl⟩)))
  rcases Finset.mem_image.mp hx with ⟨P, hP, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl
  · simp [le_max_of_le_left hA]
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma onBoundingBox_first_iff {A B : Plane}
    (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1) (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hno : HasNoAxisParallelSides 0 A B) :
    OnBoundingBox ({0, A, B} : Finset Plane) A ↔ B 0 < A 0 ∨ B 1 < A 1 := by
  have hne : ({0, A, B} : Finset Plane).Nonempty := ⟨0, by simp⟩
  rcases hno with ⟨h0A0, h0A1, hAB0, hAB1, _, _⟩
  simp only [PiLp.zero_apply] at h0A0 h0A1
  rw [onBoundingBox_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hne, ?_⟩⟩
  · rw [min'_image_triple_coord 0 hA0 hB0 hne, max'_image_triple_coord 0 hA0 hB0 hne,
      min'_image_triple_coord 1 hA1 hB1 hne, max'_image_triple_coord 1 hA1 hB1 hne] at h
    rcases h with h | h | h | h
    · exact absurd h.symm h0A0
    · exact Or.inl (lt_of_le_of_ne (le_of_max_le_right h.ge) hAB0.symm)
    · exact absurd h.symm h0A1
    · exact Or.inr (lt_of_le_of_ne (le_of_max_le_right h.ge) hAB1.symm)
  · rw [min'_image_triple_coord 0 hA0 hB0 hne, max'_image_triple_coord 0 hA0 hB0 hne,
      min'_image_triple_coord 1 hA1 hB1 hne, max'_image_triple_coord 1 hA1 hB1 hne]
    exact h.elim (fun h0 ↦ Or.inr (Or.inl (max_eq_left h0.le).symm))
      (fun h1 ↦ Or.inr (Or.inr (Or.inr (max_eq_left h1.le).symm)))

private lemma boundingBoxVertexCount_triple_eq_ite {A B : Plane}
    (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1) (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hno : HasNoAxisParallelSides 0 A B) :
    boundingBoxVertexCount ({0, A, B} : Finset Plane) =
      if (B 0 < A 0 ∧ B 1 < A 1) ∨ (A 0 < B 0 ∧ A 1 < B 1) then 2 else 3 := by
  have hne : ({0, A, B} : Finset Plane).Nonempty := ⟨0, by simp⟩
  have h0_on : OnBoundingBox ({0, A, B} : Finset Plane) 0 :=
    ⟨hne, Or.inl (by rw [min'_image_triple_coord 0 hA0 hB0 hne, PiLp.zero_apply])⟩
  have h0A : (0 : Plane) ≠ A := fun h ↦ hno.1 (by rw [h])
  have h0B : (0 : Plane) ≠ B := fun h ↦ hno.2.2.2.2.1 (by rw [h])
  have hAB : A ≠ B := fun h ↦ hno.2.2.1 (by rw [h])
  have hnoB : HasNoAxisParallelSides 0 B A :=
    ⟨hno.2.2.2.2.1.symm, hno.2.2.2.2.2.symm, hno.2.2.1.symm, hno.2.2.2.1.symm,
      hno.1.symm, hno.2.1.symm⟩
  have hA_iff := onBoundingBox_first_iff hA0 hA1 hB0 hB1 hno
  have hB_iff : OnBoundingBox ({0, A, B} : Finset Plane) B ↔ A 0 < B 0 ∨ A 1 < B 1 := by
    rw [Finset.pair_comm A B]; exact onBoundingBox_first_iff hB0 hB1 hA0 hA1 hnoB
  have hAB0 := hno.2.2.1; have hAB1 := hno.2.2.2.1
  rw [boundingBoxVertexCount_def, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]
  simp only [h0_on, ↓reduceIte]
  by_cases hA_on : OnBoundingBox ({0, A, B} : Finset Plane) A <;>
    by_cases hB_on : OnBoundingBox ({0, A, B} : Finset Plane) B <;>
    simp only [hA_on, hB_on, ↓reduceIte]
  · rw [Finset.card_insert_of_notMem (by simp [h0A, h0B]),
      Finset.card_insert_of_notMem (by simp [hAB]), Finset.card_singleton]
    rw [hA_iff] at hA_on; rw [hB_iff] at hB_on
    have hnot : ¬ ((B 0 < A 0 ∧ B 1 < A 1) ∨ (A 0 < B 0 ∧ A 1 < B 1)) := by
      rcases hA_on with h1 | h1 <;> rcases hB_on with h2 | h2 <;>
        rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
    simp [hnot]
  · rw [hB_iff] at hB_on
    have hyes : (B 0 < A 0 ∧ B 1 < A 1) ∨ (A 0 < B 0 ∧ A 1 < B 1) := Or.inl
      ⟨lt_of_le_of_ne (not_lt.mp fun h ↦ hB_on (Or.inl h)) hAB0.symm,
       lt_of_le_of_ne (not_lt.mp fun h ↦ hB_on (Or.inr h)) hAB1.symm⟩
    simp [h0A, hyes]
  · rw [hA_iff] at hA_on
    have hyes : (B 0 < A 0 ∧ B 1 < A 1) ∨ (A 0 < B 0 ∧ A 1 < B 1) := Or.inr
      ⟨lt_of_le_of_ne (not_lt.mp fun h ↦ hA_on (Or.inl h)) hAB0,
       lt_of_le_of_ne (not_lt.mp fun h ↦ hA_on (Or.inr h)) hAB1⟩
    simp [h0B, hyes]
  · rw [hA_iff] at hA_on; rw [hB_iff] at hB_on
    exact (lt_or_gt_of_ne hAB0).elim (fun h ↦ absurd (Or.inl h) hB_on)
      (fun h ↦ absurd (Or.inl h) hA_on)

/-- First-quadrant characterization of `boundingBoxVertexCount {0, A, B} = 2` when `{0, A, B}` has
no axis-parallel sides. -/
theorem boundingBoxVertexCount_eq_two_iff {A B : Plane}
    (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1) (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hno : HasNoAxisParallelSides 0 A B) :
    boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 ↔
      (B 0 < A 0 ∧ B 1 < A 1) ∨ (A 0 < B 0 ∧ A 1 < B 1) := by
  rw [boundingBoxVertexCount_triple_eq_ite hA0 hA1 hB0 hB1 hno]
  split_ifs with h <;> simp [h]

/-- First-quadrant characterization of `boundingBoxVertexCount {0, A, B} = 3` when `{0, A, B}` has
no axis-parallel sides. -/
theorem boundingBoxVertexCount_eq_three_iff {A B : Plane}
    (hA0 : 0 ≤ A 0) (hA1 : 0 ≤ A 1) (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1)
    (hno : HasNoAxisParallelSides 0 A B) :
    boundingBoxVertexCount ({0, A, B} : Finset Plane) = 3 ↔
      (B 0 < A 0 ∧ A 1 < B 1) ∨ (A 0 < B 0 ∧ B 1 < A 1) := by
  rw [boundingBoxVertexCount_triple_eq_ite hA0 hA1 hB0 hB1 hno]
  have hAB0 := hno.2.2.1; have hAB1 := hno.2.2.2.1
  split_ifs with h
  · refine ⟨fun h23 ↦ by omega, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
  · simp only [true_iff]
    rcases lt_or_gt_of_ne hAB0 with h0 | h0 <;> rcases lt_or_gt_of_ne hAB1 with h1 | h1
    · exact absurd (Or.inr ⟨h0, h1⟩) h
    · exact Or.inr ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact absurd (Or.inl ⟨h0, h1⟩) h

/-- Minimal congruency set of `{0, A, B}` (4 triangles in Type 1, 2 triangles in Type 2). -/
noncomputable def minimalCongruencySet (A B : Plane) : Finset (Finset Plane) :=
  if boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 then
    if ‖B‖ < ‖A‖ ∨ (‖B‖ = ‖A‖ ∧ (B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 ≤ A 1))) then
      {{0, A, B}, {0, swapCoords A, swapCoords B},
       {0, A, A - B}, {0, swapCoords A, swapCoords (A - B)}}
    else
      {{0, B, A}, {0, swapCoords B, swapCoords A},
       {0, B, B - A}, {0, swapCoords B, swapCoords (B - A)}}
  else
    {{0, A, B}, {0, swapCoords A, swapCoords B}}

theorem minimalCongruencySet_def (A B : Plane) :
    minimalCongruencySet A B =
      if boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 then
        if ‖B‖ < ‖A‖ ∨ (‖B‖ = ‖A‖ ∧ (B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 ≤ A 1))) then
          {{0, A, B}, {0, swapCoords A, swapCoords B},
           {0, A, A - B}, {0, swapCoords A, swapCoords (A - B)}}
        else
          {{0, B, A}, {0, swapCoords B, swapCoords A},
           {0, B, B - A}, {0, swapCoords B, swapCoords (B - A)}}
      else
        {{0, A, B}, {0, swapCoords A, swapCoords B}} := by rfl

/-- Symmetry `minimalCongruencySet A B = minimalCongruencySet B A`. -/
theorem minimalCongruencySet_comm (A B : Plane) :
    minimalCongruencySet A B = minimalCongruencySet B A := by
  by_cases hEq : A = B
  · subst hEq; rfl
  rw [minimalCongruencySet_def, minimalCongruencySet_def, Finset.pair_comm A B]
  by_cases hbb : boundingBoxVertexCount ({0, B, A} : Finset Plane) = 2
  · simp only [hbb, ↓reduceIte]
    have hiff : (‖B‖ < ‖A‖ ∨ (‖B‖ = ‖A‖ ∧ (B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 ≤ A 1)))) ↔
        ¬ (‖A‖ < ‖B‖ ∨ (‖A‖ = ‖B‖ ∧ (A 0 < B 0 ∨ (A 0 = B 0 ∧ A 1 ≤ B 1)))) := by
      refine ⟨?_, fun hn ↦ ?_⟩
      · rintro (hn1 | ⟨hn1, h1 | ⟨h0, h1⟩⟩) (hn2 | ⟨hn2, h2 | ⟨_, h2'⟩⟩) <;> try linarith
        exact hEq (plane_ext h0.symm (le_antisymm h2' h1))
      · rcases lt_trichotomy ‖B‖ ‖A‖ with hnlt | hneq | hngt
        · exact Or.inl hnlt
        · right; refine ⟨hneq, ?_⟩
          rcases lt_trichotomy (B 0) (A 0) with h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, le_of_not_gt fun h1 ↦
              hn (Or.inr ⟨hneq.symm, Or.inr ⟨h.symm, h1.le⟩⟩)⟩
          · exact absurd (Or.inr ⟨hneq.symm, Or.inl h⟩) hn
        · exact absurd (Or.inl hngt) hn
    by_cases hlex : ‖B‖ < ‖A‖ ∨ (‖B‖ = ‖A‖ ∧ (B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 ≤ A 1)))
    · have hnlex := hiff.mp hlex
      simp only [hlex, hnlex, ↓reduceIte]
    · have hlex' : ‖A‖ < ‖B‖ ∨ (‖A‖ = ‖B‖ ∧ (A 0 < B 0 ∨ (A 0 = B 0 ∧ A 1 ≤ B 1))) := by tauto
      simp only [hlex, hlex', ↓reduceIte]
  · simp only [hbb, ↓reduceIte, Finset.pair_comm (swapCoords A) (swapCoords B)]

/-- Explicit Type 1 formula for `minimalCongruencySet A B` when `0 < B 0 < A 0` and
`0 < B 1 < A 1`. -/
theorem minimalCongruencySet_of_type_one {A B : Plane}
    (hB0 : 0 < B 0) (hBA0 : B 0 < A 0) (hB1 : 0 < B 1) (hBA1 : B 1 < A 1) :
    minimalCongruencySet A B =
      {{0, A, B}, {0, swapCoords A, swapCoords B},
       {0, A, A - B}, {0, swapCoords A, swapCoords (A - B)}} := by
  have hno : HasNoAxisParallelSides 0 A B := by
    rw [hasNoAxisParallelSides_iff]; simp only [PiLp.zero_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hbb : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 2 :=
    (boundingBoxVertexCount_eq_two_iff (by linarith) (by linarith) hB0.le hB1.le hno).mpr
      (Or.inl ⟨hBA0, hBA1⟩)
  have hnorm_sq : ‖B‖ ^ 2 < ‖A‖ ^ 2 := by
    rw [← pt_eta A, ← pt_eta B, norm_pt_sq, norm_pt_sq]
    nlinarith
  have hnorm : ‖B‖ < ‖A‖ := by nlinarith [norm_nonneg A, norm_nonneg B]
  have hlex : ‖B‖ < ‖A‖ ∨ (‖B‖ = ‖A‖ ∧ (B 0 < A 0 ∨ (B 0 = A 0 ∧ B 1 ≤ A 1))) := Or.inl hnorm
  rw [minimalCongruencySet_def]; simp only [hbb, hlex, ↓reduceIte]

/-- Explicit Type 2 formula for `minimalCongruencySet A B` when `0 < B 0 < A 0` and
`0 < A 1 < B 1`. -/
theorem minimalCongruencySet_of_type_two {A B : Plane}
    (hB0 : 0 < B 0) (hBA0 : B 0 < A 0) (hA1 : 0 < A 1) (hAB1 : A 1 < B 1) :
    minimalCongruencySet A B = {{0, A, B}, {0, swapCoords A, swapCoords B}} := by
  have hno : HasNoAxisParallelSides 0 A B := by
    rw [hasNoAxisParallelSides_iff]; simp only [PiLp.zero_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hbb : boundingBoxVertexCount ({0, A, B} : Finset Plane) = 3 :=
    (boundingBoxVertexCount_eq_three_iff (by linarith) hA1.le hB0.le (by linarith) hno).mpr
      (Or.inl ⟨hBA0, hAB1⟩)
  have hne2 : boundingBoxVertexCount ({0, A, B} : Finset Plane) ≠ 2 := by omega
  rw [minimalCongruencySet_def]; simp only [hne2, ↓reduceIte]

/-- `{0, A, B}` always belongs to `minimalCongruencySet A B`. -/
theorem self_mem_minimalCongruencySet (A B : Plane) :
    ({0, A, B} : Finset Plane) ∈ minimalCongruencySet A B := by
  rw [minimalCongruencySet_def]; split_ifs <;> simp [Finset.pair_comm A B]

/-- Every element of `minimalCongruencySet A B` is congruent to `{0, A, B}`. -/
theorem areCongruent_of_mem_minimalCongruencySet {A B : Plane} {T : Finset Plane}
    (hT : T ∈ minimalCongruencySet A B) :
    (T : Set Plane).AreCongruent ({0, A, B} : Set Plane) := by
  have hswap : ∀ U V : Plane,
      ({0, swapCoords U, swapCoords V} : Set Plane).AreCongruent ({0, U, V} : Set Plane) :=
    fun U V ↦ by
      have himg : swapCoords '' ({0, U, V} : Set Plane) = {0, swapCoords U, swapCoords V} := by
        ext z; simp
      rw [← himg]
      exact (Set.AreCongruent.of_isometry isometry_swapCoords swapCoords_injective).symm
  have hsub_cong : ∀ U V : Plane,
      ({0, U, U - V} : Set Plane).AreCongruent ({0, U, V} : Set Plane) := fun U V ↦ by
    let g : Plane → Plane := fun P ↦ U - P
    have hg : Isometry g := Isometry.of_dist_eq fun P Q ↦ by simp [g, dist_eq_norm, norm_sub_rev]
    have himg : g '' ({0, U, V} : Set Plane) = {0, U, U - V} := by
      ext z; simp only [g, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, hw | hw | hw, rfl⟩
        · rw [hw, sub_zero]; exact Or.inr (Or.inl rfl)
        · rw [hw, sub_self]; exact Or.inl rfl
        · rw [hw]; exact Or.inr (Or.inr rfl)
      · rintro (hz | hz | hz)
        · exact ⟨U, Or.inr (Or.inl rfl), by rw [hz, sub_self]⟩
        · exact ⟨0, Or.inl rfl, by rw [hz, sub_zero]⟩
        · exact ⟨V, Or.inr (Or.inr rfl), hz.symm⟩
    rw [← himg]
    exact (Set.AreCongruent.of_isometry hg hg.injective).symm
  rw [minimalCongruencySet_def] at hT
  split_ifs at hT
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton]
    · exact Set.AreCongruent.refl _
    · exact hswap A B
    · exact hsub_cong A B
    · exact (hswap A (A - B)).trans (hsub_cong A B)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Set.pair_comm A B]
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton]
    · exact Set.AreCongruent.refl _
    · exact hswap B A
    · exact hsub_cong B A
    · exact (hswap B (B - A)).trans (hsub_cong B A)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton]
    · exact Set.AreCongruent.refl _
    · exact hswap A B

/-- Congruency class of `{0, A, B}` inside `originGridTriangles N`. -/
noncomputable def originCongruencyClass (N : ℕ) (A B : Plane) : Finset (Finset Plane) :=
  (originGridTriangles N).filter fun T : Finset Plane ↦
    Set.AreCongruent (T : Set Plane) ({0, A, B} : Set Plane)

theorem originCongruencyClass_def (N : ℕ) (A B : Plane) :
    originCongruencyClass N A B = (originGridTriangles N).filter fun T : Finset Plane ↦
      Set.AreCongruent (T : Set Plane) ({0, A, B} : Set Plane) := by rfl

@[simp] theorem mem_originCongruencyClass_iff {N : ℕ} {A B : Plane} {T : Finset Plane} :
    T ∈ originCongruencyClass N A B ↔
      T ∈ originGridTriangles N ∧ (T : Set Plane).AreCongruent ({0, A, B} : Set Plane) :=
  Finset.mem_filter

/-- Symmetry `originCongruencyClass N A B = originCongruencyClass N B A`. -/
theorem originCongruencyClass_comm (N : ℕ) (A B : Plane) :
    originCongruencyClass N A B = originCongruencyClass N B A := by
  rw [originCongruencyClass_def, originCongruencyClass_def, Set.pair_comm A B]

/-- The congruency class of `{0, A, B}` in `originGridTriangles N` is minimal if it coincides with
`minimalCongruencySet A B`. -/
def IsMinimalCongruencyClass (N : ℕ) (A B : Plane) : Prop :=
  originCongruencyClass N A B = minimalCongruencySet A B

theorem isMinimalCongruencyClass_def (N : ℕ) (A B : Plane) :
    IsMinimalCongruencyClass N A B = (originCongruencyClass N A B = minimalCongruencySet A B) :=
  by rfl

@[simp] theorem isMinimalCongruencyClass_iff {N : ℕ} {A B : Plane} :
    IsMinimalCongruencyClass N A B ↔ originCongruencyClass N A B = minimalCongruencySet A B :=
  by rfl

/-! ### Section 5: Planar Rotation, Lattice Rotatability, and Pythagorean Angles -/

/-- Counterclockwise rotation about the origin in `Plane` by angle `θ` (in radians). -/
noncomputable def rotateOrigin (θ : ℝ) (P : Plane) : Plane :=
  EuclideanGeometry.stdPlaneOrientation.rotation (θ : Real.Angle) P

theorem rotateOrigin_def (θ : ℝ) (P : Plane) :
    rotateOrigin θ P = EuclideanGeometry.stdPlaneOrientation.rotation (θ : Real.Angle) P := by rfl

@[simp] theorem rotateOrigin_pt (θ x y : ℝ) :
    rotateOrigin θ (pt x y) =
      pt (x * Real.cos θ - y * Real.sin θ) (x * Real.sin θ + y * Real.cos θ) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let φ : Plane ≃ₗᵢ[ℝ] ℂ := b.equiv Complex.orthonormalBasisOneI (Equiv.refl _)
  have hφ0 : φ (b 0) = 1 := by simp [φ, OrthonormalBasis.equiv_apply]
  have hφ1 : φ (b 1) = Complex.I := by simp [φ, OrthonormalBasis.equiv_apply]
  have horient : Orientation.map (Fin 2) φ.toLinearEquiv EuclideanGeometry.stdPlaneOrientation =
      Complex.orientation := by
    rw [EuclideanGeometry.stdPlaneOrientation_def, ← Module.Basis.orientation_map,
      show b.toBasis.map φ.toLinearEquiv = Complex.basisOneI by
        ext i; fin_cases i <;> simp [φ, OrthonormalBasis.equiv_apply], Complex.orientation]
  have hpt : ∀ u v : ℝ, pt u v = u • b 0 + v • b 1 := fun u v ↦ by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  apply φ.injective
  rw [rotateOrigin_def,
    EuclideanGeometry.stdPlaneOrientation.rotation_map_complex (θ : Real.Angle) φ horient,
    hpt x y, hpt (x * Real.cos θ - y * Real.sin θ) (x * Real.sin θ + y * Real.cos θ)]
  simp only [map_add, map_smul, hφ0, hφ1, Real.Angle.coe_toCircle, Real.Angle.cos_coe,
    Real.Angle.sin_coe, Complex.real_smul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem rotateOrigin_zero (θ : ℝ) : rotateOrigin θ 0 = 0 := map_zero _

@[simp] theorem rotateOrigin_zero_angle (P : Plane) : rotateOrigin 0 P = P := by
  rw [← pt_eta P]; simp

/-- Angle addition law `rotateOrigin (θ₁ + θ₂) P = rotateOrigin θ₁ (rotateOrigin θ₂ P)`. -/
theorem rotateOrigin_add_angle (θ₁ θ₂ : ℝ) (P : Plane) :
    rotateOrigin (θ₁ + θ₂) P = rotateOrigin θ₁ (rotateOrigin θ₂ P) := by
  rw [rotateOrigin_def, rotateOrigin_def, rotateOrigin_def, Real.Angle.coe_add,
    Orientation.rotation_rotation]

@[simp] theorem rotateOrigin_add (θ : ℝ) (P Q : Plane) :
    rotateOrigin θ (P + Q) = rotateOrigin θ P + rotateOrigin θ Q := map_add _ P Q

@[simp] theorem rotateOrigin_sub (θ : ℝ) (P Q : Plane) :
    rotateOrigin θ (P - Q) = rotateOrigin θ P - rotateOrigin θ Q := map_sub _ P Q

@[simp] theorem rotateOrigin_neg (θ : ℝ) (P : Plane) :
    rotateOrigin θ (-P) = -rotateOrigin θ P := map_neg _ P

/-- `rotateOrigin θ` is a Euclidean isometry of `Plane`. -/
theorem isometry_rotateOrigin (θ : ℝ) : Isometry (rotateOrigin θ) :=
  (EuclideanGeometry.stdPlaneOrientation.rotation (θ : Real.Angle)).isometry

@[simp] theorem dist_rotateOrigin (θ : ℝ) (P Q : Plane) :
    dist (rotateOrigin θ P) (rotateOrigin θ Q) = dist P Q :=
  (isometry_rotateOrigin θ).dist_eq P Q

@[simp] theorem norm_rotateOrigin (θ : ℝ) (P : Plane) : ‖rotateOrigin θ P‖ = ‖P‖ :=
  (EuclideanGeometry.stdPlaneOrientation.rotation (θ : Real.Angle)).norm_map P

/-- An angle `θ : ℝ` is non-quadrantal if it is not an integer multiple of `π / 2`. -/
def IsNonQuadrantalAngle (θ : ℝ) : Prop := ∀ k : ℤ, θ ≠ k * (Real.pi / 2)

theorem isNonQuadrantalAngle_def (θ : ℝ) :
    IsNonQuadrantalAngle θ = ∀ k : ℤ, θ ≠ k * (Real.pi / 2) := by rfl

@[simp] theorem isNonQuadrantalAngle_iff {θ : ℝ} :
    IsNonQuadrantalAngle θ ↔ ∀ k : ℤ, θ ≠ k * (Real.pi / 2) := by rfl

/-- Every open first-quadrant angle `θ ∈ (0, π / 2)` is non-quadrantal. -/
theorem IsNonQuadrantalAngle.of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : IsNonQuadrantalAngle θ := by
  intro k hk; rcases hθ with ⟨h0, hpi⟩; rw [hk] at h0 hpi
  have hk0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos])
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
  omega

private lemma exists_mem_Ioo_of_isNonQuadrantalAngle {θ : ℝ} (hθ : IsNonQuadrantalAngle θ) :
    ∃ (θ' : ℝ) (k : ℤ), θ' ∈ Set.Ioo 0 (Real.pi / 2) ∧ θ = θ' + k * (Real.pi / 2) := by
  have hpi2 : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
  let k : ℤ := ⌊θ / (Real.pi / 2)⌋
  let θ' : ℝ := θ - k * (Real.pi / 2)
  have hle : (k : ℝ) * (Real.pi / 2) ≤ θ :=
    (le_div_iff₀ hpi2).mp (Int.floor_le (θ / (Real.pi / 2)))
  have hlt : θ < ((k : ℝ) + 1) * (Real.pi / 2) :=
    (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ / (Real.pi / 2)))
  exact ⟨θ', k, ⟨lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr (hθ k)).symm,
    by simp only [θ']; linarith⟩, by simp [θ']⟩

/-- Point `P` is rotatable by `θ` if both `P` and `rotateOrigin θ P` are lattice points. -/
def IsPointRotatableBy (θ : ℝ) (P : Plane) : Prop :=
  IsLatticePoint P ∧ IsLatticePoint (rotateOrigin θ P)

theorem isPointRotatableBy_def (θ : ℝ) (P : Plane) :
    IsPointRotatableBy θ P = (IsLatticePoint P ∧ IsLatticePoint (rotateOrigin θ P)) := by rfl

@[simp] theorem isPointRotatableBy_iff {θ : ℝ} {P : Plane} :
    IsPointRotatableBy θ P ↔ IsLatticePoint P ∧ IsLatticePoint (rotateOrigin θ P) := by rfl

private lemma isLatticePoint_rotateOrigin_pi_div_two_iff (Q : Plane) :
    IsLatticePoint (rotateOrigin (Real.pi / 2) Q) ↔ IsLatticePoint Q := by
  refine ⟨fun ⟨⟨c, d⟩, hQ⟩ ↦ ?_, fun ⟨⟨a, b⟩, hQ⟩ ↦ ?_⟩
  · have hinv : rotateOrigin (-(Real.pi / 2)) (rotateOrigin (Real.pi / 2) Q) = Q := by
      rw [← rotateOrigin_add_angle, neg_add_cancel, rotateOrigin_zero_angle]
    rw [← hinv, hQ, latticePt_def, rotateOrigin_pt, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact ⟨(d, -c), by simp [latticePt]⟩
  · rw [hQ, latticePt_def, rotateOrigin_pt, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact ⟨(-b, a), by simp [latticePt]⟩

/-- Rotatability of a lattice point by `θ` is invariant under shifting `θ` by `π / 2`. -/
theorem isPointRotatableBy_add_pi_div_two_iff (θ : ℝ) (P : Plane) :
    IsPointRotatableBy (θ + Real.pi / 2) P ↔ IsPointRotatableBy θ P := by
  rw [isPointRotatableBy_iff, isPointRotatableBy_iff, add_comm θ, rotateOrigin_add_angle,
    isLatticePoint_rotateOrigin_pi_div_two_iff]

/-- Rotatability of a lattice point by `θ` is invariant under shifting `θ` by `k * (π / 2)`. -/
theorem isPointRotatableBy_add_int_mul_pi_div_two_iff (θ : ℝ) (k : ℤ) (P : Plane) :
    IsPointRotatableBy (θ + k * (Real.pi / 2)) P ↔ IsPointRotatableBy θ P := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show θ + ((m : ℤ) + 1 : ℤ) * (Real.pi / 2) =
      (θ + (m : ℤ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
      isPointRotatableBy_add_pi_div_two_iff, ih]
  | pred m ih =>
    rw [← isPointRotatableBy_add_pi_div_two_iff (θ + (-(m : ℤ) - 1 : ℤ) * (Real.pi / 2)),
      show (θ + (-(m : ℤ) - 1 : ℤ) * (Real.pi / 2)) + Real.pi / 2 =
        θ + (-(m : ℤ) : ℤ) * (Real.pi / 2) by push_cast; ring, ih]

/-- Point `P` is rotatable if it is a lattice point rotatable by some non-quadrantal angle `θ`. -/
def IsPointRotatable (P : Plane) : Prop :=
  IsLatticePoint P ∧ ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsPointRotatableBy θ P

theorem isPointRotatable_def (P : Plane) :
    IsPointRotatable P =
      (IsLatticePoint P ∧ ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsPointRotatableBy θ P) := by rfl

@[simp] theorem isPointRotatable_iff {P : Plane} :
    IsPointRotatable P ↔
      IsLatticePoint P ∧ ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsPointRotatableBy θ P := by rfl

/-- `IsPointRotatable P` is equivalent to rotatability by an angle in `(0, π / 2)`. -/
theorem isPointRotatable_iff_exists_mem_Ioo {P : Plane} :
    IsPointRotatable P ↔ ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), IsPointRotatableBy θ P := by
  rw [isPointRotatable_iff]
  refine ⟨fun ⟨_, θ, hnq, hrot⟩ ↦ ?_,
    fun ⟨θ, hmem, hrot⟩ ↦ ⟨hrot.1, θ, .of_mem_Ioo_zero_pi_div_two hmem, hrot⟩⟩
  obtain ⟨θ', k, hmem, rfl⟩ := exists_mem_Ioo_of_isNonQuadrantalAngle hnq
  exact ⟨θ', hmem, (isPointRotatableBy_add_int_mul_pi_div_two_iff θ' k P).mp hrot⟩

/-- Origin-anchored triangle `{0, A, B}` is rotatable by `θ` if both `A` and `B` are rotatable by
`θ`. -/
def IsTriRotatableBy (θ : ℝ) (A B : Plane) : Prop :=
  IsPointRotatableBy θ A ∧ IsPointRotatableBy θ B

theorem isTriRotatableBy_def (θ : ℝ) (A B : Plane) :
    IsTriRotatableBy θ A B = (IsPointRotatableBy θ A ∧ IsPointRotatableBy θ B) := by rfl

@[simp] theorem isTriRotatableBy_iff {θ : ℝ} {A B : Plane} :
    IsTriRotatableBy θ A B ↔ IsPointRotatableBy θ A ∧ IsPointRotatableBy θ B := by rfl

/-- Origin-anchored triangle `{0, A, B}` is rotatable if some non-quadrantal angle `θ` rotates
both `A` and `B` to lattice points. -/
def IsTriRotatable (A B : Plane) : Prop :=
  ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsTriRotatableBy θ A B

theorem isTriRotatable_def (A B : Plane) :
    IsTriRotatable A B = ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsTriRotatableBy θ A B := by rfl

@[simp] theorem isTriRotatable_iff {A B : Plane} :
    IsTriRotatable A B ↔ ∃ θ : ℝ, IsNonQuadrantalAngle θ ∧ IsTriRotatableBy θ A B := by rfl

/-- `IsTriRotatable A B` is equivalent to joint rotatability by an angle in `(0, π / 2)`. -/
theorem isTriRotatable_iff_exists_mem_Ioo {A B : Plane} :
    IsTriRotatable A B ↔ ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), IsTriRotatableBy θ A B := by
  rw [isTriRotatable_iff]
  refine ⟨fun ⟨θ, hnq, hA, hB⟩ ↦ ?_,
    fun ⟨θ, hmem, hrot⟩ ↦ ⟨θ, .of_mem_Ioo_zero_pi_div_two hmem, hrot⟩⟩
  obtain ⟨θ', k, hmem, rfl⟩ := exists_mem_Ioo_of_isNonQuadrantalAngle hnq
  exact ⟨θ', hmem, (isPointRotatableBy_add_int_mul_pi_div_two_iff θ' k A).mp hA,
    (isPointRotatableBy_add_int_mul_pi_div_two_iff θ' k B).mp hB⟩

/-- Signed angle `θ ∈ [-π, π]` associated with an ordered Pythagorean triple `(p, q, r)` (equal to
`arccos (q / r)` when `0 ≤ p`). -/
noncomputable def pythagoreanAngle (p q r : ℤ) : ℝ :=
  if 0 ≤ p then Real.arccos ((q : ℝ) / (r : ℝ)) else -Real.arccos ((q : ℝ) / (r : ℝ))

theorem pythagoreanAngle_def (p q r : ℤ) :
    pythagoreanAngle p q r =
      if 0 ≤ p then Real.arccos ((q : ℝ) / (r : ℝ)) else -Real.arccos ((q : ℝ) / (r : ℝ)) := by
  rfl

/-- For a positive primitive Pythagorean triple `(p, q, r)`,
`pythagoreanAngle p q r = Real.arccos (q / r)`. -/
theorem pythagoreanAngle_eq_arccos {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) :
    pythagoreanAngle p q r = Real.arccos ((q : ℝ) / (r : ℝ)) := by
  rw [pythagoreanAngle_def]; simp [h.pos_left.le]

/-- For a positive primitive Pythagorean triple `(p, q, r)`, `pythagoreanAngle p q r` lies in
`(0, π / 2)`. -/
theorem pythagoreanAngle_mem_Ioo {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) :
    pythagoreanAngle p q r ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast h.pos_right
  have hr : (0 : ℝ) < r := by exact_mod_cast h.pos_hyp
  have hqr : (q : ℝ) < r := by exact_mod_cast h.lt_hypotenuse_right
  rw [pythagoreanAngle_eq_arccos h, Set.mem_Ioo, Real.arccos_pos, Real.arccos_lt_pi_div_two]
  exact ⟨(div_lt_one hr).mpr hqr, div_pos hq hr⟩

/-- Cosine of `pythagoreanAngle p q r` for a positive primitive Pythagorean triple `(p, q, r)`. -/
theorem cos_pythagoreanAngle {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) :
    Real.cos (pythagoreanAngle p q r) = (q : ℝ) / (r : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast h.pos_right
  have hr : (0 : ℝ) < r := by exact_mod_cast h.pos_hyp
  have hqr : (q : ℝ) < r := by exact_mod_cast h.lt_hypotenuse_right
  rw [pythagoreanAngle_eq_arccos h]
  exact Real.cos_arccos (by linarith [div_pos hq hr]) ((div_le_one hr).mpr hqr.le)

/-- Sine of `pythagoreanAngle p q r` for a positive primitive Pythagorean triple `(p, q, r)`. -/
theorem sin_pythagoreanAngle {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) :
    Real.sin (pythagoreanAngle p q r) = (p : ℝ) / (r : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast h.pos_left
  have hr : (0 : ℝ) < r := by exact_mod_cast h.pos_hyp
  have hsq : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (r : ℝ) ^ 2 := by exact_mod_cast h.sq_add_sq
  rw [pythagoreanAngle_eq_arccos h, Real.sin_arccos,
    show 1 - ((q : ℝ) / (r : ℝ)) ^ 2 = ((p : ℝ) / (r : ℝ)) ^ 2 by field_simp [hr.ne']; linarith,
    Real.sqrt_sq (div_nonneg hp.le hr.le)]

/-- Equivalence `pythagoreanAngle p q r = Real.arcsin (p / r)` for a positive primitive
Pythagorean triple `(p, q, r)`. -/
theorem pythagoreanAngle_eq_arcsin {p q r : ℤ} (h : PythagoreanTriple.IsPosPrimitive p q r) :
    pythagoreanAngle p q r = Real.arcsin ((p : ℝ) / (r : ℝ)) := by
  have hmem := pythagoreanAngle_mem_Ioo h
  rw [← sin_pythagoreanAngle h, Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) hmem.2.le]

end Papers.arxiv_2308_13107
