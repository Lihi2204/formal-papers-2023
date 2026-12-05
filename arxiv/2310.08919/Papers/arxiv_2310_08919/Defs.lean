module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Canonical Carriers and Conic Definitions for Elementary Conic Constructions

This module establishes the canonical Euclidean plane carriers, affine line and affinity
constructors, and the four classical definitions of conic sections studied in Section 2 of
Ákos G. Horváth, *Elementary Constructions of conic sections*, `arXiv:2310.08919v1`.

## Main declarations

* `Papers.arxiv_2310_08919.Plane`, `Papers.arxiv_2310_08919.Space3`: canonical two- and
  three-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`).
* `Papers.arxiv_2310_08919.IsLine`, `Papers.arxiv_2310_08919.lineThrough`,
  `Papers.arxiv_2310_08919.perpLineThrough`, `Papers.arxiv_2310_08919.parallelLineThrough`:
  lines in the Euclidean plane represented as one-dimensional `AffineSubspace ℝ Plane`.
* `Papers.arxiv_2310_08919.orthogonalAffinity`: orthogonal affinity with a given axis line
  and nonzero scaling ratio.
* `Papers.arxiv_2310_08919.ellipseFociLocus`, `Papers.arxiv_2310_08919.hyperbolaFociLocus`,
  `Papers.arxiv_2310_08919.parabolaFocusLineLocus`: conic loci defined by foci and directrix
  (`def:fociandsemiaxes`).
* `Papers.arxiv_2310_08919.leadingCircleConicLocus`,
  `Papers.arxiv_2310_08919.leadingLineConicLocus`: conic loci defined by a focus and leading
  circle or leading line (`def:focusandleadingcircle`).
* `Papers.arxiv_2310_08919.focusDirectrixLocus`: conic locus defined by focus, directrix,
  and eccentricity (`def:focusandleadingline`).
* `Papers.arxiv_2310_08919.buddenCentralLocus`,
  `Papers.arxiv_2310_08919.buddenParabolaLocus`: Budden's metric/affine coordinate loci
  (`def:budden`).

## Source correspondence

* `def:fociandsemiaxes` (`hardconicconstructions_basic.tex`, lines 84–86): `ellipseFociLocus`,
  `hyperbolaFociLocus`, and `parabolaFocusLineLocus`.
* `def:focusandleadingcircle` (`hardconicconstructions_basic.tex`, lines 88–90):
  `leadingCircleConicLocus` and `leadingLineConicLocus`.
* `def:focusandleadingline` (`hardconicconstructions_basic.tex`, lines 92–94):
  `focusDirectrixLocus`.
* `def:budden` (`hardconicconstructions_basic.tex`, lines 98–110): `buddenCentralLocus` and
  `buddenParabolaLocus`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-- Canonical two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Canonical three-dimensional Euclidean space `ℝ³`, used for central cone projections. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a point in `Plane` from Cartesian coordinates `(x, y)`. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Construct a point in `Space3` from Cartesian coordinates `(x, y, z)`. -/
noncomputable def mkSpace3 (x y z : ℝ) : Space3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

@[simp]
theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by
  unfold mkPlane; rfl

@[simp]
theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by
  unfold mkPlane; rfl

@[simp]
theorem mkSpace3_apply_zero (x y z : ℝ) : mkSpace3 x y z 0 = x := by
  unfold mkSpace3; rfl

@[simp]
theorem mkSpace3_apply_one (x y z : ℝ) : mkSpace3 x y z 1 = y := by
  unfold mkSpace3; rfl

@[simp]
theorem mkSpace3_apply_two (x y z : ℝ) : mkSpace3 x y z 2 = z := by
  unfold mkSpace3; rfl

@[scoped ext]
theorem plane_ext {P Q : Plane} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i
  fin_cases i <;> assumption

@[simp]
theorem mkPlane_eta (P : Plane) : mkPlane (P 0) (P 1) = P := by
  ext <;> simp

theorem inner_plane_eq (P Q : Plane) : ⟪P, Q⟫ = P 0 * Q 0 + P 1 * Q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_plane_eq (P : Plane) : ‖P‖ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

theorem dist_sq_plane_eq (P Q : Plane) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_eq]
  simp [sq]

/-- Predicate asserting that an affine subspace of `Plane` is a one-dimensional line. -/
def IsLine (l : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ l.direction = 1

theorem isLine_iff (l : AffineSubspace ℝ Plane) :
    IsLine l ↔ Module.finrank ℝ l.direction = 1 :=
  Iff.rfl

theorem IsLine.nonempty {l : AffineSubspace ℝ Plane} (hl : IsLine l) :
    (l : Set Plane).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hmem : ∀ x : Plane, x ∉ l := fun x hx ↦ by
    have : x ∈ (l : Set Plane) := hx
    rw [h] at this
    exact this
  have hbot : l = ⊥ := by
    ext x
    simp [hmem x, AffineSubspace.notMem_bot]
  rw [isLine_iff, hbot, AffineSubspace.direction_bot, finrank_bot] at hl
  omega

/-- The affine line determined by two points `A` and `B`. -/
noncomputable def lineThrough (A B : Plane) : AffineSubspace ℝ Plane :=
  affineSpan ℝ ({A, B} : Set Plane)

theorem lineThrough_def (A B : Plane) :
    lineThrough A B = affineSpan ℝ ({A, B} : Set Plane) := by
  unfold lineThrough; rfl

@[simp]
theorem left_mem_lineThrough (A B : Plane) : A ∈ lineThrough A B :=
  subset_affineSpan ℝ _ (by simp)

@[simp]
theorem right_mem_lineThrough (A B : Plane) : B ∈ lineThrough A B :=
  subset_affineSpan ℝ _ (by simp)

theorem mem_lineThrough_iff {A B P : Plane} :
    P ∈ lineThrough A B ↔ ∃ t : ℝ, P = AffineMap.lineMap A B t := by
  rw [lineThrough_def]
  constructor
  · intro hP
    have hle : affineSpan ℝ ({A, B} : Set Plane) ≤ AffineSubspace.mk' A (ℝ ∙ (B -ᵥ A)) := by
      refine affineSpan_le.mpr ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxA | hxB
      · rw [hxA]; exact AffineSubspace.self_mem_mk' A _
      · rw [hxB]; exact AffineSubspace.mem_mk'.mpr (Submodule.mem_span_singleton_self (B -ᵥ A))
    have hmem := AffineSubspace.mem_mk'.mp (hle hP)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, ht, vsub_vadd]
  · rintro ⟨t, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t A B

theorem lineThrough_isLine {A B : Plane} (hAB : A ≠ B) : IsLine (lineThrough A B) := by
  rw [isLine_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hAB)

/-- The line passing through `P` perpendicular to `l`. -/
noncomputable def perpLineThrough (l : AffineSubspace ℝ Plane) (P : Plane) :
    AffineSubspace ℝ Plane :=
  AffineSubspace.mk' P l.directionᗮ

theorem perpLineThrough_def (l : AffineSubspace ℝ Plane) (P : Plane) :
    perpLineThrough l P = AffineSubspace.mk' P l.directionᗮ := by
  unfold perpLineThrough; rfl

@[simp]
theorem self_mem_perpLineThrough (l : AffineSubspace ℝ Plane) (P : Plane) :
    P ∈ perpLineThrough l P :=
  AffineSubspace.self_mem_mk' P l.directionᗮ

@[simp]
theorem mem_perpLineThrough_iff {l : AffineSubspace ℝ Plane} {P Q : Plane} :
    Q ∈ perpLineThrough l P ↔ Q -ᵥ P ∈ l.directionᗮ :=
  AffineSubspace.mem_mk'

theorem perpLineThrough_isLine {l : AffineSubspace ℝ Plane} (hl : IsLine l) (P : Plane) :
    IsLine (perpLineThrough l P) := by
  rw [isLine_iff, perpLineThrough_def, AffineSubspace.direction_mk']
  have hsum := Submodule.finrank_add_finrank_orthogonal l.direction
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [isLine_iff] at hl
  omega

/-- The line passing through `P` parallel to `l`. -/
noncomputable def parallelLineThrough (l : AffineSubspace ℝ Plane) (P : Plane) :
    AffineSubspace ℝ Plane :=
  AffineSubspace.mk' P l.direction

theorem parallelLineThrough_def (l : AffineSubspace ℝ Plane) (P : Plane) :
    parallelLineThrough l P = AffineSubspace.mk' P l.direction := by
  unfold parallelLineThrough; rfl

@[simp]
theorem self_mem_parallelLineThrough (l : AffineSubspace ℝ Plane) (P : Plane) :
    P ∈ parallelLineThrough l P :=
  AffineSubspace.self_mem_mk' P l.direction

@[simp]
theorem mem_parallelLineThrough_iff {l : AffineSubspace ℝ Plane} {P Q : Plane} :
    Q ∈ parallelLineThrough l P ↔ Q -ᵥ P ∈ l.direction :=
  AffineSubspace.mem_mk'

theorem parallelLineThrough_isLine {l : AffineSubspace ℝ Plane} (hl : IsLine l) (P : Plane) :
    IsLine (parallelLineThrough l P) := by
  rw [isLine_iff, parallelLineThrough_def, AffineSubspace.direction_mk']
  exact hl

/-- Orthogonal projection of a point `P` onto a nonempty affine subspace `l` of `Plane`. -/
noncomputable def affineProj (l : AffineSubspace ℝ Plane) [Nonempty l] (P : Plane) : Plane :=
  (Classical.arbitrary l : Plane) + l.direction.starProjection (P - (Classical.arbitrary l : Plane))

theorem affineProj_eq_of_mem {l : AffineSubspace ℝ Plane} [Nonempty l]
    {p₀ : Plane} (hp₀ : p₀ ∈ l) (P : Plane) :
    affineProj l P = p₀ + l.direction.starProjection (P - p₀) := by
  unfold affineProj
  have hdiff : (Classical.arbitrary l : Plane) -ᵥ p₀ ∈ l.direction :=
    AffineSubspace.vsub_mem_direction (Classical.arbitrary l).property hp₀
  have hproj :
      l.direction.starProjection ((Classical.arbitrary l : Plane) - p₀) =
        (Classical.arbitrary l : Plane) - p₀ :=
    Submodule.starProjection_eq_self_iff.mpr hdiff
  have hsub :
      P - p₀ = (P - (Classical.arbitrary l : Plane)) + ((Classical.arbitrary l : Plane) - p₀) := by
    abel
  rw [hsub, map_add, hproj]
  abel

@[simp]
theorem affineProj_mem (l : AffineSubspace ℝ Plane) [Nonempty l] (P : Plane) :
    affineProj l P ∈ l := by
  rw [affineProj, add_comm, ← vadd_eq_add]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (l.direction.starProjection_apply_mem _) (Classical.arbitrary l).property

@[simp]
theorem affineProj_eq_self_of_mem {l : AffineSubspace ℝ Plane} [Nonempty l]
    {P : Plane} (hP : P ∈ l) :
    affineProj l P = P := by
  rw [affineProj_eq_of_mem hP, sub_self, map_zero, add_zero]

theorem sub_affineProj_mem_orthogonal (l : AffineSubspace ℝ Plane) [Nonempty l] (P : Plane) :
    P - affineProj l P ∈ l.directionᗮ := by
  rw [affineProj]
  have heq :
      P - ((Classical.arbitrary l : Plane) +
        l.direction.starProjection (P - (Classical.arbitrary l : Plane))) =
      (P - (Classical.arbitrary l : Plane)) -
        l.direction.starProjection (P - (Classical.arbitrary l : Plane)) := by
    abel
  rw [heq]
  exact l.direction.sub_starProjection_mem_orthogonal _

private theorem starProjection_eq_zero_of_mem_orthogonal {K : Submodule ℝ Plane}
    {v : Plane} (hv : v ∈ Kᗮ) : K.starProjection v = 0 := by
  rw [Submodule.mem_orthogonal] at hv
  have h1 : ⟪K.starProjection v, K.starProjection v⟫ = 0 := by
    have hinner := K.starProjection_inner_eq_zero v (K.starProjection v)
      (K.starProjection_apply_mem v)
    have hv0 := hv (K.starProjection v) (K.starProjection_apply_mem v)
    rw [inner_sub_left, real_inner_comm] at hinner
    linarith
  exact inner_self_eq_zero.mp h1

theorem affineProj_add_orthogonal {l : AffineSubspace ℝ Plane} [Nonempty l]
    {p₀ : Plane} (hp₀ : p₀ ∈ l) {v : Plane} (hv : v ∈ l.directionᗮ) :
    affineProj l (p₀ + v) = p₀ := by
  rw [affineProj_eq_of_mem hp₀, add_sub_cancel_left,
    starProjection_eq_zero_of_mem_orthogonal hv, add_zero]

/-- Linear part of an orthogonal affinity fixing `K` and scaling `Kᗮ` by `k`. -/
noncomputable def orthogonalLinear (K : Submodule ℝ Plane) (k : ℝ) : Plane →ₗ[ℝ] Plane :=
  K.starProjection.toLinearMap + k • (LinearMap.id - K.starProjection.toLinearMap)

theorem orthogonalLinear_apply (K : Submodule ℝ Plane) (k : ℝ) (v : Plane) :
    orthogonalLinear K k v = K.starProjection v + k • (v - K.starProjection v) := by
  unfold orthogonalLinear
  rfl

theorem orthogonalLinear_comp (K : Submodule ℝ Plane) (k₁ k₂ : ℝ) (v : Plane) :
    orthogonalLinear K k₁ (orthogonalLinear K k₂ v) = orthogonalLinear K (k₁ * k₂) v := by
  simp only [orthogonalLinear_apply]
  have hp1 : K.starProjection (K.starProjection v) = K.starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
  have hp2 : K.starProjection (k₂ • (v - K.starProjection v)) = 0 := by
    rw [map_smul, starProjection_eq_zero_of_mem_orthogonal (K.sub_starProjection_mem_orthogonal v),
      smul_zero]
  rw [map_add, hp1, hp2, add_zero]
  module

/-- Linear equivalence fixing `K` and scaling `Kᗮ` by `k ≠ 0`. -/
noncomputable def orthogonalLinearEquiv (K : Submodule ℝ Plane) (k : ℝ) (hk : k ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap (orthogonalLinear K k) (orthogonalLinear K k⁻¹)
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, orthogonalLinear_comp,
        mul_inv_cancel₀ hk]
      simp [orthogonalLinear_apply])
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, orthogonalLinear_comp,
        inv_mul_cancel₀ hk]
      simp [orthogonalLinear_apply])

@[simp]
theorem orthogonalLinearEquiv_apply (K : Submodule ℝ Plane) (k : ℝ) (hk : k ≠ 0) (v : Plane) :
    orthogonalLinearEquiv K k hk v = K.starProjection v + k • (v - K.starProjection v) := by
  unfold orthogonalLinearEquiv
  rfl

/-- Orthogonal affinity with axis `l` and nonzero scaling ratio `k` perpendicular to `l`. -/
noncomputable def orthogonalAffinity (l : AffineSubspace ℝ Plane) [Nonempty l]
    (k : ℝ) (hk : k ≠ 0) : Plane ≃ᵃ[ℝ] Plane where
  toFun P := affineProj l P + k • (P - affineProj l P)
  invFun P := affineProj l P + k⁻¹ • (P - affineProj l P)
  left_inv P := by
    have hproj : affineProj l (affineProj l P + k • (P - affineProj l P)) = affineProj l P :=
      affineProj_add_orthogonal (affineProj_mem l P)
        (Submodule.smul_mem _ k (sub_affineProj_mem_orthogonal l P))
    simp only [hproj]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hk, one_smul, add_sub_cancel]
  right_inv P := by
    have hproj : affineProj l (affineProj l P + k⁻¹ • (P - affineProj l P)) = affineProj l P :=
      affineProj_add_orthogonal (affineProj_mem l P)
        (Submodule.smul_mem _ k⁻¹ (sub_affineProj_mem_orthogonal l P))
    simp only [hproj]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hk, one_smul, add_sub_cancel]
  linear := orthogonalLinearEquiv l.direction k hk
  map_vadd' P v := by
    simp only [vadd_eq_add, orthogonalLinearEquiv_apply]
    change affineProj l (v + P) + k • ((v + P) - affineProj l (v + P)) =
      l.direction.starProjection v + k • (v - l.direction.starProjection v) +
        (affineProj l P + k • (P - affineProj l P))
    have hproj : affineProj l (v + P) = affineProj l P + l.direction.starProjection v := by
      simp only [affineProj]
      have hsub :
          v + P - (Classical.arbitrary l : Plane) = v + (P - (Classical.arbitrary l : Plane)) := by
        abel
      rw [hsub, map_add]
      abel
    rw [hproj]
    module

@[simp]
theorem orthogonalAffinity_apply (l : AffineSubspace ℝ Plane) [Nonempty l]
    (k : ℝ) (hk : k ≠ 0) (P : Plane) :
    orthogonalAffinity l k hk P = affineProj l P + k • (P - affineProj l P) := by
  unfold orthogonalAffinity
  rfl

@[simp]
theorem orthogonalAffinity_symm_apply (l : AffineSubspace ℝ Plane) [Nonempty l]
    (k : ℝ) (hk : k ≠ 0) (P : Plane) :
    (orthogonalAffinity l k hk).symm P = affineProj l P + k⁻¹ • (P - affineProj l P) := by
  unfold orthogonalAffinity
  rfl

theorem orthogonalAffinity_apply_of_mem {l : AffineSubspace ℝ Plane} [Nonempty l]
    (k : ℝ) (hk : k ≠ 0) {P : Plane} (hP : P ∈ l) :
    orthogonalAffinity l k hk P = P := by
  simp [affineProj_eq_self_of_mem hP]

/-- Ellipse defined as the locus of points `P` with `dist P F₁ + dist P F₂ = 2 * a`
(`def:fociandsemiaxes`). -/
def ellipseFociLocus (F₁ F₂ : Plane) (a : ℝ) : Set Plane :=
  {P | dist P F₁ + dist P F₂ = 2 * a}

@[simp]
theorem mem_ellipseFociLocus_iff {F₁ F₂ P : Plane} {a : ℝ} :
    P ∈ ellipseFociLocus F₁ F₂ a ↔ dist P F₁ + dist P F₂ = 2 * a :=
  Iff.rfl

/-- Hyperbola defined as the locus of points `P` with `|dist P F₁ - dist P F₂| = 2 * a`
(`def:fociandsemiaxes`). -/
def hyperbolaFociLocus (F₁ F₂ : Plane) (a : ℝ) : Set Plane :=
  {P | |dist P F₁ - dist P F₂| = 2 * a}

@[simp]
theorem mem_hyperbolaFociLocus_iff {F₁ F₂ P : Plane} {a : ℝ} :
    P ∈ hyperbolaFociLocus F₁ F₂ a ↔ |dist P F₁ - dist P F₂| = 2 * a :=
  Iff.rfl

/-- Parabola defined as the locus of points equidistant from focus `F` and directrix `l`
(`def:fociandsemiaxes`). -/
def parabolaFocusLineLocus (F : Plane) (l : AffineSubspace ℝ Plane) : Set Plane :=
  {P | dist P F = Metric.infDist P l}

@[simp]
theorem mem_parabolaFocusLineLocus_iff {F P : Plane} {l : AffineSubspace ℝ Plane} :
    P ∈ parabolaFocusLineLocus F l ↔ dist P F = Metric.infDist P l :=
  Iff.rfl

/-- Predicate asserting that two circles in `Plane` are tangent (externally or internally). -/
def AreTangentCircles (s₁ s₂ : EuclideanGeometry.Sphere Plane) : Prop :=
  EuclideanGeometry.Sphere.IsExtTangent s₁ s₂ ∨
    EuclideanGeometry.Sphere.IsIntTangent s₁ s₂ ∨
    EuclideanGeometry.Sphere.IsIntTangent s₂ s₁

theorem areTangentCircles_iff (s₁ s₂ : EuclideanGeometry.Sphere Plane) :
    AreTangentCircles s₁ s₂ ↔
      EuclideanGeometry.Sphere.IsExtTangent s₁ s₂ ∨
      EuclideanGeometry.Sphere.IsIntTangent s₁ s₂ ∨
      EuclideanGeometry.Sphere.IsIntTangent s₂ s₁ :=
  Iff.rfl

/-- Conic defined as the locus of centers `P` of circles passing through focus `F` and tangent
to leading circle `L` (`def:focusandleadingcircle`). -/
def leadingCircleConicLocus (L : EuclideanGeometry.Sphere Plane) (F : Plane) : Set Plane :=
  {P | AreTangentCircles ⟨P, dist P F⟩ L}

@[simp]
theorem mem_leadingCircleConicLocus_iff {L : EuclideanGeometry.Sphere Plane} {F P : Plane} :
    P ∈ leadingCircleConicLocus L F ↔ AreTangentCircles ⟨P, dist P F⟩ L :=
  Iff.rfl

/-- Degenerate leading-circle conic (parabola) defined as the locus of centers `P` of circles
through focus `F` tangent to leading line `l` (`def:focusandleadingcircle`). -/
def leadingLineConicLocus (l : AffineSubspace ℝ Plane) (F : Plane) : Set Plane :=
  {P | EuclideanGeometry.Sphere.IsTangent ⟨P, dist P F⟩ l}

@[simp]
theorem mem_leadingLineConicLocus_iff {l : AffineSubspace ℝ Plane} {F P : Plane} :
    P ∈ leadingLineConicLocus l F ↔ EuclideanGeometry.Sphere.IsTangent ⟨P, dist P F⟩ l :=
  Iff.rfl

/-- Conic defined by focus `F`, directrix line `l`, and eccentricity `e`
(`def:focusandleadingline`). -/
def focusDirectrixLocus (F : Plane) (l : AffineSubspace ℝ Plane) (e : ℝ) : Set Plane :=
  {P | dist P F = e * Metric.infDist P l}

@[simp]
theorem mem_focusDirectrixLocus_iff {F P : Plane} {l : AffineSubspace ℝ Plane} {e : ℝ} :
    P ∈ focusDirectrixLocus F l e ↔ dist P F = e * Metric.infDist P l :=
  Iff.rfl

/-- Budden's metric/affine coordinate locus (`def:budden`) for a central conic with diameter
endpoints `Q, Q'`, conjugate direction `v`, and ratio constant `ν`.
For `P = V + y • v` with `V = AffineMap.lineMap Q Q' x`, the signed coordinates satisfy
`VQ = -x * dist Q Q'` and `VQ' = (1 - x) * dist Q Q'`, so `PV^2 / (VQ · VQ') = ν`. -/
def buddenCentralLocus (Q Q' v : Plane) (ν : ℝ) : Set Plane :=
  {P | ∃ x y : ℝ,
    P = AffineMap.lineMap Q Q' x + y • v ∧
    y ^ 2 * ‖v‖ ^ 2 = ν * (-x * (1 - x)) * dist Q Q' ^ 2}

@[simp]
theorem mem_buddenCentralLocus_iff {Q Q' v P : Plane} {ν : ℝ} :
    P ∈ buddenCentralLocus Q Q' v ν ↔
      ∃ x y : ℝ,
        P = AffineMap.lineMap Q Q' x + y • v ∧
        y ^ 2 * ‖v‖ ^ 2 = ν * (-x * (1 - x)) * dist Q Q' ^ 2 :=
  Iff.rfl

/-- Budden's metric/affine coordinate locus (`def:budden`) for a parabola with vertex `Q`,
axis ray direction `u`, tangent direction `v`, and focal parameter `ν > 0` (`PV^2 = ν · QV`). -/
def buddenParabolaLocus (Q u v : Plane) (ν : ℝ) : Set Plane :=
  {P | ∃ x y : ℝ,
    0 ≤ x ∧ P = Q + x • u + y • v ∧ y ^ 2 * ‖v‖ ^ 2 = ν * (x * ‖u‖)}

@[simp]
theorem mem_buddenParabolaLocus_iff {Q u v P : Plane} {ν : ℝ} :
    P ∈ buddenParabolaLocus Q u v ν ↔
      ∃ x y : ℝ, 0 ≤ x ∧ P = Q + x • u + y • v ∧ y ^ 2 * ‖v‖ ^ 2 = ν * (x * ‖u‖) :=
  Iff.rfl

end

end Papers.arxiv_2310_08919
