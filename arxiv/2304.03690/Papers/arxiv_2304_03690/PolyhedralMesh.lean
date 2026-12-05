module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Polyhedral Cells, Multivariate Polynomial Spaces, and Gauss--Green Integration by Parts

This module formalizes the element-level geometric, polynomial, and integration-by-parts
foundations for $hp$-adaptive hybridized discontinuous Galerkin (HDG) methods on polyhedral
meshes:

1. **Boundary classification and polyhedral cells (`BdryKind`, `PolyhedralCell`)**: bounded nonempty
   open convex polyhedra in $\mathbb{R}^d$ via finite unit-normal half-space presentations, with
   constructors `PolyhedralCell.box` and `PolyhedralCell.planarTriangle`.
2. **Multivariate polynomial spaces and operators**: `polyEval`, `PolyVec`, `evalPolyVec`,
   `pderivPolyVec`, `matMulPolyVec`, `constPolyVec`, and definite cell $L^2$ inner products
   (`cellL2Inner`, `cellL2NormSq`, `cellL2Inner_self_eq_zero_iff`).
3. **Polyhedral Gauss--Green integration by parts**: `cell_ibp_scalar`, `cell_ibp_matrix`,
   `cell_ibp_symm_self`, and `cell_ibp_const_cross` for $C^1$ fields on open neighborhoods of
   `K.closedSet`, proved directly from `TauCeti.setIntegral_openPolyhedron_fderiv_apply`.

## Main declarations

* `BdryKind`, `PolyhedralCell`,
  `PolyhedralCell.box`, `PolyhedralCell.planarTriangle`.
* `polyEval`, `analyticOnNhd_polyEval`,
  `contDiff_polyEval`, `fderiv_polyEval_single`,
  `PolyVec`, `evalPolyVec`, `pderivPolyVec`,
  `matMulPolyVec`, `constPolyVec`,
  `totalDegree_pderiv_le`, `cellL2Inner`,
  `cellL2NormSq`, `eq_zero_on_isOpen_of_setIntegral_eq_zero`,
  `cellL2Inner_self_eq_zero_iff`.
* `partialDeriv`, `partialDerivMat`,
  `cell_ibp_scalar`, `cell_ibp_matrix`,
  `cell_ibp_symm_self`, `cell_ibp_const_cross`.

## Source correspondence

Corresponds to `arXiv:2304.03690`, Sections 3.1--3.2 (polyhedral elements, bounded-degree
polynomial spaces, cell $L^2$ inner products, and Gauss--Green integration by parts).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Boundary Classification and Polyhedral Cells -/

/-- Classification of boundary mortar conditions: Dirichlet, Neumann, or Robin. -/
inductive BdryKind where
  /-- Dirichlet boundary condition. -/
  | dirichlet
  /-- Neumann boundary condition. -/
  | neumann
  /-- Robin boundary condition. -/
  | robin
  deriving DecidableEq, Repr

/-- `BdryKind` has at least two distinct boundary condition types. -/
instance instNontrivialBdryKind : Nontrivial BdryKind :=
  ⟨⟨.dirichlet, .neumann, BdryKind.noConfusion⟩⟩

/-- A bounded nonempty open convex polyhedron in `EuclideanSpace ℝ (Fin d)` presented by
`numFacets` half-spaces `{x | ⟪x, normal i⟫ < offset i}` with pairwise distinct unit outer
normals. -/
structure PolyhedralCell (d : ℕ) where
  /-- Number of bounding half-space facets. -/
  numFacets : ℕ
  /-- Unit outward normal vector for each facet. -/
  normal : Fin numFacets → EuclideanSpace ℝ (Fin d)
  /-- Affine half-space threshold `c_i` for each facet. -/
  offset : Fin numFacets → ℝ
  /-- Every outward normal has Euclidean norm `1`. -/
  unit_normal : ∀ i, ‖normal i‖ = 1
  /-- Distinct facets have distinct outward normals. -/
  pairwise_distinct : Pairwise fun i j ↦ normal i ≠ normal j
  /-- The open polyhedron is nonempty. -/
  nonempty : (TauCeti.openPolyhedron normal offset).Nonempty
  /-- The open polyhedron is bounded in `EuclideanSpace ℝ (Fin d)`. -/
  bounded : Bornology.IsBounded (TauCeti.openPolyhedron normal offset)

namespace PolyhedralCell

section CellAPI

variable {d : ℕ} (K : PolyhedralCell d)

/-- The open polyhedral domain `TauCeti.openPolyhedron K.normal K.offset`. -/
def openSet : Set (EuclideanSpace ℝ (Fin d)) := TauCeti.openPolyhedron K.normal K.offset
theorem openSet_def : K.openSet = TauCeti.openPolyhedron K.normal K.offset := rfl
@[simp, grind =] theorem mem_openSet_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.openSet ↔ ∀ i, ⟪x, K.normal i⟫ < K.offset i := Iff.rfl

/-- The closed polyhedral cell `TauCeti.closedPolyhedron K.normal K.offset`. -/
def closedSet : Set (EuclideanSpace ℝ (Fin d)) := TauCeti.closedPolyhedron K.normal K.offset
theorem closedSet_def : K.closedSet = TauCeti.closedPolyhedron K.normal K.offset := rfl
@[simp, grind =] theorem mem_closedSet_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.closedSet ↔ ∀ i, ⟪x, K.normal i⟫ ≤ K.offset i := Iff.rfl

/-- The `i`-th closed boundary facet `TauCeti.polyhedronFacet K.normal K.offset i`. -/
def facet (i : Fin K.numFacets) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.polyhedronFacet K.normal K.offset i
theorem facet_def (i : Fin K.numFacets) :
    K.facet i = TauCeti.polyhedronFacet K.normal K.offset i := rfl
@[simp, grind =] theorem mem_facet_iff {i : Fin K.numFacets} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.facet i ↔ x ∈ frontier K.openSet ∧ ⟪x, K.normal i⟫ = K.offset i := Iff.rfl

/-- The `i`-th open boundary facet `TauCeti.openPolyhedronFacet K.normal K.offset i`. -/
def openFacet (i : Fin K.numFacets) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.openPolyhedronFacet K.normal K.offset i
theorem openFacet_def (i : Fin K.numFacets) :
    K.openFacet i = TauCeti.openPolyhedronFacet K.normal K.offset i := rfl
@[simp, grind =] theorem mem_openFacet_iff {i : Fin K.numFacets} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.openFacet i ↔ x ∈ frontier K.openSet ∧ ⟪x, K.normal i⟫ = K.offset i ∧
      ∀ j, j ≠ i → ⟪x, K.normal j⟫ < K.offset j := Iff.rfl

/-- The Euclidean diameter `Metric.diam K.openSet` of the cell `K`. -/
def diam : ℝ := Metric.diam K.openSet
theorem diam_def : K.diam = Metric.diam K.openSet := rfl

theorem isOpen_openSet : IsOpen K.openSet := TauCeti.isOpen_openPolyhedron K.normal K.offset
theorem convex_openSet : Convex ℝ K.openSet := TauCeti.convex_openPolyhedron K.normal K.offset
theorem isConnected_openSet : IsConnected K.openSet := ⟨K.nonempty, K.convex_openSet.isPreconnected⟩
theorem closure_openSet : closure K.openSet = K.closedSet :=
  TauCeti.closure_openPolyhedron_eq_closedPolyhedron K.nonempty
theorem openSet_subset_closedSet : K.openSet ⊆ K.closedSet :=
  subset_closure.trans_eq K.closure_openSet
theorem isCompact_closedSet : IsCompact K.closedSet := by
  rw [← K.closure_openSet]; exact K.bounded.isCompact_closure
theorem facet_eq_closedSet_inter (i : Fin K.numFacets) :
    K.facet i = K.closedSet ∩ {x | ⟪x, K.normal i⟫ = K.offset i} :=
  TauCeti.polyhedronFacet_eq_closedPolyhedron_inter K.nonempty i
theorem facet_subset_closedSet (i : Fin K.numFacets) : K.facet i ⊆ K.closedSet := by
  rw [K.facet_eq_closedSet_inter]; exact Set.inter_subset_left
theorem facet_subset_hyperplane (i : Fin K.numFacets) :
    K.facet i ⊆ {x | ⟪x, K.normal i⟫ = K.offset i} := by
  rw [K.facet_eq_closedSet_inter]; exact Set.inter_subset_right
theorem isCompact_facet (i : Fin K.numFacets) : IsCompact (K.facet i) :=
  K.isCompact_closedSet.of_isClosed_subset
    (TauCeti.isClosed_polyhedronFacet K.normal K.offset i) (K.facet_subset_closedSet i)
theorem measurableSet_facet (i : Fin K.numFacets) : MeasurableSet (K.facet i) :=
  (TauCeti.isClosed_polyhedronFacet K.normal K.offset i).measurableSet
theorem measure_openSet_pos : 0 < volume K.openSet :=
  K.isOpen_openSet.measure_pos volume K.nonempty

/-- In dimension `d ≥ 1`, every cell has strictly positive diameter `0 < K.diam`. -/
theorem diam_pos (hd : 1 ≤ d) : 0 < K.diam := by
  obtain ⟨x, hx⟩ := K.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 K.isOpen_openSet x hx
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • EuclideanSpace.single ⟨0, hd⟩ 1
  have hnorm : ‖y - x‖ = r / 2 := by
    have hsub : y - x = (r / 2) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := add_sub_cancel_left x _
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  exact (show 0 < dist x y by rw [dist_eq_norm, norm_sub_rev, hnorm]; positivity).trans_le
    (Metric.dist_le_diam_of_mem K.bounded hx
      (hball (by rw [Metric.mem_ball, dist_eq_norm, hnorm]; linarith)))

/-- Every boundary facet `K.facet i` has finite `(d - 1)`-dimensional Euclidean Hausdorff
measure. -/
theorem facet_measure_lt_top (i : Fin K.numFacets) : μHE[d - 1] (K.facet i) < ⊤ := by
  rw [facet_def]
  simpa only [finrank_euclideanSpace_fin] using
    TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top K.unit_normal K.offset K.bounded i

theorem integrableOn_openSet_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : ContinuousOn f K.closedSet) :
    IntegrableOn f K.openSet :=
  (hf.integrableOn_compact K.isCompact_closedSet).mono_set K.openSet_subset_closedSet

theorem integrableOn_facet_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin d) → G} (hf : ContinuousOn f K.closedSet) (i : Fin K.numFacets) :
    IntegrableOn f (K.facet i) μHE[d - 1] :=
  (hf.mono (K.facet_subset_closedSet i)).integrableOn_of_subset_isCompact
    (K.isCompact_facet i) (K.measurableSet_facet i) Subset.rfl (K.facet_measure_lt_top i).ne

end CellAPI

/-! ### 2. Real Cell Constructors: Orthogonal Boxes and Planar Triangles -/

section BoxConstructor

/-- Facet index in `Fin (d + d)` corresponding to a signed coordinate face `Fin d ⊕ Fin d`. -/
def boxFacetIndex {d : ℕ} (s : Fin d ⊕ Fin d) : Fin (d + d) := finSumFinEquiv s
theorem boxFacetIndex_def {d : ℕ} (s : Fin d ⊕ Fin d) :
    boxFacetIndex s = finSumFinEquiv s := rfl

/-- Orthogonal polyhedral box cell `{x ∈ ℝ^d | ∀ i, a i < x i ∧ x i < b i}` built via
`TauCeti.polyhedronBox`. -/
def box {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) : PolyhedralCell d where
  numFacets := d + d
  normal := TauCeti.polyhedronBoxNormal (ι := Fin d) ∘ finSumFinEquiv.symm
  offset := TauCeti.polyhedronBoxThreshold a b ∘ finSumFinEquiv.symm
  unit_normal := fun i ↦ TauCeti.norm_polyhedronBoxNormal (finSumFinEquiv.symm i)
  pairwise_distinct := fun _ _ hij ↦
    TauCeti.pairwise_ne_polyhedronBoxNormal (finSumFinEquiv.symm.injective.ne hij)
  nonempty := by
    obtain ⟨x, hx⟩ := TauCeti.nonempty_polyhedronBox hab
    rw [← TauCeti.openPolyhedron_polyhedronBox a b] at hx
    exact ⟨x, fun i ↦ hx (finSumFinEquiv.symm i)⟩
  bounded := by
    have hsub : TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin d) ∘
        finSumFinEquiv.symm) (TauCeti.polyhedronBoxThreshold a b ∘ finSumFinEquiv.symm) ⊆
        (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
      rw [← TauCeti.openPolyhedron_polyhedronBox a b]
      intro s; simpa [TauCeti.mem_openPolyhedron_iff] using hx (finSumFinEquiv s)
    exact (TauCeti.isBounded_polyhedronBox a b).subset hsub

theorem openSet_box {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    (box a b hab).openSet = (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← TauCeti.openPolyhedron_polyhedronBox a b]; ext x
  simp only [openSet_def, box, TauCeti.mem_openPolyhedron_iff, Function.comp_apply]
  exact ⟨fun h s ↦ by simpa using h (finSumFinEquiv s), fun h i ↦ h (finSumFinEquiv.symm i)⟩

theorem closedSet_box {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    (box a b hab).closedSet = {x : EuclideanSpace ℝ (Fin d) | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  ext x; simp only [mem_closedSet_iff, box, Function.comp_apply, mem_ofPred_eq]
  have heqv : (∀ i : Fin (d + d), ⟪x, TauCeti.polyhedronBoxNormal (finSumFinEquiv.symm i)⟫ ≤
      TauCeti.polyhedronBoxThreshold a b (finSumFinEquiv.symm i)) ↔
      ∀ s : Fin d ⊕ Fin d, ⟪x, TauCeti.polyhedronBoxNormal s⟫ ≤
        TauCeti.polyhedronBoxThreshold a b s :=
    ⟨fun h s ↦ by simpa using h (finSumFinEquiv s), fun h i ↦ h (finSumFinEquiv.symm i)⟩
  rw [heqv, Sum.forall]
  simp only [TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr,
    TauCeti.polyhedronBoxThreshold_inl, TauCeti.polyhedronBoxThreshold_inr,
    EuclideanSpace.inner_single_right, inner_neg_right, one_mul, starRingEnd_apply, star_trivial,
    neg_le_neg_iff]
  exact ⟨fun ⟨hb, ha⟩ m ↦ ⟨ha m, hb m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩

/-- Outward unit normal on the box facet corresponding to `s : Fin d ⊕ Fin d`. -/
theorem normal_box_facetIndex {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (s : Fin d ⊕ Fin d) :
    (box a b hab).normal (Fin.cast rfl (boxFacetIndex s)) = TauCeti.polyhedronBoxNormal s := by
  simp [box, boxFacetIndex]

/-- Affine half-space offset on the box facet corresponding to `s : Fin d ⊕ Fin d`. -/
theorem offset_box_facetIndex {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (s : Fin d ⊕ Fin d) :
    (box a b hab).offset (Fin.cast rfl (boxFacetIndex s)) =
      TauCeti.polyhedronBoxThreshold a b s := by
  simp [box, boxFacetIndex]

/-- Facet characterization of a 2D orthogonal box `PolyhedralCell.box a b hab`. -/
theorem facet_box_two {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (s : Fin 2 ⊕ Fin 2) :
    (box a b hab).facet (Fin.cast rfl (boxFacetIndex s)) =
      match s with
      | Sum.inl 0 => {x | x 0 = b 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1}
      | Sum.inl 1 => {x | x 1 = b 1 ∧ a 0 ≤ x 0 ∧ x 0 ≤ b 0}
      | Sum.inr 0 => {x | x 0 = a 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1}
      | Sum.inr 1 => {x | x 1 = a 1 ∧ a 0 ≤ x 0 ∧ x 0 ≤ b 0} := by
  rw [facet_eq_closedSet_inter, closedSet_box, normal_box_facetIndex, offset_box_facetIndex]
  have h0 : a 0 ≤ b 0 := (hab 0).le; have h1 : a 1 ≤ b 1 := (hab 1).le
  rcases s with k | k <;> fin_cases k <;>
    · ext x
      simp only [mem_inter_iff, mem_ofPred_eq, TauCeti.polyhedronBoxNormal_inl,
        TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxThreshold_inl,
        TauCeti.polyhedronBoxThreshold_inr, EuclideanSpace.inner_single_right, inner_neg_right,
        one_mul, starRingEnd_apply, star_trivial, neg_inj, Fin.forall_fin_two, Fin.isValue]
      constructor
      · rintro ⟨⟨ha0, ha1⟩, hx⟩; exact ⟨hx, by tauto, by tauto⟩
      · rintro ⟨hx, hl, hu⟩; refine ⟨⟨?_, ?_⟩, hx⟩ <;> simp_all

/-- Facet enumeration and characterization for any facet `f : Fin (box a b hab).numFacets`. -/
theorem exists_boxFacetIndex_facet_two {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (f : Fin (box a b hab).numFacets) :
    ∃ s : Fin 2 ⊕ Fin 2, f = Fin.cast rfl (boxFacetIndex s) ∧
      (box a b hab).facet f =
        match s with
        | Sum.inl 0 => {x | x 0 = b 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1}
        | Sum.inl 1 => {x | x 1 = b 1 ∧ a 0 ≤ x 0 ∧ x 0 ≤ b 0}
        | Sum.inr 0 => {x | x 0 = a 0 ∧ a 1 ≤ x 1 ∧ x 1 ≤ b 1}
        | Sum.inr 1 => {x | x 1 = a 1 ∧ a 0 ≤ x 0 ∧ x 0 ≤ b 0} := by
  let f' : Fin (2 + 2) := Fin.cast rfl f
  have hcast : f = Fin.cast rfl (boxFacetIndex (finSumFinEquiv.symm f')) :=
    Fin.ext (congrArg Fin.val (finSumFinEquiv.apply_symm_apply f').symm)
  refine ⟨finSumFinEquiv.symm f', hcast, ?_⟩
  conv_lhs => rw [hcast]
  exact facet_box_two hab (finSumFinEquiv.symm f')

end BoxConstructor

section PlanarTriangleConstructor

/-- Twice the signed area determinant of the planar triangle `(v₀, v₁, v₂)` in `ℝ²`. -/
def triangleDet2D (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)
theorem triangleDet2D_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triangleDet2D v₀ v₁ v₂ = (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) :=
  rfl

/-- Vertex map `Fin 3 → ℝ²` for planar triangle `(v₀, v₁, v₂)`. -/
def triVert (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v₀ | 1 => v₁ | 2 => v₂
/-- Cyclic-next vertex map `Fin 3 → ℝ²` for planar triangle `(v₀, v₁, v₂)`. -/
def triNext (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v₁ | 1 => v₂ | 2 => v₀
/-- Opposite vertex map `Fin 3 → ℝ²` for planar triangle `(v₀, v₁, v₂)`. -/
def triOpp (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => v₂ | 1 => v₀ | 2 => v₁

/-- Unnormalized outward edge normal for planar triangle `(v₀, v₁, v₂)`. -/
def triRawNormal (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  let a := triVert v₀ v₁ v₂ i; let b := triNext v₀ v₁ v₂ i
  WithLp.toLp 2 ![b 1 - a 1, -(b 0 - a 0)]
/-- Unit outward edge normal for planar triangle `(v₀, v₁, v₂)`. -/
def triUnitNormal (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := ‖triRawNormal v₀ v₁ v₂ i‖⁻¹ • triRawNormal v₀ v₁ v₂ i
/-- Half-space affine offset for edge `i` of planar triangle `(v₀, v₁, v₂)`. -/
def triOffset (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) : ℝ :=
  ⟪triVert v₀ v₁ v₂ i, triUnitNormal v₀ v₁ v₂ i⟫

private lemma triRawNormal_inner (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, triRawNormal v₀ v₁ v₂ i⟫ =
      x 0 * (triNext v₀ v₁ v₂ i 1 - triVert v₀ v₁ v₂ i 1) -
      x 1 * (triNext v₀ v₁ v₂ i 0 - triVert v₀ v₁ v₂ i 0) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, triRawNormal]; ring

private lemma triRawNormal_opp_inner (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    ⟪triOpp v₀ v₁ v₂ i - triVert v₀ v₁ v₂ i, triRawNormal v₀ v₁ v₂ i⟫ =
      -triangleDet2D v₀ v₁ v₂ := by
  fin_cases i <;>
    (simp only [inner_sub_left, triRawNormal_inner, triVert, triNext, triOpp, triangleDet2D]; ring)

private lemma triRawNormal_edge_inner (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    ⟪triNext v₀ v₁ v₂ i - triVert v₀ v₁ v₂ i, triRawNormal v₀ v₁ v₂ i⟫ = 0 := by
  fin_cases i <;> (simp only [inner_sub_left, triRawNormal_inner, triVert, triNext]; ring)

private lemma triRawNormal_ne_zero {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 < triangleDet2D v₀ v₁ v₂) (i : Fin 3) : triRawNormal v₀ v₁ v₂ i ≠ 0 := fun h0 ↦ by
  have h := triRawNormal_opp_inner v₀ v₁ v₂ i; rw [h0, inner_zero_right] at h; linarith

/-- Construct a planar triangular `PolyhedralCell 2` from three positively oriented vertices
`v₀, v₁, v₂ : EuclideanSpace ℝ (Fin 2)` satisfying `0 < triangleDet2D v₀ v₁ v₂`. -/
def planarTriangle (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hdet : 0 < triangleDet2D v₀ v₁ v₂) : PolyhedralCell 2 where
  numFacets := 3
  normal := triUnitNormal v₀ v₁ v₂
  offset := triOffset v₀ v₁ v₂
  unit_normal := fun i ↦ by
    rw [triUnitNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (triRawNormal_ne_zero hdet i))]
  pairwise_distinct := fun i j hij h_eq ↦ by
    have hneq : ∀ a b : Fin 3,
        ⟪triNext v₀ v₁ v₂ a - triVert v₀ v₁ v₂ a, triRawNormal v₀ v₁ v₂ b⟫ =
          triangleDet2D v₀ v₁ v₂ →
        triUnitNormal v₀ v₁ v₂ a ≠ triUnitNormal v₀ v₁ v₂ b := fun a b hval hEq ↦ by
      have h0 : ⟪triNext v₀ v₁ v₂ a - triVert v₀ v₁ v₂ a, triUnitNormal v₀ v₁ v₂ a⟫ = 0 := by
        simp [triUnitNormal, real_inner_smul_right, triRawNormal_edge_inner]
      have hpos :
          0 < ⟪triNext v₀ v₁ v₂ a - triVert v₀ v₁ v₂ a, triUnitNormal v₀ v₁ v₂ b⟫ := by
        rw [triUnitNormal, real_inner_smul_right, hval]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (triRawNormal_ne_zero hdet b))) hdet
      rw [← hEq, h0] at hpos; exact lt_irrefl 0 hpos
    have h01 : triUnitNormal v₀ v₁ v₂ 0 ≠ triUnitNormal v₀ v₁ v₂ 1 := hneq 0 1
      (by simp only [inner_sub_left, triRawNormal_inner, triVert, triNext, triangleDet2D]; ring)
    have h12 : triUnitNormal v₀ v₁ v₂ 1 ≠ triUnitNormal v₀ v₁ v₂ 2 := hneq 1 2
      (by simp only [inner_sub_left, triRawNormal_inner, triVert, triNext, triangleDet2D]; ring)
    have h20 : triUnitNormal v₀ v₁ v₂ 2 ≠ triUnitNormal v₀ v₁ v₂ 0 := hneq 2 0
      (by simp only [inner_sub_left, triRawNormal_inner, triVert, triNext, triangleDet2D]; ring)
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | exact h01 h_eq | exact h12 h_eq | exact h20 h_eq |
        exact h01 h_eq.symm | exact h12 h_eq.symm | exact h20 h_eq.symm
  nonempty := by
    refine ⟨(1 / 3 : ℝ) • (v₀ + v₁ + v₂), fun i ↦ ?_⟩
    have hn : 0 < ‖triRawNormal v₀ v₁ v₂ i‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (triRawNormal_ne_zero hdet i))
    have hdiff : (1 / 3 : ℝ) • (v₀ + v₁ + v₂) - triVert v₀ v₁ v₂ i =
        (1 / 3 : ℝ) • ((triNext v₀ v₁ v₂ i - triVert v₀ v₁ v₂ i) +
          (triOpp v₀ v₁ v₂ i - triVert v₀ v₁ v₂ i)) := by
      fin_cases i <;> simp only [triVert, triNext, triOpp] <;> module
    have hneg : ⟪(1 / 3 : ℝ) • (v₀ + v₁ + v₂) - triVert v₀ v₁ v₂ i,
        triRawNormal v₀ v₁ v₂ i⟫ < 0 := by
      rw [hdiff, real_inner_smul_left, inner_add_left, triRawNormal_edge_inner,
        triRawNormal_opp_inner, zero_add]; linarith
    have hsub : ⟪(1 / 3 : ℝ) • (v₀ + v₁ + v₂), triUnitNormal v₀ v₁ v₂ i⟫ -
        triOffset v₀ v₁ v₂ i < 0 := by
      rw [triOffset, ← inner_sub_left, triUnitNormal, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hn hneg
    linarith
  bounded := by
    have hsub : TauCeti.openPolyhedron (triUnitNormal v₀ v₁ v₂) (triOffset v₀ v₁ v₂) ⊆
        convexHull ℝ ({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx; let D := triangleDet2D v₀ v₁ v₂
      let w : Fin 3 → ℝ := ![-⟪x - v₁, triRawNormal v₀ v₁ v₂ 1⟫ / D,
        -⟪x - v₂, triRawNormal v₀ v₁ v₂ 2⟫ / D, -⟪x - v₀, triRawNormal v₀ v₁ v₂ 0⟫ / D]
      let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₂]
      have hraw_lt : ∀ i : Fin 3,
          ⟪x - triVert v₀ v₁ v₂ i, triRawNormal v₀ v₁ v₂ i⟫ < 0 := fun i ↦ by
        have hsub_lt : ⟪x - triVert v₀ v₁ v₂ i, triUnitNormal v₀ v₁ v₂ i⟫ < 0 := by
          rw [inner_sub_left]; exact sub_neg.mpr (hx i)
        have hn : 0 < ‖triRawNormal v₀ v₁ v₂ i‖⁻¹ :=
          inv_pos.mpr (norm_pos_iff.mpr (triRawNormal_ne_zero hdet i))
        rw [triUnitNormal, real_inner_smul_right] at hsub_lt
        exact (mul_neg_iff.mp hsub_lt).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hn.not_gt)
      have hw0 : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by
        fin_cases i <;> exact div_nonneg (neg_nonneg.mpr (hraw_lt _).le) hdet.le
      have hw1 : ∑ i : Fin 3, w i = 1 := by
        rw [Fin.sum_univ_three]; dsimp [w]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hdet.ne']
        simp only [inner_sub_left, triRawNormal_inner, triVert, triNext, triangleDet2D]; ring
      have hlin : ∑ i : Fin 3, w i • z i = x := by
        rw [Fin.sum_univ_three]; dsimp [w, z]; ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_sub_left, triRawNormal_inner, triVert, triNext]
        fin_cases k <;>
          (dsimp only [D]; simp only [Fin.zero_eta, Fin.mk_one]
           field_simp [hdet.ne']; simp only [triangleDet2D]; ring)
      exact mem_convexHull_of_exists_fintype w z hw0 hw1 (fun i ↦ by fin_cases i <;> simp [z]) hlin
    exact (({v₀, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isCompact_convexHull ℝ
      ).isBounded.subset hsub

end PlanarTriangleConstructor

end PolyhedralCell

/-! ### 3. Multivariate Polynomial Spaces, Operators, and Cell $L^2$ Inner Products -/

section PolynomialSpaces

/-- Pointwise evaluation of a `d`-variate polynomial `p` at `x : EuclideanSpace ℝ (Fin d)`. -/
def polyEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (WithLp.ofLp x) p

theorem polyEval_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    polyEval p = fun x ↦ MvPolynomial.eval (WithLp.ofLp x) p := rfl
@[simp] theorem polyEval_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (0 : MvPolynomial (Fin d) ℝ) x = 0 := by simp [polyEval]
@[simp] theorem polyEval_C {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (MvPolynomial.C c : MvPolynomial (Fin d) ℝ) x = c := by simp [polyEval]
@[simp] theorem polyEval_X {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (MvPolynomial.X k : MvPolynomial (Fin d) ℝ) x = x k := by simp [polyEval]
@[simp] theorem polyEval_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p + q) x = polyEval p x + polyEval q x := by
  simp [polyEval]
@[simp] theorem polyEval_sub {d : ℕ} (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p - q) x = polyEval p x - polyEval q x := by
  simp [polyEval]
@[simp] theorem polyEval_neg {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (-p) x = -polyEval p x := by simp [polyEval]
@[simp] theorem polyEval_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (c • p) x = c * polyEval p x := by simp [polyEval]
@[simp] theorem polyEval_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval (p * q) x = polyEval p x * polyEval q x := by
  simp [polyEval]

/-- Every multivariate polynomial evaluation `polyEval p` is real-analytic on `ℝ^d`. -/
theorem analyticOnNhd_polyEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    AnalyticOnNhd ℝ (polyEval p) Set.univ :=
  AnalyticOnNhd.eval_continuousLinearMap
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap p

/-- Every multivariate polynomial evaluation `polyEval p` is `C^n` for every `n : WithTop ℕ∞`. -/
theorem contDiff_polyEval {d : ℕ} {n : WithTop ℕ∞} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ n (polyEval p) := (analyticOnNhd_polyEval p).contDiff

/-- Directional Fréchet derivative of `polyEval p` along `EuclideanSpace.single k 1` equals
evaluation of `MvPolynomial.pderiv k p`. -/
theorem fderiv_polyEval_single {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fderiv ℝ (polyEval p) x (EuclideanSpace.single k 1) =
      polyEval (MvPolynomial.pderiv k p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : polyEval (MvPolynomial.C a : MvPolynomial (Fin d) ℝ) = fun _ ↦ a := by ext; simp
    rw [hfun, fderiv_const_apply]; simp
  | add p q hp hq =>
    have hfun : polyEval (p + q) = polyEval p + polyEval q := by ext; simp
    rw [hfun, fderiv_add ((contDiff_polyEval (n := 1) p).differentiable one_ne_zero x)
      ((contDiff_polyEval (n := 1) q).differentiable one_ne_zero x),
      add_apply, hp, hq, map_add, polyEval_add]
  | mul_X p j hp =>
    have hfun : polyEval (p * MvPolynomial.X j) =
        fun y ↦ polyEval p y * EuclideanSpace.proj j y := by ext y; simp [EuclideanSpace.proj]
    have hprod := (((contDiff_polyEval (n := 1) p).differentiable one_ne_zero x).hasFDerivAt).mul
      (EuclideanSpace.proj j).hasFDerivAt
    have hfd : fderiv ℝ (fun y ↦ polyEval p y * EuclideanSpace.proj j y) x =
        polyEval p x • EuclideanSpace.proj j +
          EuclideanSpace.proj j x • fderiv ℝ (polyEval p) x := hprod.fderiv
    rw [hfun, hfd]; simp only [add_apply, smul_apply, smul_eq_mul]
    have hproj : (EuclideanSpace.proj j) (EuclideanSpace.single k (1 : ℝ)) =
        if j = k then 1 else 0 := by
      classical
      change (EuclideanSpace.single k (1 : ℝ)) j = _
      by_cases hjk : j = k <;> simp [hjk]
    have hxj : EuclideanSpace.proj j x = x j := rfl
    have hpX : MvPolynomial.pderiv k (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) =
        if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, MvPolynomial.pderiv_X_of_ne hjk]
    rw [hproj, hxj, hp, MvPolynomial.pderiv_mul, hpX]
    by_cases hjk : j = k <;> (simp [hjk]; ring)

/-- Algebraic partial differentiation does not increase total degree. -/
theorem totalDegree_pderiv_le {d : ℕ} (k : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.pderiv k p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.pderiv k p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hle := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hsum : (m + Finsupp.single k 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

/-- Vector-valued `d`-variate polynomial space `ℙ_d^{deg, m}`. -/
abbrev PolyVec (d deg m : ℕ) : Type := Fin m → MvPolynomial.restrictTotalDegree (Fin d) ℝ deg

/-- Pointwise evaluation of a `PolyVec d deg m` at `x : EuclideanSpace ℝ (Fin d)`. -/
def evalPolyVec {d deg m : ℕ} (u : PolyVec d deg m) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin m) : ℝ := polyEval (u j).1 x
theorem evalPolyVec_def {d deg m : ℕ} (u : PolyVec d deg m) :
    evalPolyVec u = fun x j ↦ polyEval (u j).1 x := rfl
@[simp] theorem evalPolyVec_apply {d deg m : ℕ} (u : PolyVec d deg m)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) : evalPolyVec u x j = polyEval (u j).1 x := rfl
@[simp] theorem evalPolyVec_zero {d deg m : ℕ} : evalPolyVec (0 : PolyVec d deg m) = 0 := by
  ext; simp
@[simp] theorem evalPolyVec_add {d deg m : ℕ} (u v : PolyVec d deg m) :
    evalPolyVec (u + v) = evalPolyVec u + evalPolyVec v := by ext; simp
@[simp] theorem evalPolyVec_sub {d deg m : ℕ} (u v : PolyVec d deg m) :
    evalPolyVec (u - v) = evalPolyVec u - evalPolyVec v := by ext; simp
@[simp] theorem evalPolyVec_neg {d deg m : ℕ} (u : PolyVec d deg m) :
    evalPolyVec (-u) = -evalPolyVec u := by ext; simp
@[simp] theorem evalPolyVec_smul {d deg m : ℕ} (c : ℝ) (u : PolyVec d deg m) :
    evalPolyVec (c • u) = c • evalPolyVec u := by ext; simp
theorem contDiff_evalPolyVec {d deg m : ℕ} {n : WithTop ℕ∞} (u : PolyVec d deg m) :
    ContDiff ℝ n (evalPolyVec u) := contDiff_pi.mpr fun j ↦ contDiff_polyEval (u j).1

/-- Componentwise `k`-th partial derivative of `u : PolyVec d deg m`. -/
def pderivPolyVec {d deg m : ℕ} (k : Fin d) (u : PolyVec d deg m) : PolyVec d deg m :=
  fun j ↦ ⟨MvPolynomial.pderiv k (u j).1, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    ((totalDegree_pderiv_le k _).trans ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 (u j).2))⟩
theorem pderivPolyVec_def {d deg m : ℕ} (k : Fin d) (u : PolyVec d deg m) (j : Fin m) :
    (pderivPolyVec k u j).1 = MvPolynomial.pderiv k (u j).1 := rfl
/-- Evaluation of the `k`-th partial derivative polynomial vector `pderivPolyVec k u`. -/
theorem evalPolyVec_pderivPolyVec {d deg m : ℕ} (k : Fin d) (u : PolyVec d deg m)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    evalPolyVec (pderivPolyVec k u) x j =
      fderiv ℝ (fun y ↦ evalPolyVec u y j) x (EuclideanSpace.single k 1) := by
  change polyEval (MvPolynomial.pderiv k (u j).1) x = _; rw [← fderiv_polyEval_single]; rfl

/-- Constant matrix multiplication `A *ᵥ u` on vector polynomials `PolyVec d deg n`. -/
def matMulPolyVec {d deg m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : PolyVec d deg n) :
    PolyVec d deg m := fun i ↦ ∑ j : Fin n, A i j • u j
theorem matMulPolyVec_def {d deg m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : PolyVec d deg n) :
    matMulPolyVec A u = fun i ↦ ∑ j : Fin n, A i j • u j := rfl
@[simp] theorem evalPolyVec_matMulPolyVec {d deg m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : PolyVec d deg n) (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyVec (matMulPolyVec A u) x = A *ᵥ evalPolyVec u x := by
  ext i
  simp [evalPolyVec_apply, matMulPolyVec_def, polyEval_def, MvPolynomial.smul_eq_C_mul,
    Matrix.mulVec, dotProduct]

/-- Constant vector embedded into `PolyVec d deg m`. -/
def constPolyVec (d deg : ℕ) {m : ℕ} (v : Fin m → ℝ) : PolyVec d deg m :=
  fun j ↦ ⟨MvPolynomial.C (v j), (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by simp)⟩
theorem constPolyVec_def (d deg : ℕ) {m : ℕ} (v : Fin m → ℝ) (j : Fin m) :
    (constPolyVec d deg v j).1 = MvPolynomial.C (v j) := rfl
@[simp] theorem evalPolyVec_constPolyVec (d deg : ℕ) {m : ℕ} (v : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : evalPolyVec (constPolyVec d deg v) x = v := by
  ext j; simp [constPolyVec]
@[simp] theorem pderivPolyVec_constPolyVec (d deg : ℕ) {m : ℕ} (k : Fin d) (v : Fin m → ℝ) :
    pderivPolyVec k (constPolyVec d deg v) = 0 := by
  ext j; simp [pderivPolyVec_def, constPolyVec_def]

/-- Cell `L²` inner product on `K`. -/
def cellL2Inner {d m : ℕ} (K : PolyhedralCell d)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ := ∫ x in K.openSet, (f x) ⬝ᵥ (g x)
theorem cellL2Inner_def {d m : ℕ} (K : PolyhedralCell d)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    cellL2Inner K f g = ∫ x in K.openSet, (f x) ⬝ᵥ (g x) := rfl
/-- Cell `L²` squared norm `‖f‖_{L²(K)}²` on `K`. -/
def cellL2NormSq {d m : ℕ} (K : PolyhedralCell d)
    (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : ℝ := cellL2Inner K f f
theorem cellL2NormSq_def {d m : ℕ} (K : PolyhedralCell d)
    (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2NormSq K f = cellL2Inner K f f := rfl

theorem cellL2Inner_comm {d m : ℕ} (K : PolyhedralCell d)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2Inner K f g = cellL2Inner K g f :=
  setIntegral_congr_fun K.isOpen_openSet.measurableSet fun _ _ ↦ dotProduct_comm _ _
theorem cellL2Inner_self_nonneg {d m : ℕ} (K : PolyhedralCell d)
    (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : 0 ≤ cellL2Inner K f f :=
  setIntegral_nonneg K.isOpen_openSet.measurableSet fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
theorem cellL2NormSq_nonneg {d m : ℕ} (K : PolyhedralCell d)
    (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : 0 ≤ cellL2NormSq K f :=
  cellL2Inner_self_nonneg K f
@[simp] theorem cellL2Inner_zero_left {d m : ℕ} (K : PolyhedralCell d)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2Inner K 0 g = 0 := by simp [cellL2Inner_def]
@[simp] theorem cellL2Inner_zero_right {d m : ℕ} (K : PolyhedralCell d)
    (f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : cellL2Inner K f 0 = 0 := by simp [cellL2Inner_def]
theorem cellL2Inner_smul_left {d m : ℕ} (K : PolyhedralCell d) (c : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    cellL2Inner K (c • f) g = c * cellL2Inner K f g := by simp [cellL2Inner_def, integral_const_mul]

private lemma integrableOn_dotProduct_of_continuousOn {d m : ℕ} (K : PolyhedralCell d)
    {f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf : ContinuousOn f K.closedSet) (hg : ContinuousOn g K.closedSet) :
    IntegrableOn (fun x ↦ (f x) ⬝ᵥ (g x)) K.openSet :=
  K.integrableOn_openSet_of_continuousOn <| continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp_continuousOn hf).mul ((continuous_apply j).comp_continuousOn hg)

theorem cellL2Inner_add_left {d m : ℕ} (K : PolyhedralCell d)
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf₁ : ContinuousOn f₁ K.closedSet) (hf₂ : ContinuousOn f₂ K.closedSet)
    (hg : ContinuousOn g K.closedSet) :
    cellL2Inner K (f₁ + f₂) g = cellL2Inner K f₁ g + cellL2Inner K f₂ g := by
  simp only [cellL2Inner_def, Pi.add_apply, add_dotProduct]
  exact integral_add (integrableOn_dotProduct_of_continuousOn K hf₁ hg)
    (integrableOn_dotProduct_of_continuousOn K hf₂ hg)

/-- A nonnegative continuous function whose integral over an open set `U` vanishes is identically
zero on `U`. -/
theorem eq_zero_on_isOpen_of_setIntegral_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : IntegrableOn φ U μ) (hzero : ∫ x in U, φ x ∂μ = 0) :
    ∀ x ∈ U, φ x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < φ x₀ := lt_of_le_of_ne (hφ_nn x₀) (Ne.symm hne)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 hφ_cont.continuousAt (φ x₀ / 2) (half_pos hpos)
  let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hB_sub : Metric.ball x₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hB_fin : μ (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_pos : 0 < μ.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos μ ⟨x₀, Metric.mem_ball_self hr⟩).ne' hB_fin
  have hlow : (φ x₀ / 2) * μ.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, φ x ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const hB_fin) (hφ_int.mono_set hB_sub)
      Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    have hdist : |φ y - φ x₀| < φ x₀ / 2 := by
      simpa [Real.dist_eq] using hball₂ ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
    linarith [(abs_lt.1 hdist).1]
  have hle := setIntegral_mono_set hφ_int (Filter.Eventually.of_forall hφ_nn)
    hB_sub.eventuallySubset
  have hprod : 0 < (φ x₀ / 2) * μ.real (Metric.ball x₀ r) := mul_pos (half_pos hpos) hB_pos
  linarith

/-- **Definiteness of the cell `L²` inner product on `PolyVec`**:
`cellL2Inner K (evalPolyVec u) (evalPolyVec u) = 0 ↔ u = 0`. -/
theorem cellL2Inner_self_eq_zero_iff {d deg m : ℕ} (K : PolyhedralCell d) (u : PolyVec d deg m) :
    cellL2Inner K (evalPolyVec u) (evalPolyVec u) = 0 ↔ u = 0 := by
  constructor
  · intro hzero
    have hcont : Continuous (fun x ↦ (evalPolyVec u x) ⬝ᵥ (evalPolyVec u x)) :=
      (contDiff_evalPolyVec (n := 0) u).continuous.dotProduct
        (contDiff_evalPolyVec (n := 0) u).continuous
    have hint := integrableOn_dotProduct_of_continuousOn K
      (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn
      (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn
    have hvanish := eq_zero_on_isOpen_of_setIntegral_eq_zero K.isOpen_openSet hcont
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hint hzero
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    ext j : 1; apply Subtype.ext; apply MvPolynomial.funext; intro y
    have h_on_K : ∀ x ∈ K.openSet, polyEval (u j).1 x = 0 := fun x hx ↦
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_self_nonneg _).1 (hvanish x hx) j (Finset.mem_univ j))
    have hall := (analyticOnNhd_polyEval (u j).1).eq_of_eventuallyEq analyticOnNhd_const
      (Filter.eventually_of_mem (K.isOpen_openSet.mem_nhds hx₀) h_on_K)
    simpa [polyEval] using
      congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦ f (WithLp.toLp 2 y)) hall
  · rintro rfl; simp

end PolynomialSpaces

/-! ### 4. Gauss--Green Integration by Parts on Polyhedral Cells -/

section GaussGreenIBP

/-- Directional partial derivative `∂_k f(x) = Df(x)(e_k)` in `EuclideanSpace ℝ (Fin d)`. -/
def partialDeriv {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → G) (x : EuclideanSpace ℝ (Fin d)) : G :=
  fderiv ℝ f x (EuclideanSpace.single k 1)
theorem partialDeriv_def {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : Fin d) (f : EuclideanSpace ℝ (Fin d) → G) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k f x = fderiv ℝ f x (EuclideanSpace.single k 1) := rfl

@[simp] theorem partialDeriv_polyEval {d : ℕ} (k : Fin d) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (polyEval p) x = polyEval (MvPolynomial.pderiv k p) x :=
  fderiv_polyEval_single p x k

@[simp] theorem partialDeriv_evalPolyVec {d deg m : ℕ} (k : Fin d) (u : PolyVec d deg m)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (evalPolyVec u) x = evalPolyVec (pderivPolyVec k u) x := by
  ext j
  have hd := ((contDiff_evalPolyVec (n := 1) u).differentiable one_ne_zero x).hasFDerivAt
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp
    x hd
  change fderiv ℝ (evalPolyVec u) x (EuclideanSpace.single k 1) j = _
  have hcomp : (fun y ↦ evalPolyVec u y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) ∘ evalPolyVec u := rfl
  rw [evalPolyVec_pderivPolyVec, hcomp, hproj.fderiv]; rfl

/-- Entrywise `k`-th partial derivative of a matrix-valued field `A`. -/
def partialDerivMat {d m n : ℕ} (k : Fin d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin n) ℝ :=
  fun r c ↦ partialDeriv k (fun y ↦ A y r c) x
theorem partialDerivMat_def {d m n : ℕ} (k : Fin d)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDerivMat k A x = fun r c ↦ partialDeriv k (fun y ↦ A y r c) x := rfl

private lemma continuousOn_partialDeriv {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : EuclideanSpace ℝ (Fin d) → G} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (k : Fin d) : ContinuousOn (partialDeriv k f) U :=
  (ContinuousLinearMap.apply ℝ G (EuclideanSpace.single k 1)).continuous.comp_continuousOn <|
    (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun _ hx ↦
      (fderivWithin_of_isOpen hU hx).symm

private lemma hasFDerivAt_of_contDiffOn {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : EuclideanSpace ℝ (Fin d) → G} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((hf.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt

private lemma partialDeriv_component_eq {d m : ℕ} {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (k : Fin d) (j : Fin m) :
    partialDeriv k u x j = partialDeriv k (fun y ↦ u y j) x := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.comp
    x (hasFDerivAt_of_contDiffOn hU hu hx)
  change fderiv ℝ u x (EuclideanSpace.single k 1) j =
    fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single k 1)
  have hcomp : (fun y ↦ u y j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) ∘ u := rfl
  rw [hcomp, hproj.fderiv]; rfl

/-- Single-function directional Gauss--Green formula for a scalar field `C^1` on an open
neighborhood `U` of `K.closedSet`. -/
theorem cell_ibp_scalar_single {d : ℕ} (K : PolyhedralCell d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K.closedSet ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 1 g U) (k : Fin d) :
    ∫ x in K.openSet, partialDeriv k g x =
      ∑ i : Fin K.numFacets, K.normal i k * ∫ x in K.facet i, g x ∂μHE[d - 1] := by
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ :=
    K.isCompact_closedSet.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let gtilde : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x • g x
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply K.unit_normal K.pairwise_distinct
    K.offset K.bounded (hg.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by simp)).contDiffOn hχU)
    (EuclideanSpace.single k 1)
  have hlhs : ∫ x in K.openSet, fderiv ℝ gtilde x (EuclideanSpace.single k 1) =
      ∫ x in K.openSet, partialDeriv k g x :=
    setIntegral_congr_fun K.isOpen_openSet.measurableSet fun x hx ↦ by
      have hev : gtilde =ᶠ[𝓝 x] g := by
        filter_upwards [hχ1 x (K.openSet_subset_closedSet hx)] with y hy; simp [gtilde, hy]
      rw [hev.fderiv_eq, partialDeriv_def]
  have hrhs : ∀ i : Fin K.numFacets,
      ⟪EuclideanSpace.single k (1 : ℝ), K.normal i⟫ *
          ∫ x in K.facet i, gtilde x ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        K.normal i k * ∫ x in K.facet i, g x ∂μHE[d - 1] := fun i ↦ by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
      finrank_euclideanSpace_fin]
    congr 1; refine setIntegral_congr_fun (K.measurableSet_facet i) fun x hx ↦ ?_
    simp [gtilde, (hχ1 x (K.facet_subset_closedSet i hx)).self_of_nhds]
  change ∫ x in K.openSet, fderiv ℝ gtilde x (EuclideanSpace.single k 1) = _ at hgg
  rw [← hlhs, hgg]; exact Finset.sum_congr rfl fun i _ ↦ hrhs i

/-- **Scalar product Gauss--Green integration by parts** on a polyhedral cell `K` for `C^1`
functions `u, v` on an open neighborhood `U` of `K.closedSet`. -/
theorem cell_ibp_scalar {d : ℕ} (K : PolyhedralCell d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K.closedSet ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (k : Fin d) :
    (∫ x in K.openSet, u x * partialDeriv k v x) +
      (∫ x in K.openSet, partialDeriv k u x * v x) =
      ∑ i : Fin K.numFacets, K.normal i k * ∫ x in K.facet i, u x * v x ∂μHE[d - 1] := by
  have hsingle := cell_ibp_scalar_single K hU hKU (hu.mul hv) k
  have hpt : ∀ x ∈ K.openSet,
      partialDeriv k (fun y ↦ u y * v y) x = u x * partialDeriv k v x + partialDeriv k u x * v x :=
    fun x hx ↦ by
      have hxU := hKU (K.openSet_subset_closedSet hx)
      have hprod := (hasFDerivAt_of_contDiffOn hU hu hxU).mul (hasFDerivAt_of_contDiffOn hU hv hxU)
      change fderiv ℝ (u * v) x (EuclideanSpace.single k 1) = _
      rw [hprod.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def]; ring
  have hint1 := K.integrableOn_openSet_of_continuousOn
    ((hu.continuousOn.mono hKU).mul ((continuousOn_partialDeriv hU hv k).mono hKU))
  have hint2 := K.integrableOn_openSet_of_continuousOn
    (((continuousOn_partialDeriv hU hu k).mono hKU).mul (hv.continuousOn.mono hKU))
  have hadd := integral_add (f := fun x ↦ u x * partialDeriv k v x)
    (g := fun x ↦ partialDeriv k u x * v x) hint1 hint2
  rw [← hadd, ← setIntegral_congr_fun K.isOpen_openSet.measurableSet hpt]; exact hsingle

private lemma cellL2Inner_matMul_eq_sum {d m n : ℕ} (K : PolyhedralCell d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hA : ∀ r c, ContinuousOn (fun x ↦ A x r c) K.closedSet)
    (hu : ∀ c, ContinuousOn (fun x ↦ u x c) K.closedSet)
    (hw : ∀ r, ContinuousOn (fun x ↦ w x r) K.closedSet) :
    cellL2Inner K (fun x ↦ A x *ᵥ u x) w =
      ∑ r : Fin m, ∑ c : Fin n, ∫ x in K.openSet, A x r c * u x c * w x r := by
  have hint : ∀ r c, IntegrableOn (fun x ↦ A x r c * u x c * w x r) K.openSet := fun r c ↦
    K.integrableOn_openSet_of_continuousOn (((hA r c).mul (hu c)).mul (hw r))
  rw [cellL2Inner_def]
  simp_rw [show ∀ x, (A x *ᵥ u x) ⬝ᵥ w x = ∑ r : Fin m, ∑ c : Fin n, A x r c * u x c * w x r
    from fun x ↦ by simp [dotProduct, Matrix.mulVec, Finset.sum_mul]]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦ hint r c]
  exact Finset.sum_congr rfl fun r _ ↦ integral_finsetSum _ fun c _ ↦ hint r c

/-- **Matrix-vector Gauss--Green integration by parts** on a polyhedral cell `K` for `C^1`
matrix coefficients `A` and vector fields `u, w` on an open neighborhood `U` of `K.closedSet`. -/
theorem cell_ibp_matrix {d m n : ℕ} (K : PolyhedralCell d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K.closedSet ⊆ U)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ r c, ContDiffOn ℝ 1 (fun x ↦ A x r c) U)
    {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} (hu : ContDiffOn ℝ 1 u U)
    {w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hw : ContDiffOn ℝ 1 w U) (k : Fin d) :
    cellL2Inner K (fun x ↦ A x *ᵥ u x) (partialDeriv k w) +
      cellL2Inner K (fun x ↦ partialDerivMat k A x *ᵥ u x) w +
      cellL2Inner K (fun x ↦ A x *ᵥ partialDeriv k u x) w =
      ∑ i : Fin K.numFacets,
        K.normal i k * ∫ x in K.facet i, (A x *ᵥ u x) ⬝ᵥ w x ∂μHE[d - 1] := by
  have hu_comp : ∀ c, ContDiffOn ℝ 1 (fun x ↦ u x c) U := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).contDiff.comp_contDiffOn hu
  have hw_comp : ∀ r, ContDiffOn ℝ 1 (fun x ↦ w x r) U := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.comp_contDiffOn hw
  have hrc : ∀ r c,
      (∫ x in K.openSet, A x r c * u x c * partialDeriv k (fun y ↦ w y r) x) +
        (∫ x in K.openSet, partialDeriv k (fun y ↦ A y r c) x * u x c * w x r) +
        (∫ x in K.openSet, A x r c * partialDeriv k (fun y ↦ u y c) x * w x r) =
        ∑ i : Fin K.numFacets,
          K.normal i k * ∫ x in K.facet i, A x r c * u x c * w x r ∂μHE[d - 1] := fun r c ↦ by
    have hAu := cell_ibp_scalar K hU hKU ((hA r c).mul (hu_comp c)) (hw_comp r) k
    have hpt : ∀ x ∈ K.openSet, partialDeriv k (fun y ↦ A y r c * u y c) x * w x r =
        partialDeriv k (fun y ↦ A y r c) x * u x c * w x r +
          A x r c * partialDeriv k (fun y ↦ u y c) x * w x r := fun x hx ↦ by
      have hxU := hKU (K.openSet_subset_closedSet hx)
      have hprod := (hasFDerivAt_of_contDiffOn hU (hA r c) hxU).mul
        (hasFDerivAt_of_contDiffOn hU (hu_comp c) hxU)
      change fderiv ℝ ((fun y ↦ A y r c) * (fun y ↦ u y c)) x (EuclideanSpace.single k 1) *
        w x r = _
      rw [hprod.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_def]; ring
    have hint_a := K.integrableOn_openSet_of_continuousOn
      ((((continuousOn_partialDeriv hU (hA r c) k).mono hKU).mul
        ((hu_comp c).continuousOn.mono hKU)).mul ((hw_comp r).continuousOn.mono hKU))
    have hint_b := K.integrableOn_openSet_of_continuousOn
      ((((hA r c).continuousOn.mono hKU).mul
        ((continuousOn_partialDeriv hU (hu_comp c) k).mono hKU)).mul
        ((hw_comp r).continuousOn.mono hKU))
    have hadd := integral_add (f := fun x ↦ partialDeriv k (fun y ↦ A y r c) x * u x c * w x r)
      (g := fun x ↦ A x r c * partialDeriv k (fun y ↦ u y c) x * w x r) hint_a hint_b
    rw [setIntegral_congr_fun K.isOpen_openSet.measurableSet hpt, hadd] at hAu
    linarith
  have ht1 : cellL2Inner K (fun x ↦ A x *ᵥ u x) (partialDeriv k w) =
      ∑ r : Fin m, ∑ c : Fin n,
        ∫ x in K.openSet, A x r c * u x c * partialDeriv k (fun y ↦ w y r) x := by
    have hcomp : cellL2Inner K (fun x ↦ A x *ᵥ u x) (partialDeriv k w) =
        cellL2Inner K (fun x ↦ A x *ᵥ u x) (fun x r ↦ partialDeriv k (fun y ↦ w y r) x) :=
      setIntegral_congr_fun K.isOpen_openSet.measurableSet fun x hx ↦ congrArg ((A x *ᵥ u x) ⬝ᵥ ·)
        (funext fun r ↦ partialDeriv_component_eq hU hw (hKU (K.openSet_subset_closedSet hx)) k r)
    rw [hcomp, cellL2Inner_matMul_eq_sum K (fun r c ↦ (hA r c).continuousOn.mono hKU)
      (fun c ↦ (hu_comp c).continuousOn.mono hKU)
      (fun r ↦ (continuousOn_partialDeriv hU (hw_comp r) k).mono hKU)]
  have ht2 : cellL2Inner K (fun x ↦ partialDerivMat k A x *ᵥ u x) w =
      ∑ r : Fin m, ∑ c : Fin n,
        ∫ x in K.openSet, partialDeriv k (fun y ↦ A y r c) x * u x c * w x r :=
    cellL2Inner_matMul_eq_sum K (fun r c ↦ (continuousOn_partialDeriv hU (hA r c) k).mono hKU)
      (fun c ↦ (hu_comp c).continuousOn.mono hKU) (fun r ↦ (hw_comp r).continuousOn.mono hKU)
  have ht3 : cellL2Inner K (fun x ↦ A x *ᵥ partialDeriv k u x) w =
      ∑ r : Fin m, ∑ c : Fin n,
        ∫ x in K.openSet, A x r c * partialDeriv k (fun y ↦ u y c) x * w x r := by
    have hcomp : cellL2Inner K (fun x ↦ A x *ᵥ partialDeriv k u x) w =
        cellL2Inner K (fun x ↦ A x *ᵥ (fun c ↦ partialDeriv k (fun y ↦ u y c) x)) w :=
      setIntegral_congr_fun K.isOpen_openSet.measurableSet fun x hx ↦
        congrArg (fun v ↦ (A x *ᵥ v) ⬝ᵥ w x)
          (funext fun c ↦ partialDeriv_component_eq hU hu (hKU (K.openSet_subset_closedSet hx)) k c)
    rw [hcomp, cellL2Inner_matMul_eq_sum K (fun r c ↦ (hA r c).continuousOn.mono hKU)
      (fun c ↦ (continuousOn_partialDeriv hU (hu_comp c) k).mono hKU)
      (fun r ↦ (hw_comp r).continuousOn.mono hKU)]
  have hfacet : ∀ i : Fin K.numFacets,
      K.normal i k * ∫ x in K.facet i, (A x *ᵥ u x) ⬝ᵥ w x ∂μHE[d - 1] =
        ∑ r : Fin m, ∑ c : Fin n,
          K.normal i k * ∫ x in K.facet i, A x r c * u x c * w x r ∂μHE[d - 1] := by
    intro i
    have hint_f : ∀ r c, IntegrableOn (fun x ↦ A x r c * u x c * w x r) (K.facet i) μHE[d - 1] :=
      fun r c ↦ K.integrableOn_facet_of_continuousOn
        ((((hA r c).continuousOn.mono hKU).mul ((hu_comp c).continuousOn.mono hKU)).mul
          ((hw_comp r).continuousOn.mono hKU)) i
    simp_rw [show ∀ x, (A x *ᵥ u x) ⬝ᵥ w x = ∑ r : Fin m, ∑ c : Fin n, A x r c * u x c * w x r
      from fun x ↦ by simp [dotProduct, Matrix.mulVec, Finset.sum_mul]]
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦ hint_f r c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ hint_f r c, Finset.mul_sum]
  rw [ht1, ht2, ht3]; simp only [← Finset.sum_add_distrib]; simp_rw [hrc, hfacet]
  exact Finset.sum_comm_cycle

private lemma facet_sum_normal_smul {d m n : ℕ} (K : PolyhedralCell d) (i : Fin K.numFacets)
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hint : ∀ k, IntegrableOn (fun x ↦ K.normal i k * ((A k x *ᵥ u x) ⬝ᵥ w x))
      (K.facet i) μHE[d - 1]) :
    ∑ k : Fin d, K.normal i k * ∫ x in K.facet i, (A k x *ᵥ u x) ⬝ᵥ w x ∂μHE[d - 1] =
      ∫ x in K.facet i, ((∑ k : Fin d, K.normal i k • A k x) *ᵥ u x) ⬝ᵥ w x ∂μHE[d - 1] := by
  simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ fun k _ ↦ hint k]
  exact setIntegral_congr_fun (K.measurableSet_facet i) fun x _ ↦ by
    simp [Matrix.sum_mulVec, Matrix.smul_mulVec, sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- **Symmetric self-pairing Gauss--Green identity**: for symmetric `C^1` matrix fields
`A_1, ..., A_d` on an open neighborhood `U` of `K.closedSet`,
`- ∑ k, (A_k z, ∂_k z)_K = (1/2) ∑ k, ((∂_k A_k) z, z)_K - (1/2) ∑ i, ⟨(∑ k, n_{i,k} A_k) z, z⟩`. -/
theorem cell_ibp_symm_self {d m : ℕ} (K : PolyhedralCell d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K.closedSet ⊆ U)
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k r c, ContDiffOn ℝ 1 (fun x ↦ A k x r c) U) (hSymm : ∀ k x, (A k x)ᵀ = A k x)
    {z : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hz : ContDiffOn ℝ 1 z U) :
    -∑ k : Fin d, cellL2Inner K (fun x ↦ A k x *ᵥ z x) (partialDeriv k z) =
      (1 / 2 : ℝ) * ∑ k : Fin d, cellL2Inner K (fun x ↦ partialDerivMat k (A k) x *ᵥ z x) z -
        (1 / 2 : ℝ) * ∑ i : Fin K.numFacets,
          ∫ x in K.facet i, ((∑ k : Fin d, K.normal i k • A k x) *ᵥ z x) ⬝ᵥ z x ∂μHE[d - 1] := by
  have hz_comp : ∀ r, ContDiffOn ℝ 1 (fun x ↦ z x r) U := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).contDiff.comp_contDiffOn hz
  have hk_eq : ∀ k : Fin d, 2 * cellL2Inner K (fun x ↦ A k x *ᵥ z x) (partialDeriv k z) +
      cellL2Inner K (fun x ↦ partialDerivMat k (A k) x *ᵥ z x) z =
      ∑ i : Fin K.numFacets,
        K.normal i k * ∫ x in K.facet i, (A k x *ᵥ z x) ⬝ᵥ z x ∂μHE[d - 1] := fun k ↦ by
    have hmat := cell_ibp_matrix K hU hKU (hA k) hz hz k
    have hsym_eq : cellL2Inner K (fun x ↦ A k x *ᵥ partialDeriv k z x) z =
        cellL2Inner K (fun x ↦ A k x *ᵥ z x) (partialDeriv k z) :=
      setIntegral_congr_fun K.isOpen_openSet.measurableSet fun x _ ↦ by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm k x]
    linarith [hmat, hsym_eq]
  have hint_f : ∀ i k, IntegrableOn (fun x ↦ K.normal i k * ((A k x *ᵥ z x) ⬝ᵥ z x))
      (K.facet i) μHE[d - 1] := fun i k ↦
    (K.integrableOn_facet_of_continuousOn
      (continuousOn_finsetSum Finset.univ fun r _ ↦
        (continuousOn_finsetSum Finset.univ fun c _ ↦
          ((hA k r c).continuousOn.mono hKU).mul ((hz_comp c).continuousOn.mono hKU)).mul
          ((hz_comp r).continuousOn.mono hKU)) i).const_mul _
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hk_eq k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [facet_sum_normal_smul K _ (hint_f _)] at hsum
  linarith

/-- **Constant-matrix cross-field Gauss--Green integration by parts**: for constant matrices
`B_1, ..., B_d ∈ ℝ^{m_σ × m_u}` and `C^1` fields `s, u` on an open neighborhood `U` of
`K.closedSet`,
`∑ k, (B_k u, ∂_k s)_K + ∑ k, (B_kᵀ s, ∂_k u)_K = ∑ i, ⟨(∑ k, n_{i,k} B_k) u, s⟩_{Γ_i}`. -/
theorem cell_ibp_const_cross {d mSigma mU : ℕ} (K : PolyhedralCell d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : K.closedSet ⊆ U)
    (B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ)
    {s : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ} (hs : ContDiffOn ℝ 1 s U)
    {u : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ} (hu : ContDiffOn ℝ 1 u U) :
    ∑ k : Fin d, cellL2Inner K (fun x ↦ B k *ᵥ u x) (partialDeriv k s) +
      ∑ k : Fin d, cellL2Inner K (fun x ↦ (B k)ᵀ *ᵥ s x) (partialDeriv k u) =
      ∑ i : Fin K.numFacets,
        ∫ x in K.facet i, ((∑ k : Fin d, K.normal i k • B k) *ᵥ u x) ⬝ᵥ s x ∂μHE[d - 1] := by
  have hs_comp : ∀ r, ContDiffOn ℝ 1 (fun x ↦ s x r) U := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mSigma ↦ ℝ) r).contDiff.comp_contDiffOn
      hs
  have hu_comp : ∀ c, ContDiffOn ℝ 1 (fun x ↦ u x c) U := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mU ↦ ℝ) c).contDiff.comp_contDiffOn hu
  have hk_eq : ∀ k : Fin d, cellL2Inner K (fun x ↦ B k *ᵥ u x) (partialDeriv k s) +
      cellL2Inner K (fun x ↦ (B k)ᵀ *ᵥ s x) (partialDeriv k u) =
      ∑ i : Fin K.numFacets,
        K.normal i k * ∫ x in K.facet i, (B k *ᵥ u x) ⬝ᵥ s x ∂μHE[d - 1] := fun k ↦ by
    have hmat := cell_ibp_matrix K hU hKU (A := fun _ ↦ B k) (fun _ _ ↦ contDiffOn_const) hu hs k
    have hderiv0 : cellL2Inner K (fun x ↦ partialDerivMat k (fun _ ↦ B k) x *ᵥ u x) s = 0 := by
      have hm0 : ∀ x, partialDerivMat k (fun _ ↦ B k) x = 0 := fun x ↦ by
        ext r c; simp [partialDerivMat_def, partialDeriv_def]
      simp [cellL2Inner_def, hm0]
    have htrans : cellL2Inner K (fun x ↦ B k *ᵥ partialDeriv k u x) s =
        cellL2Inner K (fun x ↦ (B k)ᵀ *ᵥ s x) (partialDeriv k u) :=
      setIntegral_congr_fun K.isOpen_openSet.measurableSet fun x _ ↦ by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith [hmat, hderiv0, htrans]
  have hint_f : ∀ i k, IntegrableOn (fun x ↦ K.normal i k * ((B k *ᵥ u x) ⬝ᵥ s x))
      (K.facet i) μHE[d - 1] := fun i k ↦
    (K.integrableOn_facet_of_continuousOn
      (continuousOn_finsetSum Finset.univ fun r _ ↦
        (continuousOn_finsetSum Finset.univ fun c _ ↦
          continuousOn_const.mul ((hu_comp c).continuousOn.mono hKU)).mul
          ((hs_comp r).continuousOn.mono hKU)) i).const_mul _
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hk_eq k
  rw [Finset.sum_add_distrib] at hsum; rw [hsum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ facet_sum_normal_smul K i (A := fun k _ ↦ B k) (hint_f i)

end GaussGreenIBP

end Papers.arxiv_2304_03690

end
