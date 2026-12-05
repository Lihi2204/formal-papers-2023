module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamalakar Karlapalem, "Scenic Routes in
   $R^d$", arXiv:2306.14569, https://arxiv.org/abs/2306.14569. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import PaperLib.Geometry.Euclidean.ApolloniusCircle

import Mathlib.Analysis.Convex.Between

/-!
# Scenic Routes in $\mathbb{R}^d$: Core Definitions

Core geometric and graph-theoretic definitions for *Scenic Routes in $R^d$*
(`arXiv:2306.14569`, Kamalakar Karlapalem), built on canonical `Mathlib` and `PaperLib`
carriers (`EuclideanSpace`, `AffineSubspace.perpBisector`, `EuclideanGeometry.Sphere`,
`EuclideanGeometry.Sphere.apollonius`, `SimpleGraph`, and `Finset.centroid`).

## Main definitions

* Unweighted scenic points, perpendicular bisectors, bisector intersection set $I_P$,
  scenic graph $G(I_P, E_P)$, and complete scenic routes (Sections 2, 4, 5):
  `IsScenicPointFor`, `IsScenicPoint`, `scenicBisector`, `scenicIntersections`, `scenicGraph`,
  `RouteCoversPair`, `IsCompleteScenicRoute`.
* Weighted points, apparent weight, weighted scenic loci, Apollonius spheres, and circular
  arc lengths (Section 3): `WeightedPoint`, `apparentWeight`, `IsWeightedScenicPointFor`,
  `weightedScenicLocus`, `weightedScenicCircle`, `circularArcLength`.
* Higher-dimensional hyperplane traversal graph and transit weights (Sections 4, 5):
  `hyperplaneTraversalGraph`, `nodeTransitDist`.
* Centroid and multi-color scenic points (Section 6): `centroidScenicPoint`, `ColoredPoint`,
  `IsTwoColorScenicPoint`, `IsThreeColorScenicPoint`.
-/

public section

namespace Papers.arxiv_2306_14569

open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Section 1: Unweighted Scenic Points, Bisectors, and the Scenic Graph -/

/-- A point `p ∈ ℝ^d` is scenic for a red-blue pair `(r, b)` when it is equidistant from `r`
and `b` (`paper.md:25`). -/
def IsScenicPointFor {d : ℕ} (r b p : EuclideanSpace ℝ (Fin d)) : Prop :=
  dist p r = dist p b

/-- Symmetry of the unweighted scenic-point relation in `r` and `b`. -/
theorem isScenicPointFor_comm {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    IsScenicPointFor r b p ↔ IsScenicPointFor b r p :=
  eq_comm

/-- Characterization of `IsScenicPointFor` via Euclidean distance equality. -/
theorem isScenicPointFor_iff_dist_eq {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    IsScenicPointFor r b p ↔ dist p r = dist p b :=
  Iff.rfl

/-- A point `p ∈ ℝ^d` is scenic for red set `R` and blue set `B` when it is equidistant from at
least one red point and one blue point (`paper.md:25`). -/
def IsScenicPoint {d : ℕ} (R B : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ r ∈ R, ∃ b ∈ B, IsScenicPointFor r b p

/-- Characterization of `IsScenicPoint`. -/
theorem isScenicPoint_iff {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    IsScenicPoint R B p ↔ ∃ r ∈ R, ∃ b ∈ B, IsScenicPointFor r b p :=
  Iff.rfl

/-- The perpendicular bisector affine subspace of `(r, b)` in `ℝ^d`, representing the scenic
path (2D line, 3D plane, or `(d - 1)`-dimensional hyperplane) between `r` and `b`
(`paper.md:25, 191, 205`). -/
noncomputable def scenicBisector {d : ℕ} (r b : EuclideanSpace ℝ (Fin d)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.perpBisector r b

/-- A point lies on `scenicBisector r b` iff it is equidistant from `r` and `b`. -/
theorem mem_scenicBisector_iff_dist_eq {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    p ∈ scenicBisector r b ↔ dist p r = dist p b :=
  AffineSubspace.mem_perpBisector_iff_dist_eq

/-- A point is scenic for `(r, b)` iff it lies on `scenicBisector r b`. -/
theorem isScenicPointFor_iff_mem_scenicBisector {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    IsScenicPointFor r b p ↔ p ∈ scenicBisector r b :=
  mem_scenicBisector_iff_dist_eq.symm

/-- The perpendicular bisector is symmetric in its two endpoints. -/
theorem scenicBisector_comm {d : ℕ} (r b : EuclideanSpace ℝ (Fin d)) :
    scenicBisector r b = scenicBisector b r :=
  AffineSubspace.perpBisector_comm r b

/-- The midpoint of `r` and `b` always lies on `scenicBisector r b`. -/
theorem midpoint_mem_scenicBisector {d : ℕ} (r b : EuclideanSpace ℝ (Fin d)) :
    midpoint ℝ r b ∈ scenicBisector r b :=
  AffineSubspace.midpoint_mem_perpBisector r b

/-- The direction submodule of `scenicBisector r b` is the orthogonal complement of `b - r`. -/
theorem direction_scenicBisector {d : ℕ} (r b : EuclideanSpace ℝ (Fin d)) :
    (scenicBisector r b).direction = (ℝ ∙ (b -ᵥ r))ᗮ :=
  AffineSubspace.direction_perpBisector r b

/-- Every perpendicular bisector is nonempty. -/
theorem scenicBisector_nonempty {d : ℕ} (r b : EuclideanSpace ℝ (Fin d)) :
    (scenicBisector r b : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  AffineSubspace.perpBisector_nonempty

/-- Inner-product characterization of `scenicBisector r b` relative to the midpoint. -/
theorem mem_scenicBisector_iff_inner_midpoint {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    p ∈ scenicBisector r b ↔ ⟪p -ᵥ midpoint ℝ r b, b -ᵥ r⟫ = 0 :=
  AffineSubspace.mem_perpBisector_iff_inner_eq_zero

/-- `scenicBisector r b` equals `⊤` if and only if `r = b`. -/
theorem scenicBisector_eq_top_iff {d : ℕ} {r b : EuclideanSpace ℝ (Fin d)} :
    scenicBisector r b = ⊤ ↔ r = b :=
  AffineSubspace.perpBisector_eq_top

/-- Inner-product half-space equation `⟪p - r, b - r⟫ = dist(r, b)^2 / 2` for `scenicBisector`. -/
theorem mem_scenicBisector_iff_inner_eq {d : ℕ} {r b p : EuclideanSpace ℝ (Fin d)} :
    p ∈ scenicBisector r b ↔ ⟪p -ᵥ r, b -ᵥ r⟫ = (dist r b) ^ 2 / 2 :=
  AffineSubspace.mem_perpBisector_iff_inner_eq

/-- The set `I_P` of bisector intersection points: points in `ℝ^d` lying on at least two
distinct red-blue perpendicular bisectors (`paper.md:27`). -/
def scenicIntersections {d : ℕ} (R B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∃ r₁ ∈ R, ∃ b₁ ∈ B, ∃ r₂ ∈ R, ∃ b₂ ∈ B,
    scenicBisector r₁ b₁ ≠ scenicBisector r₂ b₂ ∧
      p ∈ scenicBisector r₁ b₁ ∧ p ∈ scenicBisector r₂ b₂}

/-- Characterization of membership in `scenicIntersections R B`. -/
theorem mem_scenicIntersections_iff {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ scenicIntersections R B ↔
      ∃ r₁ ∈ R, ∃ b₁ ∈ B, ∃ r₂ ∈ R, ∃ b₂ ∈ B,
        scenicBisector r₁ b₁ ≠ scenicBisector r₂ b₂ ∧
          p ∈ scenicBisector r₁ b₁ ∧ p ∈ scenicBisector r₂ b₂ :=
  Iff.rfl

/-- Every bisector intersection point in `I_P` is a scenic point. -/
theorem isScenicPoint_of_mem_scenicIntersections {d : ℕ}
    {R B : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ scenicIntersections R B) : IsScenicPoint R B p := by
  rcases hp with ⟨r₁, hr₁, b₁, hb₁, _, _, _, _, _, hp₁, _⟩
  exact ⟨r₁, hr₁, b₁, hb₁, isScenicPointFor_iff_mem_scenicBisector.mpr hp₁⟩

/-- The scenic graph `G(I_P, E_P)` (`paper.md:27`): vertices are bisector intersection points
`I_P`, and two distinct intersection points are joined by an edge when they lie on a common
red-blue perpendicular bisector with no third intersection point strictly between them. -/
def scenicGraph {d : ℕ} (R B : Set (EuclideanSpace ℝ (Fin d))) :
    SimpleGraph (scenicIntersections R B) where
  Adj u v :=
    (u : EuclideanSpace ℝ (Fin d)) ≠ v ∧
      (∃ r ∈ R, ∃ b ∈ B,
        (u : EuclideanSpace ℝ (Fin d)) ∈ scenicBisector r b ∧
        (v : EuclideanSpace ℝ (Fin d)) ∈ scenicBisector r b) ∧
      ∀ w ∈ scenicIntersections R B,
        ¬ Sbtw ℝ (u : EuclideanSpace ℝ (Fin d)) w (v : EuclideanSpace ℝ (Fin d))
  symm := ⟨by
    intro u v ⟨hne, ⟨r, hr, b, hb, hu, hv⟩, hconsec⟩
    refine ⟨hne.symm, ⟨r, hr, b, hb, hv, hu⟩, ?_⟩
    intro w hw hbtw
    exact hconsec w hw hbtw.symm⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

/-- Characterization of adjacency in `scenicGraph R B`. -/
theorem scenicGraph_adj_iff {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} :
    (scenicGraph R B).Adj u v ↔
      (u : EuclideanSpace ℝ (Fin d)) ≠ v ∧
        (∃ r ∈ R, ∃ b ∈ B,
          (u : EuclideanSpace ℝ (Fin d)) ∈ scenicBisector r b ∧
          (v : EuclideanSpace ℝ (Fin d)) ∈ scenicBisector r b) ∧
        ∀ w ∈ scenicIntersections R B,
          ¬ Sbtw ℝ (u : EuclideanSpace ℝ (Fin d)) w (v : EuclideanSpace ℝ (Fin d)) :=
  Iff.rfl

/-- A walk on `scenicGraph R B` covers a red-blue pair `(r, b)` if some visited vertex is a
scenic point for `(r, b)` (`paper.md:49`). -/
def RouteCoversPair {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} (w : (scenicGraph R B).Walk u v)
    (r b : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p ∈ w.support, IsScenicPointFor r b p.1

/-- Characterization of `RouteCoversPair`. -/
theorem routeCoversPair_iff {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} {w : (scenicGraph R B).Walk u v}
    {r b : EuclideanSpace ℝ (Fin d)} :
    RouteCoversPair w r b ↔ ∃ p ∈ w.support, IsScenicPointFor r b p.1 :=
  Iff.rfl

/-- A walk on `scenicGraph R B` is complete if it covers every red-blue pair in `R × B`
(Requirement 2, `paper.md:49`). -/
def IsCompleteScenicRoute {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} (w : (scenicGraph R B).Walk u v) : Prop :=
  ∀ r ∈ R, ∀ b ∈ B, RouteCoversPair w r b

/-- Characterization of `IsCompleteScenicRoute`. -/
theorem isCompleteScenicRoute_iff {d : ℕ} {R B : Set (EuclideanSpace ℝ (Fin d))}
    {u v : scenicIntersections R B} {w : (scenicGraph R B).Walk u v} :
    IsCompleteScenicRoute w ↔ ∀ r ∈ R, ∀ b ∈ B, RouteCoversPair w r b :=
  Iff.rfl

/-! ### Section 2: Weighted Points, Apollonius Curves, and Circular Arcs -/

/-- A point in `ℝ^d` equipped with a strictly positive weight (`paper.md:113, 119`). -/
@[ext]
structure WeightedPoint (d : ℕ) where
  /-- Ambient Euclidean coordinates of the point. -/
  pos : EuclideanSpace ℝ (Fin d)
  /-- Positive importance weight of the point. -/
  weight : ℝ
  /-- Strict positivity of the weight (`w > 0`). -/
  weight_pos : 0 < weight

/-- Apparent weight `w_p / |p q|` of a weighted point `p` viewed from `q` (`paper.md:113`). -/
noncomputable def apparentWeight {d : ℕ} (p : WeightedPoint d)
    (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.weight / dist p.pos q

/-- Scaling identity `apparentWeight p q * dist p.pos q = p.weight` for `q ≠ p.pos`. -/
theorem apparentWeight_mul_dist {d : ℕ} (p : WeightedPoint d) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ≠ p.pos) : apparentWeight p q * dist p.pos q = p.weight :=
  div_mul_cancel₀ p.weight (dist_ne_zero.mpr hq.symm)

/-- Strict positivity of apparent weight away from the weighted point itself. -/
theorem apparentWeight_pos {d : ℕ} (p : WeightedPoint d) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ≠ p.pos) : 0 < apparentWeight p q :=
  div_pos p.weight_pos (dist_pos.mpr hq.symm)

/-- Weighted scenic point condition `w₁ d₂ = w₂ d₁` for a weighted red point `r` and weighted
blue point `b` (`paper.md:117`). -/
def IsWeightedScenicPointFor {d : ℕ} (r b : WeightedPoint d)
    (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  r.weight * dist p b.pos = b.weight * dist p r.pos

/-- Characterization of `IsWeightedScenicPointFor`. -/
theorem isWeightedScenicPointFor_iff {d : ℕ} {r b : WeightedPoint d}
    {p : EuclideanSpace ℝ (Fin d)} :
    IsWeightedScenicPointFor r b p ↔ r.weight * dist p b.pos = b.weight * dist p r.pos :=
  Iff.rfl

/-- Symmetry of the weighted scenic-point condition in `r` and `b`. -/
theorem isWeightedScenicPointFor_comm {d : ℕ} {r b : WeightedPoint d}
    {p : EuclideanSpace ℝ (Fin d)} :
    IsWeightedScenicPointFor r b p ↔ IsWeightedScenicPointFor b r p :=
  eq_comm

/-- The weighted scenic locus `{p ∈ ℝ^d | w_r dist(p, b) = w_b dist(p, r)}` (`paper.md:119, 129`).
-/
def weightedScenicLocus {d : ℕ} (r b : WeightedPoint d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | IsWeightedScenicPointFor r b p}

/-- Membership in `weightedScenicLocus r b`. -/
theorem mem_weightedScenicLocus_iff {d : ℕ} {r b : WeightedPoint d}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ weightedScenicLocus r b ↔ r.weight * dist p b.pos = b.weight * dist p r.pos :=
  Iff.rfl

/-- The Apollonius sphere associated with a weighted red-blue pair `(r, b)` at ratio
`r.weight / b.weight`, reusing `PaperLib.Geometry.Euclidean.ApolloniusCircle`
(`paper.md:129`). -/
noncomputable def weightedScenicCircle {d : ℕ} (r b : WeightedPoint d) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) :=
  EuclideanGeometry.Sphere.apollonius r.pos b.pos (r.weight / b.weight)

/-- Exact identification of `weightedScenicCircle r b` with `Sphere.apollonius`. -/
theorem weightedScenicCircle_eq_apollonius {d : ℕ} (r b : WeightedPoint d) :
    weightedScenicCircle r b =
      EuclideanGeometry.Sphere.apollonius r.pos b.pos (r.weight / b.weight) := by
  rfl

/-- Center of `weightedScenicCircle r b`. -/
theorem weightedScenicCircle_center {d : ℕ} (r b : WeightedPoint d) :
    (weightedScenicCircle r b).center =
      EuclideanGeometry.Sphere.apolloniusCenter r.pos b.pos (r.weight / b.weight) := by
  exact EuclideanGeometry.Sphere.center_apollonius r.pos b.pos (r.weight / b.weight)

/-- Radius of `weightedScenicCircle r b`. -/
theorem weightedScenicCircle_radius {d : ℕ} (r b : WeightedPoint d) :
    (weightedScenicCircle r b).radius =
      EuclideanGeometry.Sphere.apolloniusRadius r.pos b.pos (r.weight / b.weight) := by
  exact EuclideanGeometry.Sphere.radius_apollonius r.pos b.pos (r.weight / b.weight)

/-- Arc length `r · ∠ p O q` between two points `p, q` on a circle/sphere `c` with center
`O = c.center` and radius `r = c.radius` (`paper.md:132`). -/
noncomputable def circularArcLength {d : ℕ}
    (c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c.radius * ∠ p c.center q

/-- Formula expressing `circularArcLength` as radius times central angle. -/
theorem circularArcLength_eq_mul_angle {d : ℕ}
    (c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) :
    circularArcLength c p q = c.radius * ∠ p c.center q := by
  rfl

/-! ### Section 3: Higher-Dimensional Hyperplane Traversal Graph -/

/-- The hyperplane traversal graph (`paper.md:205`): nodes index a family of scenic affine
subspaces (of any dimension) in `ℝ^d`, and two distinct nodes share an edge iff their affine
subspaces intersect. -/
def hyperplaneTraversalGraph {d : ℕ} {ι : Type*}
    (H : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : SimpleGraph ι where
  Adj i j :=
    i ≠ j ∧
      ((H i : Set (EuclideanSpace ℝ (Fin d))) ∩
        (H j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty
  symm := ⟨by
    intro i j ⟨hne, hne_inter⟩
    refine ⟨hne.symm, ?_⟩
    simpa [Set.inter_comm] using hne_inter⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

/-- Characterization of adjacency in `hyperplaneTraversalGraph H`. -/
theorem hyperplaneTraversalGraph_adj_iff {d : ℕ} {ι : Type*}
    {H : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {i j : ι} :
    (hyperplaneTraversalGraph H).Adj i j ↔
      i ≠ j ∧
        ((H i : Set (EuclideanSpace ℝ (Fin d))) ∩
          (H j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty :=
  Iff.rfl

/-- Node transit distance (`paper.md:205`): infimum Euclidean distance between points of
`H₁ ∩ H₃` and `H₂ ∩ H₃` when moving from hyperplane `H₁` to `H₂` through `H₃`. -/
noncomputable def nodeTransitDist {d : ℕ}
    (H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {t : ℝ | ∃ x ∈ (H₁ : Set (EuclideanSpace ℝ (Fin d))) ∩ H₃,
    ∃ y ∈ (H₂ : Set (EuclideanSpace ℝ (Fin d))) ∩ H₃, t = dist x y}

/-- Nonnegativity of `nodeTransitDist H₁ H₂ H₃`. -/
theorem nodeTransitDist_nonneg {d : ℕ}
    (H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    0 ≤ nodeTransitDist H₁ H₂ H₃ := by
  apply Real.sInf_nonneg
  rintro _ ⟨x, _, y, _, rfl⟩
  exact dist_nonneg

/-- Any witness pair `x ∈ H₁ ∩ H₃` and `y ∈ H₂ ∩ H₃` upper-bounds `nodeTransitDist H₁ H₂ H₃`. -/
theorem nodeTransitDist_le_dist {d : ℕ}
    {H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (H₁ : Set (EuclideanSpace ℝ (Fin d))) ∩ H₃)
    (hy : y ∈ (H₂ : Set (EuclideanSpace ℝ (Fin d))) ∩ H₃) :
    nodeTransitDist H₁ H₂ H₃ ≤ dist x y := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨x', _, y', _, rfl⟩
    exact dist_nonneg
  · exact ⟨x, hx, y, hy, rfl⟩

/-- When `H₁ ∩ H₂ ∩ H₃` is nonempty, the transit distance through `H₃` vanishes. -/
theorem nodeTransitDist_eq_zero_of_triple_inter {d : ℕ}
    {H₁ H₂ H₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp₁ : p ∈ H₁) (hp₂ : p ∈ H₂) (hp₃ : p ∈ H₃) :
    nodeTransitDist H₁ H₂ H₃ = 0 := by
  apply le_antisymm
  · simpa only [dist_self] using nodeTransitDist_le_dist ⟨hp₁, hp₃⟩ ⟨hp₂, hp₃⟩
  · exact nodeTransitDist_nonneg H₁ H₂ H₃

/-! ### Section 4: Centroid and Multi-Color Scenic Points -/

/-- The centroid scenic point of a finite set of points in `ℝ^d` (`paper.md:216, 224`),
reusing `Finset.centroid`. -/
noncomputable def centroidScenicPoint {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  S.centroid ℝ id

/-- Exact identification of `centroidScenicPoint S` with `Finset.centroid`. -/
theorem centroidScenicPoint_eq_finset_centroid {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    centroidScenicPoint S = S.centroid ℝ id := by
  rfl

/-- A point in `ℝ^d` tagged with a color from an arbitrary color type `C` (`paper.md:226`). -/
@[ext]
structure ColoredPoint (d : ℕ) (C : Type*) where
  /-- Ambient Euclidean coordinates of the colored point. -/
  pos : EuclideanSpace ℝ (Fin d)
  /-- Color class label of the point. -/
  color : C

/-- A point `q ∈ ℝ^d` is a two-color scenic point for a multi-colored point set `P` if it is
equidistant to some pair of differently colored points in `P` (`paper.md:226`). -/
def IsTwoColorScenicPoint {d : ℕ} {C : Type*} (P : Set (ColoredPoint d C))
    (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁.color ≠ p₂.color ∧ IsScenicPointFor p₁.pos p₂.pos q

/-- Characterization of `IsTwoColorScenicPoint`. -/
theorem isTwoColorScenicPoint_iff {d : ℕ} {C : Type*} {P : Set (ColoredPoint d C)}
    {q : EuclideanSpace ℝ (Fin d)} :
    IsTwoColorScenicPoint P q ↔
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁.color ≠ p₂.color ∧ IsScenicPointFor p₁.pos p₂.pos q :=
  Iff.rfl

/-- A point `q ∈ ℝ^d` is a three-color scenic point for a multi-colored point set `P` if it is
equidistant to three pairwise differently colored points in `P` (`paper.md:228`). -/
def IsThreeColorScenicPoint {d : ℕ} {C : Type*} (P : Set (ColoredPoint d C))
    (q : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
    p₁.color ≠ p₂.color ∧ p₂.color ≠ p₃.color ∧ p₁.color ≠ p₃.color ∧
      dist q p₁.pos = dist q p₂.pos ∧ dist q p₂.pos = dist q p₃.pos

/-- Characterization of `IsThreeColorScenicPoint`. -/
theorem isThreeColorScenicPoint_iff {d : ℕ} {C : Type*} {P : Set (ColoredPoint d C)}
    {q : EuclideanSpace ℝ (Fin d)} :
    IsThreeColorScenicPoint P q ↔
      ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
        p₁.color ≠ p₂.color ∧ p₂.color ≠ p₃.color ∧ p₁.color ≠ p₃.color ∧
          dist q p₁.pos = dist q p₂.pos ∧ dist q p₂.pos = dist q p₃.pos :=
  Iff.rfl

end Papers.arxiv_2306_14569
