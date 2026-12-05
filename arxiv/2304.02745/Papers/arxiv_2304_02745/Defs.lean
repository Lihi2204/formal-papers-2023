module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Bumpus, Xufeng Caesar Dai, Auguste
   H. Gezalyan, Sam Munoz, Renita Santhoshkumar, Songyu Ye, David M. Mount, "Analysis of Dynamic
   Voronoi Diagrams in the Hilbert Metric", arXiv:2304.02745, https://arxiv.org/abs/2304.02745.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Geometry.Euclidean.ProjectiveConic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Real

/-!
# Core Definitions for Hilbert Metric Bisectors and Voronoi Diagrams (`arXiv:2304.02745`)

Foundational definitions for the formalization of Madeline Bumpus, Xufeng Caesar Dai, Auguste H.
Gezalyan, Sam Munoz, Renita Santhoshkumar, Songyu Ye, and David M. Mount, *"Analysis of Dynamic
Voronoi Diagrams in the Hilbert Metric"* (`arXiv:2304.02745`), built on Mathlib's `ConvexBody`,
`EuclideanSpace ℝ (Fin d)`, `Polygon`, and PaperLib's `EuclideanGeometry.affineToProj` and
`EuclideanGeometry.IsOnConic`.

## Main definitions

- **Cross ratio (`def:cross-ratio`, `main.tex:112-119`)**: `realCrossRatio`, `signedCrossRatio`.
- **Full-dimensional convex bodies and Hilbert metric (`def:hilbert-metric`, `main.tex:124-137`)**:
  `FullConvexBody`, `rayExitTime`, `rayExitPoint`, `funkDist`, `hilbertDist`, `HilbertPoint`,
  `hilbertOpenBall`, `hilbertClosedBall`, `hilbertSphere`, `hilbertBisector`,
  `hilbertVoronoiCell`.
- **Planar convex polygons, edges, vanishing points, and sectors (`main.tex:142-157`)**:
  `lineEval`, `ConvexPolygon`, `ConvexPolygon.carrier`, `ConvexPolygon.strictInt`,
  `ConvexPolygon.toFullConvexBody`, `ConvexPolygon.edge`, `ConvexPolygon.openEdge`,
  `ConvexPolygon.sector`, `ConvexPolygon.openSector`, `ConvexPolygon.projVanishingPoint`,
  `ConvexPolygon.OnVanishingLine`.
- **Conic bisector equations (`main.tex:166-200`)**: `ConicCoeffs`, `ConicCoeffs.eval`,
  `ConicCoeffs.discr`, `ConicCoeffs.toMatrix`, `ConicCoeffs.IsNondegenerate`,
  `ConicCoeffs.IsEllipse`, `ConicCoeffs.IsParabola`, `ConicCoeffs.IsHyperbola`,
  `ConicCoeffs.IsLinear`, `bisectorK`, `sectorBisectorCoeffs`.
- **Canonical polygons**: `unitSquarePolygon`, `unitSimplexPolygon`, `kitePolygon`.
-/

public section

open scoped InnerProductSpace Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section CrossRatio

/-- Signed cross ratio `(a, b; c, d) = ((a - c) * (b - d)) / ((b - c) * (a - d))` of four
real coordinates (`def:cross-ratio`, `main.tex:112-119`). -/
noncomputable def realCrossRatio (a b c d : ℝ) : ℝ :=
  ((a - c) * (b - d)) / ((b - c) * (a - d))

/-- Formula for `realCrossRatio a b c d`. -/
theorem realCrossRatio_eq (a b c d : ℝ) :
    realCrossRatio a b c d = ((a - c) * (b - d)) / ((b - c) * (a - d)) := by
  rfl

/-- Signed cross ratio `(a, b; c, d)` of four collinear points in $\mathbb{R}^d$, computed along
the oriented line direction `b - a` (`def:cross-ratio`, `main.tex:112-119`). For any affine
parametrization `p = p₀ + t_p • u` (`u ≠ 0`, `t_a ≠ t_b`), this agrees with
`realCrossRatio t_a t_b t_c t_d` independently of the choice of orientation. -/
noncomputable def signedCrossRatio {d : ℕ} (a b c d' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪a - c, b - a⟫_ℝ * ⟪b - d', b - a⟫_ℝ) / (⟪b - c, b - a⟫_ℝ * ⟪a - d', b - a⟫_ℝ)

/-- Inner-product formula for `signedCrossRatio`. -/
theorem signedCrossRatio_eq {d : ℕ} (a b c d' : EuclideanSpace ℝ (Fin d)) :
    signedCrossRatio a b c d' =
      (⟪a - c, b - a⟫_ℝ * ⟪b - d', b - a⟫_ℝ) / (⟪b - c, b - a⟫_ℝ * ⟪a - d', b - a⟫_ℝ) := by
  rfl

end CrossRatio

section HilbertBody

/-- A closed, compact, full-dimensional convex body $\Omega \subset \mathbb{R}^d$
(`main.tex:108`), represented by Mathlib's `ConvexBody` together with nonempty interior. -/
@[ext]
structure FullConvexBody (d : ℕ) where
  /-- Underlying compact nonempty convex body in $\mathbb{R}^d$. -/
  body : ConvexBody (EuclideanSpace ℝ (Fin d))
  /-- Full-dimensionality: the topological interior of $\Omega$ is nonempty. -/
  interior_nonempty : (interior (body : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

/-- Underlying set of a full-dimensional convex body $\Omega \subset \mathbb{R}^d$. -/
def FullConvexBody.toSet {d : ℕ} (Ω : FullConvexBody d) : Set (EuclideanSpace ℝ (Fin d)) :=
  (Ω.body : Set (EuclideanSpace ℝ (Fin d)))

/-- Topological interior $\mathrm{int}(\Omega)$ of a full-dimensional convex body. -/
def FullConvexBody.int {d : ℕ} (Ω : FullConvexBody d) : Set (EuclideanSpace ℝ (Fin d)) :=
  interior Ω.toSet

/-- `Ω.int` equals `interior Ω.toSet`. -/
theorem FullConvexBody.int_eq_interior {d : ℕ} (Ω : FullConvexBody d) :
    Ω.int = interior Ω.toSet := by
  rfl

/-- Membership in `Ω.int` is equivalent to membership in `interior Ω.toSet`. -/
theorem FullConvexBody.mem_int_iff {d : ℕ} {Ω : FullConvexBody d}
    {p : EuclideanSpace ℝ (Fin d)} : p ∈ Ω.int ↔ p ∈ interior Ω.toSet := by
  exact Iff.rfl

/-- The underlying set of a `FullConvexBody` is convex. -/
theorem FullConvexBody.convex {d : ℕ} (Ω : FullConvexBody d) : Convex ℝ Ω.toSet :=
  Ω.body.convex

/-- The underlying set of a `FullConvexBody` is compact. -/
theorem FullConvexBody.isCompact {d : ℕ} (Ω : FullConvexBody d) : IsCompact Ω.toSet :=
  Ω.body.isCompact

/-- The underlying set of a `FullConvexBody` is closed. -/
theorem FullConvexBody.isClosed {d : ℕ} (Ω : FullConvexBody d) : IsClosed Ω.toSet :=
  Ω.body.isClosed

/-- The underlying set of a `FullConvexBody` is bounded. -/
theorem FullConvexBody.isBounded {d : ℕ} (Ω : FullConvexBody d) : Bornology.IsBounded Ω.toSet :=
  Ω.body.isBounded

/-- The interior of a `FullConvexBody` is open. -/
theorem FullConvexBody.isOpen_int {d : ℕ} (Ω : FullConvexBody d) : IsOpen Ω.int :=
  isOpen_interior

/-- The interior of a `FullConvexBody` is contained in its carrier. -/
theorem FullConvexBody.int_subset {d : ℕ} (Ω : FullConvexBody d) : Ω.int ⊆ Ω.toSet :=
  interior_subset

/-- The interior of a `FullConvexBody` is convex. -/
theorem FullConvexBody.convex_int {d : ℕ} (Ω : FullConvexBody d) : Convex ℝ Ω.int :=
  Ω.convex.interior

/-- Maximal nonnegative parameter `r` along the ray `s + r • (t - s)` remaining inside `Ω`.
For distinct `s, t ∈ Ω.int`, `rayExitTime Ω s t > 1` and `s + rayExitTime Ω s t • (t - s)` is the
unique boundary point `r_Ω(s, t) ∈ ∂Ω` where the ray from `s` through `t` exits `Ω`. -/
noncomputable def rayExitTime {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ s + r • (t - s) ∈ Ω.toSet}

/-- Supremum characterization of `rayExitTime`. -/
theorem rayExitTime_eq_sSup {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) :
    rayExitTime Ω s t = sSup {r : ℝ | 0 ≤ r ∧ s + r • (t - s) ∈ Ω.toSet} := by
  rfl

/-- The boundary point `r_Ω(s, t)` where the ray from `s` through `t` meets `∂Ω`
(`main.tex:139`). -/
noncomputable def rayExitPoint {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  s + rayExitTime Ω s t • (t - s)

/-- Explicit ray formula `r_Ω(s, t) = s + rayExitTime Ω s t • (t - s)`. -/
theorem rayExitPoint_eq_add_smul {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) :
    rayExitPoint Ω s t = s + rayExitTime Ω s t • (t - s) := by
  rfl

/-- The forward Funk distance `F_Ω(s, t) = log (‖s - r_Ω(s, t)‖ / ‖t - r_Ω(s, t)‖)` for
`s, t ∈ Ω.int` (`main.tex:139`, `main.tex:319`), equal to `0` when `s = t`. -/
noncomputable def funkDist {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s = t then 0
  else Real.log (‖s - rayExitPoint Ω s t‖ / ‖t - rayExitPoint Ω s t‖)

/-- `funkDist Ω s s = 0`. -/
@[simp]
theorem funkDist_self {d : ℕ} (Ω : FullConvexBody d) (s : EuclideanSpace ℝ (Fin d)) :
    funkDist Ω s s = 0 := by
  simp [funkDist]

/-- Formula for `funkDist Ω s t` when `s ≠ t`. -/
theorem funkDist_of_ne {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hst : s ≠ t) :
    funkDist Ω s t = Real.log (‖s - rayExitPoint Ω s t‖ / ‖t - rayExitPoint Ω s t‖) := by
  simp [funkDist, hst]

/-- The Hilbert metric `H_Ω(s, t)` on a convex body $\Omega \subset \mathbb{R}^d$
(`def:hilbert-metric`, `main.tex:124-137`): `0` if `s = t`, and
`(1 / 2) * log (s, t; y, x)` if `s ≠ t`, where `x = r_Ω(t, s)` and `y = r_Ω(s, t)` are the chord
endpoints in order `⟨x, s, t, y⟩`. -/
noncomputable def hilbertDist {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if s = t then 0
  else (1 / 2 : ℝ) * Real.log (signedCrossRatio s t (rayExitPoint Ω s t) (rayExitPoint Ω t s))

/-- `hilbertDist Ω s s = 0`. -/
@[simp]
theorem hilbertDist_self {d : ℕ} (Ω : FullConvexBody d) (s : EuclideanSpace ℝ (Fin d)) :
    hilbertDist Ω s s = 0 := by
  simp [hilbertDist]

/-- Formula for `hilbertDist Ω s t` when `s ≠ t`. -/
theorem hilbertDist_of_ne {d : ℕ} (Ω : FullConvexBody d)
    {s t : EuclideanSpace ℝ (Fin d)} (hst : s ≠ t) :
    hilbertDist Ω s t =
      (1 / 2 : ℝ) * Real.log (signedCrossRatio s t (rayExitPoint Ω s t) (rayExitPoint Ω t s)) := by
  simp [hilbertDist, hst]

/-- An interior point of a full-dimensional convex body $\Omega \subset \mathbb{R}^d$, used to
endow `interior Ω` with a `MetricSpace` instance for the Hilbert metric without conflicting with
the Euclidean metric on `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure HilbertPoint {d : ℕ} (Ω : FullConvexBody d) where
  /-- Ambient point in $\mathbb{R}^d$. -/
  val : EuclideanSpace ℝ (Fin d)
  /-- Membership in $\mathrm{int}(\Omega)$. -/
  mem_int : val ∈ Ω.int

/-- Open Hilbert ball `{p ∈ int(Ω) | H_Ω(c, p) < r}` of center `c` and radius `r`. -/
def hilbertOpenBall {d : ℕ} (Ω : FullConvexBody d)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Ω.int | hilbertDist Ω c p < r}

/-- Membership characterization for `hilbertOpenBall`. -/
theorem mem_hilbertOpenBall_iff {d : ℕ} {Ω : FullConvexBody d}
    {c p : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    p ∈ hilbertOpenBall Ω c r ↔ p ∈ Ω.int ∧ hilbertDist Ω c p < r := by
  exact Iff.rfl

/-- Closed Hilbert ball `{p ∈ int(Ω) | H_Ω(c, p) ≤ r}` of center `c` and radius `r`. -/
def hilbertClosedBall {d : ℕ} (Ω : FullConvexBody d)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Ω.int | hilbertDist Ω c p ≤ r}

/-- Membership characterization for `hilbertClosedBall`. -/
theorem mem_hilbertClosedBall_iff {d : ℕ} {Ω : FullConvexBody d}
    {c p : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    p ∈ hilbertClosedBall Ω c r ↔ p ∈ Ω.int ∧ hilbertDist Ω c p ≤ r := by
  exact Iff.rfl

/-- Hilbert sphere (boundary of a Hilbert ball) `{p ∈ int(Ω) | H_Ω(c, p) = r}` of center `c` and
radius `r` (`main.tex:411-425`). -/
def hilbertSphere {d : ℕ} (Ω : FullConvexBody d)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Ω.int | hilbertDist Ω c p = r}

/-- Membership characterization for `hilbertSphere`. -/
theorem mem_hilbertSphere_iff {d : ℕ} {Ω : FullConvexBody d}
    {c p : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    p ∈ hilbertSphere Ω c r ↔ p ∈ Ω.int ∧ hilbertDist Ω c p = r := by
  exact Iff.rfl

/-- Hilbert bisector `{p ∈ int(Ω) | H_Ω(s, p) = H_Ω(t, p)}` between two sites `s` and `t`
(`main.tex:152`, `main.tex:166`). -/
def hilbertBisector {d : ℕ} (Ω : FullConvexBody d)
    (s t : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ Ω.int | hilbertDist Ω s p = hilbertDist Ω t p}

/-- Membership characterization for `hilbertBisector`. -/
theorem mem_hilbertBisector_iff {d : ℕ} {Ω : FullConvexBody d}
    {s t p : EuclideanSpace ℝ (Fin d)} :
    p ∈ hilbertBisector Ω s t ↔ p ∈ Ω.int ∧ hilbertDist Ω s p = hilbertDist Ω t p := by
  exact Iff.rfl

/-- Hilbert Voronoi cell `V(s) = {q ∈ int(Ω) | ∀ t ∈ S, H_Ω(q, s) ≤ H_Ω(q, t)}` of a site `s`
with respect to a site set `S` (`main.tex:145-147`). -/
def hilbertVoronoiCell {d : ℕ} (Ω : FullConvexBody d)
    (S : Set (EuclideanSpace ℝ (Fin d))) (s : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {q ∈ Ω.int | ∀ t ∈ S, hilbertDist Ω q s ≤ hilbertDist Ω q t}

/-- Membership characterization for `hilbertVoronoiCell`. -/
theorem mem_hilbertVoronoiCell_iff {d : ℕ} {Ω : FullConvexBody d}
    {S : Set (EuclideanSpace ℝ (Fin d))} {s q : EuclideanSpace ℝ (Fin d)} :
    q ∈ hilbertVoronoiCell Ω S s ↔ q ∈ Ω.int ∧ ∀ t ∈ S, hilbertDist Ω q s ≤ hilbertDist Ω q t := by
  exact Iff.rfl

end HilbertBody

section PlanarLines

/-- Evaluates a homogeneous line covector `l = (a, b, c) : Fin 3 → ℝ` at a planar point
`p = (x, y) : EuclideanSpace ℝ (Fin 2)`: `lineEval l p = l 0 * p 0 + l 1 * p 1 + l 2`. -/
def lineEval (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  l 0 * p 0 + l 1 * p 1 + l 2

/-- Coordinate formula for `lineEval l p`. -/
theorem lineEval_eq (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lineEval l p = l 0 * p 0 + l 1 * p 1 + l 2 := by
  rfl

/-- `lineEval 0 p = 0`. -/
@[simp]
theorem lineEval_zero (p : EuclideanSpace ℝ (Fin 2)) : lineEval 0 p = 0 := by
  simp [lineEval]

/-- `lineEval l p` agrees with the projective dot product `l ⬝ᵥ affineToProj p`. -/
theorem lineEval_eq_dotProduct_affineToProj (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lineEval l p = dotProduct l (affineToProj p) := by
  rw [dotProduct_affineToProj, lineEval]

/-- `lineEval l` is continuous on $\mathbb{R}^2$. -/
@[fun_prop]
theorem continuous_lineEval (l : Fin 3 → ℝ) : Continuous (lineEval l) := by
  unfold lineEval
  fun_prop

/-- Affine combination law for `lineEval`: `lineEval l ((1 - t) • p + t • q)` is the
corresponding affine combination of `lineEval l p` and `lineEval l q`. -/
theorem lineEval_affine_combo (l : Fin 3 → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lineEval l ((1 - t) • p + t • q) = (1 - t) * lineEval l p + t * lineEval l q := by
  simp only [lineEval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Translation law for `lineEval`:
`lineEval l (p + t • v) = lineEval l p + t * (l 0 * v 0 + l 1 * v 1)`. -/
theorem lineEval_add_smul (l : Fin 3 → ℝ) (p v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lineEval l (p + t • v) = lineEval l p + t * (l 0 * v 0 + l 1 * v 1) := by
  simp only [lineEval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Difference of `lineEval` at two points equals the linear part applied to `q - p`. -/
theorem lineEval_sub (l : Fin 3 → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    lineEval l q - lineEval l p = l 0 * (q 0 - p 0) + l 1 * (q 1 - p 1) := by
  simp only [lineEval]
  ring

/-- `lineEval l (s + r • (t - s))` equals `(1 - r) * lineEval l s + r * lineEval l t`. -/
theorem lineEval_ray (l : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    lineEval l (s + r • (t - s)) = (1 - r) * lineEval l s + r * lineEval l t := by
  simp only [lineEval, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- `lineEval` scales linearly in the homogeneous line covector. -/
theorem lineEval_smul (c : ℝ) (l : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lineEval (c • l) p = c * lineEval l p := by
  simp only [lineEval, Pi.smul_apply, smul_eq_mul]
  ring

/-- `lineEval` is additive in the homogeneous line covector. -/
theorem lineEval_add (l₁ l₂ : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lineEval (l₁ + l₂) p = lineEval l₁ p + lineEval l₂ p := by
  simp only [lineEval, Pi.add_apply]
  ring

/-- Normal-vector determinant `l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0` of two planar lines (equals the third
coordinate `(l₁ ⨯₃ l₂) 2` of their projective intersection). -/
def lineNormalDet (l₁ l₂ : Fin 3 → ℝ) : ℝ :=
  l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0

/-- Coordinate formula for `lineNormalDet`. -/
theorem lineNormalDet_eq (l₁ l₂ : Fin 3 → ℝ) :
    lineNormalDet l₁ l₂ = l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0 := by
  rfl

/-- `lineNormalDet l₁ l₂` equals `(l₁ ⨯₃ l₂) 2`. -/
theorem lineNormalDet_eq_cross_two (l₁ l₂ : Fin 3 → ℝ) :
    lineNormalDet l₁ l₂ = (l₁ ⨯₃ l₂) 2 := by
  simp [lineNormalDet, cross_apply]

/-- Skew-symmetry of `lineNormalDet`. -/
theorem lineNormalDet_swap (l₁ l₂ : Fin 3 → ℝ) :
    lineNormalDet l₁ l₂ = -lineNormalDet l₂ l₁ := by
  simp only [lineNormalDet]
  ring

/-- `lineNormalDet l l = 0`. -/
@[simp]
theorem lineNormalDet_self (l : Fin 3 → ℝ) : lineNormalDet l l = 0 := by
  simp only [lineNormalDet]
  ring

/-- Helper constructor for a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by
  simp [pt2]

@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by
  simp [pt2]

end PlanarLines

section ConvexPolygon

/-- A compact, full-dimensional convex polygon $\Omega \subset \mathbb{R}^2$ given by its
irredundant inward-pointing edge half-planes $L_i(p) \ge 0$ (`main.tex:143-152`). -/
@[ext]
structure ConvexPolygon where
  /-- Number of edges $m \ge 3$. -/
  numEdges : ℕ
  /-- Every bounded convex polygon in $\mathbb{R}^2$ has at least 3 edges. -/
  three_le : 3 ≤ numEdges
  /-- Inward-pointing homogeneous supporting edge lines $L_i(x, y) = a_i x + b_i y + c_i \ge 0$. -/
  lines : Fin numEdges → (Fin 3 → ℝ)
  /-- Each supporting edge line has nonzero normal vector $(a_i, b_i) \ne (0, 0)$. -/
  normal_ne_zero : ∀ i, lines i 0 ≠ 0 ∨ lines i 1 ≠ 0
  /-- The polygonal region $\{p \mid \forall i,\, L_i(p) \ge 0\}$ is bounded. -/
  isBounded_carrier :
    Bornology.IsBounded {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ lineEval (lines i) p}
  /-- The strict interior $\{p \mid \forall i,\, L_i(p) > 0\}$ is nonempty. -/
  strictInterior_nonempty :
    {p : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < lineEval (lines i) p}.Nonempty
  /-- Irredundancy: every edge contains a relative-interior point where $L_i(p) = 0$ and
  $L_j(p) > 0$ for all $j \ne i$. -/
  irredundant : ∀ i, ∃ p : EuclideanSpace ℝ (Fin 2),
    lineEval (lines i) p = 0 ∧ ∀ j, j ≠ i → 0 < lineEval (lines j) p

/-- Every convex polygon has a nonzero number of edges ($m \ge 3$). -/
instance ConvexPolygon.instNeZeroNumEdges (P : ConvexPolygon) : NeZero P.numEdges :=
  ⟨by have := P.three_le; omega⟩

/-- Closed polygonal carrier $\{p \in \mathbb{R}^2 \mid \forall i,\, L_i(p) \ge 0\}$. -/
def ConvexPolygon.carrier (P : ConvexPolygon) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i, 0 ≤ lineEval (P.lines i) p}

/-- Membership characterization for `ConvexPolygon.carrier`. -/
theorem ConvexPolygon.mem_carrier_iff {P : ConvexPolygon} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.carrier ↔ ∀ i, 0 ≤ lineEval (P.lines i) p := by
  exact Iff.rfl

/-- Strict interior $\{p \in \mathbb{R}^2 \mid \forall i,\, L_i(p) > 0\}$ of a convex polygon. -/
def ConvexPolygon.strictInt (P : ConvexPolygon) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i, 0 < lineEval (P.lines i) p}

/-- Membership characterization for `ConvexPolygon.strictInt`. -/
theorem ConvexPolygon.mem_strictInt_iff {P : ConvexPolygon} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.strictInt ↔ ∀ i, 0 < lineEval (P.lines i) p := by
  exact Iff.rfl

/-- The carrier of a `ConvexPolygon` is convex. -/
theorem ConvexPolygon.convex_carrier (P : ConvexPolygon) : Convex ℝ P.carrier := by
  intro x hx y hy a b ha hb hab i
  have hcomb : a • x + b • y = (1 - b) • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
  rw [hcomb, lineEval_affine_combo]
  have ha' : 0 ≤ 1 - b := by linarith
  nlinarith [hx i, hy i]

/-- The carrier of a `ConvexPolygon` is closed. -/
theorem ConvexPolygon.isClosed_carrier (P : ConvexPolygon) : IsClosed P.carrier := by
  have heq : P.carrier = ⋂ i : Fin P.numEdges, {p | 0 ≤ lineEval (P.lines i) p} := by
    ext p; simp [ConvexPolygon.carrier]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_lineEval (P.lines i))

/-- The carrier of a `ConvexPolygon` is compact. -/
theorem ConvexPolygon.isCompact_carrier (P : ConvexPolygon) : IsCompact P.carrier :=
  Metric.isCompact_of_isClosed_isBounded P.isClosed_carrier P.isBounded_carrier

/-- The strict interior of a `ConvexPolygon` is open. -/
theorem ConvexPolygon.isOpen_strictInt (P : ConvexPolygon) : IsOpen P.strictInt := by
  have heq : P.strictInt = ⋂ i : Fin P.numEdges, {p | 0 < lineEval (P.lines i) p} := by
    ext p; simp [ConvexPolygon.strictInt]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_lineEval (P.lines i))

/-- The strict interior of a `ConvexPolygon` is contained in its carrier. -/
theorem ConvexPolygon.strictInt_subset_carrier (P : ConvexPolygon) : P.strictInt ⊆ P.carrier :=
  fun _ hp i ↦ (hp i).le

/-- The topological interior of `P.carrier` coincides with `P.strictInt`. -/
theorem ConvexPolygon.interior_carrier_eq_strictInt (P : ConvexPolygon) :
    interior P.carrier = P.strictInt := by
  apply Set.Subset.antisymm
  · intro p hp i
    have hge : 0 ≤ lineEval (P.lines i) p := interior_subset hp i
    rcases hge.lt_or_eq with hpos | heq0
    · exact hpos
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      let n : EuclideanSpace ℝ (Fin 2) := pt2 (P.lines i 0) (P.lines i 1)
      have hn_pos : 0 < P.lines i 0 ^ 2 + P.lines i 1 ^ 2 := by
        rcases P.normal_ne_zero i with h0 | h1
        · positivity
        · positivity
      have hn_norm : 0 < ‖n‖ := by
        rw [norm_pos_iff]
        intro hn0
        have h0 : P.lines i 0 = 0 := by
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hn0
          simpa [n] using this
        have h1 : P.lines i 1 = 0 := by
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hn0
          simpa [n] using this
        rcases P.normal_ne_zero i with h | h <;> exact h (by assumption)
      let t : ℝ := (ε / 2) / ‖n‖
      have ht_pos : 0 < t := div_pos (half_pos hε) hn_norm
      let q : EuclideanSpace ℝ (Fin 2) := p + (-t) • n
      have hq_ball : q ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q - p = (-t) • n := by simp [q]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        have hmul : t * ‖n‖ = ε / 2 := div_mul_cancel₀ (ε / 2) hn_norm.ne'
        linarith
      have hq_mem : 0 ≤ lineEval (P.lines i) q := hball hq_ball i
      have hq_val : lineEval (P.lines i) q =
          -t * (P.lines i 0 ^ 2 + P.lines i 1 ^ 2) := by
        rw [show q = p + (-t) • n from rfl, lineEval_add_smul, ← heq0]
        simp only [n, pt2_zero, pt2_one]
        ring
      have hneg : lineEval (P.lines i) q < 0 := by
        rw [hq_val]
        nlinarith
      linarith
  · exact interior_maximal P.strictInt_subset_carrier P.isOpen_strictInt

/-- The carrier of a `ConvexPolygon` is nonempty. -/
theorem ConvexPolygon.nonempty_carrier (P : ConvexPolygon) : P.carrier.Nonempty :=
  let ⟨p, hp⟩ := P.strictInterior_nonempty
  ⟨p, P.strictInt_subset_carrier hp⟩

/-- Canonical `ConvexBody` associated with a `ConvexPolygon`. -/
def ConvexPolygon.toConvexBody (P : ConvexPolygon) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  ⟨P.carrier, P.convex_carrier, P.isCompact_carrier, P.nonempty_carrier⟩

/-- Canonical `FullConvexBody 2` associated with a `ConvexPolygon`. -/
def ConvexPolygon.toFullConvexBody (P : ConvexPolygon) : FullConvexBody 2 :=
  ⟨P.toConvexBody, by
    change (interior P.carrier).Nonempty
    rw [P.interior_carrier_eq_strictInt]
    exact P.strictInterior_nonempty⟩

/-- Underlying set of `P.toFullConvexBody` equals `P.carrier`. -/
@[simp]
theorem ConvexPolygon.toFullConvexBody_toSet (P : ConvexPolygon) :
    P.toFullConvexBody.toSet = P.carrier := by
  rfl

/-- Topological interior of `P.toFullConvexBody` equals `P.strictInt`. -/
@[simp]
theorem ConvexPolygon.toFullConvexBody_int (P : ConvexPolygon) :
    P.toFullConvexBody.int = P.strictInt :=
  P.interior_carrier_eq_strictInt

/-- The `i`-th closed boundary edge $E_i = \{p \in \Omega \mid L_i(p) = 0\}$ of a convex polygon. -/
def ConvexPolygon.edge (P : ConvexPolygon) (i : Fin P.numEdges) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ P.carrier | lineEval (P.lines i) p = 0}

/-- Membership characterization for `ConvexPolygon.edge`. -/
theorem ConvexPolygon.mem_edge_iff {P : ConvexPolygon} {i : Fin P.numEdges}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.edge i ↔ p ∈ P.carrier ∧ lineEval (P.lines i) p = 0 := by
  exact Iff.rfl

/-- The `i`-th open boundary edge (relative interior of $E_i$), where $L_i(p) = 0$ and
$L_j(p) > 0$ for all $j \ne i$. -/
def ConvexPolygon.openEdge (P : ConvexPolygon) (i : Fin P.numEdges) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | lineEval (P.lines i) p = 0 ∧ ∀ j, j ≠ i → 0 < lineEval (P.lines j) p}

/-- Membership characterization for `ConvexPolygon.openEdge`. -/
theorem ConvexPolygon.mem_openEdge_iff {P : ConvexPolygon} {i : Fin P.numEdges}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ P.openEdge i ↔
      lineEval (P.lines i) p = 0 ∧ ∀ j, j ≠ i → 0 < lineEval (P.lines j) p := by
  exact Iff.rfl

/-- Closed sector $S(s, t, E_A, E_B, E_C, E_D)$ (`main.tex:152`): interior points `p ≠ s, t`
for which the chord `χ(s, p)` exits through `E_A` behind `s` and `E_B` beyond `p`, and
`χ(t, p)` exits through `E_C` behind `t` and `E_D` beyond `p`. -/
def ConvexPolygon.sector (P : ConvexPolygon) (s t : EuclideanSpace ℝ (Fin 2))
    (iA iB iC iD : Fin P.numEdges) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ P.strictInt | p ≠ s ∧ p ≠ t ∧
    rayExitPoint P.toFullConvexBody p s ∈ P.edge iA ∧
    rayExitPoint P.toFullConvexBody s p ∈ P.edge iB ∧
    rayExitPoint P.toFullConvexBody p t ∈ P.edge iC ∧
    rayExitPoint P.toFullConvexBody t p ∈ P.edge iD}

/-- Membership characterization for `ConvexPolygon.sector`. -/
theorem ConvexPolygon.mem_sector_iff {P : ConvexPolygon} {s t p : EuclideanSpace ℝ (Fin 2)}
    {iA iB iC iD : Fin P.numEdges} :
    p ∈ P.sector s t iA iB iC iD ↔
      p ∈ P.strictInt ∧ p ≠ s ∧ p ≠ t ∧
      rayExitPoint P.toFullConvexBody p s ∈ P.edge iA ∧
      rayExitPoint P.toFullConvexBody s p ∈ P.edge iB ∧
      rayExitPoint P.toFullConvexBody p t ∈ P.edge iC ∧
      rayExitPoint P.toFullConvexBody t p ∈ P.edge iD := by
  exact Iff.rfl

/-- Open sector $S^\circ(s, t, E_A, E_B, E_C, E_D)$: interior points `p ≠ s, t` whose chord
endpoints with `s` and `t` lie strictly in the relative interiors of the edges
$E_A, E_B, E_C, E_D$ (avoiding all spokes through polygon vertices). -/
def ConvexPolygon.openSector (P : ConvexPolygon) (s t : EuclideanSpace ℝ (Fin 2))
    (iA iB iC iD : Fin P.numEdges) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ P.strictInt | p ≠ s ∧ p ≠ t ∧
    rayExitPoint P.toFullConvexBody p s ∈ P.openEdge iA ∧
    rayExitPoint P.toFullConvexBody s p ∈ P.openEdge iB ∧
    rayExitPoint P.toFullConvexBody p t ∈ P.openEdge iC ∧
    rayExitPoint P.toFullConvexBody t p ∈ P.openEdge iD}

/-- Membership characterization for `ConvexPolygon.openSector`. -/
theorem ConvexPolygon.mem_openSector_iff {P : ConvexPolygon} {s t p : EuclideanSpace ℝ (Fin 2)}
    {iA iB iC iD : Fin P.numEdges} :
    p ∈ P.openSector s t iA iB iC iD ↔
      p ∈ P.strictInt ∧ p ≠ s ∧ p ≠ t ∧
      rayExitPoint P.toFullConvexBody p s ∈ P.openEdge iA ∧
      rayExitPoint P.toFullConvexBody s p ∈ P.openEdge iB ∧
      rayExitPoint P.toFullConvexBody p t ∈ P.openEdge iC ∧
      rayExitPoint P.toFullConvexBody t p ∈ P.openEdge iD := by
  exact Iff.rfl

/-- Projective vanishing point $O_{i, j} = l_i \times_3 l_j \in \mathbb{RP}^2$ of two edge lines
$E_i$ and $E_j$. When $E_i$ and $E_j$ are non-parallel this is their finite intersection point;
when they are parallel this is their common point at infinity. -/
def ConvexPolygon.projVanishingPoint (P : ConvexPolygon) (i j : Fin P.numEdges) : Fin 3 → ℝ :=
  P.lines i ⨯₃ P.lines j

/-- Formula for `ConvexPolygon.projVanishingPoint`. -/
theorem ConvexPolygon.projVanishingPoint_eq (P : ConvexPolygon) (i j : Fin P.numEdges) :
    P.projVanishingPoint i j = P.lines i ⨯₃ P.lines j := by
  rfl

/-- `P.OnVanishingLine i j s t` asserts that the line joining `s` and `t` passes through the
projective vanishing point $O_{i, j}$ of edges $E_i$ and $E_j$ (`main.tex:387`, `main.tex:418`).
Algebraically, `lineEval (P.lines j) s * lineEval (P.lines i) t =
lineEval (P.lines i) s * lineEval (P.lines j) t`, which holds iff `s, t` lie on a common ray from
$E_i \cap E_j$ (when non-parallel) or on a line parallel to $E_i, E_j$ (when parallel). -/
def ConvexPolygon.OnVanishingLine (P : ConvexPolygon) (i j : Fin P.numEdges)
    (s t : EuclideanSpace ℝ (Fin 2)) : Prop :=
  lineEval (P.lines j) s * lineEval (P.lines i) t =
    lineEval (P.lines i) s * lineEval (P.lines j) t

/-- Algebraic characterization of `ConvexPolygon.OnVanishingLine`. -/
theorem ConvexPolygon.onVanishingLine_iff (P : ConvexPolygon) (i j : Fin P.numEdges)
    (s t : EuclideanSpace ℝ (Fin 2)) :
    P.OnVanishingLine i j s t ↔
      lineEval (P.lines j) s * lineEval (P.lines i) t =
        lineEval (P.lines i) s * lineEval (P.lines j) t := by
  exact Iff.rfl

/-- General position of two interior sites `s` and `t` with respect to all pairwise vanishing
points of `P`: `s ≠ t` and `s, t` do not lie on a line through any vanishing point $O_{i, j}$ of
two distinct edges of `P` (`main.tex:148`, `main.tex:408`, `main.tex:418`). -/
def ConvexPolygon.SitesInGeneralPosition (P : ConvexPolygon)
    (s t : EuclideanSpace ℝ (Fin 2)) : Prop :=
  s ≠ t ∧ ∀ i j : Fin P.numEdges, i ≠ j → ¬ P.OnVanishingLine i j s t

/-- Characterization of `ConvexPolygon.SitesInGeneralPosition`. -/
theorem ConvexPolygon.sitesInGeneralPosition_iff (P : ConvexPolygon)
    (s t : EuclideanSpace ℝ (Fin 2)) :
    P.SitesInGeneralPosition s t ↔
      s ≠ t ∧ ∀ i j : Fin P.numEdges, i ≠ j → ¬ P.OnVanishingLine i j s t := by
  exact Iff.rfl

end ConvexPolygon

section ConicEquations

/-- Coefficients `(A, B, C, D, E, F)` of a planar quadratic conic equation
$A x^2 + B x y + C y^2 + D x + E y + F = 0$ (`main.tex:167`, `main.tex:190`). -/
@[ext]
structure ConicCoeffs where
  /-- Coefficient of $x^2$. -/
  A : ℝ
  /-- Coefficient of $xy$. -/
  B : ℝ
  /-- Coefficient of $y^2$. -/
  C : ℝ
  /-- Coefficient of $x$. -/
  D : ℝ
  /-- Coefficient of $y$. -/
  E : ℝ
  /-- Constant term. -/
  F : ℝ

/-- Evaluates the quadratic polynomial `A x^2 + B x y + C y^2 + D x + E y + F` at `p = (x, y)`. -/
def ConicCoeffs.eval (Q : ConicCoeffs) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Q.A * p 0 ^ 2 + Q.B * p 0 * p 1 + Q.C * p 1 ^ 2 + Q.D * p 0 + Q.E * p 1 + Q.F

/-- Coordinate formula for `ConicCoeffs.eval`. -/
theorem ConicCoeffs.eval_eq (Q : ConicCoeffs) (p : EuclideanSpace ℝ (Fin 2)) :
    Q.eval p =
      Q.A * p 0 ^ 2 + Q.B * p 0 * p 1 + Q.C * p 1 ^ 2 + Q.D * p 0 + Q.E * p 1 + Q.F := by
  rfl

/-- Classical quadratic discriminant $B^2 - 4 A C$ (`main.tex:287`, `main.tex:331`). -/
def ConicCoeffs.discr (Q : ConicCoeffs) : ℝ :=
  Q.B ^ 2 - 4 * Q.A * Q.C

/-- Formula `Q.discr = Q.B ^ 2 - 4 * Q.A * Q.C`. -/
theorem ConicCoeffs.discr_eq (Q : ConicCoeffs) :
    Q.discr = Q.B ^ 2 - 4 * Q.A * Q.C := by
  rfl

/-- Symmetric $3 \times 3$ homogeneous conic matrix corresponding to `Q`, bridging to
`EuclideanGeometry.IsOnConic`. -/
noncomputable def ConicCoeffs.toMatrix (Q : ConicCoeffs) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Q.A, Q.B / 2, Q.D / 2],
      ![Q.B / 2, Q.C, Q.E / 2],
      ![Q.D / 2, Q.E / 2, Q.F]]

/-- Explicit matrix formula for `ConicCoeffs.toMatrix`. -/
theorem ConicCoeffs.toMatrix_eq (Q : ConicCoeffs) :
    Q.toMatrix = Matrix.of
      ![![Q.A, Q.B / 2, Q.D / 2],
        ![Q.B / 2, Q.C, Q.E / 2],
        ![Q.D / 2, Q.E / 2, Q.F]] := by
  rfl

/-- The homogeneous matrix `Q.toMatrix` is symmetric. -/
theorem ConicCoeffs.toMatrix_isSymm (Q : ConicCoeffs) : Q.toMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `Q.eval p = 0` is equivalent to `EuclideanGeometry.IsOnConic Q.toMatrix (affineToProj p)`. -/
theorem ConicCoeffs.isOnConic_iff_eval_eq_zero (Q : ConicCoeffs)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic Q.toMatrix (affineToProj p) ↔ Q.eval p = 0 := by
  rw [isOnConic_iff]
  have h : dotProduct (affineToProj p) (Q.toMatrix.mulVec (affineToProj p)) = Q.eval p := by
    simp [ConicCoeffs.toMatrix, ConicCoeffs.eval, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [h]

/-- A conic `Q` is non-degenerate iff its $3 \times 3$ symmetric matrix has nonzero determinant. -/
def ConicCoeffs.IsNondegenerate (Q : ConicCoeffs) : Prop :=
  Q.toMatrix.det ≠ 0

/-- Characterization of `ConicCoeffs.IsNondegenerate`. -/
theorem ConicCoeffs.isNondegenerate_iff (Q : ConicCoeffs) :
    Q.IsNondegenerate ↔ Q.toMatrix.det ≠ 0 := by
  exact Iff.rfl

/-- `Q` defines a non-degenerate ellipse (`det ≠ 0` and discriminant `B^2 - 4 A C < 0`). -/
def ConicCoeffs.IsEllipse (Q : ConicCoeffs) : Prop :=
  Q.IsNondegenerate ∧ Q.discr < 0

/-- Characterization of `ConicCoeffs.IsEllipse`. -/
theorem ConicCoeffs.isEllipse_iff (Q : ConicCoeffs) :
    Q.IsEllipse ↔ Q.IsNondegenerate ∧ Q.discr < 0 := by
  exact Iff.rfl

/-- `Q` defines a non-degenerate parabola (`det ≠ 0` and discriminant `B^2 - 4 A C = 0`). -/
def ConicCoeffs.IsParabola (Q : ConicCoeffs) : Prop :=
  Q.IsNondegenerate ∧ Q.discr = 0

/-- Characterization of `ConicCoeffs.IsParabola`. -/
theorem ConicCoeffs.isParabola_iff (Q : ConicCoeffs) :
    Q.IsParabola ↔ Q.IsNondegenerate ∧ Q.discr = 0 := by
  exact Iff.rfl

/-- `Q` defines a non-degenerate hyperbola (`det ≠ 0` and discriminant `B^2 - 4 A C > 0`). -/
def ConicCoeffs.IsHyperbola (Q : ConicCoeffs) : Prop :=
  Q.IsNondegenerate ∧ 0 < Q.discr

/-- Characterization of `ConicCoeffs.IsHyperbola`. -/
theorem ConicCoeffs.isHyperbola_iff (Q : ConicCoeffs) :
    Q.IsHyperbola ↔ Q.IsNondegenerate ∧ 0 < Q.discr := by
  exact Iff.rfl

/-- `Q` defines a straight line (vanishing quadratic part and nonzero linear gradient). -/
def ConicCoeffs.IsLinear (Q : ConicCoeffs) : Prop :=
  Q.A = 0 ∧ Q.B = 0 ∧ Q.C = 0 ∧ (Q.D ≠ 0 ∨ Q.E ≠ 0)

/-- Characterization of `ConicCoeffs.IsLinear`. -/
theorem ConicCoeffs.isLinear_iff (Q : ConicCoeffs) :
    Q.IsLinear ↔ Q.A = 0 ∧ Q.B = 0 ∧ Q.C = 0 ∧ (Q.D ≠ 0 ∨ Q.E ≠ 0) := by
  exact Iff.rfl

/-- The sector constant $k = \frac{L_B(s)\,L_C(t)}{L_A(s)\,L_D(t)}$ from Theorem 1
(`main.tex:185-188`). -/
noncomputable def bisectorK (lA lB lC lD : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lineEval lB s * lineEval lC t) / (lineEval lA s * lineEval lD t)

/-- Formula for `bisectorK`. -/
theorem bisectorK_eq (lA lB lC lD : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    bisectorK lA lB lC lD s t =
      (lineEval lB s * lineEval lC t) / (lineEval lA s * lineEval lD t) := by
  rfl

/-- The exact bisector conic coefficients $(A, B, C, D, E, F)$ from Theorem 1
(`main.tex:194-199`) for four edge lines `lA, lB, lC, lD` and sites `s, t`. -/
noncomputable def sectorBisectorCoeffs (lA lB lC lD : Fin 3 → ℝ)
    (s t : EuclideanSpace ℝ (Fin 2)) : ConicCoeffs :=
  let k := bisectorK lA lB lC lD s t
  { A := lB 0 * lC 0 - lA 0 * lD 0 * k
    B := lB 1 * lC 0 + lB 0 * lC 1 - lA 0 * lD 1 * k - lA 1 * lD 0 * k
    C := lB 1 * lC 1 - lA 1 * lD 1 * k
    D := lB 2 * lC 0 + lC 2 * lB 0 - lA 2 * lD 0 * k - lA 0 * lD 2 * k
    E := lB 2 * lC 1 + lB 1 * lC 2 - lA 1 * lD 2 * k - lA 2 * lD 1 * k
    F := lB 2 * lC 2 - lA 2 * lD 2 * k }

/-- Component formulas for `sectorBisectorCoeffs` matching `main.tex:194-199`. -/
theorem sectorBisectorCoeffs_eq (lA lB lC lD : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    sectorBisectorCoeffs lA lB lC lD s t =
      let k := bisectorK lA lB lC lD s t
      { A := lB 0 * lC 0 - lA 0 * lD 0 * k
        B := lB 1 * lC 0 + lB 0 * lC 1 - lA 0 * lD 1 * k - lA 1 * lD 0 * k
        C := lB 1 * lC 1 - lA 1 * lD 1 * k
        D := lB 2 * lC 0 + lC 2 * lB 0 - lA 2 * lD 0 * k - lA 0 * lD 2 * k
        E := lB 2 * lC 1 + lB 1 * lC 2 - lA 1 * lD 2 * k - lA 2 * lD 1 * k
        F := lB 2 * lC 2 - lA 2 * lD 2 * k } := by
  rfl

/-- Factored evaluation identity: `(sectorBisectorCoeffs lA lB lC lD s t).eval p` equals
`L_B(p) * L_C(p) - k * L_A(p) * L_D(p)`. -/
theorem sectorBisectorCoeffs_eval (lA lB lC lD : Fin 3 → ℝ)
    (s t p : EuclideanSpace ℝ (Fin 2)) :
    (sectorBisectorCoeffs lA lB lC lD s t).eval p =
      lineEval lB p * lineEval lC p -
        bisectorK lA lB lC lD s t * (lineEval lA p * lineEval lD p) := by
  simp only [sectorBisectorCoeffs, ConicCoeffs.eval, lineEval]
  ring

end ConicEquations

section CanonicalPolygons

/-- Edge lines of the unit square $[0, 1]^2$:
`0 ↦ x ≥ 0`, `1 ↦ 1 - x ≥ 0`, `2 ↦ y ≥ 0`, `3 ↦ 1 - y ≥ 0` (`main.tex:217-287`). -/
def unitSquareLines : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 1]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 1]

@[simp] theorem unitSquareLines_zero : unitSquareLines 0 = ![1, 0, 0] := by rfl
@[simp] theorem unitSquareLines_one : unitSquareLines 1 = ![-1, 0, 1] := by rfl
@[simp] theorem unitSquareLines_two : unitSquareLines 2 = ![0, 1, 0] := by rfl
@[simp] theorem unitSquareLines_three : unitSquareLines 3 = ![0, -1, 1] := by rfl

/-- The unit square $[0, 1]^2$ as a `ConvexPolygon`. -/
@[expose]
def unitSquarePolygon : ConvexPolygon where
  numEdges := 4
  three_le := by decide
  lines := unitSquareLines
  normal_ne_zero := by
    intro i; fin_cases i <;> simp [unitSquareLines]
  isBounded_carrier := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun p hp ↦ ?_⟩
    have h0 : 0 ≤ p 0 := by simpa [lineEval, unitSquareLines] using hp 0
    have h1 : p 0 ≤ 1 := by
      have := hp 1; simp [lineEval, unitSquareLines] at this; linarith
    have h2 : 0 ≤ p 1 := by simpa [lineEval, unitSquareLines] using hp 2
    have h3 : p 1 ≤ 1 := by
      have := hp 3; simp [lineEval, unitSquareLines] at this; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg p]
  strictInterior_nonempty := by
    refine ⟨pt2 (1 / 2) (1 / 2), fun i ↦ ?_⟩
    fin_cases i <;> simp [lineEval, unitSquareLines] <;> norm_num
  irredundant := by
    intro i; fin_cases i
    · refine ⟨pt2 0 (1 / 2), by simp [lineEval, unitSquareLines], fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · simp [lineEval, unitSquareLines]
      · simp [lineEval, unitSquareLines]
      · simp [lineEval, unitSquareLines]; norm_num
    · refine ⟨pt2 1 (1 / 2), by simp [lineEval, unitSquareLines], fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, unitSquareLines]
      · exact (hj rfl).elim
      · simp [lineEval, unitSquareLines]
      · simp [lineEval, unitSquareLines]; norm_num
    · refine ⟨pt2 (1 / 2) 0, by simp [lineEval, unitSquareLines], fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, unitSquareLines]
      · simp [lineEval, unitSquareLines]; norm_num
      · exact (hj rfl).elim
      · simp [lineEval, unitSquareLines]
    · refine ⟨pt2 (1 / 2) 1, by simp [lineEval, unitSquareLines], fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, unitSquareLines]
      · simp [lineEval, unitSquareLines]; norm_num
      · simp [lineEval, unitSquareLines]
      · exact (hj rfl).elim

@[simp] theorem unitSquarePolygon_lines_0 :
    unitSquarePolygon.lines 0 = ![1, 0, 0] := by rfl
@[simp] theorem unitSquarePolygon_lines_1 :
    unitSquarePolygon.lines 1 = ![-1, 0, 1] := by rfl
@[simp] theorem unitSquarePolygon_lines_2 :
    unitSquarePolygon.lines 2 = ![0, 1, 0] := by rfl
@[simp] theorem unitSquarePolygon_lines_3 :
    unitSquarePolygon.lines 3 = ![0, -1, 1] := by rfl
@[simp] theorem unitSquareLines_poly_0 :
    unitSquareLines (0 : Fin unitSquarePolygon.numEdges) = ![1, 0, 0] := by rfl
@[simp] theorem unitSquareLines_poly_1 :
    unitSquareLines (1 : Fin unitSquarePolygon.numEdges) = ![-1, 0, 1] := by rfl
@[simp] theorem unitSquareLines_poly_2 :
    unitSquareLines (2 : Fin unitSquarePolygon.numEdges) = ![0, 1, 0] := by rfl
@[simp] theorem unitSquareLines_poly_3 :
    unitSquareLines (3 : Fin unitSquarePolygon.numEdges) = ![0, -1, 1] := by rfl

/-- Edge count of `unitSquarePolygon`. -/
@[simp] theorem unitSquarePolygon_numEdges : unitSquarePolygon.numEdges = 4 := by rfl

/-- Value-based edge-line lookup for `unitSquarePolygon` (avoids unfolding the record). -/
theorem unitSquarePolygon_lines_val (i : Fin unitSquarePolygon.numEdges) :
    unitSquarePolygon.lines i =
      if i.val = 0 then ![1, 0, 0] else
      if i.val = 1 then ![-1, 0, 1] else
      if i.val = 2 then ![0, 1, 0] else ![0, -1, 1] := by
  fin_cases i <;> rfl

/-- Edge lines of the unit simplex $\{(x, y) \mid x \ge 0,\; y \ge 0,\; x + y \le 1\}$:
`0 ↦ y ≥ 0` ($E_A$), `1 ↦ 1 - x - y ≥ 0` ($E_B = E_C$), `2 ↦ x ≥ 0` ($E_D$)
(`main.tex:290`, `main.tex:331`). -/
def unitSimplexLines : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![0, 1, 0]
  | 1 => ![-1, -1, 1]
  | 2 => ![1, 0, 0]

@[simp] theorem unitSimplexLines_zero : unitSimplexLines 0 = ![0, 1, 0] := by rfl
@[simp] theorem unitSimplexLines_one : unitSimplexLines 1 = ![-1, -1, 1] := by rfl
@[simp] theorem unitSimplexLines_two : unitSimplexLines 2 = ![1, 0, 0] := by rfl

/-- The unit simplex (right triangle with vertices `(0, 0)`, `(1, 0)`, `(0, 1)`) as a
`ConvexPolygon` (`main.tex:290`). -/
@[expose]
def unitSimplexPolygon : ConvexPolygon where
  numEdges := 3
  three_le := le_rfl
  lines := unitSimplexLines
  normal_ne_zero := by
    intro i; fin_cases i <;> simp [unitSimplexLines]
  isBounded_carrier := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun p hp ↦ ?_⟩
    have hy : 0 ≤ p 1 := by simpa [lineEval, unitSimplexLines] using hp 0
    have hsum : p 0 + p 1 ≤ 1 := by
      have := hp 1; simp [lineEval, unitSimplexLines] at this; linarith
    have hx : 0 ≤ p 0 := by simpa [lineEval, unitSimplexLines] using hp 2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg p]
  strictInterior_nonempty := by
    refine ⟨pt2 (1 / 4) (1 / 4), fun i ↦ ?_⟩
    fin_cases i
    · simp [lineEval, unitSimplexLines]
    · simp [lineEval, unitSimplexLines]; norm_num
    · simp [lineEval, unitSimplexLines]
  irredundant := by
    intro i; fin_cases i
    · refine ⟨pt2 (1 / 2) 0, by simp [lineEval, unitSimplexLines], fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · simp [lineEval, unitSimplexLines]; norm_num
      · simp [lineEval, unitSimplexLines]
    · refine ⟨pt2 (1 / 2) (1 / 2), by simp [lineEval, unitSimplexLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, unitSimplexLines]
      · exact (hj rfl).elim
      · simp [lineEval, unitSimplexLines]
    · refine ⟨pt2 0 (1 / 2), by simp [lineEval, unitSimplexLines], fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, unitSimplexLines]
      · simp [lineEval, unitSimplexLines]; norm_num
      · exact (hj rfl).elim

@[simp] theorem unitSimplexPolygon_lines_0 :
    unitSimplexPolygon.lines 0 = ![0, 1, 0] := by rfl
@[simp] theorem unitSimplexPolygon_lines_1 :
    unitSimplexPolygon.lines 1 = ![-1, -1, 1] := by rfl
@[simp] theorem unitSimplexPolygon_lines_2 :
    unitSimplexPolygon.lines 2 = ![1, 0, 0] := by rfl
@[simp] theorem unitSimplexLines_poly_0 :
    unitSimplexLines (0 : Fin unitSimplexPolygon.numEdges) = ![0, 1, 0] := by rfl
@[simp] theorem unitSimplexLines_poly_1 :
    unitSimplexLines (1 : Fin unitSimplexPolygon.numEdges) = ![-1, -1, 1] := by rfl
@[simp] theorem unitSimplexLines_poly_2 :
    unitSimplexLines (2 : Fin unitSimplexPolygon.numEdges) = ![1, 0, 0] := by rfl

/-- Edge count of `unitSimplexPolygon`. -/
@[simp] theorem unitSimplexPolygon_numEdges : unitSimplexPolygon.numEdges = 3 := by rfl

/-- Value-based edge-line lookup for `unitSimplexPolygon` (avoids unfolding the record). -/
theorem unitSimplexPolygon_lines_val (i : Fin unitSimplexPolygon.numEdges) :
    unitSimplexPolygon.lines i =
      if i.val = 0 then ![0, 1, 0] else
      if i.val = 1 then ![-1, -1, 1] else ![1, 0, 0] := by
  fin_cases i <;> rfl

/-- Edge lines of the strictly convex kite with vertices `(0, 10)`, `(-10, 0)`, `(0, -10/3)`,
`(10, 0)`: `0 ↦ x - y + 10 ≥ 0` ($E_A$), `1 ↦ -x + 3y + 10 ≥ 0` ($E_B$),
`2 ↦ x + 3y + 10 ≥ 0` ($E_C$), `3 ↦ -x - y + 10 ≥ 0` ($E_D$). Used as a concrete witness that
4-edge Hilbert bisectors can be non-degenerate ellipses. -/
def kiteLines : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, -1, 10]
  | 1 => ![-1, 3, 10]
  | 2 => ![1, 3, 10]
  | 3 => ![-1, -1, 10]

@[simp] theorem kiteLines_zero : kiteLines 0 = ![1, -1, 10] := by rfl
@[simp] theorem kiteLines_one : kiteLines 1 = ![-1, 3, 10] := by rfl
@[simp] theorem kiteLines_two : kiteLines 2 = ![1, 3, 10] := by rfl
@[simp] theorem kiteLines_three : kiteLines 3 = ![-1, -1, 10] := by rfl

/-- The strictly convex kite $\mathrm{conv}\{(0, 10), (-10, 0), (0, -10/3), (10, 0)\}$ as a
`ConvexPolygon`. -/
@[expose]
def kitePolygon : ConvexPolygon where
  numEdges := 4
  three_le := by decide
  lines := kiteLines
  normal_ne_zero := by
    intro i; fin_cases i <;> simp [kiteLines]
  isBounded_carrier := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨20, fun p hp ↦ ?_⟩
    have h0 := hp 0; simp [lineEval, kiteLines] at h0
    have h1 := hp 1; simp [lineEval, kiteLines] at h1
    have h2 := hp 2; simp [lineEval, kiteLines] at h2
    have h3 := hp 3; simp [lineEval, kiteLines] at h3
    have hx_le : p 0 ≤ 10 := by linarith
    have hx_ge : -10 ≤ p 0 := by linarith
    have hy_le : p 1 ≤ 10 := by linarith
    have hy_ge : -10 ≤ p 1 := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 400 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg p]
  strictInterior_nonempty := by
    refine ⟨pt2 0 0, fun i ↦ ?_⟩
    fin_cases i <;> simp [lineEval, kiteLines]
  irredundant := by
    intro i; fin_cases i
    · refine ⟨pt2 (-5) 5, by simp [lineEval, kiteLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hj rfl).elim
      · simp [lineEval, kiteLines]; norm_num
      · simp [lineEval, kiteLines]; norm_num
      · simp [lineEval, kiteLines]
    · refine ⟨pt2 4 (-2), by simp [lineEval, kiteLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, kiteLines]; norm_num
      · exact (hj rfl).elim
      · simp [lineEval, kiteLines]; norm_num
      · simp [lineEval, kiteLines]; norm_num
    · refine ⟨pt2 (-4) (-2), by simp [lineEval, kiteLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, kiteLines]; norm_num
      · simp [lineEval, kiteLines]; norm_num
      · exact (hj rfl).elim
      · simp [lineEval, kiteLines]; norm_num
    · refine ⟨pt2 5 5, by simp [lineEval, kiteLines]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j
      · simp [lineEval, kiteLines]
      · simp [lineEval, kiteLines]; norm_num
      · simp [lineEval, kiteLines]; norm_num
      · exact (hj rfl).elim

@[simp] theorem kitePolygon_lines_0 :
    kitePolygon.lines 0 = ![1, -1, 10] := by rfl
@[simp] theorem kitePolygon_lines_1 :
    kitePolygon.lines 1 = ![-1, 3, 10] := by rfl
@[simp] theorem kitePolygon_lines_2 :
    kitePolygon.lines 2 = ![1, 3, 10] := by rfl
@[simp] theorem kitePolygon_lines_3 :
    kitePolygon.lines 3 = ![-1, -1, 10] := by rfl
@[simp] theorem kiteLines_poly_0 :
    kiteLines (0 : Fin kitePolygon.numEdges) = ![1, -1, 10] := by rfl
@[simp] theorem kiteLines_poly_1 :
    kiteLines (1 : Fin kitePolygon.numEdges) = ![-1, 3, 10] := by rfl
@[simp] theorem kiteLines_poly_2 :
    kiteLines (2 : Fin kitePolygon.numEdges) = ![1, 3, 10] := by rfl
@[simp] theorem kiteLines_poly_3 :
    kiteLines (3 : Fin kitePolygon.numEdges) = ![-1, -1, 10] := by rfl

/-- Edge count of `kitePolygon`. -/
@[simp] theorem kitePolygon_numEdges : kitePolygon.numEdges = 4 := by rfl

/-- Value-based edge-line lookup for `kitePolygon` (avoids unfolding the record). -/
theorem kitePolygon_lines_val (i : Fin kitePolygon.numEdges) :
    kitePolygon.lines i =
      if i.val = 0 then ![1, -1, 10] else
      if i.val = 1 then ![-1, 3, 10] else
      if i.val = 2 then ![1, 3, 10] else ![-1, -1, 10] := by
  fin_cases i <;> rfl

end CanonicalPolygons

end Papers.arxiv_2304_02745
