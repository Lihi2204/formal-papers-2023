module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.SouthPole
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Euclidean.Sphere.PolePolar
public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.BarycentricLine
public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Core Definitions for Concyclic Centroids and the Anti-Fuhrmann Triangle

Foundational planar Euclidean constructions and triangle centers for the formalization of
`arXiv:2312.02024v1` (*Concyclic Centroids and the Anti-Fuhrmann Triangle* by Sudharshan K and
Shantanu Nene):

* Rectangular hyperbolas in homogeneous planar coordinates (`IsRectangularHyperbola`,
  `IsNondegenerateRectHyperbola`, `rectHyperbolaCenter`, `ConicOn`, `conicCenter`,
  `circumRectHyperbolaMatrix`).
* Sub-triangles and orthocenters attached to a quadrangle $A B C P$ (`subOrthocenterA`,
  `subOrthocenterB`, `subOrthocenterC`, `orthocenterTriangleA`, `orthocenterTriangleB`,
  `orthocenterTriangleC`).
* Classical triangle centers (`nagelPoint`, `feuerbachPoint`, `eulerReflectionPoint`).
* The Fuhrmann triangle and Fuhrmann circle (`fuhrmannSubTriangleA`, `fuhrmannSubTriangleB`,
  `fuhrmannSubTriangleC`, `fuhrmannTriangle`, `fuhrmannCircle`) and the Anti-Fuhrmann triangle
  and Anti-Fuhrmann circle (`antiFuhrmannTriangle`, `antiFuhrmannCircle`).

## Main declarations
* `Papers.arxiv_2312_02024.IsRectangularHyperbola`: predicate for symmetric $3 \times 3$ conic
  matrices with zero quadratic trace and nonzero quadratic part.
* `Papers.arxiv_2312_02024.rectHyperbolaCenter`: center of a planar rectangular hyperbola.
* `Papers.arxiv_2312_02024.subOrthocenterA`, `subOrthocenterB`, `subOrthocenterC`: orthocenters
  $H_A, H_B, H_C$ of $B P C$, $C P A$, $P A B$.
* `Papers.arxiv_2312_02024.orthocenterTriangleA`, `orthocenterTriangleB`, `orthocenterTriangleC`:
  the triangles $\triangle_A = A H_B H_C$, $\triangle_B = B H_C H_A$, $\triangle_C = C H_A H_B$.
* `Papers.arxiv_2312_02024.nagelPoint`, `feuerbachPoint`, `eulerReflectionPoint`: Nagel point
  $N_a$, Feuerbach point $F_e$, and Euler reflection point of a Euclidean triangle.
* `Papers.arxiv_2312_02024.fuhrmannTriangle`, `fuhrmannCircle`: Fuhrmann triangle $\triangle_f$
  and Fuhrmann circle $\Omega_f$.
* `Papers.arxiv_2312_02024.antiFuhrmannTriangle`, `antiFuhrmannCircle`: Anti-Fuhrmann triangle
  $\triangle_r$ and Anti-Fuhrmann circle $\Omega_r$.

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 1 (`Introduction`, lines 90–92): `IsRectangularHyperbola`, `rectHyperbolaCenter`,
    `circumRectHyperbolaMatrix`, `subOrthocenterA`, `subOrthocenterB`, `subOrthocenterC`.
  - Section 2 (`Preliminaries`, line 132): `orthocenterTriangleA`, `orthocenterTriangleB`,
    `orthocenterTriangleC`.
  - Section 4 (`A Special Case`, line 221): `nagelPoint`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, lines 248–252):
    `fuhrmannSubTriangleA`, `fuhrmannSubTriangleB`, `fuhrmannSubTriangleC`, `fuhrmannTriangle`,
    `fuhrmannCircle`, `eulerReflectionPoint`.
  - Section 5 (`The Anti-Fuhrmann Triangle`, Definition 5.1, lines 305–307 & line 354):
    `antiFuhrmannTriangle`, `antiFuhrmannCircle`, `feuerbachPoint`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section RectangularHyperbolaDefs

/-- A symmetric $3 \times 3$ matrix $M$ over $\mathbb{R}$ represents a planar rectangular hyperbola
when its quadratic trace $M_{00} + M_{11}$ vanishes and its quadratic part $(M_{00}, M_{01})$ is
nonzero. -/
def IsRectangularHyperbola (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M.IsSymm ∧ M 0 0 + M 1 1 = 0 ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0)

/-- Definitional unfolding of `IsRectangularHyperbola`. -/
theorem isRectangularHyperbola_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsRectangularHyperbola M ↔ M.IsSymm ∧ M 0 0 + M 1 1 = 0 ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0) :=
  Iff.rfl

/-- A rectangular hyperbola $M$ is nondegenerate when $\det(M) \ne 0$. -/
def IsNondegenerateRectHyperbola (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsRectangularHyperbola M ∧ M.det ≠ 0

/-- Definitional unfolding of `IsNondegenerateRectHyperbola`. -/
theorem isNondegenerateRectHyperbola_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsNondegenerateRectHyperbola M ↔ IsRectangularHyperbola M ∧ M.det ≠ 0 :=
  Iff.rfl

/-- The center of a planar rectangular hyperbola represented by $M$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rectHyperbolaCenter (M : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-(M 0 0 * M 0 2 + M 0 1 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2),
    -(M 0 1 * M 0 2 - M 0 0 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2)]

/-- Definitional unfolding of `rectHyperbolaCenter`. -/
theorem rectHyperbolaCenter_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rectHyperbolaCenter M =
      !₂[-(M 0 0 * M 0 2 + M 0 1 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2),
        -(M 0 1 * M 0 2 - M 0 0 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2)] :=
  by rfl

/-- First coordinate of `rectHyperbolaCenter M`. -/
@[simp, grind =]
theorem rectHyperbolaCenter_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rectHyperbolaCenter M 0 =
      -(M 0 0 * M 0 2 + M 0 1 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2) :=
  by rfl

/-- Second coordinate of `rectHyperbolaCenter M`. -/
@[simp, grind =]
theorem rectHyperbolaCenter_one (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rectHyperbolaCenter M 1 =
      -(M 0 1 * M 0 2 - M 0 0 * M 1 2) / (M 0 0 ^ 2 + M 0 1 ^ 2) :=
  by rfl

/-- The locus of points in a 2-dimensional Euclidean affine space $P$ lying on the conic
represented by $M$ under an isometric chart `e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def ConicOn {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) : Set P :=
  {p | IsOnConic M (affineToProj (e p))}

/-- Membership characterization for `ConicOn`. -/
@[simp, grind =]
theorem mem_conicOn_iff {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) (p : P) :
    p ∈ ConicOn e M ↔ IsOnConic M (affineToProj (e p)) :=
  Iff.rfl

/-- The center in $P$ of a planar rectangular hyperbola represented by $M$ under chart `e`. -/
noncomputable def conicCenter {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) : P :=
  e.symm (rectHyperbolaCenter M)

/-- Definitional unfolding of `conicCenter`. -/
theorem conicCenter_def {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    conicCenter e M = e.symm (rectHyperbolaCenter M) :=
  by rfl

/-- The $3 \times 3$ symmetric matrix of the circumrectangular hyperbola of $(A, B, C)$ passing
through $P_0$ in `EuclideanSpace ℝ (Fin 2)`, constructed from the pencil of circumrectangular
hyperbolas $x^2 - y^2 + 2 d_1 x + 2 e_1 y + f_1 = 0$ and $2 x y + 2 d_2 x + 2 e_2 y + f_2 = 0$. -/
noncomputable def circumRectHyperbolaMatrix
    (A B C P₀ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
  let q₁ (X : EuclideanSpace ℝ (Fin 2)) := X 0 ^ 2 - X 1 ^ 2
  let q₂ (X : EuclideanSpace ℝ (Fin 2)) := 2 * X 0 * X 1
  let d₁ := -((q₁ B - q₁ A) * (C 1 - A 1) - (q₁ C - q₁ A) * (B 1 - A 1)) / (2 * Δ)
  let e₁ := -((B 0 - A 0) * (q₁ C - q₁ A) - (C 0 - A 0) * (q₁ B - q₁ A)) / (2 * Δ)
  let f₁ := -(q₁ A + 2 * d₁ * A 0 + 2 * e₁ * A 1)
  let d₂ := -((q₂ B - q₂ A) * (C 1 - A 1) - (q₂ C - q₂ A) * (B 1 - A 1)) / (2 * Δ)
  let e₂ := -((B 0 - A 0) * (q₂ C - q₂ A) - (C 0 - A 0) * (q₂ B - q₂ A)) / (2 * Δ)
  let f₂ := -(q₂ A + 2 * d₂ * A 0 + 2 * e₂ * A 1)
  let val₁ := q₁ P₀ + 2 * d₁ * P₀ 0 + 2 * e₁ * P₀ 1 + f₁
  let val₂ := q₂ P₀ + 2 * d₂ * P₀ 0 + 2 * e₂ * P₀ 1 + f₂
  Matrix.of ![
    ![val₂, -val₁, val₂ * d₁ - val₁ * d₂],
    ![-val₁, -val₂, val₂ * e₁ - val₁ * e₂],
    ![val₂ * d₁ - val₁ * d₂, val₂ * e₁ - val₁ * e₂, val₂ * f₁ - val₁ * f₂]
  ]

/-- Definitional unfolding of `circumRectHyperbolaMatrix`. -/
theorem circumRectHyperbolaMatrix_def (A B C P₀ : EuclideanSpace ℝ (Fin 2)) :
    circumRectHyperbolaMatrix A B C P₀ =
      let Δ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
      let q₁ (X : EuclideanSpace ℝ (Fin 2)) := X 0 ^ 2 - X 1 ^ 2
      let q₂ (X : EuclideanSpace ℝ (Fin 2)) := 2 * X 0 * X 1
      let d₁ := -((q₁ B - q₁ A) * (C 1 - A 1) - (q₁ C - q₁ A) * (B 1 - A 1)) / (2 * Δ)
      let e₁ := -((B 0 - A 0) * (q₁ C - q₁ A) - (C 0 - A 0) * (q₁ B - q₁ A)) / (2 * Δ)
      let f₁ := -(q₁ A + 2 * d₁ * A 0 + 2 * e₁ * A 1)
      let d₂ := -((q₂ B - q₂ A) * (C 1 - A 1) - (q₂ C - q₂ A) * (B 1 - A 1)) / (2 * Δ)
      let e₂ := -((B 0 - A 0) * (q₂ C - q₂ A) - (C 0 - A 0) * (q₂ B - q₂ A)) / (2 * Δ)
      let f₂ := -(q₂ A + 2 * d₂ * A 0 + 2 * e₂ * A 1)
      let val₁ := q₁ P₀ + 2 * d₁ * P₀ 0 + 2 * e₁ * P₀ 1 + f₁
      let val₂ := q₂ P₀ + 2 * d₂ * P₀ 0 + 2 * e₂ * P₀ 1 + f₂
      Matrix.of ![
        ![val₂, -val₁, val₂ * d₁ - val₁ * d₂],
        ![-val₁, -val₂, val₂ * e₁ - val₁ * e₂],
        ![val₂ * d₁ - val₁ * d₂, val₂ * e₁ - val₁ * e₂, val₂ * f₁ - val₁ * f₂]
      ] :=
  by rfl

end RectangularHyperbolaDefs

section TriangleConstructions

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Bundle three affinely independent points $A, B, C$ into an `Affine.Triangle ℝ P`. -/
def mkTriangle {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) : Affine.Triangle ℝ P :=
  ⟨![A, B, C], h⟩

/-- Definitional unfolding of `mkTriangle`. -/
theorem mkTriangle_def {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    mkTriangle h = ⟨![A, B, C], h⟩ :=
  by rfl

/-- Zeroth vertex of `mkTriangle h` is `A`. -/
@[simp, grind =]
theorem mkTriangle_points_zero {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (mkTriangle h).points 0 = A :=
  by rfl

/-- First vertex of `mkTriangle h` is `B`. -/
@[simp, grind =]
theorem mkTriangle_points_one {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (mkTriangle h).points 1 = B :=
  by rfl

/-- Second vertex of `mkTriangle h` is `C`. -/
@[simp, grind =]
theorem mkTriangle_points_two {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (mkTriangle h).points 2 = C :=
  by rfl

/-- Orthocenter $H_A$ of triangle $B P C$. -/
noncomputable def subOrthocenterA {B C P₀ : P}
    (h : AffineIndependent ℝ ![B, P₀, C]) : P :=
  (mkTriangle h).orthocenter

/-- Definitional unfolding of `subOrthocenterA`. -/
theorem subOrthocenterA_def {B C P₀ : P} (h : AffineIndependent ℝ ![B, P₀, C]) :
    subOrthocenterA h = (mkTriangle h).orthocenter :=
  by rfl

/-- Orthocenter $H_B$ of triangle $C P A$. -/
noncomputable def subOrthocenterB {C A P₀ : P}
    (h : AffineIndependent ℝ ![C, P₀, A]) : P :=
  (mkTriangle h).orthocenter

/-- Definitional unfolding of `subOrthocenterB`. -/
theorem subOrthocenterB_def {C A P₀ : P} (h : AffineIndependent ℝ ![C, P₀, A]) :
    subOrthocenterB h = (mkTriangle h).orthocenter :=
  by rfl

/-- Orthocenter $H_C$ of triangle $P A B$. -/
noncomputable def subOrthocenterC {A B P₀ : P}
    (h : AffineIndependent ℝ ![P₀, A, B]) : P :=
  (mkTriangle h).orthocenter

/-- Definitional unfolding of `subOrthocenterC`. -/
theorem subOrthocenterC_def {A B P₀ : P} (h : AffineIndependent ℝ ![P₀, A, B]) :
    subOrthocenterC h = (mkTriangle h).orthocenter :=
  by rfl

/-- The triangle $\triangle_A = A H_B H_C$. -/
def orthocenterTriangleA {A H_B H_C : P}
    (h : AffineIndependent ℝ ![A, H_B, H_C]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `orthocenterTriangleA`. -/
theorem orthocenterTriangleA_def {A H_B H_C : P}
    (h : AffineIndependent ℝ ![A, H_B, H_C]) :
    orthocenterTriangleA h = mkTriangle h :=
  by rfl

/-- The triangle $\triangle_B = B H_C H_A$. -/
def orthocenterTriangleB {B H_C H_A : P}
    (h : AffineIndependent ℝ ![B, H_C, H_A]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `orthocenterTriangleB`. -/
theorem orthocenterTriangleB_def {B H_C H_A : P}
    (h : AffineIndependent ℝ ![B, H_C, H_A]) :
    orthocenterTriangleB h = mkTriangle h :=
  by rfl

/-- The triangle $\triangle_C = C H_A H_B$. -/
def orthocenterTriangleC {C H_A H_B : P}
    (h : AffineIndependent ℝ ![C, H_A, H_B]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `orthocenterTriangleC`. -/
theorem orthocenterTriangleC_def {C H_A H_B : P}
    (h : AffineIndependent ℝ ![C, H_A, H_B]) :
    orthocenterTriangleC h = mkTriangle h :=
  by rfl

/-- The Nagel point $N_a$ of a Euclidean triangle $T = A B C$, with homogeneous barycentric
coordinates $(b + c - a : c + a - b : a + b - c)$. -/
noncomputable def nagelPoint (T : Affine.Triangle ℝ P) : P :=
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let a := dist B C
  let b := dist C A
  let c := dist A B
  baryPoint A B C (b + c - a) (c + a - b) (a + b - c)

/-- Definitional unfolding of `nagelPoint`. -/
theorem nagelPoint_def (T : Affine.Triangle ℝ P) :
    nagelPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (dist (T.points 2) (T.points 0) + dist (T.points 0) (T.points 1) -
          dist (T.points 1) (T.points 2))
        (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) -
          dist (T.points 2) (T.points 0))
        (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) -
          dist (T.points 0) (T.points 1)) :=
  by rfl

/-- The Feuerbach point $F_e$ of a Euclidean triangle $T = A B C$ (tangency point of the
incircle and nine-point circle for non-equilateral $T$), with homogeneous barycentric
coordinates $((b - c)^2 (b + c - a) : (c - a)^2 (c + a - b) : (a - b)^2 (a + b - c))$. -/
noncomputable def feuerbachPoint (T : Affine.Triangle ℝ P) : P :=
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let a := dist B C
  let b := dist C A
  let c := dist A B
  baryPoint A B C
    ((b - c) ^ 2 * (b + c - a))
    ((c - a) ^ 2 * (c + a - b))
    ((a - b) ^ 2 * (a + b - c))

/-- Definitional unfolding of `feuerbachPoint`. -/
theorem feuerbachPoint_def (T : Affine.Triangle ℝ P) :
    feuerbachPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        ((dist (T.points 2) (T.points 0) - dist (T.points 0) (T.points 1)) ^ 2 *
          (dist (T.points 2) (T.points 0) + dist (T.points 0) (T.points 1) -
            dist (T.points 1) (T.points 2)))
        ((dist (T.points 0) (T.points 1) - dist (T.points 1) (T.points 2)) ^ 2 *
          (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) -
            dist (T.points 2) (T.points 0)))
        ((dist (T.points 1) (T.points 2) - dist (T.points 2) (T.points 0)) ^ 2 *
          (dist (T.points 1) (T.points 2) + dist (T.points 2) (T.points 0) -
            dist (T.points 0) (T.points 1))) :=
  by rfl

/-- The Euler reflection point $X(110)$ of a Euclidean triangle $T = A B C$ (concurrency point of
the reflections of the Euler line about the three sidelines when $T$ is non-equilateral),
given by homogeneous barycentric coordinates
$(a^2 (c^2 - a^2)(a^2 - b^2) : b^2 (a^2 - b^2)(b^2 - c^2) : c^2 (b^2 - c^2)(c^2 - a^2))$. -/
noncomputable def eulerReflectionPoint (T : Affine.Triangle ℝ P) : P :=
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let a2 := dist B C ^ 2
  let b2 := dist C A ^ 2
  let c2 := dist A B ^ 2
  baryPoint A B C
    (a2 * (c2 - a2) * (a2 - b2))
    (b2 * (a2 - b2) * (b2 - c2))
    (c2 * (b2 - c2) * (c2 - a2))

/-- Definitional unfolding of `eulerReflectionPoint`. -/
theorem eulerReflectionPoint_def (T : Affine.Triangle ℝ P) :
    eulerReflectionPoint T =
      baryPoint (T.points 0) (T.points 1) (T.points 2)
        (dist (T.points 1) (T.points 2) ^ 2 *
          (dist (T.points 0) (T.points 1) ^ 2 - dist (T.points 1) (T.points 2) ^ 2) *
          (dist (T.points 1) (T.points 2) ^ 2 - dist (T.points 2) (T.points 0) ^ 2))
        (dist (T.points 2) (T.points 0) ^ 2 *
          (dist (T.points 1) (T.points 2) ^ 2 - dist (T.points 2) (T.points 0) ^ 2) *
          (dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 0) (T.points 1) ^ 2))
        (dist (T.points 0) (T.points 1) ^ 2 *
          (dist (T.points 2) (T.points 0) ^ 2 - dist (T.points 0) (T.points 1) ^ 2) *
          (dist (T.points 0) (T.points 1) ^ 2 - dist (T.points 1) (T.points 2) ^ 2)) :=
  by rfl

/-- Sub-triangle $\triangle_a = H_A B C$ where $H_A$ is the orthocenter of $B I C$. -/
def fuhrmannSubTriangleA {H_A B C : P}
    (h : AffineIndependent ℝ ![H_A, B, C]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `fuhrmannSubTriangleA`. -/
theorem fuhrmannSubTriangleA_def {H_A B C : P}
    (h : AffineIndependent ℝ ![H_A, B, C]) :
    fuhrmannSubTriangleA h = mkTriangle h :=
  by rfl

/-- Sub-triangle $\triangle_b = H_B C A$ where $H_B$ is the orthocenter of $C I A$. -/
def fuhrmannSubTriangleB {H_B C A : P}
    (h : AffineIndependent ℝ ![H_B, C, A]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `fuhrmannSubTriangleB`. -/
theorem fuhrmannSubTriangleB_def {H_B C A : P}
    (h : AffineIndependent ℝ ![H_B, C, A]) :
    fuhrmannSubTriangleB h = mkTriangle h :=
  by rfl

/-- Sub-triangle $\triangle_c = H_C B A$ where $H_C$ is the orthocenter of $I A B$. -/
def fuhrmannSubTriangleC {H_C B A : P}
    (h : AffineIndependent ℝ ![H_C, B, A]) : Affine.Triangle ℝ P :=
  mkTriangle h

/-- Definitional unfolding of `fuhrmannSubTriangleC`. -/
theorem fuhrmannSubTriangleC_def {H_C B A : P}
    (h : AffineIndependent ℝ ![H_C, B, A]) :
    fuhrmannSubTriangleC h = mkTriangle h :=
  by rfl

/-- **Definition 4.1**: The Fuhrmann triangle $\triangle_f = O_a O_b O_c$
formed by the circumcenters $O_a, O_b, O_c$ of $\triangle_a, \triangle_b, \triangle_c$. -/
noncomputable def fuhrmannTriangle
    {H_A H_B H_C A B C : P}
    (ha : AffineIndependent ℝ ![H_A, B, C])
    (hb : AffineIndependent ℝ ![H_B, C, A])
    (hc : AffineIndependent ℝ ![H_C, B, A])
    (hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]) :
    Affine.Triangle ℝ P :=
  mkTriangle hf

/-- Definitional unfolding of `fuhrmannTriangle`. -/
theorem fuhrmannTriangle_def
    {H_A H_B H_C A B C : P}
    (ha : AffineIndependent ℝ ![H_A, B, C])
    (hb : AffineIndependent ℝ ![H_B, C, A])
    (hc : AffineIndependent ℝ ![H_C, B, A])
    (hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]) :
    fuhrmannTriangle ha hb hc hf = mkTriangle hf :=
  by rfl

/-- **Definition 4.1**: The Fuhrmann circle $\Omega_f$, defined as the
circumcircle of the Fuhrmann triangle $\triangle_f$. -/
noncomputable def fuhrmannCircle
    {H_A H_B H_C A B C : P}
    (ha : AffineIndependent ℝ ![H_A, B, C])
    (hb : AffineIndependent ℝ ![H_B, C, A])
    (hc : AffineIndependent ℝ ![H_C, B, A])
    (hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]) :
    Sphere P :=
  (fuhrmannTriangle ha hb hc hf).circumsphere

/-- Definitional unfolding of `fuhrmannCircle`. -/
theorem fuhrmannCircle_def
    {H_A H_B H_C A B C : P}
    (ha : AffineIndependent ℝ ![H_A, B, C])
    (hb : AffineIndependent ℝ ![H_B, C, A])
    (hc : AffineIndependent ℝ ![H_C, B, A])
    (hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]) :
    fuhrmannCircle ha hb hc hf = (fuhrmannTriangle ha hb hc hf).circumsphere :=
  by rfl

/-- **Definition 5.1**: The Anti-Fuhrmann triangle $\triangle_r = O_A O_B O_C$ formed by the
circumcenters $O_A, O_B, O_C$ of $\triangle_A, \triangle_B, \triangle_C$. -/
noncomputable def antiFuhrmannTriangle
    {H_A H_B H_C A B C : P}
    (hA : AffineIndependent ℝ ![A, H_B, H_C])
    (hB : AffineIndependent ℝ ![B, H_C, H_A])
    (hC : AffineIndependent ℝ ![C, H_A, H_B])
    (hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]) :
    Affine.Triangle ℝ P :=
  mkTriangle hr

/-- Definitional unfolding of `antiFuhrmannTriangle`. -/
theorem antiFuhrmannTriangle_def
    {H_A H_B H_C A B C : P}
    (hA : AffineIndependent ℝ ![A, H_B, H_C])
    (hB : AffineIndependent ℝ ![B, H_C, H_A])
    (hC : AffineIndependent ℝ ![C, H_A, H_B])
    (hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]) :
    antiFuhrmannTriangle hA hB hC hr = mkTriangle hr :=
  by rfl

/-- **Definition 5.1**: The Anti-Fuhrmann circle $\Omega_r$, defined as the circumcircle of the
Anti-Fuhrmann triangle $\triangle_r$. -/
noncomputable def antiFuhrmannCircle
    {H_A H_B H_C A B C : P}
    (hA : AffineIndependent ℝ ![A, H_B, H_C])
    (hB : AffineIndependent ℝ ![B, H_C, H_A])
    (hC : AffineIndependent ℝ ![C, H_A, H_B])
    (hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]) :
    Sphere P :=
  (antiFuhrmannTriangle hA hB hC hr).circumsphere

/-- Definitional unfolding of `antiFuhrmannCircle`. -/
theorem antiFuhrmannCircle_def
    {H_A H_B H_C A B C : P}
    (hA : AffineIndependent ℝ ![A, H_B, H_C])
    (hB : AffineIndependent ℝ ![B, H_C, H_A])
    (hC : AffineIndependent ℝ ![C, H_A, H_B])
    (hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]) :
    antiFuhrmannCircle hA hB hC hr = (antiFuhrmannTriangle hA hB hC hr).circumsphere :=
  by rfl

end TriangleConstructions

end Papers.arxiv_2312_02024
