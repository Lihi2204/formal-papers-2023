module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolygonDiagonal
public import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for the Photography Method and Pentagon Equation (`arXiv:2305.11945`)

Shared lightweight definitions and data structures used across the formalization modules of
Manturov and Wan, *The photography method: solving pentagon equation* (`arXiv:2305.11945`).
-/

@[expose] public section

/-- A triangulation of a convex `m`-gon represented as a pairwise non-crossing set of `m - 3`
internal diagonals. -/
@[ext]
structure PolygonTriangulation (m : ℕ) where
  /-- The finite set of internal diagonals of the triangulation. -/
  diagonals : Finset (PolygonDiagonal m)
  /-- The diagonals form an `(m - 3)`-clique in `polygonDiagonalGraph m`. -/
  isNClique : (polygonDiagonalGraph m).IsNClique (m - 3) diagonals

namespace PolygonTriangulation

/-- Every triangulation of a convex `m`-gon has `m - 3` internal diagonals. -/
theorem card_diagonals {m : ℕ} (T : PolygonTriangulation m) :
    T.diagonals.card = m - 3 :=
  T.isNClique.2

/-- Any two diagonals in a triangulation are non-crossing. -/
theorem not_crosses_of_mem {m : ℕ} (T : PolygonTriangulation m)
    {d₁ d₂ : PolygonDiagonal m} (h₁ : d₁ ∈ T.diagonals) (h₂ : d₂ ∈ T.diagonals) :
    ¬ d₁.Crosses d₂ := by
  by_cases hne : d₁ = d₂
  · subst hne
    exact PolygonDiagonal.not_crosses_self d₁
  · exact (T.isNClique.1 h₁ h₂ hne).2

end PolygonTriangulation

end

namespace Papers.arxiv_2305_11945

@[expose] public section

/-- The Ptolemy transformation `(a * c + b * d) / x` computing the opposite diagonal label
of a quadrilateral with cyclic edge labels `(a, b, c, d)` and initial diagonal label `x`
(`\eqref{eq:Ptolemy}`). -/
def ptolemyTransform {K : Type*} [Field K] (a b c d x : K) : K :=
  (a * c + b * d) / x

/-- Unfolding lemma for `ptolemyTransform`. -/
@[simp, grind =]
theorem ptolemyTransform_def {K : Type*} [Field K] (a b c d x : K) :
    ptolemyTransform a b c d x = (a * c + b * d) / x :=
  rfl

/-- Step 1 of the pentagon flip sequence: keep `A₁ A₃` (`x`) and flip `A₁ A₄` (`y`) inside
`A₁ A₃ A₄ A₅` to `A₃ A₅` (`f(x, c, d, e, y)`). -/
def pentagonStep1 {K : Type*} [Field K] (_a _b c d e x y : K) : K × K :=
  (x, ptolemyTransform x c d e y)

@[simp, grind =]
theorem pentagonStep1_def {K : Type*} [Field K] (a b c d e x y : K) :
    pentagonStep1 a b c d e x y = (x, ptolemyTransform x c d e y) := rfl

/-- Step 2 of the pentagon flip sequence: keep `A₃ A₅` (`z`) and flip `A₁ A₃` (`x`) inside
`A₁ A₂ A₃ A₅` to `A₂ A₅` (`f(a, b, z, e, x)`). -/
def pentagonStep2 {K : Type*} [Field K] (a b _c _d e x z : K) : K × K :=
  (ptolemyTransform a b z e x, z)

@[simp, grind =]
theorem pentagonStep2_def {K : Type*} [Field K] (a b c d e x z : K) :
    pentagonStep2 a b c d e x z = (ptolemyTransform a b z e x, z) := rfl

/-- Step 3 of the pentagon flip sequence: keep `A₂ A₅` (`w`) and flip `A₃ A₅` (`z`) inside
`A₂ A₃ A₄ A₅` to `A₂ A₄` (`f(b, c, d, w, z)`). -/
def pentagonStep3 {K : Type*} [Field K] (_a b c d _e w z : K) : K × K :=
  (w, ptolemyTransform b c d w z)

@[simp, grind =]
theorem pentagonStep3_def {K : Type*} [Field K] (a b c d e w z : K) :
    pentagonStep3 a b c d e w z = (w, ptolemyTransform b c d w z) := rfl

/-- Step 4 of the pentagon flip sequence: keep `A₂ A₄` (`u`) and flip `A₂ A₅` (`w`) inside
`A₁ A₂ A₄ A₅` to `A₁ A₄` (`f(a, u, d, e, w)`). -/
def pentagonStep4 {K : Type*} [Field K] (a _b _c d e w u : K) : K × K :=
  (ptolemyTransform a u d e w, u)

@[simp, grind =]
theorem pentagonStep4_def {K : Type*} [Field K] (a b c d e w u : K) :
    pentagonStep4 a b c d e w u = (ptolemyTransform a u d e w, u) := rfl

/-- Step 5 of the pentagon flip sequence: keep `A₁ A₄` (`v`) and flip `A₂ A₄` (`u`) inside
`A₁ A₂ A₃ A₄` to `A₁ A₃` (`f(a, b, c, v, u)`). -/
def pentagonStep5 {K : Type*} [Field K] (a b c _d _e v u : K) : K × K :=
  (ptolemyTransform a b c v u, v)

@[simp, grind =]
theorem pentagonStep5_def {K : Type*} [Field K] (a b c d e v u : K) :
    pentagonStep5 a b c d e v u = (ptolemyTransform a b c v u, v) := rfl

/-- Composition of the five diagonal flips on a labeled pentagon with boundary edge labels
`(a, b, c, d, e)` and initial diagonal labels `(x, y)`. -/
def pentagonFiveFlips {K : Type*} [Field K] (a b c d e x y : K) : K × K :=
  let p1 := pentagonStep1 a b c d e x y
  let p2 := pentagonStep2 a b c d e p1.1 p1.2
  let p3 := pentagonStep3 a b c d e p2.1 p2.2
  let p4 := pentagonStep4 a b c d e p3.1 p3.2
  pentagonStep5 a b c d e p4.1 p4.2

theorem pentagonFiveFlips_def {K : Type*} [Field K] (a b c d e x y : K) :
    pentagonFiveFlips a b c d e x y =
      let p1 := pentagonStep1 a b c d e x y
      let p2 := pentagonStep2 a b c d e p1.1 p1.2
      let p3 := pentagonStep3 a b c d e p2.1 p2.2
      let p4 := pentagonStep4 a b c d e p3.1 p3.2
      pentagonStep5 a b c d e p4.1 p4.2 := rfl

/-- Canonical ideal boundary $\partial \mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$ via
`TopologicalSpace.OnePoint ℝ`. -/
abbrev IdealBoundary : Type := OnePoint ℝ

/-- A horocycle in the upper half-plane $\mathbb{H}^2$, centered at `center : OnePoint ℝ`
($\infty$ or $r \in \mathbb{R}$) with Euclidean height or diameter `param > 0`. -/
@[ext]
structure Horocycle where
  /-- Ideal center of the horocycle in $\partial \mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$. -/
  center : IdealBoundary
  /-- Euclidean height (when centered at $\infty$) or Euclidean diameter (when centered at
  $r \in \mathbb{R}$). -/
  param : ℝ
  /-- Positivity of the height or Euclidean diameter parameter. -/
  param_pos : 0 < param

/-- Membership of a point $z \in \mathbb{H}^2$ in a horocycle `h`. -/
def memHorocycle (h : Horocycle) (z : UpperHalfPlane) : Prop :=
  match h.center with
  | OnePoint.infty => z.im = h.param
  | OnePoint.some r => Complex.normSq ((z : ℂ) - r) = h.param * z.im

/-- Unfolding lemma for `memHorocycle`. -/
theorem memHorocycle_def (h : Horocycle) (z : UpperHalfPlane) :
    memHorocycle h z ↔
      match h.center with
      | OnePoint.infty => z.im = h.param
      | OnePoint.some r => Complex.normSq ((z : ℂ) - r) = h.param * z.im :=
  Iff.rfl

/-- Membership in a horocycle centered at `∞`. -/
@[simp]
theorem memHorocycle_infty (p : ℝ) (hp : 0 < p) (z : UpperHalfPlane) :
    memHorocycle ⟨OnePoint.infty, p, hp⟩ z ↔ z.im = p :=
  Iff.rfl

/-- Membership in a horocycle centered at a finite real boundary point `r : ℝ`. -/
@[simp]
theorem memHorocycle_coe (r p : ℝ) (hp : 0 < p) (z : UpperHalfPlane) :
    memHorocycle ⟨(r : IdealBoundary), p, hp⟩ z ↔
      Complex.normSq ((z : ℂ) - r) = p * z.im :=
  Iff.rfl

/-- An unordered chord (boundary edge or internal diagonal) between two distinct vertices of a
convex `m`-gon with vertex set `Fin m`. -/
abbrev PolygonChord (m : ℕ) : Type :=
  { e : Sym2 (Fin m) // ¬ e.IsDiag }

/-- A canonical `PolygonTriangulation m` together with a `K`-valued label assigned to each
chord (boundary edge or internal diagonal). -/
@[ext]
structure LabelledTriangulation (m : ℕ) (K : Type*) where
  /-- The underlying canonical triangulation of the convex `m`-gon. -/
  triangulation : PolygonTriangulation m
  /-- The label assigned to each chord of the `m`-gon. -/
  label : PolygonChord m → K

/-- General $2 \times 2$ area-splitting flip matrix with column sums equal to $1$
(`\eqref{eq:matrix}` generalized): maps pre-flip areas $(A+C, B+D)^T$ to post-flip areas
$(A+B, C+D)^T$. -/
def areaFlipMatrix {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => 1 - a
    | 1, 1 => 1 - b

/-- Entry $(0, 0)$ of `areaFlipMatrix a b`. -/
@[simp]
theorem areaFlipMatrix_zero_zero {K : Type*} [Field K] (a b : K) :
    areaFlipMatrix a b 0 0 = a := rfl

/-- Entry $(0, 1)$ of `areaFlipMatrix a b`. -/
@[simp]
theorem areaFlipMatrix_zero_one {K : Type*} [Field K] (a b : K) :
    areaFlipMatrix a b 0 1 = b := rfl

/-- Entry $(1, 0)$ of `areaFlipMatrix a b`. -/
@[simp]
theorem areaFlipMatrix_one_zero {K : Type*} [Field K] (a b : K) :
    areaFlipMatrix a b 1 0 = 1 - a := rfl

/-- Entry $(1, 1)$ of `areaFlipMatrix a b`. -/
@[simp]
theorem areaFlipMatrix_one_one {K : Type*} [Field K] (a b : K) :
    areaFlipMatrix a b 1 1 = 1 - b := rfl

/-- Korepanov's vertex-parameterized $2 \times 2$ flip matrix (`\eqref{eq:matrix}`) for
quadrilateral `(1, 2, 3, 4)` with vertex parameters `z1, z2, z3, z4 : K`. -/
def korepanovMatrix {K : Type*} [Field K] (z1 z2 z3 z4 : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (z3 - z2) / (z4 - z2)
    | 0, 1 => (z1 - z2) / (z4 - z2)
    | 1, 0 => (z3 - z4) / (z2 - z4)
    | 1, 1 => (z1 - z4) / (z2 - z4)

/-- Entry $(0, 0)$ of `korepanovMatrix z1 z2 z3 z4`. -/
@[simp]
theorem korepanovMatrix_zero_zero {K : Type*} [Field K] (z1 z2 z3 z4 : K) :
    korepanovMatrix z1 z2 z3 z4 0 0 = (z3 - z2) / (z4 - z2) := rfl

/-- Entry $(0, 1)$ of `korepanovMatrix z1 z2 z3 z4`. -/
@[simp]
theorem korepanovMatrix_zero_one {K : Type*} [Field K] (z1 z2 z3 z4 : K) :
    korepanovMatrix z1 z2 z3 z4 0 1 = (z1 - z2) / (z4 - z2) := rfl

/-- Entry $(1, 0)$ of `korepanovMatrix z1 z2 z3 z4`. -/
@[simp]
theorem korepanovMatrix_one_zero {K : Type*} [Field K] (z1 z2 z3 z4 : K) :
    korepanovMatrix z1 z2 z3 z4 1 0 = (z3 - z4) / (z2 - z4) := rfl

/-- Entry $(1, 1)$ of `korepanovMatrix z1 z2 z3 z4`. -/
@[simp]
theorem korepanovMatrix_one_one {K : Type*} [Field K] (z1 z2 z3 z4 : K) :
    korepanovMatrix z1 z2 z3 z4 1 1 = (z1 - z4) / (z2 - z4) := rfl

/-- Edge index of the standard triangulated $n$-punctured bigon with boundary vertices $N, S$
and $n$ interior punctures $p_0, \dots, p_{n-1}$: `e 0 ... e n` are the $n+1$ vertical chords
between $N$ and $S$, `u 0 ... u (n-1)` are the $n$ upper radial chords $(N, p_k)$, and
`v 0 ... v (n-1)` are the $n$ lower radial chords $(p_k, S)$. -/
inductive BigonEdge (n : ℕ) : Type
  | e (k : Fin (n + 1))
  | u (k : Fin n)
  | v (k : Fin n)
  deriving DecidableEq

end

end Papers.arxiv_2305_11945
