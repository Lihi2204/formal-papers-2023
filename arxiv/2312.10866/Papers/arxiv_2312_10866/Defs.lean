module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Less than
   Equable Triangles on the Eisenstein lattice", arXiv:2312.10866,
   https://arxiv.org/abs/2312.10866. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Quadrilateral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Euclidean.Volume.Def

import PaperLib.Geometry.Polygon.OrientedArea
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Euclidean Triangles, Perimeter-Dominance, and the Eisenstein Lattice

Foundational Euclidean-triangle and lattice definitions and identities under standard Lean axioms
for Christian Aebi and Grant Cairns, *Less than Equable Triangles on the Eisenstein lattice*
(`arXiv:2312.10866`):

* **Perimeter, semiperimeter, and Heron's formula in arbitrary Euclidean spaces**:
  `trianglePerimeter` and `triangleSemiperimeter` on `Affine.Triangle ℝ P` via `T.toPolygon`,
  invariance under `Affine.Simplex.reindex` and `AffineIsometry`, dimension-free Heron area
  identities (`sixteen_mul_volume_sq_eq`, `volume_sq_eq_heron`, `volume_eq_sqrt_heron`), and the
  converse construction of planar triangles in `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
* **Relabelling-invariant side lengths, perimeter-dominance, equability, Heron, and
  Eisenstein--Heron triangles**: `HasSideLengths`, `IsPerimeterDominant`, `IsEquable`,
  `IsHeronTriangle`, and `IsEisensteinHeronTriangle`, together with the integer Heron equation
  $n^2 = 3(a + b + c)(-a + b + c)(a - b + c)(a + b - c)$ and perimeter-dominance criterion
  $n < 4(a + b + c)$.
* **The Eisenstein lattice and integer lattice in $\mathbb{C}$**: `eisensteinOmega`,
  `eisensteinLattice`, `eisensteinCoord` with quadratic norm-form distance
  $(a_1 - a_2)^2 - (a_1 - a_2)(b_1 - b_2) + (b_1 - b_2)^2$ and multiplicative closure,
  `HasEisensteinVertices`, `integerLatticeComplex`, `HasIntegerVertices` (with half-integrality of
  area and disjointness from `IsEisensteinHeronTriangle`), and concrete planar triangle witnesses.

## Main declarations

* `Papers.arxiv_2312_10866.trianglePerimeter`, `Papers.arxiv_2312_10866.triangleSemiperimeter`,
  `Papers.arxiv_2312_10866.volume_sq_eq_heron`, `Papers.arxiv_2312_10866.volume_eq_sqrt_heron`,
  `Papers.arxiv_2312_10866.exists_planarTriangle_of_sides`,
  `Papers.arxiv_2312_10866.exists_euclideanPlaneTriangle_of_sides`.
* `Papers.arxiv_2312_10866.HasSideLengths`, `Papers.arxiv_2312_10866.IsPerimeterDominant`,
  `Papers.arxiv_2312_10866.IsEquable`, `Papers.arxiv_2312_10866.IsHeronTriangle`,
  `Papers.arxiv_2312_10866.IsEisensteinHeronTriangle`,
  `Papers.arxiv_2312_10866.eisensteinHeron_area_sq_eq`.
* `Papers.arxiv_2312_10866.eisensteinOmega`, `Papers.arxiv_2312_10866.eisensteinLattice`,
  `Papers.arxiv_2312_10866.eisensteinCoord`, `Papers.arxiv_2312_10866.HasEisensteinVertices`,
  `Papers.arxiv_2312_10866.integerLatticeComplex`,
  `Papers.arxiv_2312_10866.HasIntegerVertices`.

## Source correspondence

* `main.tex` (`arXiv:2312.10866`):
  - Section 1 (lines 51--56): `IsPerimeterDominant`, `IsHeronTriangle`, `IsEisensteinHeronTriangle`.
  - Section 2, Proof of the Main Theorem and Equation `(1)` (`\label{E:heron}`, lines 71--86):
    `volume_eq_sqrt_heron`, `volume_sq_eq_heron_of_sides`, `volume_eq_sqrt_heron_of_sides`,
    `HasSideLengths`, `eisensteinHeron_area_sq_eq`, `isPerimeterDominant_iff_lt_four_mul_sum`,
    `isPerimeterDominant_iff_sq_lt_sixteen_mul_sq`.
  - Section 3, *The Eisenstein Lattice* (lines 241--246) and Figure 1:
    `eisensteinOmega`, `eisensteinLattice`, `eisensteinCoord`, `HasEisensteinVertices`,
    `integerLatticeComplex`, `HasIntegerVertices`, `IsEquable`,
    `HasIntegerVertices.exists_two_mul_volume_eq_nat`,
    `IsEisensteinHeronTriangle.not_hasIntegerVertices`, `unitEisensteinTriangle`,
    `sqrtThreeEisensteinTriangle`, `equableEisensteinTriangle`, `threeFourFiveTriangle`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry

namespace Papers.arxiv_2312_10866

/-! ### Section 1: Perimeter, Semiperimeter, and Heron's Formula in Arbitrary Euclidean Space -/

section EuclideanTriangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- The metric perimeter of a Euclidean triangle `T : Affine.Triangle ℝ P` via `T.toPolygon`. -/
noncomputable def trianglePerimeter (T : Affine.Triangle ℝ P) : ℝ := T.toPolygon.perimeter

/-- Definitional unfolding of `trianglePerimeter`. -/
theorem trianglePerimeter_def (T : Affine.Triangle ℝ P) :
    trianglePerimeter T = T.toPolygon.perimeter := by rfl

/-- Explicit three-edge sum expansion of `trianglePerimeter T`. -/
@[grind =] theorem trianglePerimeter_eq_add (T : Affine.Triangle ℝ P) :
    trianglePerimeter T = dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
      dist (T.points 2) (T.points 0) := by
  rw [trianglePerimeter_def, Polygon.perimeter_def, Fin.sum_univ_three]
  simp only [Polygon.edgeLength_def, finRotate_apply, Fin.reduceAdd]; rfl

private lemma dist_points_pos_of_ne (T : Affine.Triangle ℝ P) {i j : Fin 3} (hij : i ≠ j) :
    0 < dist (T.points i) (T.points j) := dist_pos.mpr (T.independent.injective.ne hij)

/-- Every Euclidean triangle has strictly positive perimeter. -/
theorem trianglePerimeter_pos (T : Affine.Triangle ℝ P) : 0 < trianglePerimeter T := by
  rw [trianglePerimeter_eq_add]
  linarith [dist_points_pos_of_ne T (by decide : (0 : Fin 3) ≠ 1),
    @dist_nonneg _ _ (T.points 1) (T.points 2), @dist_nonneg _ _ (T.points 2) (T.points 0)]

/-- Reindexing the vertices of a Euclidean triangle preserves its perimeter. -/
@[simp, grind =] theorem trianglePerimeter_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    trianglePerimeter (T.reindex e) = trianglePerimeter T := by
  rw [trianglePerimeter_eq_add, trianglePerimeter_eq_add]
  simp only [Affine.Simplex.reindex_points, Function.comp_apply]
  have h01 : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have h02 : e.symm 0 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  have h12 : e.symm 1 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  revert h01 h02 h12; generalize e.symm 0 = i₀, e.symm 1 = i₁, e.symm 2 = i₂
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> intro h01 h02 h12 <;>
    first
    | contradiction
    | rfl
    | { dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        linarith [dist_comm (T.points 0) (T.points 1), dist_comm (T.points 1) (T.points 2),
          dist_comm (T.points 2) (T.points 0)] }

/-- Mapping a Euclidean triangle by an affine isometry preserves its perimeter. -/
@[simp, grind =] theorem trianglePerimeter_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    trianglePerimeter (T.map f.toAffineMap f.injective) = trianglePerimeter T := by
  rw [trianglePerimeter_eq_add, trianglePerimeter_eq_add]; simp [f.isometry.dist_eq]

/-- The semiperimeter of a Euclidean triangle `T : Affine.Triangle ℝ P` via `T.toPolygon`. -/
noncomputable def triangleSemiperimeter (T : Affine.Triangle ℝ P) : ℝ := T.toPolygon.semiperimeter

/-- Definitional unfolding of `triangleSemiperimeter`. -/
theorem triangleSemiperimeter_def (T : Affine.Triangle ℝ P) :
    triangleSemiperimeter T = T.toPolygon.semiperimeter := by rfl

/-- The semiperimeter of a Euclidean triangle equals half of its perimeter. -/
theorem triangleSemiperimeter_eq_half_perimeter (T : Affine.Triangle ℝ P) :
    triangleSemiperimeter T = trianglePerimeter T / 2 := by
  rw [triangleSemiperimeter_def, Polygon.semiperimeter_def, trianglePerimeter_def]; ring

/-- Explicit formula for `triangleSemiperimeter T` in terms of the three vertex distances. -/
theorem triangleSemiperimeter_eq_add (T : Affine.Triangle ℝ P) :
    triangleSemiperimeter T = (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
      dist (T.points 2) (T.points 0)) / 2 := by
  rw [triangleSemiperimeter_eq_half_perimeter, trianglePerimeter_eq_add]

/-- Twice the semiperimeter of a Euclidean triangle equals its perimeter. -/
@[simp, grind =] theorem two_mul_triangleSemiperimeter (T : Affine.Triangle ℝ P) :
    2 * triangleSemiperimeter T = trianglePerimeter T := by
  rw [triangleSemiperimeter_eq_half_perimeter]; ring

/-- Every Euclidean triangle has strictly positive semiperimeter. -/
theorem triangleSemiperimeter_pos (T : Affine.Triangle ℝ P) : 0 < triangleSemiperimeter T := by
  rw [triangleSemiperimeter_eq_half_perimeter]; linarith [trianglePerimeter_pos T]

/-- Reindexing the vertices of a Euclidean triangle preserves its semiperimeter. -/
@[simp, grind =] theorem triangleSemiperimeter_reindex (T : Affine.Triangle ℝ P)
    (e : Fin 3 ≃ Fin 3) : triangleSemiperimeter (T.reindex e) = triangleSemiperimeter T := by
  simp [triangleSemiperimeter_eq_half_perimeter]

/-- Mapping a Euclidean triangle by an affine isometry preserves its semiperimeter. -/
@[simp, grind =] theorem triangleSemiperimeter_map (T : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    triangleSemiperimeter (T.map f.toAffineMap f.injective) = triangleSemiperimeter T := by
  simp [triangleSemiperimeter_eq_half_perimeter]

/-- **Expanded Heron identity** in an arbitrary real inner product space: sixteen times the squared
area of a Euclidean triangle equals $(a + b + c)(-a + b + c)(a - b + c)(a + b - c)$. -/
theorem sixteen_mul_volume_sq_eq (T : Affine.Triangle ℝ P) :
    16 * T.volume ^ 2 =
      (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
          dist (T.points 2) (T.points 0)) *
        (-dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
          dist (T.points 2) (T.points 0)) *
        (dist (T.points 0) (T.points 1) - dist (T.points 1) (T.points 2) +
          dist (T.points 2) (T.points 0)) *
        (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) -
          dist (T.points 2) (T.points 0)) := by
  set a := dist (T.points 0) (T.points 1); set b := dist (T.points 1) (T.points 2)
  set c := dist (T.points 2) (T.points 0); set θ := ∠ (T.points 0) (T.points 1) (T.points 2)
  have hvol : T.volume = 2⁻¹ * a * b * Real.sin θ :=
    T.volume_eq_mul_sin (by decide) (by decide) (by decide)
  have hcos_raw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.points 0) (T.points 1) (T.points 2)
  have hcos : 2 * a * b * Real.cos θ = a ^ 2 + b ^ 2 - c ^ 2 := by
    rw [dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)] at hcos_raw
    change c * c = a * a + b * b - 2 * a * b * Real.cos θ at hcos_raw; linarith
  rw [hvol]
  linear_combination 4 * a ^ 2 * b ^ 2 * Real.sin_sq_add_cos_sq θ -
    (2 * a * b * Real.cos θ + a ^ 2 + b ^ 2 - c ^ 2) * hcos

/-- **Heron's formula (squared form)** in an arbitrary real inner product space, without any
dimension restriction on `V`. -/
theorem volume_sq_eq_heron (T : Affine.Triangle ℝ P) :
    T.volume ^ 2 = triangleSemiperimeter T *
      (triangleSemiperimeter T - dist (T.points 0) (T.points 1)) *
      (triangleSemiperimeter T - dist (T.points 1) (T.points 2)) *
      (triangleSemiperimeter T - dist (T.points 2) (T.points 0)) := by
  rw [triangleSemiperimeter_eq_add]; linarith [sixteen_mul_volume_sq_eq T]

/-- **Heron's formula** in an arbitrary real inner product space: `T.volume` equals
$\sqrt{s(s - a)(s - b)(s - c)}$ where $s$ is `triangleSemiperimeter T`. -/
theorem volume_eq_sqrt_heron (T : Affine.Triangle ℝ P) :
    T.volume = Real.sqrt (triangleSemiperimeter T *
      (triangleSemiperimeter T - dist (T.points 0) (T.points 1)) *
      (triangleSemiperimeter T - dist (T.points 1) (T.points 2)) *
      (triangleSemiperimeter T - dist (T.points 2) (T.points 0))) := by
  rw [← volume_sq_eq_heron, Real.sqrt_sq T.volume_pos.le]

/-- Flexible squared Heron's formula for a triangle with permuted side lengths `x`, `y`, `z`. -/
theorem volume_sq_eq_heron_of_sides (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (h : ∃ σ : Equiv.Perm (Fin 3), dist (T.points (σ 0)) (T.points (σ 1)) = x ∧
      dist (T.points (σ 1)) (T.points (σ 2)) = y ∧ dist (T.points (σ 2)) (T.points (σ 0)) = z) :
    T.volume ^ 2 = ((x + y + z) / 2) * (((x + y + z) / 2) - x) *
      (((x + y + z) / 2) - y) * (((x + y + z) / 2) - z) := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  let T' := T.reindex σ.symm
  rw [← T.volume_reindex σ.symm, volume_sq_eq_heron, triangleSemiperimeter_eq_add]
  have h01 : dist (T'.points 0) (T'.points 1) = x := by simpa [T'] using hx
  have h12 : dist (T'.points 1) (T'.points 2) = y := by simpa [T'] using hy
  have h20 : dist (T'.points 2) (T'.points 0) = z := by simpa [T'] using hz
  rw [h01, h12, h20]

/-- Flexible square-root Heron's formula for a triangle with permuted side lengths `x`, `y`, `z`. -/
theorem volume_eq_sqrt_heron_of_sides (T : Affine.Triangle ℝ P) {x y z : ℝ}
    (h : ∃ σ : Equiv.Perm (Fin 3), dist (T.points (σ 0)) (T.points (σ 1)) = x ∧
      dist (T.points (σ 1)) (T.points (σ 2)) = y ∧ dist (T.points (σ 2)) (T.points (σ 0)) = z) :
    T.volume = Real.sqrt (((x + y + z) / 2) * (((x + y + z) / 2) - x) *
      (((x + y + z) / 2) - y) * (((x + y + z) / 2) - z)) := by
  rw [← volume_sq_eq_heron_of_sides T h, Real.sqrt_sq T.volume_pos.le]

end EuclideanTriangle

/-! ### Converse Construction of Planar Euclidean Triangles from Side Lengths -/

private lemma eq_of_dist_sq_eq {P : Type*} [PseudoMetricSpace P] {x y : P} {r : ℝ}
    (hr : 0 ≤ r) (h : dist x y ^ 2 = r ^ 2) : dist x y = r := by nlinarith [@dist_nonneg _ _ x y]

private lemma complex_dist_sq (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [dist_eq_norm, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

private lemma affineIndependent_complex_of_det_ne_zero {p₀ p₁ p₂ : ℂ}
    (hdet : (p₁.re - p₀.re) * (p₂.im - p₀.im) - (p₁.im - p₀.im) * (p₂.re - p₀.re) ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0, Fintype.linearIndependent_iff]
  intro g hg
  let i₁ : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let i₂ : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i₁, i₂} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  change g i₁ • (p₁ - p₀) + g i₂ • (p₂ - p₀) = 0 at hg
  have hre : g i₁ * (p₁.re - p₀.re) + g i₂ * (p₂.re - p₀.re) = 0 := by
    simpa [Complex.add_re, Complex.real_smul, Complex.mul_re] using congrArg Complex.re hg
  have him : g i₁ * (p₁.im - p₀.im) + g i₂ * (p₂.im - p₀.im) = 0 := by
    simpa [Complex.add_im, Complex.real_smul, Complex.mul_im] using congrArg Complex.im hg
  have hg₁_det : g i₁ * ((p₁.re - p₀.re) * (p₂.im - p₀.im) -
      (p₁.im - p₀.im) * (p₂.re - p₀.re)) = 0 := by
    linear_combination (p₂.im - p₀.im) * hre - (p₂.re - p₀.re) * him
  have hg₂_det : g i₂ * ((p₁.re - p₀.re) * (p₂.im - p₀.im) -
      (p₁.im - p₀.im) * (p₂.re - p₀.re)) = 0 := by
    linear_combination (p₁.re - p₀.re) * him - (p₁.im - p₀.im) * hre
  have hg₁ : g i₁ = 0 := (mul_eq_zero.mp hg₁_det).resolve_right hdet
  have hg₂ : g i₂ = 0 := (mul_eq_zero.mp hg₂_det).resolve_right hdet
  rintro ⟨j, hj⟩; fin_cases j
  · contradiction
  · exact hg₁
  · exact hg₂

/-- **Converse existence of a planar triangle in `ℂ`**: any three positive real numbers `a`, `b`,
`c` satisfying the strict triangle inequalities arise as the ordered side lengths of an affine
triangle in `ℂ`. -/
theorem exists_planarTriangle_of_sides {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    ∃ T : Affine.Triangle ℝ ℂ, dist (T.points 0) (T.points 1) = a ∧
      dist (T.points 1) (T.points 2) = b ∧ dist (T.points 2) (T.points 0) = c := by
  let x : ℝ := (a ^ 2 + c ^ 2 - b ^ 2) / (2 * a)
  have hx_mul : 2 * a * x = a ^ 2 + c ^ 2 - b ^ 2 := by dsimp [x]; field_simp [ha.ne']
  have hprod_pos : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have h4a_ident : 4 * a ^ 2 * (c ^ 2 - x ^ 2) =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    linear_combination -(2 * a * x + a ^ 2 + c ^ 2 - b ^ 2) * hx_mul
  have hcx_pos : 0 < c ^ 2 - x ^ 2 := by nlinarith [show 0 < 4 * a ^ 2 by positivity]
  let y : ℝ := Real.sqrt (c ^ 2 - x ^ 2)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hcx_pos
  have hy_sq : y ^ 2 = c ^ 2 - x ^ 2 := Real.sq_sqrt hcx_pos.le
  let p₀ : ℂ := 0; let p₁ : ℂ := (a : ℂ); let p₂ : ℂ := ⟨x, y⟩
  have hind : AffineIndependent ℝ ![p₀, p₁, p₂] := by
    refine affineIndependent_complex_of_det_ne_zero ?_
    simp only [p₀, p₁, p₂, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [mul_pos ha hy_pos]
  refine ⟨⟨![p₀, p₁, p₂], hind⟩, eq_of_dist_sq_eq ha.le ?_, eq_of_dist_sq_eq hb.le ?_,
    eq_of_dist_sq_eq hc.le ?_⟩
  · change dist p₀ p₁ ^ 2 = a ^ 2; rw [complex_dist_sq]; simp [p₀, p₁]
  · change dist p₁ p₂ ^ 2 = b ^ 2; rw [complex_dist_sq]
    simp only [p₁, p₂, Complex.ofReal_re, Complex.ofReal_im]; linarith [hy_sq, hx_mul]
  · change dist p₂ p₀ ^ 2 = c ^ 2; rw [complex_dist_sq]
    simp only [p₀, p₂, Complex.zero_re, Complex.zero_im]; linarith [hy_sq]

/-- **Converse existence of a planar triangle in `EuclideanSpace ℝ (Fin 2)`** from positive side
lengths satisfying the strict triangle inequalities. -/
theorem exists_euclideanPlaneTriangle_of_sides {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), dist (T.points 0) (T.points 1) = a ∧
      dist (T.points 1) (T.points 2) = b ∧ dist (T.points 2) (T.points 0) = c := by
  obtain ⟨T, h01, h12, h20⟩ := exists_planarTriangle_of_sides ha hb hc hab hbc hca
  let f : ℂ →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    EuclideanGeometry.planeToComplexL2.symm.toLinearIsometry.toAffineIsometry
  refine ⟨T.map f.toAffineMap f.injective, ?_, ?_, ?_⟩ <;> simp [f.isometry.dist_eq, h01, h12, h20]

/-! ### Section 2: Side-Length Matching, Perimeter-Dominance, Equability, and Heron Triangles -/

section TrianglePredicates

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- Relabelling-invariant side-length matching predicate on `T : Affine.Triangle ℝ P`. -/
def HasSideLengths (T : Affine.Triangle ℝ P) (x y z : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), dist (T.points (σ 0)) (T.points (σ 1)) = x ∧
    dist (T.points (σ 1)) (T.points (σ 2)) = y ∧ dist (T.points (σ 2)) (T.points (σ 0)) = z

/-- Definitional unfolding of `HasSideLengths`. -/
theorem hasSideLengths_def (T : Affine.Triangle ℝ P) (x y z : ℝ) :
    HasSideLengths T x y z = (∃ σ : Equiv.Perm (Fin 3), dist (T.points (σ 0)) (T.points (σ 1)) = x ∧
      dist (T.points (σ 1)) (T.points (σ 2)) = y ∧ dist (T.points (σ 2)) (T.points (σ 0)) = z) := by
  rfl

/-- Characterization of `HasSideLengths T x y z` via a vertex permutation `σ : Equiv.Perm (Fin 3)`.
-/
@[simp, grind =] theorem hasSideLengths_iff {T : Affine.Triangle ℝ P} {x y z : ℝ} :
    HasSideLengths T x y z ↔ ∃ σ : Equiv.Perm (Fin 3), dist (T.points (σ 0)) (T.points (σ 1)) = x ∧
      dist (T.points (σ 1)) (T.points (σ 2)) = y ∧ dist (T.points (σ 2)) (T.points (σ 0)) = z := by
  rfl

/-- Every Euclidean triangle `T` satisfies `HasSideLengths` for its own ordered vertex distances. -/
theorem hasSideLengths_self (T : Affine.Triangle ℝ P) :
    HasSideLengths T (dist (T.points 0) (T.points 1)) (dist (T.points 1) (T.points 2))
      (dist (T.points 2) (T.points 0)) := ⟨Equiv.refl (Fin 3), rfl, rfl, rfl⟩

/-- Cyclic permutation of `(x, y, z)` preserves `HasSideLengths`. -/
theorem HasSideLengths.rotate {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : HasSideLengths T y z x := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  exact ⟨(finRotate 3).trans σ, by simpa [finRotate_apply] using hy,
    by simpa [finRotate_apply] using hz, by simpa [finRotate_apply] using hx⟩

/-- Swapping the first two side lengths `(x, y, z) ↦ (y, x, z)` preserves `HasSideLengths`. -/
theorem HasSideLengths.swap_left {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : HasSideLengths T y x z := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  have hs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  exact ⟨(Equiv.swap (0 : Fin 3) 2).trans σ, by dsimp; rw [hs0, hs1, dist_comm]; exact hy,
    by dsimp; rw [hs1, hs2, dist_comm]; exact hx, by dsimp; rw [hs2, hs0, dist_comm]; exact hz⟩

/-- Swapping the last two side lengths `(x, y, z) ↦ (x, z, y)` preserves `HasSideLengths`. -/
theorem HasSideLengths.swap_right {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : HasSideLengths T x z y := h.rotate.swap_left.rotate.rotate

/-- Arbitrary permutation of the triple `(x, y, z)` preserves `HasSideLengths`. -/
theorem HasSideLengths.perm {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) (π : Equiv.Perm (Fin 3)) :
    HasSideLengths T (![x, y, z] (π 0)) (![x, y, z] (π 1)) (![x, y, z] (π 2)) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  revert h01 h02 h12; generalize π 0 = i₀, π 1 = i₁, π 2 = i₂
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> intro h01 h02 h12 <;>
    first
    | contradiction
    | { dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        first
        | exact h
        | exact h.swap_right
        | exact h.swap_left
        | exact h.rotate
        | exact h.rotate.rotate
        | exact h.rotate.rotate.swap_right }

/-- Distinct vertices of a triangle satisfying `HasSideLengths T x y z` have distance `x`, `y`, or
`z`. -/
theorem HasSideLengths.dist_points_eq_or {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) {i j : Fin 3} (hij : i ≠ j) :
    dist (T.points i) (T.points j) = x ∨ dist (T.points i) (T.points j) = y ∨
      dist (T.points i) (T.points j) = z := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  have huv : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
  rw [(σ.apply_symm_apply i).symm, (σ.apply_symm_apply j).symm]
  revert huv; generalize σ.symm i = u, σ.symm j = v
  fin_cases u <;> fin_cases v <;> intro huv <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · contradiction
  · exact Or.inl hx
  · exact Or.inr (Or.inr (by rwa [dist_comm]))
  · exact Or.inl (by rwa [dist_comm])
  · contradiction
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr hz)
  · exact Or.inr (Or.inl (by rwa [dist_comm]))
  · contradiction

/-- First side length in `HasSideLengths T x y z` is strictly positive. -/
theorem HasSideLengths.pos_left {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : 0 < x := by
  obtain ⟨σ, rfl, -, -⟩ := h; exact dist_points_pos_of_ne T (σ.injective.ne (by decide))

/-- Second side length in `HasSideLengths T x y z` is strictly positive. -/
theorem HasSideLengths.pos_mid {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : 0 < y := h.rotate.pos_left

/-- Third side length in `HasSideLengths T x y z` is strictly positive. -/
theorem HasSideLengths.pos_right {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : 0 < z := h.rotate.rotate.pos_left

/-- All three side lengths in `HasSideLengths T x y z` are strictly positive. -/
theorem HasSideLengths.pos {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : 0 < x ∧ 0 < y ∧ 0 < z := ⟨h.pos_left, h.pos_mid, h.pos_right⟩

/-- If `HasSideLengths T x y z`, then `trianglePerimeter T = x + y + z`. -/
theorem trianglePerimeter_eq_of_hasSideLengths {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : trianglePerimeter T = x + y + z := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  rw [← trianglePerimeter_reindex T σ.symm, trianglePerimeter_eq_add]
  simpa using congrArg₂ (· + ·) (congrArg₂ (· + ·) hx hy) hz

/-- Expanded Heron formula from `HasSideLengths T x y z`. -/
theorem volume_sq_eq_of_hasSideLengths {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) :
    16 * T.volume ^ 2 = (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) := by
  linarith [volume_sq_eq_heron_of_sides T h]

/-- First strict triangle inequality from `HasSideLengths`: `x < y + z`. -/
theorem HasSideLengths.lt_add_left {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : x < y + z := by
  have h16 : 0 < (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) := by
    rw [← volume_sq_eq_of_hasSideLengths h]; positivity [T.volume_pos]
  rcases h with ⟨σ, hx, hy, hz⟩
  have hle : x ≤ y + z := by
    rw [← hx, ← hy, ← hz, dist_comm (T.points (σ 2)) (T.points (σ 0))]
    linarith [dist_triangle (T.points (σ 0)) (T.points (σ 2)) (T.points (σ 1)),
      dist_comm (T.points (σ 2)) (T.points (σ 1))]
  have hne : -x + y + z ≠ 0 := fun h0 ↦ by rw [h0] at h16; simp at h16
  exact lt_of_le_of_ne hle (by grind)

/-- Second strict triangle inequality from `HasSideLengths`: `y < z + x`. -/
theorem HasSideLengths.lt_add_mid {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : y < z + x := h.rotate.lt_add_left

/-- Third strict triangle inequality from `HasSideLengths`: `z < x + y`. -/
theorem HasSideLengths.lt_add_right {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : z < x + y := h.rotate.rotate.lt_add_left

/-- All three strict triangle inequalities hold for `HasSideLengths T x y z`. -/
theorem HasSideLengths.triangle_ineq {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) : x < y + z ∧ y < z + x ∧ z < x + y :=
  ⟨h.lt_add_left, h.lt_add_mid, h.lt_add_right⟩

/-- Reindexing a triangle preserves `HasSideLengths`. -/
theorem HasSideLengths.reindex {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) (e : Fin 3 ≃ Fin 3) : HasSideLengths (T.reindex e) x y z := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  exact ⟨σ.trans e, by simpa using hx, by simpa using hy, by simpa using hz⟩

/-- Mapping a triangle by an affine isometry preserves `HasSideLengths`. -/
theorem HasSideLengths.map_isometry {T : Affine.Triangle ℝ P} {x y z : ℝ}
    (h : HasSideLengths T x y z) (f : P →ᵃⁱ[ℝ] P₂) :
    HasSideLengths (T.map f.toAffineMap f.injective) x y z := by
  obtain ⟨σ, hx, hy, hz⟩ := h
  exact ⟨σ, by simpa [f.isometry.dist_eq] using hx, by simpa [f.isometry.dist_eq] using hy,
    by simpa [f.isometry.dist_eq] using hz⟩

/-- Real numbers `x`, `y`, `z` are the side lengths of a planar triangle in `ℂ` if and only if they
are strictly positive and satisfy all three strict triangle inequalities. -/
theorem exists_triangle_complex_hasSideLengths {x y z : ℝ} :
    (∃ T : Affine.Triangle ℝ ℂ, HasSideLengths T x y z) ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x < y + z ∧ y < z + x ∧ z < x + y := by
  refine ⟨fun ⟨T, h⟩ ↦ ⟨h.pos_left, h.pos_mid, h.pos_right, h.lt_add_left, h.lt_add_mid,
    h.lt_add_right⟩, fun ⟨hx, hy, hz, h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨T, ha, hb, hc⟩ := exists_planarTriangle_of_sides hx hy hz h3 h1 h2
  exact ⟨T, Equiv.refl (Fin 3), ha, hb, hc⟩

/-- Real numbers `x`, `y`, `z` are the side lengths of a planar triangle in
`EuclideanSpace ℝ (Fin 2)` iff they are positive and satisfy the strict triangle inequalities. -/
theorem exists_triangle_euclideanPlane_hasSideLengths {x y z : ℝ} :
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), HasSideLengths T x y z) ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x < y + z ∧ y < z + x ∧ z < x + y := by
  refine ⟨fun ⟨T, h⟩ ↦ ⟨h.pos_left, h.pos_mid, h.pos_right, h.lt_add_left, h.lt_add_mid,
    h.lt_add_right⟩, fun ⟨hx, hy, hz, h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨T, ha, hb, hc⟩ := exists_euclideanPlaneTriangle_of_sides hx hy hz h3 h1 h2
  exact ⟨T, Equiv.refl (Fin 3), ha, hb, hc⟩

/-- A Euclidean triangle `T` is **perimeter-dominant** if `T.volume < trianglePerimeter T`. -/
def IsPerimeterDominant (T : Affine.Triangle ℝ P) : Prop := T.volume < trianglePerimeter T

/-- Definitional unfolding of `IsPerimeterDominant`. -/
theorem isPerimeterDominant_def (T : Affine.Triangle ℝ P) :
    IsPerimeterDominant T = (T.volume < trianglePerimeter T) := by rfl

/-- Characterization of `IsPerimeterDominant T` as `T.volume < trianglePerimeter T`. -/
@[simp, grind =] theorem isPerimeterDominant_iff {T : Affine.Triangle ℝ P} :
    IsPerimeterDominant T ↔ T.volume < trianglePerimeter T := by rfl

/-- Reindexing vertices preserves `IsPerimeterDominant`. -/
theorem IsPerimeterDominant.reindex {T : Affine.Triangle ℝ P} (h : IsPerimeterDominant T)
    (e : Fin 3 ≃ Fin 3) : IsPerimeterDominant (T.reindex e) := by simpa using h

/-- Mapping by an affine isometry preserves `IsPerimeterDominant`. -/
theorem IsPerimeterDominant.map_isometry {T : Affine.Triangle ℝ P} (h : IsPerimeterDominant T)
    (f : P →ᵃⁱ[ℝ] P₂) : IsPerimeterDominant (T.map f.toAffineMap f.injective) := by simpa using h

/-- A Euclidean triangle `T` is **equable** if `trianglePerimeter T = T.volume`. -/
def IsEquable (T : Affine.Triangle ℝ P) : Prop := trianglePerimeter T = T.volume

/-- Definitional unfolding of `IsEquable`. -/
theorem isEquable_def (T : Affine.Triangle ℝ P) :
    IsEquable T = (trianglePerimeter T = T.volume) := by rfl

/-- Characterization of `IsEquable T` as `trianglePerimeter T = T.volume`. -/
@[simp, grind =] theorem isEquable_iff {T : Affine.Triangle ℝ P} :
    IsEquable T ↔ trianglePerimeter T = T.volume := by rfl

/-- An equable triangle is not perimeter-dominant. -/
theorem IsEquable.not_isPerimeterDominant {T : Affine.Triangle ℝ P} (h : IsEquable T) :
    ¬ IsPerimeterDominant T := by rw [isPerimeterDominant_iff, h.symm]; exact lt_irrefl _

/-- Reindexing vertices preserves `IsEquable`. -/
theorem IsEquable.reindex {T : Affine.Triangle ℝ P} (h : IsEquable T) (e : Fin 3 ≃ Fin 3) :
    IsEquable (T.reindex e) := by simpa using h

/-- Mapping by an affine isometry preserves `IsEquable`. -/
theorem IsEquable.map_isometry {T : Affine.Triangle ℝ P} (h : IsEquable T) (f : P →ᵃⁱ[ℝ] P₂) :
    IsEquable (T.map f.toAffineMap f.injective) := by simpa using h

/-- A Euclidean triangle is a **Heron triangle** if all three side lengths and its area are
positive integers. -/
def IsHeronTriangle (T : Affine.Triangle ℝ P) : Prop :=
  (∀ i j : Fin 3, i ≠ j → ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ)) ∧
    ∃ k : ℕ, 0 < k ∧ T.volume = (k : ℝ)

/-- Definitional unfolding of `IsHeronTriangle`. -/
theorem isHeronTriangle_def (T : Affine.Triangle ℝ P) :
    IsHeronTriangle T =
      ((∀ i j : Fin 3, i ≠ j → ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ)) ∧
        ∃ k : ℕ, 0 < k ∧ T.volume = (k : ℝ)) := by rfl

/-- Characterization of `IsHeronTriangle`. -/
@[simp, grind =] theorem isHeronTriangle_iff {T : Affine.Triangle ℝ P} :
    IsHeronTriangle T ↔
      (∀ i j : Fin 3, i ≠ j → ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ)) ∧
        ∃ k : ℕ, 0 < k ∧ T.volume = (k : ℝ) := by rfl

/-- Characterization of `IsHeronTriangle` via `HasSideLengths`. -/
theorem isHeronTriangle_iff_hasSideLengths (T : Affine.Triangle ℝ P) :
    IsHeronTriangle T ↔ ∃ a b c k : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < k ∧
      HasSideLengths T (a : ℝ) (b : ℝ) (c : ℝ) ∧ T.volume = (k : ℝ) := by
  refine ⟨fun ⟨hsides, k, hk0, hk⟩ ↦ ?_, fun ⟨a, b, c, k, ha0, hb0, hc0, hk0, hS, hk⟩ ↦ ?_⟩
  · obtain ⟨a, ha0, ha⟩ := hsides 0 1 (by decide); obtain ⟨b, hb0, hb⟩ := hsides 1 2 (by decide)
    obtain ⟨c, hc0, hc⟩ := hsides 2 0 (by decide)
    exact ⟨a, b, c, k, ha0, hb0, hc0, hk0, ⟨Equiv.refl (Fin 3), ha, hb, hc⟩, hk⟩
  · refine ⟨fun i j hij ↦ ?_, k, hk0, hk⟩
    rcases hS.dist_points_eq_or hij with h | h | h
    exacts [⟨a, ha0, h⟩, ⟨b, hb0, h⟩, ⟨c, hc0, h⟩]

/-- Reindexing vertices preserves `IsHeronTriangle`. -/
theorem IsHeronTriangle.reindex {T : Affine.Triangle ℝ P} (h : IsHeronTriangle T)
    (e : Fin 3 ≃ Fin 3) : IsHeronTriangle (T.reindex e) := by
  rw [isHeronTriangle_iff_hasSideLengths] at h ⊢
  obtain ⟨a, b, c, k, ha, hb, hc, hk, hS, hV⟩ := h
  exact ⟨a, b, c, k, ha, hb, hc, hk, hS.reindex e, by simpa using hV⟩

/-- Mapping by an affine isometry preserves `IsHeronTriangle`. -/
theorem IsHeronTriangle.map_isometry {T : Affine.Triangle ℝ P} (h : IsHeronTriangle T)
    (f : P →ᵃⁱ[ℝ] P₂) : IsHeronTriangle (T.map f.toAffineMap f.injective) := by
  rw [isHeronTriangle_iff_hasSideLengths] at h ⊢
  obtain ⟨a, b, c, k, ha, hb, hc, hk, hS, hV⟩ := h
  exact ⟨a, b, c, k, ha, hb, hc, hk, hS.map_isometry f, by simpa using hV⟩

/-- A Euclidean triangle is an **Eisenstein--Heron triangle** if all three side lengths lie in
$\sqrt{3}\,\mathbb{N}_{>0}$ and its area lies in $\frac{\sqrt{3}}{4}\mathbb{N}_{>0}$. -/
def IsEisensteinHeronTriangle (T : Affine.Triangle ℝ P) : Prop :=
  (∀ i j : Fin 3, i ≠ j →
    ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ) * Real.sqrt 3) ∧
    ∃ n : ℕ, 0 < n ∧ T.volume = (n : ℝ) * Real.sqrt 3 / 4

/-- Definitional unfolding of `IsEisensteinHeronTriangle`. -/
theorem isEisensteinHeronTriangle_def (T : Affine.Triangle ℝ P) :
    IsEisensteinHeronTriangle T = ((∀ i j : Fin 3, i ≠ j →
      ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ) * Real.sqrt 3) ∧
      ∃ n : ℕ, 0 < n ∧ T.volume = (n : ℝ) * Real.sqrt 3 / 4) := by rfl

/-- Characterization of `IsEisensteinHeronTriangle`. -/
@[simp, grind =] theorem isEisensteinHeronTriangle_iff {T : Affine.Triangle ℝ P} :
    IsEisensteinHeronTriangle T ↔ (∀ i j : Fin 3, i ≠ j →
      ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ) * Real.sqrt 3) ∧
      ∃ n : ℕ, 0 < n ∧ T.volume = (n : ℝ) * Real.sqrt 3 / 4 := by rfl

/-- Characterization of `IsEisensteinHeronTriangle` via `HasSideLengths`. -/
theorem isEisensteinHeronTriangle_iff_hasSideLengths (T : Affine.Triangle ℝ P) :
    IsEisensteinHeronTriangle T ↔ ∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < n ∧
      HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3) ∧
      T.volume = (n : ℝ) * Real.sqrt 3 / 4 := by
  refine ⟨fun ⟨hsides, n, hn0, hn⟩ ↦ ?_, fun ⟨a, b, c, n, ha0, hb0, hc0, hn0, hS, hn⟩ ↦ ?_⟩
  · obtain ⟨a, ha0, ha⟩ := hsides 0 1 (by decide); obtain ⟨b, hb0, hb⟩ := hsides 1 2 (by decide)
    obtain ⟨c, hc0, hc⟩ := hsides 2 0 (by decide)
    exact ⟨a, b, c, n, ha0, hb0, hc0, hn0, ⟨Equiv.refl (Fin 3), ha, hb, hc⟩, hn⟩
  · refine ⟨fun i j hij ↦ ?_, n, hn0, hn⟩
    rcases hS.dist_points_eq_or hij with h | h | h
    exacts [⟨a, ha0, h⟩, ⟨b, hb0, h⟩, ⟨c, hc0, h⟩]

/-- Reindexing vertices preserves `IsEisensteinHeronTriangle`. -/
theorem IsEisensteinHeronTriangle.reindex {T : Affine.Triangle ℝ P}
    (h : IsEisensteinHeronTriangle T) (e : Fin 3 ≃ Fin 3) :
    IsEisensteinHeronTriangle (T.reindex e) := by
  rw [isEisensteinHeronTriangle_iff_hasSideLengths] at h ⊢
  obtain ⟨a, b, c, n, ha, hb, hc, hn, hS, hV⟩ := h
  exact ⟨a, b, c, n, ha, hb, hc, hn, hS.reindex e, by simpa using hV⟩

/-- Mapping by an affine isometry preserves `IsEisensteinHeronTriangle`. -/
theorem IsEisensteinHeronTriangle.map_isometry {T : Affine.Triangle ℝ P}
    (h : IsEisensteinHeronTriangle T) (f : P →ᵃⁱ[ℝ] P₂) :
    IsEisensteinHeronTriangle (T.map f.toAffineMap f.injective) := by
  rw [isEisensteinHeronTriangle_iff_hasSideLengths] at h ⊢
  obtain ⟨a, b, c, n, ha, hb, hc, hn, hS, hV⟩ := h
  exact ⟨a, b, c, n, ha, hb, hc, hn, hS.map_isometry f, by simpa using hV⟩

/-- **Integer Heron equation for Eisenstein--Heron triangles**: if `T` has side lengths
$a\sqrt{3}, b\sqrt{3}, c\sqrt{3}$ and area $\frac{n\sqrt{3}}{4}$, then
$n^2 = 3(a + b + c)(-a + b + c)(a - b + c)(a + b - c)$ in `ℤ`. -/
theorem eisensteinHeron_area_sq_eq {T : Affine.Triangle ℝ P} {a b c n : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3))
    (hV : T.volume = (n : ℝ) * Real.sqrt 3 / 4) :
    (n : ℤ) ^ 2 =
      3 * ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c) := by
  have h16 := volume_sq_eq_of_hasSideLengths hS; rw [hV] at h16
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : 16 * ((n : ℝ) * Real.sqrt 3 / 4) ^ 2 = (n : ℝ) ^ 2 * Real.sqrt 3 ^ 2 := by ring
  have hR : ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      (-((a : ℝ) * Real.sqrt 3) + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 - (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 - (c : ℝ) * Real.sqrt 3) =
      ((a : ℝ) + b + c) * (-(a : ℝ) + b + c) * ((a : ℝ) - b + c) * ((a : ℝ) + b - c) *
        (Real.sqrt 3 ^ 2) ^ 2 := by ring
  rw [hL, hR, hs3] at h16
  have hreal : ((n : ℤ) ^ 2 : ℝ) = (3 * ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) *
      ((a : ℤ) - b + c) * ((a : ℤ) + b - c) : ℤ) := by push_cast; linarith
  exact_mod_cast hreal

/-- Strict triangle inequalities in `ℕ` for side lengths $a\sqrt{3}, b\sqrt{3}, c\sqrt{3}$. -/
theorem eisensteinHeron_nat_triangle_ineq {T : Affine.Triangle ℝ P} {a b c : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3)
      ((c : ℝ) * Real.sqrt 3)) : a < b + c ∧ b < c + a ∧ c < a + b := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := hS.lt_add_left; have h2 := hS.lt_add_mid; have h3 := hS.lt_add_right
  rw [← add_mul] at h1 h2 h3
  exact ⟨by exact_mod_cast lt_of_mul_lt_mul_right h1 hs3.le,
    by exact_mod_cast lt_of_mul_lt_mul_right h2 hs3.le,
    by exact_mod_cast lt_of_mul_lt_mul_right h3 hs3.le⟩

/-- Positivity of the integer excess factors $-a + b + c$, $a - b + c$, $a + b - c$. -/
theorem eisensteinHeron_int_factors_pos {T : Affine.Triangle ℝ P} {a b c : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3)
      ((c : ℝ) * Real.sqrt 3)) :
    0 < -(a : ℤ) + b + c ∧ 0 < (a : ℤ) - b + c ∧ 0 < (a : ℤ) + b - c := by
  obtain ⟨h1, h2, h3⟩ := eisensteinHeron_nat_triangle_ineq hS; omega

/-- Perimeter-dominance criterion `n < 4 * (a + b + c)` for side lengths $a\sqrt{3}, b\sqrt{3},
c\sqrt{3}$ and area $\frac{n\sqrt{3}}{4}$. -/
theorem isPerimeterDominant_iff_lt_four_mul_sum {T : Affine.Triangle ℝ P} {a b c n : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3))
    (hV : T.volume = (n : ℝ) * Real.sqrt 3 / 4) :
    IsPerimeterDominant T ↔ n < 4 * (a + b + c) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [isPerimeterDominant_iff, hV, trianglePerimeter_eq_of_hasSideLengths hS]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : (n : ℝ) * Real.sqrt 3 < ((4 * (a + b + c) : ℕ) : ℝ) * Real.sqrt 3 := by
      push_cast; linarith
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hmul hs3.le)
  · have hmul := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ).mpr h) hs3
    push_cast at hmul; linarith

/-- Squared integer perimeter-dominance criterion $(n : \mathbb{Z})^2 < 16(a + b + c)^2$. -/
theorem isPerimeterDominant_iff_sq_lt_sixteen_mul_sq {T : Affine.Triangle ℝ P} {a b c n : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3))
    (hV : T.volume = (n : ℝ) * Real.sqrt 3 / 4) :
    IsPerimeterDominant T ↔ (n : ℤ) ^ 2 < 16 * ((a : ℤ) + b + c) ^ 2 := by
  rw [isPerimeterDominant_iff_lt_four_mul_sum hS hV]
  refine ⟨fun h ↦ by
      nlinarith [show (n : ℤ) < 4 * ((a : ℤ) + b + c) by omega,
        (Nat.cast_nonneg n : (0 : ℤ) ≤ n)],
    fun h ↦ ?_⟩
  by_contra! hge
  nlinarith [show 4 * ((a : ℤ) + b + c) ≤ (n : ℤ) by omega,
    show (0 : ℤ) ≤ 4 * ((a : ℤ) + b + c) by positivity]

end TrianglePredicates

/-! ### Section 3: The Eisenstein Lattice and Integer Lattice in `ℂ` -/

/-- The primitive cube root of unity $\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2} \in \mathbb{C}$.
-/
noncomputable def eisensteinOmega : ℂ := ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩

/-- Definitional unfolding of `eisensteinOmega`. -/
theorem eisensteinOmega_def : eisensteinOmega = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by rfl

/-- Real part of `eisensteinOmega`. -/
@[simp, grind =] theorem eisensteinOmega_re : eisensteinOmega.re = -(1 : ℝ) / 2 := by rfl

/-- Imaginary part of `eisensteinOmega`. -/
@[simp, grind =] theorem eisensteinOmega_im : eisensteinOmega.im = Real.sqrt 3 / 2 := by rfl

/-- Minimal polynomial identity `eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0`. -/
theorem eisensteinOmega_sq_add_add_one : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.mul_re, eisensteinOmega_re, eisensteinOmega_im,
      Complex.one_re, Complex.zero_re]; nlinarith
  · simp only [sq, Complex.add_im, Complex.mul_im, eisensteinOmega_re, eisensteinOmega_im,
      Complex.one_im, Complex.zero_im]; ring

/-- `eisensteinOmega` is a cube root of unity: `eisensteinOmega ^ 3 = 1`. -/
theorem eisensteinOmega_pow_three : eisensteinOmega ^ 3 = 1 := by
  linear_combination (eisensteinOmega - 1) * eisensteinOmega_sq_add_add_one

/-- Unit complex norm `‖eisensteinOmega‖ = 1`. -/
@[simp] theorem norm_eisensteinOmega : ‖eisensteinOmega‖ = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : Complex.normSq eisensteinOmega = 1 := by
    rw [Complex.normSq_apply, eisensteinOmega_re, eisensteinOmega_im]; nlinarith
  rw [Complex.norm_def, hnsq, Real.sqrt_one]

/-- Complex conjugate of `eisensteinOmega` equals `-1 - eisensteinOmega`. -/
theorem star_eisensteinOmega : starRingEnd ℂ eisensteinOmega = -1 - eisensteinOmega := by
  apply Complex.ext <;> simp; ring

/-- The **Eisenstein lattice** in `ℂ`, generated as an additive subgroup by `1` and
`eisensteinOmega`. -/
noncomputable def eisensteinLattice : AddSubgroup ℂ :=
  AddSubgroup.closure ({1, eisensteinOmega} : Set ℂ)

/-- Definitional unfolding of `eisensteinLattice`. -/
theorem eisensteinLattice_def :
    eisensteinLattice = AddSubgroup.closure ({1, eisensteinOmega} : Set ℂ) := by rfl

/-- `1` belongs to `eisensteinLattice`. -/
theorem one_mem_eisensteinLattice : (1 : ℂ) ∈ eisensteinLattice :=
  AddSubgroup.subset_closure (by simp)

/-- `eisensteinOmega` belongs to `eisensteinLattice`. -/
theorem eisensteinOmega_mem_eisensteinLattice : eisensteinOmega ∈ eisensteinLattice :=
  AddSubgroup.subset_closure (by simp)

/-- Integer coordinate parameterization `(a : ℂ) + (b : ℂ) * eisensteinOmega` of Eisenstein points.
-/
noncomputable def eisensteinCoord (a b : ℤ) : ℂ := (a : ℂ) + (b : ℂ) * eisensteinOmega

/-- Definitional unfolding of `eisensteinCoord`. -/
theorem eisensteinCoord_def (a b : ℤ) :
    eisensteinCoord a b = (a : ℂ) + (b : ℂ) * eisensteinOmega := by rfl

/-- Real part of `eisensteinCoord a b`. -/
@[simp, grind =] theorem eisensteinCoord_re (a b : ℤ) :
    (eisensteinCoord a b).re = (a : ℝ) - (b : ℝ) / 2 := by simp [eisensteinCoord_def]; ring

/-- Imaginary part of `eisensteinCoord a b`. -/
@[simp, grind =] theorem eisensteinCoord_im (a b : ℤ) :
    (eisensteinCoord a b).im = (b : ℝ) * Real.sqrt 3 / 2 := by simp [eisensteinCoord_def]; ring

/-- Additivity of `eisensteinCoord` in both integer coordinates. -/
@[simp] theorem eisensteinCoord_add (a₁ b₁ a₂ b₂ : ℤ) :
    eisensteinCoord (a₁ + a₂) (b₁ + b₂) = eisensteinCoord a₁ b₁ + eisensteinCoord a₂ b₂ := by
  simp only [eisensteinCoord_def, Int.cast_add]; ring

/-- Subtraction law for `eisensteinCoord`. -/
@[simp] theorem eisensteinCoord_sub (a₁ b₁ a₂ b₂ : ℤ) :
    eisensteinCoord (a₁ - a₂) (b₁ - b₂) = eisensteinCoord a₁ b₁ - eisensteinCoord a₂ b₂ := by
  simp only [eisensteinCoord_def, Int.cast_sub]; ring

/-- Negation law for `eisensteinCoord`. -/
@[simp] theorem eisensteinCoord_neg (a b : ℤ) :
    eisensteinCoord (-a) (-b) = -eisensteinCoord a b := by
  simp only [eisensteinCoord_def, Int.cast_neg]; ring

/-- Every `eisensteinCoord a b` lies in `eisensteinLattice`. -/
@[simp] theorem eisensteinCoord_mem (a b : ℤ) : eisensteinCoord a b ∈ eisensteinLattice := by
  have ha : (a : ℂ) ∈ eisensteinLattice := by
    simpa [zsmul_eq_mul] using eisensteinLattice.zsmul_mem one_mem_eisensteinLattice a
  have hb : (b : ℂ) * eisensteinOmega ∈ eisensteinLattice := by
    simpa [zsmul_eq_mul] using eisensteinLattice.zsmul_mem eisensteinOmega_mem_eisensteinLattice b
  exact eisensteinLattice.add_mem ha hb

/-- Membership characterization for `eisensteinLattice`: `z ∈ eisensteinLattice` iff
`z = (a : ℂ) + (b : ℂ) * eisensteinOmega` for some `a, b : ℤ`. -/
theorem mem_eisensteinLattice_iff {z : ℂ} :
    z ∈ eisensteinLattice ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * eisensteinOmega := by
  refine ⟨fun hz ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ eisensteinCoord_mem a b⟩
  rw [eisensteinLattice_def] at hz
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  | neg _ _ ih => obtain ⟨a, b, rfl⟩ := ih; exact ⟨-a, -b, by push_cast; ring⟩

/-- Two Eisenstein coordinates are equal iff their integer coordinate pairs are equal. -/
@[simp] theorem eisensteinCoord_inj {a₁ b₁ a₂ b₂ : ℤ} :
    eisensteinCoord a₁ b₁ = eisensteinCoord a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have him : (b₁ : ℝ) * Real.sqrt 3 / 2 = (b₂ : ℝ) * Real.sqrt 3 / 2 := by
    simpa [eisensteinCoord_im] using congrArg Complex.im h
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hb_real : (b₁ : ℝ) = (b₂ : ℝ) := by
    linarith [(mul_eq_zero.mp (show ((b₁ : ℝ) - b₂) * Real.sqrt 3 = 0 by linarith)).resolve_right
      hs3]
  have hb : b₁ = b₂ := Int.cast_inj.mp hb_real
  subst hb
  have hre : (a₁ : ℝ) - (b₁ : ℝ) / 2 = (a₂ : ℝ) - (b₁ : ℝ) / 2 := by
    simpa [eisensteinCoord_re] using congrArg Complex.re h
  exact ⟨Int.cast_inj.mp (show (a₁ : ℝ) = a₂ by linarith), rfl⟩

/-- `eisensteinCoord` is injective in `(a, b) : ℤ × ℤ`. -/
theorem eisensteinCoord_injective : Function.Injective (Function.uncurry eisensteinCoord) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨rfl, rfl⟩ := eisensteinCoord_inj.mp h; rfl

/-- **Eisenstein norm-form distance identity**: squared Euclidean distance between
`eisensteinCoord a₁ b₁` and `eisensteinCoord a₂ b₂`. -/
@[simp] theorem dist_sq_eisensteinCoord (a₁ b₁ a₂ b₂ : ℤ) :
    dist (eisensteinCoord a₁ b₁) (eisensteinCoord a₂ b₂) ^ 2 =
      (((a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 : ℤ) : ℝ) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [complex_dist_sq, eisensteinCoord_re, eisensteinCoord_re, eisensteinCoord_im,
    eisensteinCoord_im]
  push_cast; linear_combination ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2 / 4 * hs3

/-- `eisensteinLattice` is closed under complex multiplication. -/
theorem mul_mem_eisensteinLattice {z w : ℂ} (hz : z ∈ eisensteinLattice)
    (hw : w ∈ eisensteinLattice) : z * w ∈ eisensteinLattice := by
  obtain ⟨a, b, rfl⟩ := mem_eisensteinLattice_iff.mp hz
  obtain ⟨c, d, rfl⟩ := mem_eisensteinLattice_iff.mp hw
  have hmul : ((a : ℂ) + (b : ℂ) * eisensteinOmega) * ((c : ℂ) + (d : ℂ) * eisensteinOmega) =
      eisensteinCoord (a * c - b * d) (a * d + b * c - b * d) := by
    rw [eisensteinCoord_def]; push_cast
    linear_combination (b : ℂ) * (d : ℂ) * eisensteinOmega_sq_add_add_one
  rw [hmul]; exact eisensteinCoord_mem _ _

/-- A planar Euclidean triangle `T : Affine.Triangle ℝ ℂ` has **Eisenstein vertices** if all three
of its vertices belong to `eisensteinLattice`. -/
def HasEisensteinVertices (T : Affine.Triangle ℝ ℂ) : Prop :=
  ∀ i : Fin 3, T.points i ∈ eisensteinLattice

/-- Definitional unfolding of `HasEisensteinVertices`. -/
theorem hasEisensteinVertices_def (T : Affine.Triangle ℝ ℂ) :
    HasEisensteinVertices T = (∀ i : Fin 3, T.points i ∈ eisensteinLattice) := by rfl

/-- Characterization of `HasEisensteinVertices`. -/
@[simp, grind =] theorem hasEisensteinVertices_iff {T : Affine.Triangle ℝ ℂ} :
    HasEisensteinVertices T ↔ ∀ i : Fin 3, T.points i ∈ eisensteinLattice := by rfl

/-- Reindexing vertices preserves `HasEisensteinVertices`. -/
theorem HasEisensteinVertices.reindex {T : Affine.Triangle ℝ ℂ} (h : HasEisensteinVertices T)
    (e : Fin 3 ≃ Fin 3) : HasEisensteinVertices (T.reindex e) := fun i ↦ h (e.symm i)

/-- The **integer lattice** $\mathbb{Z} + \mathbb{Z}i$ in `ℂ`. -/
def integerLatticeComplex : AddSubgroup ℂ := AddSubgroup.closure ({1, Complex.I} : Set ℂ)

/-- Definitional unfolding of `integerLatticeComplex`. -/
theorem integerLatticeComplex_def :
    integerLatticeComplex = AddSubgroup.closure ({1, Complex.I} : Set ℂ) := by rfl

/-- `1` belongs to `integerLatticeComplex`. -/
theorem one_mem_integerLatticeComplex : (1 : ℂ) ∈ integerLatticeComplex :=
  AddSubgroup.subset_closure (by simp)

/-- `Complex.I` belongs to `integerLatticeComplex`. -/
theorem I_mem_integerLatticeComplex : Complex.I ∈ integerLatticeComplex :=
  AddSubgroup.subset_closure (by simp)

/-- Membership characterization for `integerLatticeComplex`: `z ∈ integerLatticeComplex` iff
`z = (a : ℂ) + (b : ℂ) * Complex.I` for some `a, b : ℤ`. -/
theorem mem_integerLatticeComplex_iff {z : ℂ} :
    z ∈ integerLatticeComplex ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  refine ⟨fun hz ↦ ?_, fun ⟨a, b, h⟩ ↦ ?_⟩
  · rw [integerLatticeComplex_def] at hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ⟨1, 0, by simp⟩
      · rw [Set.mem_singleton_iff.mp hx']; exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, b₁, rfl⟩ := ih₁; obtain ⟨a₂, b₂, rfl⟩ := ih₂
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    | neg _ _ ih => obtain ⟨a, b, rfl⟩ := ih; exact ⟨-a, -b, by push_cast; ring⟩
  · subst h
    have ha : (a : ℂ) ∈ integerLatticeComplex := by
      simpa [zsmul_eq_mul] using integerLatticeComplex.zsmul_mem one_mem_integerLatticeComplex a
    have hb : (b : ℂ) * Complex.I ∈ integerLatticeComplex := by
      simpa [zsmul_eq_mul] using integerLatticeComplex.zsmul_mem I_mem_integerLatticeComplex b
    exact integerLatticeComplex.add_mem ha hb

/-- A planar Euclidean triangle `T : Affine.Triangle ℝ ℂ` has **integer vertices** if all three of
its vertices belong to `integerLatticeComplex`. -/
def HasIntegerVertices (T : Affine.Triangle ℝ ℂ) : Prop :=
  ∀ i : Fin 3, T.points i ∈ integerLatticeComplex

/-- Definitional unfolding of `HasIntegerVertices`. -/
theorem hasIntegerVertices_def (T : Affine.Triangle ℝ ℂ) :
    HasIntegerVertices T = (∀ i : Fin 3, T.points i ∈ integerLatticeComplex) := by rfl

/-- Characterization of `HasIntegerVertices`. -/
@[simp, grind =] theorem hasIntegerVertices_iff {T : Affine.Triangle ℝ ℂ} :
    HasIntegerVertices T ↔ ∀ i : Fin 3, T.points i ∈ integerLatticeComplex := by rfl

/-- Every triangle in `ℂ` with integer vertices has integer or half-integer area. -/
theorem HasIntegerVertices.exists_two_mul_volume_eq_nat {T : Affine.Triangle ℝ ℂ}
    (h : HasIntegerVertices T) : ∃ m : ℕ, 0 < m ∧ 2 * T.volume = (m : ℝ) := by
  obtain ⟨x₀, y₀, hp₀⟩ := mem_integerLatticeComplex_iff.mp (h 0)
  obtain ⟨x₁, y₁, hp₁⟩ := mem_integerLatticeComplex_iff.mp (h 1)
  obtain ⟨x₂, y₂, hp₂⟩ := mem_integerLatticeComplex_iff.mp (h 2)
  have hd01 : dist (T.points 0) (T.points 1) ^ 2 = ((x₀ : ℝ) - x₁) ^ 2 + ((y₀ : ℝ) - y₁) ^ 2 := by
    rw [complex_dist_sq, hp₀, hp₁]; simp
  have hd12 : dist (T.points 1) (T.points 2) ^ 2 = ((x₁ : ℝ) - x₂) ^ 2 + ((y₁ : ℝ) - y₂) ^ 2 := by
    rw [complex_dist_sq, hp₁, hp₂]; simp
  have hd20 : dist (T.points 2) (T.points 0) ^ 2 = ((x₂ : ℝ) - x₀) ^ 2 + ((y₂ : ℝ) - y₀) ^ 2 := by
    rw [complex_dist_sq, hp₂, hp₀]; simp
  let detZ : ℤ := (x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀)
  have h4vol : (2 * T.volume) ^ 2 = (detZ : ℝ) ^ 2 := by
    have hpoly : 16 * T.volume ^ 2 =
        4 * dist (T.points 0) (T.points 1) ^ 2 * dist (T.points 2) (T.points 0) ^ 2 -
          (dist (T.points 0) (T.points 1) ^ 2 + dist (T.points 2) (T.points 0) ^ 2 -
            dist (T.points 1) (T.points 2) ^ 2) ^ 2 := by
      linarith [sixteen_mul_volume_sq_eq T,
        show (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
            dist (T.points 2) (T.points 0)) *
          (-dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) +
            dist (T.points 2) (T.points 0)) *
          (dist (T.points 0) (T.points 1) - dist (T.points 1) (T.points 2) +
            dist (T.points 2) (T.points 0)) *
          (dist (T.points 0) (T.points 1) + dist (T.points 1) (T.points 2) -
            dist (T.points 2) (T.points 0)) =
          4 * dist (T.points 0) (T.points 1) ^ 2 * dist (T.points 2) (T.points 0) ^ 2 -
            (dist (T.points 0) (T.points 1) ^ 2 + dist (T.points 2) (T.points 0) ^ 2 -
              dist (T.points 1) (T.points 2) ^ 2) ^ 2 by ring]
    rw [hd01, hd12, hd20] at hpoly; dsimp [detZ]; push_cast
    linarith [hpoly,
      show 4 * (((x₀ : ℝ) - x₁) ^ 2 + ((y₀ : ℝ) - y₁) ^ 2) *
          (((x₂ : ℝ) - x₀) ^ 2 + ((y₂ : ℝ) - y₀) ^ 2) -
        (((x₀ : ℝ) - x₁) ^ 2 + ((y₀ : ℝ) - y₁) ^ 2 + (((x₂ : ℝ) - x₀) ^ 2 + ((y₂ : ℝ) - y₀) ^ 2) -
          (((x₁ : ℝ) - x₂) ^ 2 + ((y₁ : ℝ) - y₂) ^ 2)) ^ 2 =
        4 * (((x₁ : ℝ) - x₀) * ((y₂ : ℝ) - y₀) - ((y₁ : ℝ) - y₀) * ((x₂ : ℝ) - x₀)) ^ 2 by ring]
  have h2pos : 0 < 2 * T.volume := by positivity [T.volume_pos]
  have habs : 2 * T.volume = (detZ.natAbs : ℝ) := by
    have hsq := congrArg Real.sqrt h4vol
    rwa [Real.sqrt_sq h2pos.le, Real.sqrt_sq_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast] at hsq
  refine ⟨detZ.natAbs, ?_, habs⟩
  by_contra! hm0; rw [Nat.le_zero.mp hm0, Nat.cast_zero] at habs; linarith

private lemma three_mul_sq_ne_sq : ∀ a b : ℕ, 0 < a → 3 * a ^ 2 ≠ b ^ 2
  | a, b, ha, h => by
    obtain ⟨b', rfl⟩ :=
      Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [← h]; exact dvd_mul_right 3 _)
    have ha2 : a ^ 2 = 3 * b' ^ 2 := by linarith [show (3 * b') ^ 2 = 9 * b' ^ 2 by ring]
    obtain ⟨a', rfl⟩ :=
      Nat.prime_three.dvd_of_dvd_pow (n := 2) (by rw [ha2]; exact dvd_mul_right 3 _)
    have : a' < 3 * a' := by omega
    exact three_mul_sq_ne_sq a' b' (by omega)
      (by linarith [show (3 * a') ^ 2 = 9 * a' ^ 2 by ring])

/-- No Eisenstein--Heron triangle can be realized with vertices on `integerLatticeComplex`. -/
theorem IsEisensteinHeronTriangle.not_hasIntegerVertices {T : Affine.Triangle ℝ ℂ}
    (hE : IsEisensteinHeronTriangle T) : ¬ HasIntegerVertices T := by
  intro hI
  obtain ⟨_, n, hn0, hV⟩ := hE; obtain ⟨m, _, hm⟩ := hI.exists_two_mul_volume_eq_nat
  have hsq : ((n : ℝ) * Real.sqrt 3) ^ 2 = (2 * (m : ℝ)) ^ 2 := by
    rw [show (n : ℝ) * Real.sqrt 3 = 4 * T.volume by linarith,
      show 2 * (m : ℝ) = 4 * T.volume by linarith]
  have hrel : (3 * n ^ 2 : ℝ) = ((2 * m) ^ 2 : ℝ) := by
    linear_combination hsq - (n : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  exact three_mul_sq_ne_sq n (2 * m) hn0 (by exact_mod_cast hrel)

/-! ### Concrete Benchmark Triangles and Separation Witnesses -/

private lemma dist_eisensteinCoord_eq (a₁ b₁ a₂ b₂ : ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : (((a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 : ℤ) : ℝ) = r ^ 2) :
    dist (eisensteinCoord a₁ b₁) (eisensteinCoord a₂ b₂) = r :=
  eq_of_dist_sq_eq hr ((dist_sq_eisensteinCoord a₁ b₁ a₂ b₂).trans h)

/-- Unit equilateral triangle `(0, 1, 1 + ω)` on `eisensteinLattice` (side `1`, area `√3 / 4`). -/
noncomputable def unitEisensteinTriangle : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord 1 0, eisensteinCoord 1 1]
  independent := affineIndependent_complex_of_det_ne_zero (by
    simp only [eisensteinCoord_re, eisensteinCoord_im, Int.cast_zero, Int.cast_one]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])

/-- `unitEisensteinTriangle` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_unitEisensteinTriangle :
    HasEisensteinVertices unitEisensteinTriangle := fun i ↦ by
  fin_cases i <;> exact eisensteinCoord_mem _ _

/-- `unitEisensteinTriangle` has side lengths `1`, `1`, `1`. -/
theorem hasSideLengths_unitEisensteinTriangle : HasSideLengths unitEisensteinTriangle 1 1 1 :=
  ⟨Equiv.refl (Fin 3), dist_eisensteinCoord_eq 0 0 1 0 zero_le_one (by norm_num),
    dist_eisensteinCoord_eq 1 0 1 1 zero_le_one (by norm_num),
    dist_eisensteinCoord_eq 1 1 0 0 zero_le_one (by norm_num)⟩

/-- `unitEisensteinTriangle` is perimeter-dominant (`√3 / 4 < 3`). -/
theorem isPerimeterDominant_unitEisensteinTriangle :
    IsPerimeterDominant unitEisensteinTriangle := by
  rw [isPerimeterDominant_iff,
    trianglePerimeter_eq_of_hasSideLengths hasSideLengths_unitEisensteinTriangle]
  nlinarith [volume_sq_eq_of_hasSideLengths hasSideLengths_unitEisensteinTriangle,
    unitEisensteinTriangle.volume_pos]

/-- `unitEisensteinTriangle` is not an `IsEisensteinHeronTriangle`. -/
theorem not_isEisensteinHeronTriangle_unitEisensteinTriangle :
    ¬ IsEisensteinHeronTriangle unitEisensteinTriangle := by
  rintro ⟨hsides, -⟩
  obtain ⟨m, hm0, hm⟩ := hsides 0 1 (by decide)
  have hd : dist (unitEisensteinTriangle.points 0) (unitEisensteinTriangle.points 1) = 1 :=
    dist_eisensteinCoord_eq 0 0 1 0 zero_le_one (by norm_num)
  have hs3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm0]

/-- Equilateral triangle `(0, 2 + ω, 1 + 2ω)` of side `√3` on `eisensteinLattice`. -/
noncomputable def sqrtThreeEisensteinTriangle : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord 2 1, eisensteinCoord 1 2]
  independent := affineIndependent_complex_of_det_ne_zero (by
    simp only [eisensteinCoord_re, eisensteinCoord_im]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])

/-- `sqrtThreeEisensteinTriangle` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_sqrtThreeEisensteinTriangle :
    HasEisensteinVertices sqrtThreeEisensteinTriangle := fun i ↦ by
  fin_cases i <;> exact eisensteinCoord_mem _ _

/-- `sqrtThreeEisensteinTriangle` has side lengths `√3`, `√3`, `√3`. -/
theorem hasSideLengths_sqrtThreeEisensteinTriangle :
    HasSideLengths sqrtThreeEisensteinTriangle (Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 := (Real.sqrt_pos.mpr (by norm_num)).le
  exact ⟨Equiv.refl (Fin 3),
    dist_eisensteinCoord_eq 0 0 2 1 hp (by rw [hs3]; norm_num),
    dist_eisensteinCoord_eq 2 1 1 2 hp (by rw [hs3]; norm_num),
    dist_eisensteinCoord_eq 1 2 0 0 hp (by rw [hs3]; norm_num)⟩

/-- `sqrtThreeEisensteinTriangle` has area `3 * √3 / 4`. -/
theorem volume_sqrtThreeEisensteinTriangle :
    sqrtThreeEisensteinTriangle.volume = 3 * Real.sqrt 3 / 4 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16 := volume_sq_eq_of_hasSideLengths hasSideLengths_sqrtThreeEisensteinTriangle
  have hR : (Real.sqrt 3 + Real.sqrt 3 + Real.sqrt 3) *
      (-Real.sqrt 3 + Real.sqrt 3 + Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 3 + Real.sqrt 3) *
      (Real.sqrt 3 + Real.sqrt 3 - Real.sqrt 3) = 3 * (Real.sqrt 3 ^ 2) ^ 2 := by ring
  have hV2 : 16 * (3 * Real.sqrt 3 / 4) ^ 2 = 9 * Real.sqrt 3 ^ 2 := by ring
  rw [hR, hs3] at h16; rw [hs3] at hV2
  nlinarith [sqrtThreeEisensteinTriangle.volume_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- `sqrtThreeEisensteinTriangle` is both `IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem isEisensteinHeron_and_perimeterDominant_sqrtThreeEisensteinTriangle :
    IsEisensteinHeronTriangle sqrtThreeEisensteinTriangle ∧
      IsPerimeterDominant sqrtThreeEisensteinTriangle := by
  have hS1 : HasSideLengths sqrtThreeEisensteinTriangle ((1 : ℕ) * Real.sqrt 3)
      ((1 : ℕ) * Real.sqrt 3) ((1 : ℕ) * Real.sqrt 3) := by
    simpa using hasSideLengths_sqrtThreeEisensteinTriangle
  have hV : sqrtThreeEisensteinTriangle.volume = (3 : ℕ) * Real.sqrt 3 / 4 := by
    simpa using volume_sqrtThreeEisensteinTriangle
  exact ⟨(isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
    ⟨1, 1, 1, 3, by omega, by omega, by omega, by omega, hS1, hV⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS1 hV).mpr (by omega)⟩

/-- Equable equilateral triangle `(0, 8 + 4ω, 4 + 8ω)` of side `4√3` on `eisensteinLattice`. -/
noncomputable def equableEisensteinTriangle : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord 8 4, eisensteinCoord 4 8]
  independent := affineIndependent_complex_of_det_ne_zero (by
    simp only [eisensteinCoord_re, eisensteinCoord_im]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])

/-- `equableEisensteinTriangle` has Eisenstein vertices, is `IsEisensteinHeronTriangle`, and is
`IsEquable` (hence not `IsPerimeterDominant`). -/
theorem isEquable_equableEisensteinTriangle :
    HasEisensteinVertices equableEisensteinTriangle ∧
      IsEisensteinHeronTriangle equableEisensteinTriangle ∧
      IsEquable equableEisensteinTriangle := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ ((4 : ℕ) : ℝ) * Real.sqrt 3 := by positivity
  have hsq48 : (((4 : ℕ) : ℝ) * Real.sqrt 3) ^ 2 = 48 := by rw [mul_pow, hs3]; norm_num
  have hS : HasSideLengths equableEisensteinTriangle ((4 : ℕ) * Real.sqrt 3)
      ((4 : ℕ) * Real.sqrt 3) ((4 : ℕ) * Real.sqrt 3) :=
    ⟨Equiv.refl (Fin 3),
      dist_eisensteinCoord_eq 0 0 8 4 hp (by rw [hsq48]; norm_num),
      dist_eisensteinCoord_eq 8 4 4 8 hp (by rw [hsq48]; norm_num),
      dist_eisensteinCoord_eq 4 8 0 0 hp (by rw [hsq48]; norm_num)⟩
  have h16 := volume_sq_eq_of_hasSideLengths hS
  have hV : equableEisensteinTriangle.volume = (48 : ℕ) * Real.sqrt 3 / 4 := by
    push_cast at h16 ⊢
    have hR : (4 * Real.sqrt 3 + 4 * Real.sqrt 3 + 4 * Real.sqrt 3) *
        (-(4 * Real.sqrt 3) + 4 * Real.sqrt 3 + 4 * Real.sqrt 3) *
        (4 * Real.sqrt 3 - 4 * Real.sqrt 3 + 4 * Real.sqrt 3) *
        (4 * Real.sqrt 3 + 4 * Real.sqrt 3 - 4 * Real.sqrt 3) = 768 * (Real.sqrt 3 ^ 2) ^ 2 := by
      ring
    have hV2 : 16 * (48 * Real.sqrt 3 / 4) ^ 2 = 2304 * Real.sqrt 3 ^ 2 := by ring
    rw [hR, hs3] at h16; rw [hs3] at hV2
    nlinarith [equableEisensteinTriangle.volume_pos,
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  refine ⟨fun i ↦ by fin_cases i <;> exact eisensteinCoord_mem _ _,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨4, 4, 4, 48, by omega, by omega, by omega, by omega, hS, hV⟩, ?_⟩
  rw [isEquable_iff, trianglePerimeter_eq_of_hasSideLengths hS, hV]; push_cast; ring

/-- Classic $(3, 4, 5)$ right triangle `(0, 3, 4i)` on `integerLatticeComplex`. -/
noncomputable def threeFourFiveTriangle : Affine.Triangle ℝ ℂ where
  points := ![0, 3, 4 * Complex.I]
  independent := affineIndependent_complex_of_det_ne_zero (by norm_num)

/-- `threeFourFiveTriangle` has integer vertices, is a Heron triangle, and is perimeter-dominant. -/
theorem isHeron_and_perimeterDominant_threeFourFiveTriangle :
    HasIntegerVertices threeFourFiveTriangle ∧ IsHeronTriangle threeFourFiveTriangle ∧
      IsPerimeterDominant threeFourFiveTriangle := by
  have hI : HasIntegerVertices threeFourFiveTriangle := fun i ↦ by
    fin_cases i <;> dsimp [threeFourFiveTriangle] <;> rw [mem_integerLatticeComplex_iff]
    exacts [⟨0, 0, by simp⟩, ⟨3, 0, by simp⟩, ⟨0, 4, by simp⟩]
  have hS : HasSideLengths threeFourFiveTriangle ((3 : ℕ) : ℝ) ((5 : ℕ) : ℝ) ((4 : ℕ) : ℝ) := by
    refine ⟨Equiv.refl (Fin 3), eq_of_dist_sq_eq (by positivity) ?_,
      eq_of_dist_sq_eq (by positivity) ?_, eq_of_dist_sq_eq (by positivity) ?_⟩
    · change dist (0 : ℂ) 3 ^ 2 = ((3 : ℕ) : ℝ) ^ 2; rw [complex_dist_sq]; norm_num
    · change dist (3 : ℂ) (4 * Complex.I) ^ 2 = ((5 : ℕ) : ℝ) ^ 2; rw [complex_dist_sq]; norm_num
    · change dist (4 * Complex.I : ℂ) 0 ^ 2 = ((4 : ℕ) : ℝ) ^ 2; rw [complex_dist_sq]; norm_num
  have h16 := volume_sq_eq_of_hasSideLengths hS
  have hV : threeFourFiveTriangle.volume = ((6 : ℕ) : ℝ) := by
    push_cast at h16 ⊢; nlinarith [threeFourFiveTriangle.volume_pos]
  refine ⟨hI, (isHeronTriangle_iff_hasSideLengths _).mpr
    ⟨3, 5, 4, 6, by omega, by omega, by omega, by omega, hS, hV⟩, ?_⟩
  rw [isPerimeterDominant_iff, trianglePerimeter_eq_of_hasSideLengths hS, hV]; norm_num

end Papers.arxiv_2312_10866
