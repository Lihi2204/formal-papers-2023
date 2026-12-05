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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Papers.arxiv_2312_10866.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Eisenstein Lattice: Equilateral Tiling, Realizability, and Explicit Families

Complete formalization under standard Lean axioms of the geometric and arithmetic theory of the
Eisenstein lattice and its perimeter-dominant triangles for Christian Aebi and Grant Cairns,
*Less than Equable Triangles on the Eisenstein lattice* (`arXiv:2312.10866`):

* **Equilateral unit-triangle tiling of $\mathbb{C}$ and lattice area invariants**:
  `upwardUnitTile` and `downwardUnitTile` form unit-side equilateral triangles of area
  $\frac{\sqrt{3}}{4}$ whose closed convex hulls cover $\mathbb{C}$ (`iUnion_unitTile_convexHull`)
  and whose vertex set equals `eisensteinLattice` (`unitTile_vertices_eq_eisensteinLattice`).
  Every triangle with vertices on `eisensteinLattice` has area in
  $\frac{\sqrt{3}}{4}\mathbb{N}_{>0}$
  (`HasEisensteinVertices.exists_volume_eq_mul_sqrt_three_div_four`), reducing
  `IsEisensteinHeronTriangle` on `eisensteinLattice` to the side-length condition
  (`hasEisensteinVertices_isEisensteinHeronTriangle_iff`).
* **General realizability on the Eisenstein lattice**:
  every `IsEisensteinHeronTriangle` in an arbitrary Euclidean affine space admits a side-length-,
  perimeter-, and area-preserving realization `T' : Affine.Triangle ℝ ℂ` with vertices in
  `eisensteinLattice` (`IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices`), proved
  via Euclidean norm factorization in the Eisenstein integer ring $\mathbb{Z}[\tau]$.
* **Closed-form lattice realizations of the infinite families and the five illustrated examples**:
  explicit `eisensteinLattice` constructions `caseAEisensteinTriangle`, `caseBEisensteinTriangle`,
  and `caseCEisensteinTriangle` for all positive integer solutions $(x, y)$ of the three Pell-type
  equations, together with exact coordinate, side-length, area, perimeter-dominance, and
  equilaterality/scalene theorems for all five plotted triangles (`fig1EquilateralOne`,
  `fig1EquilateralTwo`, `fig1EquilateralThree`, `fig1IsoscelesSeven`, `fig1ScaleneThreeFiveSeven`).

## Main declarations

* `Papers.arxiv_2312_10866.upwardUnitTile`, `Papers.arxiv_2312_10866.downwardUnitTile`,
  `Papers.arxiv_2312_10866.iUnion_unitTile_convexHull`,
  `Papers.arxiv_2312_10866.unitTile_vertices_eq_eisensteinLattice`.
* `Papers.arxiv_2312_10866.HasEisensteinVertices.exists_volume_eq_mul_sqrt_three_div_four`,
  `Papers.arxiv_2312_10866.hasEisensteinVertices_isEisensteinHeronTriangle_iff`.
* `Papers.arxiv_2312_10866.IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices`,
  `Papers.arxiv_2312_10866.IsEisensteinHeronTriangle.exists_lattice_isPerimeterDominant`.
* `Papers.arxiv_2312_10866.caseAEisensteinTriangle`,
  `Papers.arxiv_2312_10866.caseBEisensteinTriangle`,
  `Papers.arxiv_2312_10866.caseCEisensteinTriangle`.
* `Papers.arxiv_2312_10866.fig1EquilateralOne`, `Papers.arxiv_2312_10866.fig1EquilateralTwo`,
  `Papers.arxiv_2312_10866.fig1EquilateralThree`, `Papers.arxiv_2312_10866.fig1IsoscelesSeven`,
  `Papers.arxiv_2312_10866.fig1ScaleneThreeFiveSeven`.

## Source correspondence

* `main.tex` (`arXiv:2312.10866`):
  - Section 3, *The Eisenstein Lattice* (lines 241--246):
    - Equilateral unit-triangle tiling characterization of the Eisenstein lattice (line 244):
      `upwardUnitTile`, `downwardUnitTile`, `upwardUnitTile_equilateral`,
      `downwardUnitTile_equilateral`, `volume_upwardUnitTile`, `volume_downwardUnitTile`,
      `iUnion_unitTile_convexHull`, `unitTile_vertices_eq_eisensteinLattice`,
      `HasEisensteinVertices.exists_volume_eq_mul_sqrt_three_div_four`,
      `hasEisensteinVertices_isEisensteinHeronTriangle_iff`.
    - Realizability of all triangles with sides in $\sqrt{3}\mathbb{N}$ and area in
      $\frac{\sqrt{3}}{4}\mathbb{N}$ on the Eisenstein lattice (line 244, citing `\cite{AC2}`):
      `IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices`,
      `IsEisensteinHeronTriangle.exists_lattice_isPerimeterDominant`.
  - Section 2, Theorem (`\label{T:main}`, lines 60--68) and Remark 1 / Table 2 (`\label{T}`,
    lines 137--153): closed-form Eisenstein lattice realizations `caseAEisensteinTriangle`,
    `caseBEisensteinTriangle`, and `caseCEisensteinTriangle`.
  - Figure 1 (`\label{F}`, TikZ code lines 167--237 and Section 3 description lines 244--245):
    - `blue!40` (`(8, 0) -- (8+3/2, √3/2) -- (8, √3)`, lines 213--221): `fig1EquilateralOne`.
    - `blue!30` (`(9, √3) -- (12, 2√3) -- (9, 3√3)`, lines 203--211): `fig1EquilateralTwo`.
    - `blue!20` (`(8, 3√3) -- (8+9/2, 9√3/2) -- (8, 6√3)`, lines 193--201): `fig1EquilateralThree`.
    - `green` (`(0, 0) -- (2+11/2, 11√3/2) -- (-2+13/2, 13√3/2)`, lines 173--181):
      `fig1IsoscelesSeven`.
    - `red` (`(0, 0) -- (2+11/2, 11√3/2) -- (5+5/2, 5√3/2)`, lines 183--191):
      `fig1ScaleneThreeFiveSeven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10866

/-! ### Private Planar Geometry and Arithmetic Helpers -/

private lemma eq_of_dist_sq_eq' {P : Type*} [PseudoMetricSpace P] {x y : P} {r : ℝ}
    (hr : 0 ≤ r) (h : dist x y ^ 2 = r ^ 2) : dist x y = r := by
  nlinarith [@dist_nonneg _ _ x y]

private lemma dist_eisensteinCoord_eq_of_sq (a₁ b₁ a₂ b₂ : ℤ) {r : ℝ} (hr : 0 ≤ r)
    (h : (((a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 : ℤ) : ℝ) = r ^ 2) :
    dist (eisensteinCoord a₁ b₁) (eisensteinCoord a₂ b₂) = r :=
  eq_of_dist_sq_eq' hr ((dist_sq_eisensteinCoord a₁ b₁ a₂ b₂).trans h)

private lemma affineIndependent_of_det_ne_zero {p₀ p₁ p₂ : ℂ}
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

private lemma affineIndependent_eisensteinCoord {a₀ b₀ a₁ b₁ a₂ b₂ : ℤ}
    (hdet : (a₁ - a₀) * (b₂ - b₀) - (b₁ - b₀) * (a₂ - a₀) ≠ 0) :
    AffineIndependent ℝ ![eisensteinCoord a₀ b₀, eisensteinCoord a₁ b₁, eisensteinCoord a₂ b₂] := by
  refine affineIndependent_of_det_ne_zero ?_
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcast : (((a₁ - a₀) * (b₂ - b₀) - (b₁ - b₀) * (a₂ - a₀) : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr hdet
  have heq : ((a₁ : ℝ) - b₁ / 2 - ((a₀ : ℝ) - b₀ / 2)) * (b₂ * Real.sqrt 3 / 2 -
        b₀ * Real.sqrt 3 / 2) -
      (b₁ * Real.sqrt 3 / 2 - b₀ * Real.sqrt 3 / 2) *
        ((a₂ : ℝ) - b₂ / 2 - ((a₀ : ℝ) - b₀ / 2)) =
      (((a₁ - a₀) * (b₂ - b₀) - (b₁ - b₀) * (a₂ - a₀) : ℤ) : ℝ) * (Real.sqrt 3 / 2) := by
    push_cast; ring
  rw [heq]
  exact mul_ne_zero hcast (div_ne_zero hs3 two_ne_zero)

private lemma hasEisensteinVertices_mk {a₀ b₀ a₁ b₁ a₂ b₂ : ℤ}
    {h : AffineIndependent ℝ
      ![eisensteinCoord a₀ b₀, eisensteinCoord a₁ b₁, eisensteinCoord a₂ b₂]} :
    HasEisensteinVertices
      ⟨![eisensteinCoord a₀ b₀, eisensteinCoord a₁ b₁, eisensteinCoord a₂ b₂], h⟩ := by
  rw [hasEisensteinVertices_iff]
  intro i; fin_cases i <;> exact eisensteinCoord_mem _ _

private lemma hasSideLengths_mk_sqrt3 {a₀ b₀ a₁ b₁ a₂ b₂ : ℤ}
    {h : AffineIndependent ℝ
      ![eisensteinCoord a₀ b₀, eisensteinCoord a₁ b₁, eisensteinCoord a₂ b₂]}
    {m₀₁ m₁₂ m₂₀ : ℕ}
    (h01 : (a₀ - a₁) ^ 2 - (a₀ - a₁) * (b₀ - b₁) + (b₀ - b₁) ^ 2 = 3 * (m₀₁ : ℤ) ^ 2)
    (h12 : (a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 = 3 * (m₁₂ : ℤ) ^ 2)
    (h20 : (a₂ - a₀) ^ 2 - (a₂ - a₀) * (b₂ - b₀) + (b₂ - b₀) ^ 2 = 3 * (m₂₀ : ℤ) ^ 2) :
    HasSideLengths ⟨![eisensteinCoord a₀ b₀, eisensteinCoord a₁ b₁, eisensteinCoord a₂ b₂], h⟩
      ((m₀₁ : ℝ) * Real.sqrt 3) ((m₁₂ : ℝ) * Real.sqrt 3) ((m₂₀ : ℝ) * Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hasSideLengths_iff]
  exact ⟨Equiv.refl (Fin 3),
    dist_eisensteinCoord_eq_of_sq a₀ b₀ a₁ b₁ (by positivity)
      (by rw [h01, mul_pow, hs3]; push_cast; ring),
    dist_eisensteinCoord_eq_of_sq a₁ b₁ a₂ b₂ (by positivity)
      (by rw [h12, mul_pow, hs3]; push_cast; ring),
    dist_eisensteinCoord_eq_of_sq a₂ b₂ a₀ b₀ (by positivity)
      (by rw [h20, mul_pow, hs3]; push_cast; ring)⟩

private lemma volume_of_hasSideLengths_mul_sqrt3 {T : Affine.Triangle ℝ ℂ} {a b c n : ℕ}
    (hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((b : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3))
    (hn : (n : ℤ) ^ 2 =
      3 * ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c)) :
    T.volume = (n : ℝ) * Real.sqrt 3 / 4 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16 := volume_sq_eq_of_hasSideLengths hS
  have hR : ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      (-((a : ℝ) * Real.sqrt 3) + (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 - (b : ℝ) * Real.sqrt 3 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3 - (c : ℝ) * Real.sqrt 3) =
      ((a : ℝ) + b + c) * (-(a : ℝ) + b + c) * ((a : ℝ) - b + c) * ((a : ℝ) + b - c) *
        (Real.sqrt 3 ^ 2) ^ 2 := by ring
  have hnR : (n : ℝ) ^ 2 =
      3 * ((a : ℝ) + b + c) * (-(a : ℝ) + b + c) * ((a : ℝ) - b + c) * ((a : ℝ) + b - c) := by
    exact_mod_cast hn
  have hrhs : ((n : ℝ) * Real.sqrt 3) ^ 2 = 3 * (n : ℝ) ^ 2 := by rw [mul_pow, hs3]; ring
  rw [hR, hs3] at h16
  have hsq : (4 * T.volume) ^ 2 = ((n : ℝ) * Real.sqrt 3) ^ 2 := by
    linarith [h16, hnR, hrhs]
  have h4eq : 4 * T.volume = (n : ℝ) * Real.sqrt 3 := by
    nlinarith [T.volume_pos, show 0 ≤ (n : ℝ) * Real.sqrt 3 by positivity]
  linarith

private lemma equilateral_of_hasSideLengths {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {T : Affine.Triangle ℝ P} {r : ℝ}
    (h : HasSideLengths T r r r) : T.Equilateral := by
  refine ⟨r, fun i j hij ↦ ?_⟩
  rcases h.dist_points_eq_or hij with hd | hd | hd <;> exact hd

private lemma two_dvd_of_two_dvd_sq {m : ℤ} (h : (2 : ℤ) ∣ m ^ 2) : (2 : ℤ) ∣ m := by
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · obtain ⟨c, hc⟩ := h
    let q := m / 2
    have hm : m = 2 * q + 1 := by dsimp [q]; linarith [Int.mul_ediv_add_emod m 2]
    have hsq : m ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by rw [hm]; ring
    omega

private lemma mem_convexHull_three {p₀ p₁ p₂ : ℂ} {s : Set ℂ}
    (hp₀ : p₀ ∈ s) (hp₁ : p₁ ∈ s) (hp₂ : p₂ ∈ s) {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ convexHull ℝ s := by
  have hc := convex_convexHull ℝ s
  have hsub := subset_convexHull ℝ s
  by_cases h1 : w₂ = 1
  · have hz₀ : w₀ = 0 := by linarith
    have hz₁ : w₁ = 0 := by linarith
    simpa [h1, hz₀, hz₁] using hsub hp₂
  · have hpos : 0 < 1 - w₂ := by
      have : w₂ < 1 := lt_of_le_of_ne (by linarith) h1
      linarith
    let q : ℂ := (w₀ / (1 - w₂)) • p₀ + (w₁ / (1 - w₂)) • p₁
    have hq : q ∈ convexHull ℝ s := hc (hsub hp₀) (hsub hp₁) (div_nonneg hw₀ hpos.le)
      (div_nonneg hw₁ hpos.le) (by rw [← add_div, div_eq_one_iff_eq hpos.ne']; linarith)
    have hcomb : (1 - w₂) • q + w₂ • p₂ ∈ convexHull ℝ s :=
      hc hq (hsub hp₂) hpos.le hw₂ (by ring)
    have h0 : (1 - w₂) * (w₀ / (1 - w₂)) = w₀ := mul_div_cancel₀ _ hpos.ne'
    have h1' : (1 - w₂) * (w₁ / (1 - w₂)) = w₁ := mul_div_cancel₀ _ hpos.ne'
    have heq : (1 - w₂) • q + w₂ • p₂ = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
      apply Complex.ext
      · simp only [q, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        linear_combination p₀.re * h0 + p₁.re * h1'
      · simp only [q, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linear_combination p₀.im * h0 + p₁.im * h1'
    rwa [← heq]

/-! ### Section 1: Equilateral Unit-Triangle Tiling and Eisenstein Lattice Area Invariants -/

/-- Upward-pointing unit equilateral tile on `eisensteinLattice` at integer coordinates `(a, b)`,
with vertices `eisensteinCoord a b`, `eisensteinCoord (a + 1) b`, and
`eisensteinCoord (a + 1) (b + 1)`. -/
noncomputable def upwardUnitTile (a b : ℤ) : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord a b, eisensteinCoord (a + 1) b, eisensteinCoord (a + 1) (b + 1)]
  independent := affineIndependent_eisensteinCoord (by omega)

/-- Vertex formula for `upwardUnitTile a b`. -/
theorem upwardUnitTile_points (a b : ℤ) :
    (upwardUnitTile a b).points =
      ![eisensteinCoord a b, eisensteinCoord (a + 1) b, eisensteinCoord (a + 1) (b + 1)] := by rfl

/-- Zeroth vertex of `upwardUnitTile a b`. -/
@[simp, grind =] theorem upwardUnitTile_points_zero (a b : ℤ) :
    (upwardUnitTile a b).points 0 = eisensteinCoord a b := by rfl

/-- First vertex of `upwardUnitTile a b`. -/
@[simp, grind =] theorem upwardUnitTile_points_one (a b : ℤ) :
    (upwardUnitTile a b).points 1 = eisensteinCoord (a + 1) b := by rfl

/-- Second vertex of `upwardUnitTile a b`. -/
@[simp, grind =] theorem upwardUnitTile_points_two (a b : ℤ) :
    (upwardUnitTile a b).points 2 = eisensteinCoord (a + 1) (b + 1) := by rfl

/-- Downward-pointing unit equilateral tile on `eisensteinLattice` at integer coordinates `(a, b)`,
with vertices `eisensteinCoord a b`, `eisensteinCoord (a + 1) (b + 1)`, and
`eisensteinCoord a (b + 1)`. -/
noncomputable def downwardUnitTile (a b : ℤ) : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord a b, eisensteinCoord (a + 1) (b + 1), eisensteinCoord a (b + 1)]
  independent := affineIndependent_eisensteinCoord (by omega)

/-- Vertex formula for `downwardUnitTile a b`. -/
theorem downwardUnitTile_points (a b : ℤ) :
    (downwardUnitTile a b).points =
      ![eisensteinCoord a b, eisensteinCoord (a + 1) (b + 1), eisensteinCoord a (b + 1)] := by rfl

/-- Zeroth vertex of `downwardUnitTile a b`. -/
@[simp, grind =] theorem downwardUnitTile_points_zero (a b : ℤ) :
    (downwardUnitTile a b).points 0 = eisensteinCoord a b := by rfl

/-- First vertex of `downwardUnitTile a b`. -/
@[simp, grind =] theorem downwardUnitTile_points_one (a b : ℤ) :
    (downwardUnitTile a b).points 1 = eisensteinCoord (a + 1) (b + 1) := by rfl

/-- Second vertex of `downwardUnitTile a b`. -/
@[simp, grind =] theorem downwardUnitTile_points_two (a b : ℤ) :
    (downwardUnitTile a b).points 2 = eisensteinCoord a (b + 1) := by rfl

/-- Every `upwardUnitTile a b` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_upwardUnitTile (a b : ℤ) :
    HasEisensteinVertices (upwardUnitTile a b) := hasEisensteinVertices_mk

/-- Every `downwardUnitTile a b` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_downwardUnitTile (a b : ℤ) :
    HasEisensteinVertices (downwardUnitTile a b) := hasEisensteinVertices_mk

/-- Every `upwardUnitTile a b` has side lengths `1`, `1`, `1`. -/
theorem hasSideLengths_upwardUnitTile (a b : ℤ) :
    HasSideLengths (upwardUnitTile a b) 1 1 1 := by
  rw [hasSideLengths_iff]
  exact ⟨Equiv.refl (Fin 3),
    dist_eisensteinCoord_eq_of_sq a b (a + 1) b zero_le_one (by push_cast; ring),
    dist_eisensteinCoord_eq_of_sq (a + 1) b (a + 1) (b + 1) zero_le_one (by push_cast; ring),
    dist_eisensteinCoord_eq_of_sq (a + 1) (b + 1) a b zero_le_one (by push_cast; ring)⟩

/-- Every `downwardUnitTile a b` has side lengths `1`, `1`, `1`. -/
theorem hasSideLengths_downwardUnitTile (a b : ℤ) :
    HasSideLengths (downwardUnitTile a b) 1 1 1 := by
  rw [hasSideLengths_iff]
  exact ⟨Equiv.refl (Fin 3),
    dist_eisensteinCoord_eq_of_sq a b (a + 1) (b + 1) zero_le_one (by push_cast; ring),
    dist_eisensteinCoord_eq_of_sq (a + 1) (b + 1) a (b + 1) zero_le_one (by push_cast; ring),
    dist_eisensteinCoord_eq_of_sq a (b + 1) a b zero_le_one (by push_cast; ring)⟩

/-- Distinct vertices of `upwardUnitTile a b` lie at Euclidean distance `1`. -/
theorem dist_upwardUnitTile_eq_one (a b : ℤ) {i j : Fin 3} (hij : i ≠ j) :
    dist ((upwardUnitTile a b).points i) ((upwardUnitTile a b).points j) = 1 := by
  rcases (hasSideLengths_upwardUnitTile a b).dist_points_eq_or hij with h | h | h <;> exact h

/-- Distinct vertices of `downwardUnitTile a b` lie at Euclidean distance `1`. -/
theorem dist_downwardUnitTile_eq_one (a b : ℤ) {i j : Fin 3} (hij : i ≠ j) :
    dist ((downwardUnitTile a b).points i) ((downwardUnitTile a b).points j) = 1 := by
  rcases (hasSideLengths_downwardUnitTile a b).dist_points_eq_or hij with h | h | h <;> exact h

/-- Every `upwardUnitTile a b` is an equilateral triangle. -/
theorem upwardUnitTile_equilateral (a b : ℤ) : (upwardUnitTile a b).Equilateral :=
  equilateral_of_hasSideLengths (hasSideLengths_upwardUnitTile a b)

/-- Every `downwardUnitTile a b` is an equilateral triangle. -/
theorem downwardUnitTile_equilateral (a b : ℤ) : (downwardUnitTile a b).Equilateral :=
  equilateral_of_hasSideLengths (hasSideLengths_downwardUnitTile a b)

/-- Every `upwardUnitTile a b` has area $\frac{\sqrt{3}}{4}$. -/
@[simp] theorem volume_upwardUnitTile (a b : ℤ) :
    (upwardUnitTile a b).volume = Real.sqrt 3 / 4 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16 := volume_sq_eq_of_hasSideLengths (hasSideLengths_upwardUnitTile a b)
  have hsq : (upwardUnitTile a b).volume ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by nlinarith
  nlinarith [(upwardUnitTile a b).volume_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Every `downwardUnitTile a b` has area $\frac{\sqrt{3}}{4}$. -/
@[simp] theorem volume_downwardUnitTile (a b : ℤ) :
    (downwardUnitTile a b).volume = Real.sqrt 3 / 4 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16 := volume_sq_eq_of_hasSideLengths (hasSideLengths_downwardUnitTile a b)
  have hsq : (downwardUnitTile a b).volume ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by nlinarith
  nlinarith [(downwardUnitTile a b).volume_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- **Equilateral unit-triangle tiling of $\mathbb{C}$**: the closed convex hulls of all upward and
downward unit Eisenstein tiles cover the complex plane. -/
theorem iUnion_unitTile_convexHull :
    (⋃ a : ℤ, ⋃ b : ℤ,
      (convexHull ℝ (Set.range (upwardUnitTile a b).points) ∪
        convexHull ℝ (Set.range (downwardUnitTile a b).points))) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let t : ℝ := 2 * z.im / Real.sqrt 3
  let s : ℝ := z.re + t / 2
  let a : ℤ := ⌊s⌋
  let b : ℤ := ⌊t⌋
  let u : ℝ := s - (a : ℝ)
  let v : ℝ := t - (b : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le s)
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le t)
  have hv1 : v ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have ht_im : t * (Real.sqrt 3 / 2) = z.im := by dsimp [t]; field_simp [hs3_pos.ne']
  have hz_decomp : z = eisensteinCoord a b + u • (1 : ℂ) + v • eisensteinOmega := by
    apply Complex.ext
    · simp only [Complex.add_re, eisensteinCoord_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, eisensteinOmega_re,
        eisensteinOmega_im]
      dsimp [u, v, s]; ring
    · simp only [Complex.add_im, eisensteinCoord_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, eisensteinOmega_re,
        eisensteinOmega_im]
      dsimp [u, v]; linear_combination -ht_im
  refine ⟨a, b, ?_⟩
  rcases le_total v u with hvu | huv
  · left
    have heq : z = (1 - u) • (upwardUnitTile a b).points 0 +
        (u - v) • (upwardUnitTile a b).points 1 + v • (upwardUnitTile a b).points 2 := by
      rw [hz_decomp]
      simp only [upwardUnitTile_points_zero, upwardUnitTile_points_one, upwardUnitTile_points_two,
        eisensteinCoord_def, Int.cast_add, Int.cast_one, Complex.real_smul]
      push_cast; ring
    rw [heq]
    exact mem_convexHull_three (s := Set.range (upwardUnitTile a b).points)
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (by linarith) (by linarith) hv0 (by ring)
  · right
    have heq : z = (1 - v) • (downwardUnitTile a b).points 0 +
        u • (downwardUnitTile a b).points 1 + (v - u) • (downwardUnitTile a b).points 2 := by
      rw [hz_decomp]
      simp only [downwardUnitTile_points_zero, downwardUnitTile_points_one,
        downwardUnitTile_points_two, eisensteinCoord_def, Int.cast_add, Int.cast_one,
        Complex.real_smul]
      push_cast; ring
    rw [heq]
    exact mem_convexHull_three (s := Set.range (downwardUnitTile a b).points)
      ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (by linarith) hu0 (by linarith) (by ring)

/-- The set of vertices of the equilateral unit-triangle tiling of $\mathbb{C}$ is exactly
`eisensteinLattice`. -/
theorem unitTile_vertices_eq_eisensteinLattice :
    (⋃ a : ℤ, ⋃ b : ℤ,
      (Set.range (upwardUnitTile a b).points ∪ Set.range (downwardUnitTile a b).points)) =
      (eisensteinLattice : Set ℂ) := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_range, SetLike.mem_coe]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨a, b, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact hasEisensteinVertices_iff.mp (hasEisensteinVertices_upwardUnitTile a b) i
    · exact hasEisensteinVertices_iff.mp (hasEisensteinVertices_downwardUnitTile a b) i
  · obtain ⟨a, b, h⟩ := mem_eisensteinLattice_iff.mp hz
    rw [← eisensteinCoord_def] at h
    exact ⟨a, b, Or.inl ⟨0, (upwardUnitTile_points_zero a b).trans h.symm⟩⟩

/-- Squared Euclidean distance between any two vertices of a triangle on `eisensteinLattice` is a
natural number. -/
theorem HasEisensteinVertices.exists_dist_sq_eq_nat {T : Affine.Triangle ℝ ℂ}
    (h : HasEisensteinVertices T) (i j : Fin 3) :
    ∃ k : ℕ, dist (T.points i) (T.points j) ^ 2 = (k : ℝ) := by
  rw [hasEisensteinVertices_iff] at h
  obtain ⟨a₁, b₁, hp₁⟩ := mem_eisensteinLattice_iff.mp (h i)
  obtain ⟨a₂, b₂, hp₂⟩ := mem_eisensteinLattice_iff.mp (h j)
  rw [← eisensteinCoord_def] at hp₁ hp₂
  let m : ℤ := (a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2
  have hm : 0 ≤ m := by
    have h4 : 4 * m = (2 * (a₁ - a₂) - (b₁ - b₂)) ^ 2 + 3 * (b₁ - b₂) ^ 2 := by dsimp [m]; ring
    nlinarith [sq_nonneg (2 * (a₁ - a₂) - (b₁ - b₂)), sq_nonneg (b₁ - b₂)]
  have hm_cast : (m : ℝ) = (m.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm).symm
  exact ⟨m.toNat, by rw [hp₁, hp₂, dist_sq_eisensteinCoord]; exact hm_cast⟩

/-- **Area invariant of Eisenstein lattice triangles**: every triangle in $\mathbb{C}$ with
vertices in `eisensteinLattice` has area of the form $\frac{n\sqrt{3}}{4}$ for a positive natural
number $n$. -/
theorem HasEisensteinVertices.exists_volume_eq_mul_sqrt_three_div_four {T : Affine.Triangle ℝ ℂ}
    (h : HasEisensteinVertices T) :
    ∃ n : ℕ, 0 < n ∧ T.volume = (n : ℝ) * Real.sqrt 3 / 4 := by
  rw [hasEisensteinVertices_iff] at h
  obtain ⟨a₀, b₀, hp₀⟩ := mem_eisensteinLattice_iff.mp (h 0)
  obtain ⟨a₁, b₁, hp₁⟩ := mem_eisensteinLattice_iff.mp (h 1)
  obtain ⟨a₂, b₂, hp₂⟩ := mem_eisensteinLattice_iff.mp (h 2)
  rw [← eisensteinCoord_def] at hp₀ hp₁ hp₂
  have hd01 : dist (T.points 0) (T.points 1) ^ 2 =
      (((a₀ - a₁) ^ 2 - (a₀ - a₁) * (b₀ - b₁) + (b₀ - b₁) ^ 2 : ℤ) : ℝ) := by
    rw [hp₀, hp₁, dist_sq_eisensteinCoord]
  have hd12 : dist (T.points 1) (T.points 2) ^ 2 =
      (((a₁ - a₂) ^ 2 - (a₁ - a₂) * (b₁ - b₂) + (b₁ - b₂) ^ 2 : ℤ) : ℝ) := by
    rw [hp₁, hp₂, dist_sq_eisensteinCoord]
  have hd20 : dist (T.points 2) (T.points 0) ^ 2 =
      (((a₂ - a₀) ^ 2 - (a₂ - a₀) * (b₂ - b₀) + (b₂ - b₀) ^ 2 : ℤ) : ℝ) := by
    rw [hp₂, hp₀, dist_sq_eisensteinCoord]
  let detZ : ℤ := (a₁ - a₀) * (b₂ - b₀) - (b₁ - b₀) * (a₂ - a₀)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h16_eq : 16 * T.volume ^ 2 = 3 * (detZ : ℝ) ^ 2 := by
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
    rw [hd01, hd12, hd20] at hpoly
    dsimp [detZ]; push_cast at hpoly ⊢
    linarith [hpoly,
      show 4 * (((a₀ : ℝ) - a₁) ^ 2 - ((a₀ : ℝ) - a₁) * ((b₀ : ℝ) - b₁) + ((b₀ : ℝ) - b₁) ^ 2) *
          (((a₂ : ℝ) - a₀) ^ 2 - ((a₂ : ℝ) - a₀) * ((b₂ : ℝ) - b₀) + ((b₂ : ℝ) - b₀) ^ 2) -
        (((a₀ : ℝ) - a₁) ^ 2 - ((a₀ : ℝ) - a₁) * ((b₀ : ℝ) - b₁) + ((b₀ : ℝ) - b₁) ^ 2 +
          (((a₂ : ℝ) - a₀) ^ 2 - ((a₂ : ℝ) - a₀) * ((b₂ : ℝ) - b₀) + ((b₂ : ℝ) - b₀) ^ 2) -
          (((a₁ : ℝ) - a₂) ^ 2 - ((a₁ : ℝ) - a₂) * ((b₁ : ℝ) - b₂) + ((b₁ : ℝ) - b₂) ^ 2)) ^ 2 =
        3 * (((a₁ : ℝ) - a₀) * ((b₂ : ℝ) - b₀) - ((b₁ : ℝ) - b₀) * ((a₂ : ℝ) - a₀)) ^ 2 by ring]
  have hnat_sq : (detZ.natAbs : ℝ) ^ 2 = (detZ : ℝ) ^ 2 := by
    have habs : ((detZ.natAbs : ℤ) : ℝ) = |(detZ : ℝ)| := by
      rw [← Int.abs_eq_natAbs, Int.cast_abs]
    calc (detZ.natAbs : ℝ) ^ 2 = |(detZ : ℝ)| ^ 2 := by rw [← habs]; simp
      _ = (detZ : ℝ) ^ 2 := sq_abs _
  have hrhs_sq : ((detZ.natAbs : ℝ) * Real.sqrt 3) ^ 2 = 3 * (detZ : ℝ) ^ 2 := by
    rw [mul_pow, hs3_sq, hnat_sq]; ring
  have h4pos : 0 < 4 * T.volume := by positivity [T.volume_pos]
  have h4eq : 4 * T.volume = (detZ.natAbs : ℝ) * Real.sqrt 3 := by
    nlinarith [h16_eq, hrhs_sq, show 0 ≤ (detZ.natAbs : ℝ) * Real.sqrt 3 by positivity]
  refine ⟨detZ.natAbs, ?_, by linarith⟩
  by_contra! hm0
  rw [Nat.le_zero.mp hm0, Nat.cast_zero, zero_mul] at h4eq
  linarith

/-- On `eisensteinLattice`, `IsEisensteinHeronTriangle T` reduces to all three side lengths lying in
$\sqrt{3}\,\mathbb{N}_{>0}$, since the area condition holds automatically. -/
theorem hasEisensteinVertices_isEisensteinHeronTriangle_iff {T : Affine.Triangle ℝ ℂ}
    (h : HasEisensteinVertices T) :
    IsEisensteinHeronTriangle T ↔
      ∀ i j : Fin 3, i ≠ j →
        ∃ m : ℕ, 0 < m ∧ dist (T.points i) (T.points j) = (m : ℝ) * Real.sqrt 3 := by
  rw [isEisensteinHeronTriangle_iff]
  exact ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, h.exists_volume_eq_mul_sqrt_three_div_four⟩⟩

/-! ### Section 2: General Realizability of Eisenstein--Heron Triangles on `eisensteinLattice` -/

private abbrev EisRing := QuadraticAlgebra ℤ (-1) 1

private lemma eisRing_norm_eq (z : EisRing) :
    z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private lemma eisRing_four_mul_norm (z : EisRing) :
    4 * z.norm = (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [eisRing_norm_eq]; ring

private lemma eisRing_norm_nonneg (z : EisRing) : 0 ≤ z.norm := by
  nlinarith [eisRing_four_mul_norm z, sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private lemma eisRing_norm_eq_zero_iff {z : EisRing} : z.norm = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  have h4 := eisRing_four_mul_norm z
  have him : z.im = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im])
  rw [him] at h4
  have hre : z.re = 0 := by
    have := sq_eq_zero_iff.mp (by nlinarith : (2 * z.re) ^ 2 = 0); omega
  ext <;> simp [hre, him]

private lemma eisRing_isUnit_iff_norm_eq_one {z : EisRing} : IsUnit z ↔ z.norm = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := eisRing_norm_nonneg z; omega

private lemma eisRing_mul_star (z : EisRing) : z * star z = algebraMap ℤ EisRing z.norm :=
  (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

private def eisNearDiv (m N : ℤ) : ℤ := (2 * m + N) / (2 * N)

private lemma two_mul_sub_eisNearDiv_sq_le (m : ℤ) {N : ℤ} (hN : 0 < N) :
    (2 * (m - N * eisNearDiv m N)) ^ 2 ≤ N ^ 2 := by
  have hsub : 2 * (m - N * eisNearDiv m N) = (2 * m + N) % (2 * N) - N := by
    dsimp [eisNearDiv]; linear_combination -Int.mul_ediv_add_emod (2 * m + N) (2 * N)
  rw [hsub]
  nlinarith [Int.emod_nonneg (2 * m + N) (by omega : 2 * N ≠ 0),
    Int.emod_lt_of_pos (2 * m + N) (by omega : 0 < 2 * N)]

private def eisDiv (z w : EisRing) : EisRing :=
  if w = 0 then 0 else ⟨eisNearDiv (z * star w).re w.norm, eisNearDiv (z * star w).im w.norm⟩

private def eisMod (z w : EisRing) : EisRing := z - w * eisDiv z w

private lemma eisMod_norm_lt (z : EisRing) {w : EisRing} (hw : w ≠ 0) :
    (eisMod z w).norm < w.norm := by
  have hN : 0 < w.norm := lt_of_le_of_ne (eisRing_norm_nonneg w)
    (Ne.symm (eisRing_norm_eq_zero_iff.not.mpr hw))
  set u := z * star w
  set N := w.norm
  set q : EisRing := ⟨eisNearDiv u.re N, eisNearDiv u.im N⟩
  have hmul : eisMod z w * star w = ⟨u.re - N * q.re, u.im - N * q.im⟩ := by
    have hexpand : eisMod z w * star w = u - algebraMap ℤ EisRing N * q := by
      rw [eisMod, eisDiv, ite_eq_right_iff.mpr fun h ↦ (hw h).elim, sub_mul, mul_right_comm,
        eisRing_mul_star]
    rw [hexpand]
    ext <;> simp
  have hprod : (eisMod z w * star w).norm = (eisMod z w).norm * N := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  have hre := two_mul_sub_eisNearDiv_sq_le u.re hN
  have him := two_mul_sub_eisNearDiv_sq_le u.im hN
  set α := u.re - N * q.re
  set β := u.im - N * q.im
  have hαβ : |2 * α * (2 * β)| ≤ N ^ 2 := by
    have hsq : (2 * α * (2 * β)) ^ 2 ≤ (N ^ 2) ^ 2 := by
      calc (2 * α * (2 * β)) ^ 2 = (2 * α) ^ 2 * (2 * β) ^ 2 := by ring
        _ ≤ N ^ 2 * N ^ 2 := mul_le_mul hre him (sq_nonneg _) (sq_nonneg _)
        _ = (N ^ 2) ^ 2 := by ring
    simpa [abs_of_nonneg (sq_nonneg N)] using sq_le_sq.mp hsq
  have hbound : 4 * (eisMod z w * star w).norm ≤ 3 * N ^ 2 := by
    rw [hmul, eisRing_norm_eq]; dsimp only
    have := abs_le.mp hαβ; nlinarith
  nlinarith

private local instance instEuclideanDomainEisRing : EuclideanDomain EisRing where
  __ := (inferInstance : CommRing EisRing)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
  quotient := eisDiv
  quotient_zero z := by simp [eisDiv]
  remainder := eisMod
  quotient_mul_add_remainder_eq z w := by simp [eisMod]
  r z w := z.norm.natAbs < w.norm.natAbs
  r_wellFounded := (measure (fun z : EisRing ↦ z.norm.natAbs)).wf
  remainder_lt z {w} hw := by
    have := eisMod_norm_lt z hw; have := eisRing_norm_nonneg (eisMod z w)
    have := eisRing_norm_nonneg w; omega
  mul_left_not_lt z {w} hw := by
    rw [not_lt]
    have h1 : 1 ≤ w.norm := by
      have := lt_of_le_of_ne (eisRing_norm_nonneg w)
        (Ne.symm (eisRing_norm_eq_zero_iff.not.mpr hw)); omega
    have hle : z.norm ≤ (z * w).norm := by
      rw [map_mul]; exact le_mul_of_one_le_right (eisRing_norm_nonneg z) h1
    have := eisRing_norm_nonneg z; omega

private lemma eisRing_prime_of_norm_eq_prime {π : EisRing} {p : ℕ} (hp : p.Prime)
    (hn : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 := eisRing_isUnit_iff_norm_eq_one.mp hu
    have hp2 := hp.two_le; omega
  · have hmul : a.norm * b.norm = (p : ℤ) := by rw [← map_mul, ← hab, hn]
    have ha0 := eisRing_norm_nonneg a; have hb0 := eisRing_norm_nonneg b
    have hnat : a.norm.toNat * b.norm.toNat = p := Nat.cast_inj (R := ℤ).mp (by
      push_cast; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, hmul])
    rcases hp.eq_one_or_self_of_dvd a.norm.toNat ⟨b.norm.toNat, hnat.symm⟩ with ha1 | hap
    · exact Or.inl (eisRing_isUnit_iff_norm_eq_one.mpr (by omega))
    · refine Or.inr (eisRing_isUnit_iff_norm_eq_one.mpr ?_)
      have hb1 : b.norm.toNat = 1 := by rw [hap] at hnat; nlinarith [hp.pos]
      omega

private lemma dvd_of_dvd_star {x y : EisRing} (h : x ∣ star y) : star x ∣ y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨star c, ?_⟩
  have hs := congrArg star hc
  simpa [star_mul, mul_comm] using hs

private lemma exists_dvd_of_prime_sq_dvd_norm {p : ℕ} (hp : p.Prime) (α : EisRing)
    (hdvd : (p : ℤ) ^ 2 ∣ α.norm) :
    ∃ w : EisRing, w.norm = (p : ℤ) ^ 2 ∧ w ∣ α := by
  classical
  let pR : EisRing := algebraMap ℤ EisRing (p : ℤ)
  have hpR_norm : pR.norm = (p : ℤ) ^ 2 := QuadraticAlgebra.norm_algebraMap (p : ℤ)
  have hpR_star : star pR = pR := by ext <;> simp [pR]
  obtain ⟨c, hc⟩ := hdvd
  have hpR_sq_dvd : pR ^ 2 ∣ α * star α := ⟨algebraMap ℤ EisRing c, by
    rw [eisRing_mul_star, hc, map_mul, map_pow]⟩
  by_cases hirr : Irreducible pR
  · have hprime : Prime pR := irreducible_iff_prime.mp hirr
    rcases hprime.dvd_or_dvd (dvd_trans (dvd_pow_self pR (by decide)) hpR_sq_dvd) with h1 | h2
    · exact ⟨pR, hpR_norm, h1⟩
    · exact ⟨pR, hpR_norm, hpR_star ▸ dvd_of_dvd_star h2⟩
  · have hp2 := hp.two_le
    have hnot_unit : ¬ IsUnit pR := by rw [eisRing_isUnit_iff_norm_eq_one, hpR_norm]; nlinarith
    have hfac : ∃ π ρ : EisRing, pR = π * ρ ∧ ¬ IsUnit π ∧ ¬ IsUnit ρ := by
      by_contra! hall
      exact hirr ⟨hnot_unit, fun π ρ h ↦
        if hπ : IsUnit π then Or.inl hπ else Or.inr (hall π ρ h hπ)⟩
    obtain ⟨π, ρ, hpR_eq, hπ_nu, hρ_nu⟩ := hfac
    have hπ_norm : π.norm = (p : ℤ) := by
      have hmul : π.norm * ρ.norm = (p : ℤ) ^ 2 := by rw [← map_mul, ← hpR_eq, hpR_norm]
      have hπ0 := eisRing_norm_nonneg π; have hρ0 := eisRing_norm_nonneg ρ
      have hπ1 : π.norm ≠ 1 := mt eisRing_isUnit_iff_norm_eq_one.mpr hπ_nu
      have hρ1 : ρ.norm ≠ 1 := mt eisRing_isUnit_iff_norm_eq_one.mpr hρ_nu
      have hπ2 : 2 ≤ π.norm := by
        have : π.norm ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; nlinarith
        omega
      have hρ2 : 2 ≤ ρ.norm := by
        have : ρ.norm ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; nlinarith
        omega
      have hnat : π.norm.toNat * ρ.norm.toNat = p * p := Nat.cast_inj (R := ℤ).mp (by
        push_cast; rw [Int.toNat_of_nonneg hπ0, Int.toNat_of_nonneg hρ0, hmul]; ring)
      have hm2 : 2 ≤ π.norm.toNat := by omega
      have hn2 : 2 ≤ ρ.norm.toNat := by omega
      have hm_eq : π.norm.toNat = p := by
        rcases hp.dvd_mul.mp ⟨p, hnat⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
        · rw [hd] at hnat
          have hdn : ρ.norm.toNat * d = p := by nlinarith [hp.pos]
          rcases hp.eq_one_or_self_of_dvd ρ.norm.toNat ⟨d, hdn.symm⟩ with h1 | hp_eq
          · omega
          · rw [hp_eq] at hdn; rw [hd]; nlinarith [hp.pos]
        · rw [hd] at hnat
          have hdm : π.norm.toNat * d = p := by nlinarith [hp.pos]
          exact (hp.eq_one_or_self_of_dvd π.norm.toNat ⟨d, hdm.symm⟩).resolve_left (by omega)
      omega
    have hπ_prime : Prime π := eisRing_prime_of_norm_eq_prime hp hπ_norm
    have hπs_prime : Prime (star π) :=
      eisRing_prime_of_norm_eq_prime hp (by rw [QuadraticAlgebra.norm_star, hπ_norm])
    have hpR_split : pR = π * star π := by
      change algebraMap ℤ EisRing (p : ℤ) = π * star π
      rw [← hπ_norm, ← eisRing_mul_star]
    have hπ2_dvd_prod : π ^ 2 ∣ α * star α :=
      dvd_trans ⟨(star π) ^ 2, by rw [hpR_split]; ring⟩ hpR_sq_dvd
    have hπ_dvd_prod : π ∣ α * star α := dvd_trans (dvd_pow_self π (by decide)) hπ2_dvd_prod
    by_cases hα : π ∣ α
    · obtain ⟨β, rfl⟩ := hα
      by_cases hαs : π ∣ star (π * β)
      · by_cases hassoc : π ∣ star π
        · have ⟨u, hu⟩ := hassoc
          have hu_unit : IsUnit u := by
            have hmul : (p : ℤ) = (p : ℤ) * u.norm := by
              have := congrArg QuadraticAlgebra.norm hu
              rwa [QuadraticAlgebra.norm_star, hπ_norm, map_mul, hπ_norm] at this
            exact eisRing_isUnit_iff_norm_eq_one.mpr (by nlinarith)
          have hπ4 : π ^ 4 * u ^ 2 = pR ^ 2 := by rw [hpR_split, hu]; ring
          obtain ⟨q, hq⟩ := hpR_sq_dvd
          have hcancel : π ^ 2 * u ^ 2 * q = β * star β * u := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hπ_prime.ne_zero)
            calc π ^ 2 * (π ^ 2 * u ^ 2 * q) = pR ^ 2 * q := by rw [← hπ4]; ring
              _ = (π * β) * star (π * β) := hq.symm
              _ = π ^ 2 * (β * star β * u) := by rw [star_mul, mul_comm (star β), hu]; ring
          have hπ_dvd_β : π ∣ (β * star β) * u := ⟨π * u ^ 2 * q, by linear_combination -hcancel⟩
          have hπ_not_u : ¬ (π ∣ u) := fun hdu ↦ hπ_nu (isUnit_of_dvd_unit hdu hu_unit)
          have hπ_ββ : π ∣ β * star β := (hπ_prime.dvd_or_dvd hπ_dvd_β).resolve_right hπ_not_u
          have hπ_β : π ∣ β := by
            rcases hπ_prime.dvd_or_dvd hπ_ββ with hd1 | hd2
            · exact hd1
            · exact dvd_trans hassoc (dvd_of_dvd_star hd2)
          obtain ⟨γ, rfl⟩ := hπ_β
          exact ⟨π ^ 2, by rw [map_pow, hπ_norm], ⟨γ, by ring⟩⟩
        · have hπs_dvd_α : star π ∣ π * β := dvd_of_dvd_star hαs
          have hπs_not_π : ¬ (star π ∣ π) := fun ⟨u, hu⟩ ↦ hassoc ⟨star u, by
            have hs := congrArg star hu
            rw [star_mul, star_star, mul_comm] at hs
            exact hs⟩
          have hπs_β : star π ∣ β := (hπs_prime.dvd_or_dvd hπs_dvd_α).resolve_left hπs_not_π
          obtain ⟨γ, rfl⟩ := hπs_β
          exact ⟨pR, hpR_norm, ⟨γ, by rw [hpR_split]; ring⟩⟩
      · obtain ⟨q, hq⟩ := hπ2_dvd_prod
        have hcancel : π * q = β * star (π * β) :=
          mul_left_cancel₀ hπ_prime.ne_zero (by linear_combination -hq)
        have hπ_β : π ∣ β := (hπ_prime.dvd_or_dvd ⟨q, hcancel.symm⟩).resolve_right hαs
        obtain ⟨γ, rfl⟩ := hπ_β
        exact ⟨π ^ 2, by rw [map_pow, hπ_norm], ⟨γ, by ring⟩⟩
    · have hαs : π ∣ star α := (hπ_prime.dvd_or_dvd hπ_dvd_prod).resolve_left hα
      obtain ⟨β, hβ⟩ := hαs
      obtain ⟨q, hq⟩ := hπ2_dvd_prod
      have hcancel : π * q = α * β :=
        mul_left_cancel₀ hπ_prime.ne_zero (by rw [hβ] at hq; linear_combination -hq)
      have hπ_β : π ∣ β := (hπ_prime.dvd_or_dvd ⟨q, hcancel.symm⟩).resolve_left hα
      obtain ⟨γ, rfl⟩ := hπ_β
      have hπ2_star : π ^ 2 ∣ star α := ⟨γ, by rw [hβ]; ring⟩
      refine ⟨(star π) ^ 2, by rw [map_pow, QuadraticAlgebra.norm_star, hπ_norm], ?_⟩
      simpa [star_pow] using dvd_of_dvd_star hπ2_star

private lemma exists_dvd_of_sq_dvd_norm :
    ∀ a : ℕ, 0 < a → ∀ α : EisRing, (a : ℤ) ^ 2 ∣ α.norm →
      ∃ w : EisRing, w.norm = (a : ℤ) ^ 2 ∧ w ∣ α := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha0 α hdvd
    by_cases ha1 : a = 1
    · subst ha1; exact ⟨1, by simp, one_dvd α⟩
    · let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      obtain ⟨a', ha_eq⟩ : p ∣ a := Nat.minFac_dvd a
      have ha'0 : 0 < a' := by
        by_contra! h0; rw [Nat.le_zero.mp h0, mul_zero] at ha_eq; omega
      have ha'_lt : a' < a := by nlinarith [hp.two_le]
      have hp_sq_dvd : (p : ℤ) ^ 2 ∣ α.norm :=
        dvd_trans ⟨(a' : ℤ) ^ 2, by rw [ha_eq]; push_cast; ring⟩ hdvd
      obtain ⟨w₁, hw₁_norm, α', rfl⟩ := exists_dvd_of_prime_sq_dvd_norm hp α hp_sq_dvd
      have ha'_sq_dvd : (a' : ℤ) ^ 2 ∣ α'.norm := by
        obtain ⟨c, hc⟩ := hdvd
        rw [map_mul, hw₁_norm, ha_eq] at hc
        push_cast at hc
        have hp_nz : (p : ℤ) ^ 2 ≠ 0 := by positivity [hp.pos]
        exact ⟨c, mul_left_cancel₀ hp_nz (by linear_combination hc)⟩
      obtain ⟨w₂, hw₂_norm, γ, rfl⟩ := ih a' ha'_lt ha'0 α' ha'_sq_dvd
      exact ⟨w₁ * w₂, by rw [map_mul, hw₁_norm, hw₂_norm, ha_eq]; push_cast; ring,
        ⟨γ, by ring⟩⟩

private noncomputable def eisToComplex (z : EisRing) : ℂ :=
  eisensteinCoord (z.re + z.im) z.im

private lemma eisToComplex_mem (z : EisRing) : eisToComplex z ∈ eisensteinLattice :=
  eisensteinCoord_mem _ _

private lemma dist_sq_eisToComplex (z w : EisRing) :
    dist (eisToComplex z) (eisToComplex w) ^ 2 = (((z - w).norm : ℤ) : ℝ) := by
  rw [eisToComplex, eisToComplex, dist_sq_eisensteinCoord, eisRing_norm_eq]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  push_cast; ring

/-- **Realizability of Eisenstein--Heron triangles on the Eisenstein lattice**: every
`IsEisensteinHeronTriangle` in an arbitrary Euclidean affine space admits a congruent realization
`T' : Affine.Triangle ℝ ℂ` with vertices in `eisensteinLattice`, matching `T` in all vertex
distances, perimeter, and area. -/
theorem IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {T : Affine.Triangle ℝ P}
    (hT : IsEisensteinHeronTriangle T) :
    ∃ T' : Affine.Triangle ℝ ℂ,
      HasEisensteinVertices T' ∧ IsEisensteinHeronTriangle T' ∧
      T'.volume = T.volume ∧ trianglePerimeter T' = trianglePerimeter T ∧
      ∀ i j : Fin 3, dist (T'.points i) (T'.points j) = dist (T.points i) (T.points j) := by
  obtain ⟨hsides, n, hn0, hV⟩ := isEisensteinHeronTriangle_iff.mp hT
  obtain ⟨a, ha0, h01⟩ := hsides 0 1 (by decide)
  obtain ⟨c, hc0, h12⟩ := hsides 1 2 (by decide)
  obtain ⟨b, hb0, h20⟩ := hsides 2 0 (by decide)
  have hS : HasSideLengths T ((a : ℝ) * Real.sqrt 3) ((c : ℝ) * Real.sqrt 3)
      ((b : ℝ) * Real.sqrt 3) := by
    rw [hasSideLengths_iff]; exact ⟨Equiv.refl (Fin 3), h01, h12, h20⟩
  have hheron := eisensteinHeron_area_sq_eq hS hV
  let D : ℤ := (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2
  have hn_sq : (n : ℤ) ^ 2 = 3 * (4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - D ^ 2) := by
    dsimp [D]; linarith [hheron,
      show 3 * ((a : ℤ) + c + b) * (-(a : ℤ) + c + b) * ((a : ℤ) - c + b) * ((a : ℤ) + c - b) =
        3 * (4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2) ^ 2) by
        ring]
  have h3_dvd_n : 3 ∣ n := by
    apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
    have h3z : (3 : ℤ) ∣ ((n ^ 2 : ℕ) : ℤ) :=
      ⟨4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - D ^ 2, by push_cast; exact hn_sq⟩
    exact Int.ofNat_dvd.mp h3z
  obtain ⟨k, rfl⟩ := h3_dvd_n
  have hk0 : 0 < k := by omega
  have hk_eq : D ^ 2 + 3 * (k : ℤ) ^ 2 = 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
    push_cast at hn_sq; linarith
  obtain ⟨r, hr⟩ : (2 : ℤ) ∣ D - (k : ℤ) := two_dvd_of_two_dvd_sq
    ⟨2 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (k : ℤ) * (D + k), by linear_combination hk_eq⟩
  have hD_eq : D = 2 * r + (k : ℤ) := by linarith
  let α : EisRing := ⟨r, (k : ℤ)⟩
  have hα_norm : α.norm = (a : ℤ) ^ 2 * (b : ℤ) ^ 2 := by
    have h4 := eisRing_four_mul_norm α
    dsimp [α] at h4; rw [← hD_eq] at h4; linarith
  obtain ⟨w, hw_norm, v, hα_fac⟩ :=
    exists_dvd_of_sq_dvd_norm a ha0 α ⟨(b : ℤ) ^ 2, hα_norm⟩
  have hv_norm : v.norm = (b : ℤ) ^ 2 := by
    have hprod : α.norm = w.norm * v.norm := by rw [hα_fac, map_mul]
    rw [hα_norm, hw_norm] at hprod
    exact mul_left_cancel₀ (by positivity : (a : ℤ) ^ 2 ≠ 0) hprod.symm
  have hdiff_norm : (v - star w).norm = (c : ℤ) ^ 2 := by
    have hident : (v - star w).norm = w.norm + v.norm - (2 * (w * v).re + (w * v).im) := by
      simp only [eisRing_norm_eq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]; ring
    have hre : (w * v).re = r := by rw [← hα_fac]
    have him : (w * v).im = (k : ℤ) := by rw [← hα_fac]
    rw [hident, hw_norm, hv_norm, hre, him, ← hD_eq]; dsimp [D]; ring
  let θ : EisRing := ⟨1, 1⟩
  have hθ_norm : θ.norm = 3 := by decide
  let u₁ : EisRing := θ * star w
  let u₂ : EisRing := θ * v
  have hu_det : (u₁.re + u₁.im) * u₂.im - u₁.im * (u₂.re + u₂.im) = 3 * (k : ℤ) := by
    have hconj : (u₂ * star u₁).im = (u₁.re + u₁.im) * u₂.im - u₁.im * (u₂.re + u₂.im) := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring
    have hprod : u₂ * star u₁ = ⟨3, 0⟩ * α := by
      have hθs : θ * star θ = ⟨3, 0⟩ := by decide
      calc u₂ * star u₁ = (θ * star θ) * (w * v) := by
            dsimp [u₁, u₂]; rw [star_mul, star_star]; ring
        _ = ⟨3, 0⟩ * α := by rw [hθs, ← hα_fac]
    rw [← hconj, hprod]
    change (({ re := 3, im := 0 } : EisRing) * α).im = 3 * (k : ℤ)
    simp only [QuadraticAlgebra.im_mul, α]; ring
  have hind : AffineIndependent ℝ ![eisToComplex 0, eisToComplex u₁, eisToComplex u₂] := by
    refine affineIndependent_eisensteinCoord ?_
    simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, add_zero, sub_zero, hu_det]
    omega
  let T' : Affine.Triangle ℝ ℂ := ⟨![eisToComplex 0, eisToComplex u₁, eisToComplex u₂], hind⟩
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd01 : dist (eisToComplex 0) (eisToComplex u₁) = (a : ℝ) * Real.sqrt 3 := by
    refine eq_of_dist_sq_eq' (by positivity) ?_
    rw [dist_comm, dist_sq_eisToComplex, sub_zero, show u₁.norm = 3 * (a : ℤ) ^ 2 by
      dsimp [u₁]; rw [map_mul, hθ_norm, QuadraticAlgebra.norm_star, hw_norm]]
    rw [mul_pow, hs3_sq]; push_cast; ring
  have hd12 : dist (eisToComplex u₁) (eisToComplex u₂) = (c : ℝ) * Real.sqrt 3 := by
    refine eq_of_dist_sq_eq' (by positivity) ?_
    rw [dist_comm, dist_sq_eisToComplex, show (u₂ - u₁).norm = 3 * (c : ℤ) ^ 2 by
      rw [show u₂ - u₁ = θ * (v - star w) by dsimp [u₁, u₂]; ring,
        map_mul, hθ_norm, hdiff_norm]]
    rw [mul_pow, hs3_sq]; push_cast; ring
  have hd20 : dist (eisToComplex u₂) (eisToComplex 0) = (b : ℝ) * Real.sqrt 3 := by
    refine eq_of_dist_sq_eq' (by positivity) ?_
    rw [dist_sq_eisToComplex, sub_zero, show u₂.norm = 3 * (b : ℤ) ^ 2 by
      dsimp [u₂]; rw [map_mul, hθ_norm, hv_norm]]
    rw [mul_pow, hs3_sq]; push_cast; ring
  have hdist : ∀ i j : Fin 3,
      dist (T'.points i) (T'.points j) = dist (T.points i) (T.points j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [T', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · simp
    · exact hd01.trans h01.symm
    · rw [dist_comm (eisToComplex 0), dist_comm (T.points 0)]; exact hd20.trans h20.symm
    · rw [dist_comm (eisToComplex u₁), dist_comm (T.points 1)]; exact hd01.trans h01.symm
    · simp
    · exact hd12.trans h12.symm
    · exact hd20.trans h20.symm
    · rw [dist_comm (eisToComplex u₂), dist_comm (T.points 2)]; exact hd12.trans h12.symm
    · simp
  have hperim : trianglePerimeter T' = trianglePerimeter T := by
    rw [trianglePerimeter_eq_add, trianglePerimeter_eq_add, hdist 0 1, hdist 1 2, hdist 2 0]
  have hvol : T'.volume = T.volume := by
    have h16' := sixteen_mul_volume_sq_eq T'
    have h16 := sixteen_mul_volume_sq_eq T
    rw [hdist 0 1, hdist 1 2, hdist 2 0] at h16'
    nlinarith [T'.volume_pos, T.volume_pos]
  have hEisVert : HasEisensteinVertices T' := hasEisensteinVertices_mk
  have hEisHeron : IsEisensteinHeronTriangle T' := by
    rw [isEisensteinHeronTriangle_iff]
    exact ⟨fun i j hij ↦ by rw [hdist i j]; exact hsides i j hij, 3 * k, hn0, hvol.trans hV⟩
  exact ⟨T', hEisVert, hEisHeron, hvol, hperim, hdist⟩

/-- Every perimeter-dominant Eisenstein--Heron triangle can be realized on `eisensteinLattice` as a
perimeter-dominant Eisenstein--Heron triangle with identical side lengths, perimeter, and area. -/
theorem IsEisensteinHeronTriangle.exists_lattice_isPerimeterDominant
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {T : Affine.Triangle ℝ P}
    (hT : IsEisensteinHeronTriangle T) (hdom : IsPerimeterDominant T) :
    ∃ T' : Affine.Triangle ℝ ℂ,
      HasEisensteinVertices T' ∧ IsEisensteinHeronTriangle T' ∧ IsPerimeterDominant T' ∧
      T'.volume = T.volume ∧ trianglePerimeter T' = trianglePerimeter T ∧
      ∀ i j : Fin 3, dist (T'.points i) (T'.points j) = dist (T.points i) (T.points j) := by
  obtain ⟨T', hV_eis, hEH, hvol, hperim, hdist⟩ := hT.exists_congruent_hasEisensteinVertices
  refine ⟨T', hV_eis, hEH, ?_, hvol, hperim, hdist⟩
  rw [isPerimeterDominant_iff, hvol, hperim]
  exact isPerimeterDominant_iff.mp hdom

/-! ### Section 3: Explicit Closed-Form Eisenstein Realizations of the Infinite Families -/

private lemma pos_of_four_mul_sq_sub {b x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - (b : ℤ) * (y : ℤ) ^ 2 = 1) : 0 < x ∧ 0 < y := by
  refine ⟨?_, ?_⟩
  · by_contra hx
    have hx0 : x = 0 := by omega
    subst hx0; push_cast at h
    have hb0 : 0 ≤ (b : ℤ) * (y : ℤ) ^ 2 := by positivity
    linarith
  · by_contra hy
    have hy0 : y = 0 := by omega
    subst hy0; push_cast at h
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num at h
    · have hx1 : 1 ≤ (x : ℤ) := by omega
      nlinarith [sq_nonneg ((x : ℤ) - 1)]

/-- Explicit Eisenstein lattice triangle parameterized by `y : ℕ`, with vertices `(0, 0)`,
`((3y + 1) / 2, 1)`, and `(1, 2)` in Eisenstein coordinates; whenever `4x^2 - 3y^2 = 1`, it realizes
side lengths $x\sqrt{3}, x\sqrt{3}, \sqrt{3}$ and area $\frac{3y\sqrt{3}}{4}$. -/
noncomputable def caseAEisensteinTriangle (y : ℕ) : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord ((3 * (y : ℤ) + 1) / 2) 1, eisensteinCoord 1 2]
  independent := affineIndependent_eisensteinCoord (by omega)

/-- `caseAEisensteinTriangle y` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_caseAEisensteinTriangle (y : ℕ) :
    HasEisensteinVertices (caseAEisensteinTriangle y) := hasEisensteinVertices_mk

/-- When $4x^2 - 3y^2 = 1$, `caseAEisensteinTriangle y` has side lengths
$x\sqrt{3}, x\sqrt{3}, \sqrt{3}$. -/
theorem hasSideLengths_caseAEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    HasSideLengths (caseAEisensteinTriangle y)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (Real.sqrt 3) := by
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ 3 * (y : ℤ) + 1 := two_dvd_of_two_dvd_sq
    ⟨6 * (x : ℤ) ^ 2 + 3 * (y : ℤ) - 1, by linear_combination -3 * h⟩
  have hdiv : (3 * (y : ℤ) + 1) / 2 = q := by omega
  have hq_norm : q ^ 2 - q + 1 = 3 * (x : ℤ) ^ 2 := by
    have : 4 * (q ^ 2 - q + 1) = 12 * (x : ℤ) ^ 2 := by
      calc 4 * (q ^ 2 - q + 1) = (2 * q - 1) ^ 2 + 3 := by ring
        _ = (3 * (y : ℤ)) ^ 2 + 3 := by rw [show 2 * q - 1 = 3 * (y : ℤ) by omega]
        _ = 12 * (x : ℤ) ^ 2 := by linear_combination -3 * h
    omega
  have hS0 : HasSideLengths (caseAEisensteinTriangle y)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((1 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3
      (by rw [hdiv]; linear_combination hq_norm)
      (by rw [hdiv]; linear_combination hq_norm)
      (by decide)
  simpa using hS0

/-- When $4x^2 - 3y^2 = 1$, `caseAEisensteinTriangle y` has area $\frac{3y\sqrt{3}}{4}$. -/
theorem volume_caseAEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    (caseAEisensteinTriangle y).volume = 3 * (y : ℝ) * Real.sqrt 3 / 4 := by
  have hS : HasSideLengths (caseAEisensteinTriangle y)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((1 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseAEisensteinTriangle h
  have hV := volume_of_hasSideLengths_mul_sqrt3 (n := 3 * y) hS
    (by push_cast; linear_combination -3 * h)
  push_cast at hV; exact hV

/-- When $4x^2 - 3y^2 = 1$, `caseAEisensteinTriangle y` is both an `IsEisensteinHeronTriangle` and
`IsPerimeterDominant`. -/
theorem isEisensteinHeron_and_perimeterDominant_caseAEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    IsEisensteinHeronTriangle (caseAEisensteinTriangle y) ∧
      IsPerimeterDominant (caseAEisensteinTriangle y) := by
  obtain ⟨hx, hy⟩ := pos_of_four_mul_sq_sub (b := 3) (by simpa using h)
  have hS : HasSideLengths (caseAEisensteinTriangle y)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((1 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseAEisensteinTriangle h
  have hV : (caseAEisensteinTriangle y).volume =
      ((3 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by
    push_cast; exact volume_caseAEisensteinTriangle h
  refine ⟨(isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
    ⟨x, x, 1, 3 * y, hx, hx, by omega, by omega, hS, hV⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS hV).mpr ?_⟩
  by_contra! hge
  have hgeZ : 4 * ((x : ℤ) + x + 1) ≤ 3 * (y : ℤ) := by omega
  nlinarith [show (0 : ℤ) < x by omega, show (0 : ℤ) ≤ 4 * ((x : ℤ) + x + 1) by positivity]

/-- Explicit Eisenstein lattice triangle parameterized by positive `y : ℕ`, with vertices `(0, 0)`,
`(3y + 1, 2)`, and `(2, 4)` in Eisenstein coordinates; whenever `x^2 - 3y^2 = 1`, it realizes side
lengths $x\sqrt{3}, x\sqrt{3}, 2\sqrt{3}$ and area $3y\sqrt{3}$. -/
noncomputable def caseBEisensteinTriangle (y : ℕ) (hy : 0 < y) : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord (3 * (y : ℤ) + 1) 2, eisensteinCoord 2 4]
  independent := affineIndependent_eisensteinCoord (by omega)

/-- For `0 < y`, `caseBEisensteinTriangle y hy` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_caseBEisensteinTriangle {y : ℕ} (hy : 0 < y) :
    HasEisensteinVertices (caseBEisensteinTriangle y hy) := hasEisensteinVertices_mk

/-- When $x^2 - 3y^2 = 1$ with $0 < y$, `caseBEisensteinTriangle y hy` has side lengths
$x\sqrt{3}, x\sqrt{3}, 2\sqrt{3}$. -/
theorem hasSideLengths_caseBEisensteinTriangle {x y : ℕ} (hy : 0 < y)
    (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    HasSideLengths (caseBEisensteinTriangle y hy)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (2 * Real.sqrt 3) := by
  have hS0 : HasSideLengths (caseBEisensteinTriangle y hy)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((2 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3
      (by linear_combination -3 * h)
      (by linear_combination -3 * h)
      (by decide)
  simpa using hS0

/-- When $x^2 - 3y^2 = 1$ with $0 < y$, `caseBEisensteinTriangle y hy` has area $3y\sqrt{3}$. -/
theorem volume_caseBEisensteinTriangle {x y : ℕ} (hy : 0 < y)
    (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    (caseBEisensteinTriangle y hy).volume = 3 * (y : ℝ) * Real.sqrt 3 := by
  have hS : HasSideLengths (caseBEisensteinTriangle y hy)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((2 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseBEisensteinTriangle hy h
  have hV := volume_of_hasSideLengths_mul_sqrt3 (n := 12 * y) hS
    (by push_cast; linear_combination -48 * h)
  push_cast at hV; linarith

/-- When $x^2 - 3y^2 = 1$ with $0 < y$, `caseBEisensteinTriangle y hy` is both an
`IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem isEisensteinHeron_and_perimeterDominant_caseBEisensteinTriangle {x y : ℕ}
    (hy : 0 < y) (h : (x : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 1) :
    IsEisensteinHeronTriangle (caseBEisensteinTriangle y hy) ∧
      IsPerimeterDominant (caseBEisensteinTriangle y hy) := by
  have hx : 0 < x := by
    by_contra hx
    have hx0 : x = 0 := by omega
    subst hx0; push_cast at h
    have hy0 : 0 ≤ 3 * (y : ℤ) ^ 2 := by positivity
    linarith
  have hS : HasSideLengths (caseBEisensteinTriangle y hy)
      ((x : ℝ) * Real.sqrt 3) ((x : ℝ) * Real.sqrt 3) (((2 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseBEisensteinTriangle hy h
  have hV : (caseBEisensteinTriangle y hy).volume =
      ((12 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by
    rw [volume_caseBEisensteinTriangle hy h]; push_cast; ring
  refine ⟨(isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
    ⟨x, x, 2, 12 * y, hx, hx, by omega, by omega, hS, hV⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS hV).mpr ?_⟩
  by_contra! hge
  have hgeZ : 4 * ((x : ℤ) + x + 2) ≤ 12 * (y : ℤ) := by omega
  nlinarith [show (0 : ℤ) < x by omega, show (0 : ℤ) ≤ 4 * ((x : ℤ) + x + 2) by positivity]

/-- Explicit Eisenstein lattice triangle parameterized by `x, y : ℕ`, with vertices `(0, 0)`,
`(2x + (15y + 3) / 2, 4x + 3)`, and `(3, 6)` in Eisenstein coordinates; whenever
$4x^2 - 15y^2 = 1$, it realizes side lengths $(3x + 1)\sqrt{3}, (3x - 1)\sqrt{3}, 3\sqrt{3}$ and
area $\frac{45y\sqrt{3}}{4}$. -/
noncomputable def caseCEisensteinTriangle (x y : ℕ) : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0,
    eisensteinCoord (2 * (x : ℤ) + (15 * (y : ℤ) + 3) / 2) (4 * (x : ℤ) + 3),
    eisensteinCoord 3 6]
  independent := affineIndependent_eisensteinCoord (by omega)

/-- `caseCEisensteinTriangle x y` has vertices on `eisensteinLattice`. -/
theorem hasEisensteinVertices_caseCEisensteinTriangle (x y : ℕ) :
    HasEisensteinVertices (caseCEisensteinTriangle x y) := hasEisensteinVertices_mk

/-- When $4x^2 - 15y^2 = 1$, `caseCEisensteinTriangle x y` has side lengths
$(3x + 1)\sqrt{3}, (3x - 1)\sqrt{3}, 3\sqrt{3}$. -/
theorem hasSideLengths_caseCEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) :
    HasSideLengths (caseCEisensteinTriangle x y)
      (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3)
      (3 * Real.sqrt 3) := by
  have hx : 0 < x := (pos_of_four_mul_sq_sub (b := 15) (by simpa using h)).1
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ 15 * (y : ℤ) + 3 := two_dvd_of_two_dvd_sq
    ⟨30 * (x : ℤ) ^ 2 + 45 * (y : ℤ) - 3, by linear_combination -15 * h⟩
  have hdiv : (15 * (y : ℤ) + 3) / 2 = q := by omega
  let A : ℤ := 2 * (x : ℤ) + q
  let B : ℤ := 4 * (x : ℤ) + 3
  have h2AB : 2 * A - B = 15 * (y : ℤ) := by dsimp [A, B]; omega
  have hnorm1 : A ^ 2 - A * B + B ^ 2 = 3 * (3 * (x : ℤ) + 1) ^ 2 := by
    have : 4 * (A ^ 2 - A * B + B ^ 2) = 12 * (3 * (x : ℤ) + 1) ^ 2 := by
      calc 4 * (A ^ 2 - A * B + B ^ 2) = (2 * A - B) ^ 2 + 3 * B ^ 2 := by ring
        _ = (15 * (y : ℤ)) ^ 2 + 3 * (4 * (x : ℤ) + 3) ^ 2 := by rw [h2AB]
        _ = 12 * (3 * (x : ℤ) + 1) ^ 2 := by linear_combination -15 * h
    omega
  have hnorm2 : (A - 3) ^ 2 - (A - 3) * (B - 6) + (B - 6) ^ 2 = 3 * (3 * (x : ℤ) - 1) ^ 2 := by
    have : 4 * ((A - 3) ^ 2 - (A - 3) * (B - 6) + (B - 6) ^ 2) =
        12 * (3 * (x : ℤ) - 1) ^ 2 := by
      calc 4 * ((A - 3) ^ 2 - (A - 3) * (B - 6) + (B - 6) ^ 2)
          = (2 * A - B) ^ 2 + 3 * (B - 6) ^ 2 := by ring
        _ = (15 * (y : ℤ)) ^ 2 + 3 * (4 * (x : ℤ) - 3) ^ 2 := by
          rw [h2AB, show B - 6 = 4 * (x : ℤ) - 3 by dsimp [B]; ring]
        _ = 12 * (3 * (x : ℤ) - 1) ^ 2 := by linear_combination -15 * h
    omega
  have hsubZ : ((3 * x - 1 : ℕ) : ℤ) = 3 * (x : ℤ) - 1 := by omega
  have hS0 : HasSideLengths (caseCEisensteinTriangle x y)
      (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3
      (by rw [hdiv]; push_cast; linear_combination hnorm1)
      (by rw [hdiv, hsubZ]; exact hnorm2)
      (by decide)
  simpa using hS0

/-- When $4x^2 - 15y^2 = 1$, `caseCEisensteinTriangle x y` has area $\frac{45y\sqrt{3}}{4}$. -/
theorem volume_caseCEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) :
    (caseCEisensteinTriangle x y).volume = 45 * (y : ℝ) * Real.sqrt 3 / 4 := by
  have hx : 0 < x := (pos_of_four_mul_sq_sub (b := 15) (by simpa using h)).1
  have hS : HasSideLengths (caseCEisensteinTriangle x y)
      (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseCEisensteinTriangle h
  have hsubZ : ((3 * x - 1 : ℕ) : ℤ) = 3 * (x : ℤ) - 1 := by omega
  have hV := volume_of_hasSideLengths_mul_sqrt3 (n := 45 * y) hS
    (by rw [hsubZ]; push_cast; linear_combination -135 * h)
  push_cast at hV; exact hV

/-- When $4x^2 - 15y^2 = 1$, `caseCEisensteinTriangle x y` is both an `IsEisensteinHeronTriangle`
and `IsPerimeterDominant`. -/
theorem isEisensteinHeron_and_perimeterDominant_caseCEisensteinTriangle {x y : ℕ}
    (h : 4 * (x : ℤ) ^ 2 - 15 * (y : ℤ) ^ 2 = 1) :
    IsEisensteinHeronTriangle (caseCEisensteinTriangle x y) ∧
      IsPerimeterDominant (caseCEisensteinTriangle x y) := by
  obtain ⟨hx, hy⟩ := pos_of_four_mul_sq_sub (b := 15) (by simpa using h)
  have hS : HasSideLengths (caseCEisensteinTriangle x y)
      (((3 * x + 1 : ℕ) : ℝ) * Real.sqrt 3) (((3 * x - 1 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) := by
    simpa using hasSideLengths_caseCEisensteinTriangle h
  have hV : (caseCEisensteinTriangle x y).volume =
      ((45 * y : ℕ) : ℝ) * Real.sqrt 3 / 4 := by
    push_cast; exact volume_caseCEisensteinTriangle h
  refine ⟨(isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
    ⟨3 * x + 1, 3 * x - 1, 3, 45 * y, by omega, by omega, by omega, by omega, hS, hV⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS hV).mpr ?_⟩
  have hsum : 4 * ((3 * x + 1) + (3 * x - 1) + 3) = 24 * x + 12 := by omega
  rw [hsum]
  by_contra! hge
  have hgeZ : 24 * (x : ℤ) + 12 ≤ 45 * (y : ℤ) := by omega
  nlinarith [show (0 : ℤ) < x by omega, show (0 : ℤ) ≤ 24 * (x : ℤ) + 12 by positivity]

/-! ### Section 4: The Five Illustrated Perimeter-Dominant Eisenstein Lattice Triangles -/

/-- First illustrated equilateral triangle, with Eisenstein vertices `(8, 0)`, `(10, 1)`, `(9, 2)`,
Cartesian coordinates `(8, 0)`, `(8 + 3/2, √3/2)`, `(8, √3)`, side length `√3`, and area
`3√3 / 4`. -/
noncomputable def fig1EquilateralOne : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 8 0, eisensteinCoord 10 1, eisensteinCoord 9 2]
  independent := affineIndependent_eisensteinCoord (by decide)

/-- Exact Cartesian `(re, im)` coordinates of the vertices of `fig1EquilateralOne`. -/
theorem fig1EquilateralOne_coords :
    ((fig1EquilateralOne.points 0).re = 8 ∧ (fig1EquilateralOne.points 0).im = 0) ∧
    ((fig1EquilateralOne.points 1).re = 8 + 3 / 2 ∧
      (fig1EquilateralOne.points 1).im = Real.sqrt 3 / 2) ∧
    ((fig1EquilateralOne.points 2).re = 8 ∧ (fig1EquilateralOne.points 2).im = Real.sqrt 3) := by
  dsimp [fig1EquilateralOne]
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩⟩

/-- `fig1EquilateralOne` has Eisenstein vertices, side lengths `(√3, √3, √3)`, area `3√3 / 4`, is
equilateral, and is both an `IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem fig1EquilateralOne_properties :
    HasEisensteinVertices fig1EquilateralOne ∧
      HasSideLengths fig1EquilateralOne (Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) ∧
      fig1EquilateralOne.Equilateral ∧
      fig1EquilateralOne.volume = 3 * Real.sqrt 3 / 4 ∧
      IsEisensteinHeronTriangle fig1EquilateralOne ∧
      IsPerimeterDominant fig1EquilateralOne := by
  have hS1 : HasSideLengths fig1EquilateralOne (((1 : ℕ) : ℝ) * Real.sqrt 3)
      (((1 : ℕ) : ℝ) * Real.sqrt 3) (((1 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3 (by decide) (by decide) (by decide)
  have hS : HasSideLengths fig1EquilateralOne (Real.sqrt 3) (Real.sqrt 3) (Real.sqrt 3) := by
    simpa using hS1
  have hV1 : fig1EquilateralOne.volume = ((3 : ℕ) : ℝ) * Real.sqrt 3 / 4 :=
    volume_of_hasSideLengths_mul_sqrt3 hS1 (by decide)
  have hV : fig1EquilateralOne.volume = 3 * Real.sqrt 3 / 4 := by simpa using hV1
  exact ⟨hasEisensteinVertices_mk, hS, equilateral_of_hasSideLengths hS, hV,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨1, 1, 1, 3, by omega, by omega, by omega, by omega, hS1, hV1⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS1 hV1).mpr (by omega)⟩

/-- Second illustrated equilateral triangle, with Eisenstein vertices `(10, 2)`, `(14, 4)`,
`(12, 6)`, Cartesian coordinates `(9, √3)`, `(12, 2√3)`, `(9, 3√3)`, side length `2√3`, and area
`3√3`. -/
noncomputable def fig1EquilateralTwo : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 10 2, eisensteinCoord 14 4, eisensteinCoord 12 6]
  independent := affineIndependent_eisensteinCoord (by decide)

/-- Exact Cartesian `(re, im)` coordinates of the vertices of `fig1EquilateralTwo`. -/
theorem fig1EquilateralTwo_coords :
    ((fig1EquilateralTwo.points 0).re = 9 ∧ (fig1EquilateralTwo.points 0).im = Real.sqrt 3) ∧
    ((fig1EquilateralTwo.points 1).re = 12 ∧
      (fig1EquilateralTwo.points 1).im = 2 * Real.sqrt 3) ∧
    ((fig1EquilateralTwo.points 2).re = 9 ∧
      (fig1EquilateralTwo.points 2).im = 3 * Real.sqrt 3) := by
  dsimp [fig1EquilateralTwo]
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  exact ⟨⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩⟩

/-- `fig1EquilateralTwo` has Eisenstein vertices, side lengths `(2√3, 2√3, 2√3)`, area `3√3`, is
equilateral, and is both an `IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem fig1EquilateralTwo_properties :
    HasEisensteinVertices fig1EquilateralTwo ∧
      HasSideLengths fig1EquilateralTwo (2 * Real.sqrt 3) (2 * Real.sqrt 3) (2 * Real.sqrt 3) ∧
      fig1EquilateralTwo.Equilateral ∧
      fig1EquilateralTwo.volume = 3 * Real.sqrt 3 ∧
      IsEisensteinHeronTriangle fig1EquilateralTwo ∧
      IsPerimeterDominant fig1EquilateralTwo := by
  have hS2 : HasSideLengths fig1EquilateralTwo (((2 : ℕ) : ℝ) * Real.sqrt 3)
      (((2 : ℕ) : ℝ) * Real.sqrt 3) (((2 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3 (by decide) (by decide) (by decide)
  have hS : HasSideLengths fig1EquilateralTwo
      (2 * Real.sqrt 3) (2 * Real.sqrt 3) (2 * Real.sqrt 3) := by simpa using hS2
  have hV2 : fig1EquilateralTwo.volume = ((12 : ℕ) : ℝ) * Real.sqrt 3 / 4 :=
    volume_of_hasSideLengths_mul_sqrt3 hS2 (by decide)
  have hV : fig1EquilateralTwo.volume = 3 * Real.sqrt 3 := by rw [hV2]; push_cast; ring
  exact ⟨hasEisensteinVertices_mk, hS, equilateral_of_hasSideLengths hS, hV,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨2, 2, 2, 12, by omega, by omega, by omega, by omega, hS2, hV2⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS2 hV2).mpr (by omega)⟩

/-- Exceptional equilateral triangle of side length `3√3` on `eisensteinLattice`, with Eisenstein
vertices `(11, 6)`, `(17, 9)`, `(14, 12)`, Cartesian coordinates `(8, 3√3)`,
`(8 + 9/2, 9√3/2)`, `(8, 6√3)`, and area `27√3 / 4`. -/
noncomputable def fig1EquilateralThree : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 11 6, eisensteinCoord 17 9, eisensteinCoord 14 12]
  independent := affineIndependent_eisensteinCoord (by decide)

/-- Exact Cartesian `(re, im)` coordinates of the vertices of `fig1EquilateralThree`. -/
theorem fig1EquilateralThree_coords :
    ((fig1EquilateralThree.points 0).re = 8 ∧
      (fig1EquilateralThree.points 0).im = 3 * Real.sqrt 3) ∧
    ((fig1EquilateralThree.points 1).re = 8 + 9 / 2 ∧
      (fig1EquilateralThree.points 1).im = 9 * Real.sqrt 3 / 2) ∧
    ((fig1EquilateralThree.points 2).re = 8 ∧
      (fig1EquilateralThree.points 2).im = 6 * Real.sqrt 3) := by
  dsimp [fig1EquilateralThree]
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  exact ⟨⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩⟩

/-- `fig1EquilateralThree` has Eisenstein vertices, side lengths `(3√3, 3√3, 3√3)`, area
`27√3 / 4`, is equilateral, and is both an `IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem fig1EquilateralThree_properties :
    HasEisensteinVertices fig1EquilateralThree ∧
      HasSideLengths fig1EquilateralThree (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) ∧
      fig1EquilateralThree.Equilateral ∧
      fig1EquilateralThree.volume = 27 * Real.sqrt 3 / 4 ∧
      IsEisensteinHeronTriangle fig1EquilateralThree ∧
      IsPerimeterDominant fig1EquilateralThree := by
  have hS3 : HasSideLengths fig1EquilateralThree (((3 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) (((3 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3 (by decide) (by decide) (by decide)
  have hS : HasSideLengths fig1EquilateralThree
      (3 * Real.sqrt 3) (3 * Real.sqrt 3) (3 * Real.sqrt 3) := by simpa using hS3
  have hV3 : fig1EquilateralThree.volume = ((27 : ℕ) : ℝ) * Real.sqrt 3 / 4 :=
    volume_of_hasSideLengths_mul_sqrt3 hS3 (by decide)
  have hV : fig1EquilateralThree.volume = 27 * Real.sqrt 3 / 4 := by simpa using hV3
  exact ⟨hasEisensteinVertices_mk, hS, equilateral_of_hasSideLengths hS, hV,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨3, 3, 3, 27, by omega, by omega, by omega, by omega, hS3, hV3⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hS3 hV3).mpr (by omega)⟩

/-- Illustrated isosceles triangle on `eisensteinLattice`, with Eisenstein vertices `(0, 0)`,
`(13, 11)`, `(11, 13)`, Cartesian coordinates `(0, 0)`, `(2 + 11/2, 11√3/2)`,
`(-2 + 13/2, 13√3/2)`, side lengths `(7√3, 7√3, 2√3)`, and area `12√3`. -/
noncomputable def fig1IsoscelesSeven : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord 13 11, eisensteinCoord 11 13]
  independent := affineIndependent_eisensteinCoord (by decide)

/-- Exact Cartesian `(re, im)` coordinates of the vertices of `fig1IsoscelesSeven`. -/
theorem fig1IsoscelesSeven_coords :
    ((fig1IsoscelesSeven.points 0).re = 0 ∧ (fig1IsoscelesSeven.points 0).im = 0) ∧
    ((fig1IsoscelesSeven.points 1).re = 2 + 11 / 2 ∧
      (fig1IsoscelesSeven.points 1).im = 11 * Real.sqrt 3 / 2) ∧
    ((fig1IsoscelesSeven.points 2).re = -2 + 13 / 2 ∧
      (fig1IsoscelesSeven.points 2).im = 13 * Real.sqrt 3 / 2) := by
  dsimp [fig1IsoscelesSeven]
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩⟩

/-- `fig1IsoscelesSeven` has Eisenstein vertices, side lengths `(7√3, 7√3, 2√3)`, area `12√3`, and
is both an `IsEisensteinHeronTriangle` and `IsPerimeterDominant`. -/
theorem fig1IsoscelesSeven_properties :
    HasEisensteinVertices fig1IsoscelesSeven ∧
      HasSideLengths fig1IsoscelesSeven (7 * Real.sqrt 3) (7 * Real.sqrt 3) (2 * Real.sqrt 3) ∧
      fig1IsoscelesSeven.volume = 12 * Real.sqrt 3 ∧
      IsEisensteinHeronTriangle fig1IsoscelesSeven ∧
      IsPerimeterDominant fig1IsoscelesSeven := by
  have hS_ord : HasSideLengths fig1IsoscelesSeven (((7 : ℕ) : ℝ) * Real.sqrt 3)
      (((2 : ℕ) : ℝ) * Real.sqrt 3) (((7 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3 (by decide) (by decide) (by decide)
  have hSN := hS_ord.swap_right
  have hS : HasSideLengths fig1IsoscelesSeven
      (7 * Real.sqrt 3) (7 * Real.sqrt 3) (2 * Real.sqrt 3) := by simpa using hSN
  have hVN : fig1IsoscelesSeven.volume = ((48 : ℕ) : ℝ) * Real.sqrt 3 / 4 :=
    volume_of_hasSideLengths_mul_sqrt3 hSN (by decide)
  have hV : fig1IsoscelesSeven.volume = 12 * Real.sqrt 3 := by rw [hVN]; push_cast; ring
  exact ⟨hasEisensteinVertices_mk, hS, hV,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨7, 7, 2, 48, by omega, by omega, by omega, by omega, hSN, hVN⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hSN hVN).mpr (by omega)⟩

/-- Illustrated scalene triangle on `eisensteinLattice`, with Eisenstein vertices `(0, 0)`,
`(13, 11)`, `(10, 5)`, Cartesian coordinates `(0, 0)`, `(2 + 11/2, 11√3/2)`, `(5 + 5/2, 5√3/2)`,
side lengths `(3√3, 5√3, 7√3)`, and area `45√3 / 4`. -/
noncomputable def fig1ScaleneThreeFiveSeven : Affine.Triangle ℝ ℂ where
  points := ![eisensteinCoord 0 0, eisensteinCoord 13 11, eisensteinCoord 10 5]
  independent := affineIndependent_eisensteinCoord (by decide)

/-- Exact Cartesian `(re, im)` coordinates of the vertices of `fig1ScaleneThreeFiveSeven`. -/
theorem fig1ScaleneThreeFiveSeven_coords :
    ((fig1ScaleneThreeFiveSeven.points 0).re = 0 ∧
      (fig1ScaleneThreeFiveSeven.points 0).im = 0) ∧
    ((fig1ScaleneThreeFiveSeven.points 1).re = 2 + 11 / 2 ∧
      (fig1ScaleneThreeFiveSeven.points 1).im = 11 * Real.sqrt 3 / 2) ∧
    ((fig1ScaleneThreeFiveSeven.points 2).re = 5 + 5 / 2 ∧
      (fig1ScaleneThreeFiveSeven.points 2).im = 5 * Real.sqrt 3 / 2) := by
  dsimp [fig1ScaleneThreeFiveSeven]
  simp only [eisensteinCoord_re, eisensteinCoord_im]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by ring⟩, ⟨by norm_num, by ring⟩⟩

/-- `fig1ScaleneThreeFiveSeven` has Eisenstein vertices, side lengths `(3√3, 5√3, 7√3)` (and
`(7√3, 5√3, 3√3)`), area `45√3 / 4`, is scalene, and is both an `IsEisensteinHeronTriangle` and
`IsPerimeterDominant`. -/
theorem fig1ScaleneThreeFiveSeven_properties :
    HasEisensteinVertices fig1ScaleneThreeFiveSeven ∧
      HasSideLengths fig1ScaleneThreeFiveSeven
        (3 * Real.sqrt 3) (5 * Real.sqrt 3) (7 * Real.sqrt 3) ∧
      HasSideLengths fig1ScaleneThreeFiveSeven
        (7 * Real.sqrt 3) (5 * Real.sqrt 3) (3 * Real.sqrt 3) ∧
      fig1ScaleneThreeFiveSeven.Scalene ∧
      fig1ScaleneThreeFiveSeven.volume = 45 * Real.sqrt 3 / 4 ∧
      IsEisensteinHeronTriangle fig1ScaleneThreeFiveSeven ∧
      IsPerimeterDominant fig1ScaleneThreeFiveSeven := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd01 : dist (fig1ScaleneThreeFiveSeven.points 0) (fig1ScaleneThreeFiveSeven.points 1) =
      7 * Real.sqrt 3 :=
    dist_eisensteinCoord_eq_of_sq 0 0 13 11 (by positivity) (by rw [mul_pow, hs3]; norm_num)
  have hd12 : dist (fig1ScaleneThreeFiveSeven.points 1) (fig1ScaleneThreeFiveSeven.points 2) =
      3 * Real.sqrt 3 :=
    dist_eisensteinCoord_eq_of_sq 13 11 10 5 (by positivity) (by rw [mul_pow, hs3]; norm_num)
  have hd20 : dist (fig1ScaleneThreeFiveSeven.points 2) (fig1ScaleneThreeFiveSeven.points 0) =
      5 * Real.sqrt 3 :=
    dist_eisensteinCoord_eq_of_sq 10 5 0 0 (by positivity) (by rw [mul_pow, hs3]; norm_num)
  have hd02 : dist (fig1ScaleneThreeFiveSeven.points 0) (fig1ScaleneThreeFiveSeven.points 2) =
      5 * Real.sqrt 3 := by rw [dist_comm]; exact hd20
  have hS_ord : HasSideLengths fig1ScaleneThreeFiveSeven (((7 : ℕ) : ℝ) * Real.sqrt 3)
      (((3 : ℕ) : ℝ) * Real.sqrt 3) (((5 : ℕ) : ℝ) * Real.sqrt 3) :=
    hasSideLengths_mk_sqrt3 (by decide) (by decide) (by decide)
  have hSN := hS_ord.rotate
  have hS357 : HasSideLengths fig1ScaleneThreeFiveSeven
      (3 * Real.sqrt 3) (5 * Real.sqrt 3) (7 * Real.sqrt 3) := by simpa using hSN
  have hS753 : HasSideLengths fig1ScaleneThreeFiveSeven
      (7 * Real.sqrt 3) (5 * Real.sqrt 3) (3 * Real.sqrt 3) := by simpa using hS_ord.swap_right
  have hscalene : fig1ScaleneThreeFiveSeven.Scalene := by
    rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
    dsimp only at heq
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h₁ h₂ heq
    all_goals first
      | rfl
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | (rw [hd01, hd02] at heq; linarith)
      | (rw [hd01, hd12] at heq; linarith)
      | (rw [hd02, hd12] at heq; linarith)
  have hVN : fig1ScaleneThreeFiveSeven.volume = ((45 : ℕ) : ℝ) * Real.sqrt 3 / 4 :=
    volume_of_hasSideLengths_mul_sqrt3 hSN (by decide)
  have hV : fig1ScaleneThreeFiveSeven.volume = 45 * Real.sqrt 3 / 4 := by simpa using hVN
  exact ⟨hasEisensteinVertices_mk, hS357, hS753, hscalene, hV,
    (isEisensteinHeronTriangle_iff_hasSideLengths _).mpr
      ⟨3, 5, 7, 45, by omega, by omega, by omega, by omega, hSN, hVN⟩,
    (isPerimeterDominant_iff_lt_four_mul_sum hSN hVN).mpr (by omega)⟩

end Papers.arxiv_2312_10866
