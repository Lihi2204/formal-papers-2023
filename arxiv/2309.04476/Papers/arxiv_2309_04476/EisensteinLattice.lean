module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Triangles on the Eisenstein Lattice", arXiv:2309.04476 (v1),
   https://arxiv.org/abs/2309.04476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingSignMatrix.DoubleStaircase
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Eisenstein Lattice, Equable Triangles, and Euclidean Normalization

This module establishes the geometric and arithmetic foundations for equable triangles on the
Eisenstein lattice $\mathbb{Z}[\omega] \subset \mathbb{C}$, where
$\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$ is the primitive cube root of unity in the upper
half-plane:

* **Eisenstein integers in $\mathbb{C}$**: `eisensteinOmega`, the embedding
  `eisensteinComplexLift` from `AlternatingSignMatrix.EisensteinInt` into $\mathbb{C}$, the
  `ℤ`-submodule `eisensteinLattice`, its $\mathbb{R}$-basis `eisensteinRealBasis`, ring/conjugation
  closure, and exact integer formulas for squared Euclidean distances, real inner products, and the
  complex area form.
* **Triangles, perimeter, area, and Heron's formula**: `trianglePerimeter` and `IsEquableTriangle`
  on `Affine.Triangle ℝ P`, Euclidean-isometry and permutation invariance, the complex determinant
  area formula matching Lebesgue measure on `t.closedInterior`, the signed area formula
  $\frac{\sqrt{3}}{4}(a_1 b_2 - a_2 b_1)$ on `eisensteinLattice`, Heron's identity, and a
  degeneracy guard for collinear triples.
* **Congruence and first-quadrant lattice normalization**: `AreTrianglesCongruent` via global
  affine isometries $f : P \simeq_{\mathrm{ai}} P$ and vertex permutations, equivalence with
  vertex-set congruence and pairwise distance matching, and normalization of any triangle with
  vertices in `eisensteinLattice` to $C = 0$, $A = a_1 + a_2\omega$, $B = b_1 + b_2\omega$ with
  $a_1, a_2, b_1, b_2 \in \mathbb{N}$ and $a_1 b_2 > a_2 b_1$.

## Main declarations

* `Papers.arxiv_2309_04476.eisensteinOmega`, `Papers.arxiv_2309_04476.eisensteinLattice`,
  `Papers.arxiv_2309_04476.mem_eisensteinLattice_iff`,
  `Papers.arxiv_2309_04476.eisensteinComplexLift`,
  `Papers.arxiv_2309_04476.eisensteinRealBasis`.
* `Papers.arxiv_2309_04476.normSq_int_add_int_mul_omega`,
  `Papers.arxiv_2309_04476.dist_sq_int_add_int_mul_omega`,
  `Papers.arxiv_2309_04476.trianglePerimeter`,
  `Papers.arxiv_2309_04476.IsEquableTriangle`,
  `Papers.arxiv_2309_04476.isEquableTriangle_iff_measure_real_closedInterior`,
  `Papers.arxiv_2309_04476.triangle_volume_eisenstein`,
  `Papers.arxiv_2309_04476.sixteen_mul_volume_sq_eq_heron`.
* `Papers.arxiv_2309_04476.AreTrianglesCongruent`,
  `Papers.arxiv_2309_04476.exists_congruent_eisenstein_triangle_nonneg_coords`.

## Source correspondence

* Section 1 (`main.tex`, lines 42--43): `eisensteinOmega`,
  `eisensteinLattice`, `trianglePerimeter`, `IsEquableTriangle`.
* Section 2 (`main.tex`, lines 109--110, `\eqref{E}`):
  `exists_congruent_eisenstein_triangle_nonneg_coords`, `dist_sq_int_add_int_mul_omega`,
  `triangle_signed_volume_eisenstein`, `sixteen_mul_volume_sq_eq_heron`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04476

open scoped ComplexConjugate EuclideanGeometry RealInnerProductSpace

/-! ### 1. The Eisenstein Generator and Lattice in `ℂ` -/

/-- The primitive cube root of unity $\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2} \in \mathbb{C}$
generating the Eisenstein lattice. -/
noncomputable def eisensteinOmega : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Definitional unfolding of `eisensteinOmega`. -/
theorem eisensteinOmega_def : eisensteinOmega = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by rfl

/-- Real part of `eisensteinOmega`. -/
@[simp, grind =]
theorem eisensteinOmega_re : eisensteinOmega.re = -1 / 2 := by rfl

/-- Imaginary part of `eisensteinOmega`. -/
@[simp, grind =]
theorem eisensteinOmega_im : eisensteinOmega.im = Real.sqrt 3 / 2 := by rfl

/-- The minimal polynomial identity $\omega^2 + \omega + 1 = 0$ for `eisensteinOmega`. -/
theorem eisensteinOmega_sq_add_add_one : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := by
  apply Complex.ext
  · simp [sq, eisensteinOmega_def]
    ring_nf
    norm_num
  · simp [sq, eisensteinOmega_def]
    ring

/-- The quadratic reduction $\omega^2 = -\omega - 1$ for `eisensteinOmega`. -/
theorem eisensteinOmega_sq : eisensteinOmega ^ 2 = -eisensteinOmega - 1 := by
  linear_combination eisensteinOmega_sq_add_add_one

/-- Cube relation $\omega^3 = 1$ for `eisensteinOmega`. -/
theorem eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 := by
  linear_combination (eisensteinOmega - 1) * eisensteinOmega_sq_add_add_one

/-- Complex conjugate $\overline{\omega} = -1 - \omega$ of `eisensteinOmega`. -/
theorem star_eisensteinOmega : star eisensteinOmega = -1 - eisensteinOmega := by
  apply Complex.ext
  · simp [eisensteinOmega_re]
    ring
  · simp [eisensteinOmega_im]

/-- Squared norm $|\omega|^2 = 1$ of `eisensteinOmega`. -/
@[simp]
theorem normSq_eisensteinOmega : Complex.normSq eisensteinOmega = 1 := by
  rw [Complex.normSq_apply]
  simp only [eisensteinOmega_re, eisensteinOmega_im]
  ring_nf
  norm_num

/-- Euclidean norm $\|\omega\| = 1$ of `eisensteinOmega`. -/
@[simp]
theorem norm_eisensteinOmega : ‖eisensteinOmega‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, normSq_eisensteinOmega]

/-- Canonical ring embedding from `AlternatingSignMatrix.EisensteinInt` into `ℂ` sending
`eisensteinOmegaInt` to `eisensteinOmega`. -/
noncomputable def eisensteinComplexLift : AlternatingSignMatrix.EisensteinInt →+* ℂ :=
  AlternatingSignMatrix.eisensteinLift eisensteinOmega eisensteinOmega_sq_add_add_one

/-- Definitional unfolding of `eisensteinComplexLift`. -/
theorem eisensteinComplexLift_def :
    eisensteinComplexLift =
      AlternatingSignMatrix.eisensteinLift eisensteinOmega eisensteinOmega_sq_add_add_one := by
  rfl

/-- Evaluation formula for `eisensteinComplexLift`. -/
@[simp, grind =]
theorem eisensteinComplexLift_apply (z : AlternatingSignMatrix.EisensteinInt) :
    eisensteinComplexLift z = (z.re : ℂ) + (z.im : ℂ) * eisensteinOmega := by
  rfl

/-- Real part of `a + b * eisensteinOmega` for integers `a, b`. -/
theorem re_int_add_int_mul_omega (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * eisensteinOmega).re = (a : ℝ) - (b : ℝ) / 2 := by
  simp [eisensteinOmega_re]
  ring

/-- Imaginary part of `a + b * eisensteinOmega` for integers `a, b`. -/
theorem im_int_add_int_mul_omega (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * eisensteinOmega).im = (b : ℝ) * (Real.sqrt 3 / 2) := by
  simp [eisensteinOmega_im]

/-- Uniqueness of integer coordinates for elements of the form `a + b * eisensteinOmega`. -/
theorem int_add_int_mul_omega_inj {a₁ a₂ b₁ b₂ : ℤ}
    (h : (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega = (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have him := congrArg Complex.im h
  simp only [im_int_add_int_mul_omega] at him
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have ha2 : (a₂ : ℝ) = b₂ := mul_right_cancel₀ hsqrt_pos.ne' him
  have h2 : a₂ = b₂ := Int.cast_injective ha2
  have hre := congrArg Complex.re h
  simp only [re_int_add_int_mul_omega, h2] at hre
  have h1 : a₁ = b₁ := Int.cast_injective (sub_left_inj.mp hre)
  exact ⟨h1, h2⟩

/-- Injectivity of `eisensteinComplexLift`. -/
theorem eisensteinComplexLift_injective : Function.Injective eisensteinComplexLift := by
  intro z w h
  simp only [eisensteinComplexLift_apply] at h
  obtain ⟨hre, him⟩ := int_add_int_mul_omega_inj h
  exact QuadraticAlgebra.ext hre him

/-- The Eisenstein lattice $\mathbb{Z}[\omega] \subset \mathbb{C}$, defined as the
$\mathbb{Z}$-submodule generated by $1$ and $\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$. -/
noncomputable def eisensteinLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ {1, eisensteinOmega}

/-- Definitional unfolding of `eisensteinLattice`. -/
theorem eisensteinLattice_def :
    eisensteinLattice = Submodule.span ℤ {1, eisensteinOmega} := by
  rfl

/-- Membership characterization for `eisensteinLattice`: $z \in \mathbb{Z}[\omega]$ if and only if
$z = a + b\omega$ for integers $a, b \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mem_eisensteinLattice_iff {z : ℂ} :
    z ∈ eisensteinLattice ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * eisensteinOmega := by
  rw [eisensteinLattice_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by simp [zsmul_eq_mul]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by simp [zsmul_eq_mul]⟩

/-- Unique integer coordinates for every element of `eisensteinLattice`. -/
theorem existsUnique_coords_of_mem_eisensteinLattice {z : ℂ} (hz : z ∈ eisensteinLattice) :
    ∃! p : ℤ × ℤ, z = (p.1 : ℂ) + (p.2 : ℂ) * eisensteinOmega := by
  obtain ⟨a, b, rfl⟩ := mem_eisensteinLattice_iff.mp hz
  refine ⟨(a, b), rfl, ?_⟩
  rintro ⟨a', b'⟩ hp
  obtain ⟨h1, h2⟩ := int_add_int_mul_omega_inj hp.symm
  exact Prod.ext h1 h2

/-- Equivalence between membership in `eisensteinLattice` and membership in the range of
`eisensteinComplexLift`. -/
theorem mem_eisensteinLattice_iff_mem_range_lift {z : ℂ} :
    z ∈ eisensteinLattice ↔ z ∈ Set.range eisensteinComplexLift := by
  rw [mem_eisensteinLattice_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.re, w.im, by simp⟩

/-- Any integer linear combination $a + b\omega$ belongs to `eisensteinLattice`. -/
theorem eisensteinLattice_int_add_int_mul_omega (a b : ℤ) :
    (a : ℂ) + (b : ℂ) * eisensteinOmega ∈ eisensteinLattice :=
  mem_eisensteinLattice_iff.mpr ⟨a, b, rfl⟩

/-- `1` belongs to `eisensteinLattice`. -/
theorem eisensteinLattice_one_mem : (1 : ℂ) ∈ eisensteinLattice :=
  mem_eisensteinLattice_iff.mpr ⟨1, 0, by simp⟩

/-- `eisensteinOmega` belongs to `eisensteinLattice`. -/
theorem eisensteinLattice_omega_mem : eisensteinOmega ∈ eisensteinLattice :=
  mem_eisensteinLattice_iff.mpr ⟨0, 1, by simp⟩

/-- Natural-number combinations $a + b\omega$ belong to `eisensteinLattice`. -/
theorem eisensteinLattice_nat_add_nat_mul_omega (a b : ℕ) :
    (a : ℂ) + (b : ℂ) * eisensteinOmega ∈ eisensteinLattice := by
  simpa using eisensteinLattice_int_add_int_mul_omega a b

/-- `eisensteinLattice` is closed under multiplication in `ℂ`. -/
theorem eisensteinLattice_mul_mem {w z : ℂ} (hw : w ∈ eisensteinLattice)
    (hz : z ∈ eisensteinLattice) : w * z ∈ eisensteinLattice := by
  obtain ⟨a₁, a₂, rfl⟩ := mem_eisensteinLattice_iff.mp hw
  obtain ⟨b₁, b₂, rfl⟩ := mem_eisensteinLattice_iff.mp hz
  refine mem_eisensteinLattice_iff.mpr ⟨a₁ * b₁ - a₂ * b₂, a₁ * b₂ + a₂ * b₁ - a₂ * b₂, ?_⟩
  have hsq : eisensteinOmega * eisensteinOmega = -eisensteinOmega - 1 := by
    simpa [sq] using eisensteinOmega_sq
  push_cast
  calc
    ((a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega) * ((b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega)
        = (a₁ : ℂ) * b₁ + ((a₁ : ℂ) * b₂ + (a₂ : ℂ) * b₁) * eisensteinOmega +
            (a₂ : ℂ) * b₂ * (eisensteinOmega * eisensteinOmega) := by ring
    _ = (a₁ : ℂ) * b₁ + ((a₁ : ℂ) * b₂ + (a₂ : ℂ) * b₁) * eisensteinOmega +
            (a₂ : ℂ) * b₂ * (-eisensteinOmega - 1) := by rw [hsq]
    _ = ((a₁ : ℂ) * b₁ - (a₂ : ℂ) * b₂) +
            ((a₁ : ℂ) * b₂ + (a₂ : ℂ) * b₁ - (a₂ : ℂ) * b₂) * eisensteinOmega := by ring

/-- `eisensteinLattice` is closed under complex conjugation. -/
theorem eisensteinLattice_star_mem {z : ℂ} (hz : z ∈ eisensteinLattice) :
    star z ∈ eisensteinLattice := by
  obtain ⟨a, b, rfl⟩ := mem_eisensteinLattice_iff.mp hz
  refine mem_eisensteinLattice_iff.mpr ⟨a - b, -b, ?_⟩
  simp [star_eisensteinOmega]
  ring

private lemma linearIndependent_one_eisensteinOmega :
    LinearIndependent ℝ ![1, eisensteinOmega] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : (c 0 : ℂ) + (c 1 : ℂ) * eisensteinOmega = 0 := by
    simpa [Fin.sum_univ_two, Complex.real_smul] using hc
  have him := congrArg Complex.im hc'
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    eisensteinOmega_im, Complex.zero_im, zero_mul, add_zero, zero_add] at him
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hc1 : c 1 = 0 := (mul_eq_zero.mp him).resolve_right hsqrt_pos.ne'
  have hre := congrArg Complex.re hc'
  simp only [hc1, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_re,
    Complex.zero_re] at hre
  fin_cases i
  · exact hre
  · exact hc1

/-- The $\mathbb{R}$-basis `(1, eisensteinOmega)` of `ℂ`, realizing `eisensteinLattice` as a
two-dimensional lattice span. -/
noncomputable def eisensteinRealBasis : Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_one_eisensteinOmega
    (by simp [Complex.finrank_real_complex])

/-- Evaluation of `eisensteinRealBasis`. -/
@[simp]
theorem coe_eisensteinRealBasis :
    ⇑eisensteinRealBasis = ![1, eisensteinOmega] := by
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-! ### 2. Distance, Inner Product, and Area Formulas on `eisensteinLattice` -/

/-- Exact quadratic norm formula $|a + b\omega|^2 = a^2 - ab + b^2$ on `eisensteinLattice`. -/
theorem normSq_int_add_int_mul_omega (a b : ℤ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * eisensteinOmega) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  rw [Complex.normSq_apply]
  simp only [re_int_add_int_mul_omega, im_int_add_int_mul_omega]
  have hsq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  linear_combination (b : ℝ) ^ 2 * hsq

private lemma int_sq_sub_mul_add_sq_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private lemma int_sq_sub_mul_add_sq_pos {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 - a * b + b ^ 2 := by
  have h4 : 0 < (2 * a - b) ^ 2 + 3 * b ^ 2 := by
    rcases h with ha | hb
    · by_cases hb0 : b = 0
      · subst hb0
        have := sq_pos_of_ne_zero ha
        nlinarith
      · have := sq_pos_of_ne_zero hb0
        nlinarith [sq_nonneg (2 * a - b)]
    · have := sq_pos_of_ne_zero hb
      nlinarith [sq_nonneg (2 * a - b)]
  linarith

/-- Squared Euclidean distance between two Eisenstein lattice points
$a_1 + a_2\omega$ and $b_1 + b_2\omega$ equals $(a_1 - b_1)^2 - (a_1 - b_1)(a_2 - b_2) +
(a_2 - b_2)^2$. -/
theorem dist_sq_int_add_int_mul_omega (a₁ a₂ b₁ b₂ : ℤ) :
    dist ((a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega) ((b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) ^ 2 =
      (((a₁ - b₁) ^ 2 - (a₁ - b₁) * (a₂ - b₂) + (a₂ - b₂) ^ 2 : ℤ) : ℝ) := by
  rw [Complex.dist_eq, Complex.sq_norm]
  have hsub : ((a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega) -
      ((b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) =
      ((a₁ - b₁ : ℤ) : ℂ) + ((a₂ - b₂ : ℤ) : ℂ) * eisensteinOmega := by
    push_cast
    ring
  rw [hsub, normSq_int_add_int_mul_omega]

/-- The squared Euclidean distance between any two points of `eisensteinLattice` is a natural
number. -/
theorem dist_sq_mem_eisensteinLattice_isNat {w z : ℂ} (hw : w ∈ eisensteinLattice)
    (hz : z ∈ eisensteinLattice) : ∃ n : ℕ, dist w z ^ 2 = (n : ℝ) := by
  obtain ⟨a₁, a₂, rfl⟩ := mem_eisensteinLattice_iff.mp hw
  obtain ⟨b₁, b₂, rfl⟩ := mem_eisensteinLattice_iff.mp hz
  let d : ℤ := (a₁ - b₁) ^ 2 - (a₁ - b₁) * (a₂ - b₂) + (a₂ - b₂) ^ 2
  have hd : 0 ≤ d := int_sq_sub_mul_add_sq_nonneg (a₁ - b₁) (a₂ - b₂)
  refine ⟨d.toNat, ?_⟩
  rw [dist_sq_int_add_int_mul_omega]
  exact_mod_cast (Int.toNat_of_nonneg hd).symm

/-- Real inner product formula for two elements $a_1 + a_2\omega$ and $b_1 + b_2\omega$ of
`eisensteinLattice`. -/
theorem inner_int_add_int_mul_omega (a₁ a₂ b₁ b₂ : ℤ) :
    ⟪(a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega, (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega⟫ =
      (a₁ : ℝ) * b₁ - ((a₁ : ℝ) * b₂ + (a₂ : ℝ) * b₁) / 2 + (a₂ : ℝ) * b₂ := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_int_add_int_mul_omega,
    im_int_add_int_mul_omega]
  have hsq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linear_combination (a₂ : ℝ) * (b₂ : ℝ) * hsq

/-- Imaginary part of $\overline{a_1 + a_2\omega}(b_1 + b_2\omega)$, giving twice the signed area
determinant $\frac{\sqrt{3}}{2}(a_1 b_2 - a_2 b_1)$. -/
theorem im_star_mul_int_add_int_mul_omega (a₁ a₂ b₁ b₂ : ℤ) :
    (star ((a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega) *
        ((b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega)).im =
      (Real.sqrt 3 / 2) * ((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁) := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    re_int_add_int_mul_omega, im_int_add_int_mul_omega]
  ring

/-! ### 3. Triangles, Perimeter, Area, and Equable Triangles -/

section TriangleAPI

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
  [NormedAddTorsor V₂ P₂]

/-- The perimeter of a Euclidean triangle `t : Affine.Triangle ℝ P`, defined as the sum of its three
side lengths. -/
noncomputable def trianglePerimeter (t : Affine.Triangle ℝ P) : ℝ :=
  dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0)

/-- Definitional unfolding of `trianglePerimeter`. -/
theorem trianglePerimeter_def (t : Affine.Triangle ℝ P) :
    trianglePerimeter t =
      dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) +
        dist (t.points 2) (t.points 0) := by
  rfl

/-- Every non-degenerate Euclidean triangle has strictly positive perimeter. -/
theorem trianglePerimeter_pos (t : Affine.Triangle ℝ P) : 0 < trianglePerimeter t := by
  rw [trianglePerimeter_def]
  have h01 : 0 < dist (t.points 0) (t.points 1) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have h12 : 0 ≤ dist (t.points 1) (t.points 2) := dist_nonneg
  have h20 : 0 ≤ dist (t.points 2) (t.points 0) := dist_nonneg
  linarith

/-- Affine isometries preserve `trianglePerimeter`. -/
@[simp]
theorem trianglePerimeter_map (t : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    trianglePerimeter (t.map f.toAffineMap f.injective) = trianglePerimeter t := by
  simp [trianglePerimeter_def, f.dist_map]

/-- Reindexing the vertices of a triangle preserves `trianglePerimeter`. -/
@[simp]
theorem trianglePerimeter_reindex (t : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    trianglePerimeter (t.reindex σ) = trianglePerimeter t := by
  simp only [trianglePerimeter_def, Affine.Simplex.reindex_points, Function.comp_apply]
  have h01 : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
  have h12 : σ.symm 1 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
  have h02 : σ.symm 0 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
  obtain ⟨a, ha⟩ : ∃ a, σ.symm 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ.symm 1 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, σ.symm 2 = c := ⟨_, rfl⟩
  rw [ha] at h01 h02 ⊢
  rw [hb] at h01 h12 ⊢
  rw [hc] at h12 h02 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false]
  all_goals
    try rw [dist_comm (t.points 1) (t.points 0)]
    try rw [dist_comm (t.points 2) (t.points 1)]
    rw [dist_comm (t.points 2) (t.points 0)]
    ring

/-- A Euclidean triangle `t : Affine.Triangle ℝ P` is *equable* if its perimeter equals its area
(`t.volume`). -/
def IsEquableTriangle (t : Affine.Triangle ℝ P) : Prop :=
  trianglePerimeter t = t.volume

/-- Definitional unfolding of `IsEquableTriangle`. -/
theorem isEquableTriangle_def (t : Affine.Triangle ℝ P) :
    IsEquableTriangle t = (trianglePerimeter t = t.volume) := by
  rfl

/-- Equivalence characterization of `IsEquableTriangle`. -/
@[simp, grind =]
theorem isEquableTriangle_iff (t : Affine.Triangle ℝ P) :
    IsEquableTriangle t ↔ trianglePerimeter t = t.volume := by
  rfl

/-- Affine isometries preserve `IsEquableTriangle`. -/
theorem isEquableTriangle_map (t : Affine.Triangle ℝ P) (f : P →ᵃⁱ[ℝ] P₂) :
    IsEquableTriangle (t.map f.toAffineMap f.injective) ↔ IsEquableTriangle t := by
  simp [isEquableTriangle_iff]

/-- Reindexing vertices preserves `IsEquableTriangle`. -/
theorem isEquableTriangle_reindex (t : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    IsEquableTriangle (t.reindex σ) ↔ IsEquableTriangle t := by
  simp [isEquableTriangle_iff]

/-- **Heron's identity** for an arbitrary Euclidean triangle `t : Affine.Triangle ℝ P`. -/
theorem sixteen_mul_volume_sq_eq_heron (t : Affine.Triangle ℝ P) :
    (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (-dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (dist (t.points 0) (t.points 2) - dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) -
        dist (t.points 0) (t.points 1)) =
      16 * t.volume ^ 2 := by
  set a := dist (t.points 0) (t.points 2)
  set b := dist (t.points 1) (t.points 2)
  set c := dist (t.points 0) (t.points 1)
  set θ := ∠ (t.points 0) (t.points 2) (t.points 1)
  have hvol : t.volume = 2⁻¹ * a * b * Real.sin θ := by
    simpa [a, b, θ, dist_comm] using
      t.volume_eq_mul_sin (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
  have hcos : c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
    simpa [a, b, c, θ, pow_two] using
      EuclideanGeometry.law_cos (t.points 0) (t.points 2) (t.points 1)
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  calc
    (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
        = (2 * a * b) ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 := by ring
    _ = 4 * a ^ 2 * b ^ 2 - (2 * a * b * Real.cos θ) ^ 2 := by
          rw [show a ^ 2 + b ^ 2 - c ^ 2 = 2 * a * b * Real.cos θ by linarith]; ring
    _ = 4 * a ^ 2 * b ^ 2 * (1 - Real.cos θ ^ 2) := by ring
    _ = 16 * (2⁻¹ * a * b * Real.sin θ) ^ 2 := by rw [← hsin_sq]; ring
    _ = 16 * t.volume ^ 2 := by rw [← hvol]

end TriangleAPI

/-- Equivalence between `IsEquableTriangle t` for a complex triangle and equality of Euclidean
perimeter with the planar Lebesgue measure of `t.closedInterior`. -/
theorem isEquableTriangle_iff_measure_real_closedInterior (t : Affine.Triangle ℝ ℂ) :
    IsEquableTriangle t ↔
      trianglePerimeter t = MeasureTheory.MeasureSpace.volume.real t.closedInterior := by
  rw [isEquableTriangle_iff,
    Affine.Simplex.volume_eq_volume_real_closedInterior Complex.finrank_real_complex t]

/-- Determinant area formula for a complex triangle:
$\mathrm{Area}(t) = \frac{1}{2}|\mathrm{Im}(\overline{A - C}(B - C))|$. -/
theorem triangle_volume_eq_half_abs_im_star_mul (t : Affine.Triangle ℝ ℂ) :
    t.volume = |(star (t.points 0 - t.points 2) * (t.points 1 - t.points 2)).im| / 2 := by
  have : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  let x : ℂ := t.points 0 - t.points 2
  let y : ℂ := t.points 1 - t.points 2
  have hvol : t.volume = 2⁻¹ * ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y) := by
    have hv := t.volume_eq_mul_sin (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
    rw [dist_comm (t.points 2) (t.points 1), Complex.dist_eq, Complex.dist_eq] at hv
    exact hv
  have hsq : (‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y)) ^ 2 =
      |(Complex.orientation.areaForm x y)| ^ 2 := by
    rw [sq_abs]
    have hnorm : (‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y)) ^ 2 =
        ‖x‖ ^ 2 * ‖y‖ ^ 2 - (Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sin_sq]
      ring
    rw [hnorm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    have hpyth := Complex.orientation.inner_sq_add_areaForm_sq x y
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle x y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hprod : ‖x‖ * ‖y‖ * Real.sin (InnerProductGeometry.angle x y) =
      |(Complex.orientation.areaForm x y)| :=
    (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp hsq
  have harea : Complex.orientation.areaForm x y = (star x * y).im := Complex.areaForm x y
  rw [hvol, mul_assoc, mul_assoc, ← mul_assoc ‖x‖ ‖y‖ _, hprod, harea]
  ring

/-- Area formula for a complex triangle with vertices $A = a_1 + a_2\omega$, $B = b_1 + b_2\omega$,
and $C = 0$: $\mathrm{Area}(t) = \frac{\sqrt{3}}{4}|a_1 b_2 - a_2 b_1|$. -/
theorem triangle_volume_eisenstein (t : Affine.Triangle ℝ ℂ) (a₁ a₂ b₁ b₂ : ℤ)
    (h0 : t.points 0 = (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega)
    (h1 : t.points 1 = (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) (h2 : t.points 2 = 0) :
    t.volume = (Real.sqrt 3 / 4) * |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)| := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  rw [triangle_volume_eq_half_abs_im_star_mul, h0, h1, h2, sub_zero, sub_zero,
    im_star_mul_int_add_int_mul_omega, abs_mul, abs_of_pos hsqrt_pos]
  ring

/-- Signed area formula $\mathrm{Area}(t) = \frac{\sqrt{3}}{4}(a_1 b_2 - a_2 b_1)$ when
$a_1 b_2 > a_2 b_1$. -/
theorem triangle_signed_volume_eisenstein (t : Affine.Triangle ℝ ℂ) (a₁ a₂ b₁ b₂ : ℤ)
    (h0 : t.points 0 = (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega)
    (h1 : t.points 1 = (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) (h2 : t.points 2 = 0)
    (hpos : a₂ * b₁ < a₁ * b₂) :
    t.volume = (Real.sqrt 3 / 4) * ((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁) := by
  have hreal : (0 : ℝ) < (a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁ := by
    exact_mod_cast sub_pos.mpr hpos
  rw [triangle_volume_eisenstein t a₁ a₂ b₁ b₂ h0 h1 h2, abs_of_pos hreal]

/-- Collinearity degeneracy guard: any collinear triple $A, B, C \in \mathbb{C}$ whose Euclidean
perimeter equals its planar Lebesgue area must satisfy $A = B = C$. -/
theorem collinear_equable_degenerate (A B C : ℂ) (hcol : Collinear ℝ ({A, B, C} : Set ℂ))
    (heq : dist A B + dist B C + dist C A =
      MeasureTheory.MeasureSpace.volume.real (convexHull ℝ ({A, B, C} : Set ℂ))) :
    A = B ∧ B = C := by
  have hne_top : affineSpan ℝ ({A, B, C} : Set ℂ) ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set ℂ)) ≤ 1 := hcol.finrank_le_one
    have hdir : (affineSpan ℝ ({A, B, C} : Set ℂ)).direction =
        vectorSpan ℝ ({A, B, C} : Set ℂ) :=
      direction_affineSpan ℝ _
    rw [htop, AffineSubspace.direction_top] at hdir
    have h2 : Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set ℂ)) = 2 := by
      rw [← hdir]
      simp [Complex.finrank_real_complex]
    omega
  have hspan0 : MeasureTheory.MeasureSpace.volume
      ((affineSpan ℝ ({A, B, C} : Set ℂ) : AffineSubspace ℝ ℂ) : Set ℂ) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.MeasureSpace.volume _ hne_top
  have hsub : convexHull ℝ ({A, B, C} : Set ℂ) ⊆
      (affineSpan ℝ ({A, B, C} : Set ℂ) : Set ℂ) :=
    convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ ({A, B, C} : Set ℂ)).convex
  have harea0 : MeasureTheory.MeasureSpace.volume (convexHull ℝ ({A, B, C} : Set ℂ)) = 0 :=
    MeasureTheory.measure_mono_null hsub hspan0
  have hper0 : dist A B + dist B C + dist C A = 0 := by
    rw [heq, MeasureTheory.measureReal_def, harea0, ENNReal.toReal_zero]
  have h1 : 0 ≤ dist A B := dist_nonneg
  have h2 : 0 ≤ dist B C := dist_nonneg
  have h3 : 0 ≤ dist C A := dist_nonneg
  exact ⟨dist_eq_zero.mp (by linarith), dist_eq_zero.mp (by linarith)⟩

/-! ### 4. Euclidean Congruence and Normalization on `eisensteinLattice` -/

section Congruence

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Two Euclidean triangles are congruent up to Euclidean motions if there exists a global affine
isometry equivalence $f : P \simeq_{\mathrm{ai}} P$ and a vertex permutation $\sigma \in S_3$
satisfying $f(t_1(i)) = t_2(\sigma(i))$ for all $i \in \mathrm{Fin}\,3$. -/
def AreTrianglesCongruent (t₁ t₂ : Affine.Triangle ℝ P) : Prop :=
  ∃ (f : P ≃ᵃⁱ[ℝ] P) (σ : Equiv.Perm (Fin 3)), ∀ i : Fin 3, f (t₁.points i) = t₂.points (σ i)

/-- Definitional unfolding of `AreTrianglesCongruent`. -/
theorem areTrianglesCongruent_def (t₁ t₂ : Affine.Triangle ℝ P) :
    AreTrianglesCongruent t₁ t₂ =
      ∃ (f : P ≃ᵃⁱ[ℝ] P) (σ : Equiv.Perm (Fin 3)),
        ∀ i : Fin 3, f (t₁.points i) = t₂.points (σ i) := by
  rfl

/-- Reflexivity of `AreTrianglesCongruent`. -/
theorem areTrianglesCongruent_refl (t : Affine.Triangle ℝ P) : AreTrianglesCongruent t t := by
  exact ⟨AffineIsometryEquiv.refl ℝ P, 1, fun _ ↦ rfl⟩

/-- Symmetry of `AreTrianglesCongruent`. -/
theorem areTrianglesCongruent_symm {t₁ t₂ : Affine.Triangle ℝ P}
    (h : AreTrianglesCongruent t₁ t₂) : AreTrianglesCongruent t₂ t₁ := by
  obtain ⟨f, σ, hσ⟩ := h
  refine ⟨f.symm, σ⁻¹, fun i ↦ ?_⟩
  apply f.injective
  rw [f.apply_symm_apply, hσ (σ⁻¹ i)]
  simp

/-- Transitivity of `AreTrianglesCongruent`. -/
theorem areTrianglesCongruent_trans {t₁ t₂ t₃ : Affine.Triangle ℝ P}
    (h₁₂ : AreTrianglesCongruent t₁ t₂) (h₂₃ : AreTrianglesCongruent t₂ t₃) :
    AreTrianglesCongruent t₁ t₃ := by
  obtain ⟨f₁, σ₁, h₁⟩ := h₁₂
  obtain ⟨f₂, σ₂, h₂⟩ := h₂₃
  refine ⟨f₁.trans f₂, σ₂ * σ₁, fun i ↦ ?_⟩
  simp [h₁ i, h₂ (σ₁ i)]

/-- In a finite-dimensional real inner product space `E`, `AreTrianglesCongruent` is equivalent to
pairwise distance matching up to a vertex permutation. -/
theorem areTrianglesCongruent_iff_exists_perm_dist_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (t₁ t₂ : Affine.Triangle ℝ E) :
    AreTrianglesCongruent t₁ t₂ ↔
      ∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
        dist (t₁.points i) (t₁.points j) = dist (t₂.points (σ i)) (t₂.points (σ j)) := by
  constructor
  · rintro ⟨f, σ, hσ⟩
    refine ⟨σ, fun i j ↦ ?_⟩
    rw [← hσ i, ← hσ j, f.dist_map]
  · rintro ⟨σ, hdist⟩
    obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
      t₁.points (fun i ↦ t₂.points (σ i)) hdist
    exact ⟨f, σ, hf⟩

/-- Two triangles are congruent via `AreTrianglesCongruent` if and only if there is an affine
isometry mapping the vertex set of the first onto the vertex set of the second. -/
theorem areTrianglesCongruent_iff_exists_setRange_eq (t₁ t₂ : Affine.Triangle ℝ P) :
    AreTrianglesCongruent t₁ t₂ ↔
      ∃ f : P ≃ᵃⁱ[ℝ] P, Set.range (f ∘ t₁.points) = Set.range t₂.points := by
  constructor
  · rintro ⟨f, σ, hσ⟩
    refine ⟨f, ?_⟩
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, (hσ i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ.symm j, by simpa using hσ (σ.symm j)⟩
  · rintro ⟨f, hrange⟩
    have hbij : ∀ i : Fin 3, ∃! j : Fin 3, t₂.points j = f (t₁.points i) := by
      intro i
      have hmem : f (t₁.points i) ∈ Set.range t₂.points := by
        rw [← hrange]
        exact ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj, fun j' hj' ↦ t₂.independent.injective (hj'.trans hj.symm)⟩
    have hsurj : ∀ j : Fin 3, ∃ i : Fin 3, f (t₁.points i) = t₂.points j := by
      intro j
      have hmem : t₂.points j ∈ Set.range (f ∘ t₁.points) := by
        rw [hrange]
        exact ⟨j, rfl⟩
      exact hmem
    choose σ hσ using fun i ↦ (hbij i).exists
    have hσ_inj : Function.Injective σ := by
      intro i₁ i₂ heq
      apply t₁.independent.injective
      apply f.injective
      rw [← hσ i₁, ← hσ i₂, heq]
    have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
    exact ⟨f, Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩, fun i ↦ (hσ i).symm⟩

end Congruence

private noncomputable def eisensteinRotZeta : ℂ := 1 + eisensteinOmega

private lemma eisensteinRotZeta_eq_neg_sq : eisensteinRotZeta = -eisensteinOmega ^ 2 := by
  dsimp [eisensteinRotZeta]
  linear_combination eisensteinOmega_sq_add_add_one

private lemma norm_eisensteinRotZeta : ‖eisensteinRotZeta‖ = 1 := by
  rw [eisensteinRotZeta_eq_neg_sq, norm_neg, norm_pow, norm_eisensteinOmega, one_pow]

private lemma eisensteinRotZeta_pow_six : eisensteinRotZeta ^ 6 = 1 := by
  rw [eisensteinRotZeta_eq_neg_sq, neg_pow, show (-1 : ℂ) ^ 6 = 1 by norm_num, one_mul, ← pow_mul,
    show 2 * 6 = 3 * 4 by norm_num, pow_mul, eisensteinOmega_cube, one_pow]

private noncomputable def eisensteinRotIso (k : ℕ) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  ({ toFun := fun z ↦ eisensteinRotZeta ^ k * z
     invFun := fun z ↦ eisensteinRotZeta ^ (5 * k) * z
     map_add' := fun x y ↦ mul_add _ _ _
     map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
     left_inv := fun z ↦ by
       dsimp only
       rw [← mul_assoc, ← pow_add, show 5 * k + k = 6 * k by ring, pow_mul,
         eisensteinRotZeta_pow_six, one_pow, one_mul]
     right_inv := fun z ↦ by
       dsimp only
       rw [← mul_assoc, ← pow_add, show k + 5 * k = 6 * k by ring, pow_mul,
         eisensteinRotZeta_pow_six, one_pow, one_mul]
     norm_map' := fun z ↦ by
       change ‖eisensteinRotZeta ^ k * z‖ = ‖z‖
       rw [norm_mul, norm_pow, norm_eisensteinRotZeta, one_pow, one_mul] } :
      ℂ ≃ₗᵢ[ℝ] ℂ).toAffineIsometryEquiv

private lemma eisensteinRotZeta_mem_lattice : eisensteinRotZeta ∈ eisensteinLattice :=
  eisensteinLattice.add_mem eisensteinLattice_one_mem eisensteinLattice_omega_mem

private lemma eisensteinRotZeta_pow_mul_mem (k : ℕ) {z : ℂ} (hz : z ∈ eisensteinLattice) :
    eisensteinRotZeta ^ k * z ∈ eisensteinLattice := by
  induction k with
  | zero => simpa using hz
  | succ m ihm =>
    rw [pow_succ', mul_assoc]
    exact eisensteinLattice_mul_mem eisensteinRotZeta_mem_lattice ihm

private lemma eisensteinRotZeta_mul_coords (x y : ℤ) :
    eisensteinRotZeta * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((x - y : ℤ) : ℂ) + (x : ℂ) * eisensteinOmega := by
  dsimp [eisensteinRotZeta]
  have hsq : eisensteinOmega * eisensteinOmega = -eisensteinOmega - 1 := by
    simpa [sq] using eisensteinOmega_sq
  push_cast
  calc
    (1 + eisensteinOmega) * ((x : ℂ) + (y : ℂ) * eisensteinOmega)
        = (x : ℂ) + ((x : ℂ) + y) * eisensteinOmega + y * (eisensteinOmega * eisensteinOmega) := by
          ring
    _ = (x : ℂ) + ((x : ℂ) + y) * eisensteinOmega + y * (-eisensteinOmega - 1) := by rw [hsq]
    _ = ((x : ℂ) - y) + (x : ℂ) * eisensteinOmega := by ring

private lemma exists_rot_fundamental_sector (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ k : ℕ, ∃ a₁ a₂ : ℤ,
      eisensteinRotZeta ^ k * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
        (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega ∧ 0 ≤ a₂ ∧ a₂ < a₁ := by
  have h1 : eisensteinRotZeta ^ 1 * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((x - y : ℤ) : ℂ) + (x : ℂ) * eisensteinOmega := by
    simpa using eisensteinRotZeta_mul_coords x y
  have h2 : eisensteinRotZeta ^ 2 * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((-y : ℤ) : ℂ) + ((x - y : ℤ) : ℂ) * eisensteinOmega := by
    rw [pow_succ', mul_assoc, h1, eisensteinRotZeta_mul_coords]
    push_cast
    ring
  have h3 : eisensteinRotZeta ^ 3 * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((-x : ℤ) : ℂ) + ((-y : ℤ) : ℂ) * eisensteinOmega := by
    rw [pow_succ', mul_assoc, h2, eisensteinRotZeta_mul_coords]
    push_cast
    ring
  have h4 : eisensteinRotZeta ^ 4 * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((y - x : ℤ) : ℂ) + ((-x : ℤ) : ℂ) * eisensteinOmega := by
    rw [pow_succ', mul_assoc, h3, eisensteinRotZeta_mul_coords]
    push_cast
    ring
  have h5 : eisensteinRotZeta ^ 5 * ((x : ℂ) + (y : ℂ) * eisensteinOmega) =
      ((y : ℂ) + ((y - x : ℤ) : ℂ) * eisensteinOmega) := by
    rw [pow_succ', mul_assoc, h4, eisensteinRotZeta_mul_coords]
    push_cast
    ring
  by_cases c0 : 0 ≤ y ∧ y < x
  · exact ⟨0, x, y, by simp, c0.1, c0.2⟩
  · by_cases c1 : y < 0 ∧ 0 ≤ x
    · exact ⟨1, x - y, x, h1, c1.2, by omega⟩
    · by_cases c2 : y ≤ x ∧ x < 0
      · exact ⟨2, -y, x - y, h2, by omega, by omega⟩
      · by_cases c3 : x < y ∧ y ≤ 0
        · exact ⟨3, -x, -y, h3, by omega, by omega⟩
        · by_cases c4 : x ≤ 0 ∧ 0 < y
          · exact ⟨4, y - x, -x, h4, by omega, by omega⟩
          · exact ⟨5, y, y - x, h5, by omega, by omega⟩

private lemma sector_cone_pos_coords {a₁ a₂ b₁ b₂ : ℤ} (ha : 0 ≤ a₂ ∧ a₂ < a₁)
    (horient : a₂ * b₁ < a₁ * b₂)
    (hangle : (a₁ - a₂) * b₂ ≤ a₁ * b₁) : 0 < b₁ ∧ 0 < b₂ := by
  have ha1 : 0 < a₁ := by omega
  have hnorm_pos : 0 < a₁ ^ 2 - a₁ * a₂ + a₂ ^ 2 :=
    int_sq_sub_mul_add_sq_pos (Or.inl ha1.ne')
  have hmul_b2 : 0 < (a₁ ^ 2 - a₁ * a₂ + a₂ ^ 2) * b₂ := by
    have hid : (a₁ ^ 2 - a₁ * a₂ + a₂ ^ 2) * b₂ =
        a₁ * (a₁ * b₂ - a₂ * b₁) + a₂ * (a₁ * b₁ - (a₁ - a₂) * b₂) := by
      ring
    rw [hid]
    have hterm1 : 0 < a₁ * (a₁ * b₂ - a₂ * b₁) := mul_pos ha1 (sub_pos.mpr horient)
    have hterm2 : 0 ≤ a₂ * (a₁ * b₁ - (a₁ - a₂) * b₂) :=
      mul_nonneg ha.1 (sub_nonneg.mpr hangle)
    linarith
  have hb2 : 0 < b₂ := pos_of_mul_pos_right hmul_b2 hnorm_pos.le
  have hb1_mul : 0 < a₁ * b₁ := by
    have : 0 < (a₁ - a₂) * b₂ := mul_pos (by omega) hb2
    omega
  have hb1 : 0 < b₁ := pos_of_mul_pos_right hb1_mul ha1.le
  exact ⟨hb1, hb2⟩

private lemma angle_le_pi_div_three_implies_ineq {a₁ a₂ b₁ b₂ : ℤ}
    (hz0 : (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega ≠ 0)
    (hz1 : (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega ≠ 0)
    (horient : a₂ * b₁ < a₁ * b₂)
    (hle : ∠ ((a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega) 0
      ((b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) ≤ Real.pi / 3) :
    (a₁ - a₂) * b₂ ≤ a₁ * b₁ := by
  let z₀ : ℂ := (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega
  let z₁ : ℂ := (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega
  have hθ0 : 0 ≤ InnerProductGeometry.angle z₀ z₁ := InnerProductGeometry.angle_nonneg _ _
  have hθpi : InnerProductGeometry.angle z₀ z₁ ≤ Real.pi / 3 := by
    simpa [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, z₀, z₁] using hle
  have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hθ_mem : InnerProductGeometry.angle z₀ z₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi / 3) ≤ Real.cos (InnerProductGeometry.angle z₀ z₁) :=
    Real.strictAntiOn_cos.antitoneOn hθ_mem hpi3_mem hθpi
  rw [Real.cos_pi_div_three, InnerProductGeometry.cos_angle] at hcos_le
  have hnorm0 : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
  have hnorm1 : 0 < ‖z₁‖ := norm_pos_iff.mpr hz1
  have hinner_ge : ‖z₀‖ * ‖z₁‖ ≤ 2 * ⟪z₀, z₁⟫ := by
    rw [one_div, le_div_iff₀ (mul_pos hnorm0 hnorm1)] at hcos_le
    linarith
  have hinner_nonneg : 0 ≤ ⟪z₀, z₁⟫ := by
    have : 0 ≤ ‖z₀‖ * ‖z₁‖ := by positivity
    linarith
  have hsq : ‖z₀‖ ^ 2 * ‖z₁‖ ^ 2 ≤ 4 * ⟪z₀, z₁⟫ ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hinner_ge
    linarith
  have hnorm_id : ‖z₀‖ ^ 2 * ‖z₁‖ ^ 2 = ⟪z₀, z₁⟫ ^ 2 + (star z₀ * z₁).im ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.inner, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have him_le_sq : (star z₀ * z₁).im ^ 2 ≤ 3 * ⟪z₀, z₁⟫ ^ 2 := by linarith
  have him_pos : 0 < (star z₀ * z₁).im := by
    rw [im_star_mul_int_add_int_mul_omega]
    have hsub : (0 : ℝ) < (a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁ := by
      exact_mod_cast sub_pos.mpr horient
    positivity
  have h3_sq : (Real.sqrt 3 * ⟪z₀, z₁⟫) ^ 2 = 3 * ⟪z₀, z₁⟫ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have him_le : (star z₀ * z₁).im ≤ Real.sqrt 3 * ⟪z₀, z₁⟫ := by
    by_contra hlt
    push Not at hlt
    have hsq_lt : (Real.sqrt 3 * ⟪z₀, z₁⟫) ^ 2 < (star z₀ * z₁).im ^ 2 :=
      sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg 3) hinner_nonneg]) hlt
    linarith
  rw [im_star_mul_int_add_int_mul_omega, inner_int_add_int_mul_omega] at him_le
  have hcancel : (a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁ ≤
      2 * ((a₁ : ℝ) * b₁ - ((a₁ : ℝ) * b₂ + (a₂ : ℝ) * b₁) / 2 + (a₂ : ℝ) * b₂) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
    nlinarith
  have hineq_real : ((a₁ : ℝ) - a₂) * b₂ ≤ (a₁ : ℝ) * b₁ := by linarith
  exact_mod_cast hineq_real

/-- Every triangle with vertices in `eisensteinLattice` is congruent via a lattice-preserving
Euclidean motion and vertex permutation to a triangle with vertices $A = a_1 + a_2\omega$,
$B = b_1 + b_2\omega$, and $C = 0$, where $a_1, a_2, b_1, b_2 \in \mathbb{N}$ and
$a_1 b_2 - a_2 b_1 > 0$. -/
theorem exists_congruent_eisenstein_triangle_nonneg_coords (t : Affine.Triangle ℝ ℂ)
    (ht : ∀ i : Fin 3, t.points i ∈ eisensteinLattice) :
    ∃ (t' : Affine.Triangle ℝ ℂ) (a₁ a₂ b₁ b₂ : ℕ),
      AreTrianglesCongruent t t' ∧
        t'.points 0 = (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega ∧
        t'.points 1 = (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega ∧
        t'.points 2 = 0 ∧
        (a₂ : ℤ) * b₁ < (a₁ : ℤ) * b₂ := by
  have h01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
  have hsum :
      ∠ (t.points 0) (t.points 1) (t.points 2) +
        ∠ (t.points 1) (t.points 2) (t.points 0) +
        ∠ (t.points 2) (t.points 0) (t.points 1) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (t.points 2) h01.symm
  have hleast : ∃ σ₀ : Equiv.Perm (Fin 3),
      ∠ (t.points (σ₀ 0)) (t.points (σ₀ 2)) (t.points (σ₀ 1)) ≤ Real.pi / 3 := by
    by_cases hA : ∠ (t.points 1) (t.points 0) (t.points 2) ≤ Real.pi / 3
    · refine ⟨Equiv.swap 0 2, ?_⟩
      have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs1, EuclideanGeometry.angle_comm]
      exact hA
    · by_cases hB : ∠ (t.points 0) (t.points 1) (t.points 2) ≤ Real.pi / 3
      · refine ⟨Equiv.swap 1 2, ?_⟩
        have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hs0]
        exact hB
      · refine ⟨1, ?_⟩
        have hC : ∠ (t.points 0) (t.points 2) (t.points 1) ≤ Real.pi / 3 := by
          rw [EuclideanGeometry.angle_comm (t.points 1) (t.points 2) (t.points 0),
            EuclideanGeometry.angle_comm (t.points 2) (t.points 0) (t.points 1)] at hsum
          linarith
        simpa using hC
  obtain ⟨σ₀, hσ₀⟩ := hleast
  let t₁ : Affine.Triangle ℝ ℂ := t.reindex σ₀⁻¹
  have ht₁_pts : ∀ i : Fin 3, t₁.points i = t.points (σ₀ i) := by
    intro i
    simp only [t₁, Affine.Simplex.reindex_points, Function.comp_apply]
    exact congrArg t.points (DFunLike.congr_fun (Equiv.symm_symm σ₀) i)
  let ftrans : ℂ ≃ᵃⁱ[ℝ] ℂ := AffineIsometryEquiv.vaddConst ℝ (-t₁.points 2)
  let t₂ : Affine.Triangle ℝ ℂ := t₁.map ftrans.toAffineMap ftrans.injective
  have ht₂_pts : ∀ i : Fin 3, t₂.points i = ftrans (t₁.points i) := fun _ ↦ rfl
  have ht₂_0 : t₂.points 0 = t₁.points 0 - t₁.points 2 := by
    simp [ht₂_pts, ftrans, vadd_eq_add, sub_eq_add_neg]
  have ht₂_1 : t₂.points 1 = t₁.points 1 - t₁.points 2 := by
    simp [ht₂_pts, ftrans, vadd_eq_add, sub_eq_add_neg]
  have ht₂_2 : t₂.points 2 = 0 := by
    simp [ht₂_pts, ftrans, vadd_eq_add]
  have hz0_mem : t₂.points 0 ∈ eisensteinLattice := by
    rw [ht₂_0, ht₁_pts 0, ht₁_pts 2]
    exact eisensteinLattice.sub_mem (ht (σ₀ 0)) (ht (σ₀ 2))
  have hz1_mem : t₂.points 1 ∈ eisensteinLattice := by
    rw [ht₂_1, ht₁_pts 1, ht₁_pts 2]
    exact eisensteinLattice.sub_mem (ht (σ₀ 1)) (ht (σ₀ 2))
  have hang₂ : ∠ (t₂.points 0) 0 (t₂.points 1) ≤ Real.pi / 3 := by
    rw [← ht₂_2]
    change ∠ (ftrans.toAffineIsometry (t₁.points 0)) (ftrans.toAffineIsometry (t₁.points 2))
      (ftrans.toAffineIsometry (t₁.points 1)) ≤ Real.pi / 3
    rw [ftrans.toAffineIsometry.angle_map, ht₁_pts 0, ht₁_pts 2, ht₁_pts 1]
    exact hσ₀
  obtain ⟨u₁, u₂, hu⟩ := mem_eisensteinLattice_iff.mp hz0_mem
  obtain ⟨v₁, v₂, hv⟩ := mem_eisensteinLattice_iff.mp hz1_mem
  have him_ne : u₁ * v₂ - u₂ * v₁ ≠ 0 := by
    intro h0
    have hvol0 : t₂.volume = 0 := by
      rw [triangle_volume_eisenstein t₂ u₁ u₂ v₁ v₂ hu hv ht₂_2]
      have hreal0 : (u₁ : ℝ) * v₂ - (u₂ : ℝ) * v₁ = 0 := by exact_mod_cast h0
      rw [hreal0, abs_zero, mul_zero]
    exact t₂.volume_pos.ne' hvol0
  let conjIso : ℂ ≃ᵃⁱ[ℝ] ℂ := Complex.conjLIE.toAffineIsometryEquiv
  let f_orient : ℂ ≃ᵃⁱ[ℝ] ℂ :=
    if u₁ * v₂ - u₂ * v₁ < 0 then ftrans.trans conjIso else ftrans
  let t₃ : Affine.Triangle ℝ ℂ := t₁.map f_orient.toAffineMap f_orient.injective
  have ht₃_pts : ∀ i : Fin 3, t₃.points i = f_orient (t₁.points i) := fun _ ↦ rfl
  have ht₃_2 : t₃.points 2 = 0 := by
    rw [ht₃_pts 2]
    dsimp [f_orient]
    split_ifs <;> simp [ftrans, conjIso, vadd_eq_add]
  have ht₃_0_mem : t₃.points 0 ∈ eisensteinLattice := by
    rw [ht₃_pts 0]
    dsimp [f_orient]
    split_ifs
    · simpa [conjIso, ht₂_pts 0] using eisensteinLattice_star_mem hz0_mem
    · simpa [ht₂_pts 0] using hz0_mem
  have ht₃_1_mem : t₃.points 1 ∈ eisensteinLattice := by
    rw [ht₃_pts 1]
    dsimp [f_orient]
    split_ifs
    · simpa [conjIso, ht₂_pts 1] using eisensteinLattice_star_mem hz1_mem
    · simpa [ht₂_pts 1] using hz1_mem
  have hang₃ : ∠ (t₃.points 0) 0 (t₃.points 1) ≤ Real.pi / 3 := by
    rw [ht₃_pts 0, ht₃_pts 1]
    dsimp [f_orient]
    split_ifs
    · have h0 : (ftrans.trans conjIso) (t₁.points 0) = conjIso.toAffineIsometry (t₂.points 0) :=
        rfl
      have h1 : (ftrans.trans conjIso) (t₁.points 1) = conjIso.toAffineIsometry (t₂.points 1) :=
        rfl
      have h2 : (0 : ℂ) = conjIso.toAffineIsometry 0 := by simp [conjIso]
      rw [h0, h1, h2, conjIso.toAffineIsometry.angle_map]
      exact hang₂
    · simpa [ht₂_pts 0, ht₂_pts 1] using hang₂
  have him_pos₃ : 0 < (star (t₃.points 0) * t₃.points 1).im := by
    rw [ht₃_pts 0, ht₃_pts 1]
    dsimp [f_orient]
    split_ifs with hneg
    · have h0 : (ftrans.trans conjIso) (t₁.points 0) = star (t₂.points 0) := rfl
      have h1 : (ftrans.trans conjIso) (t₁.points 1) = star (t₂.points 1) := rfl
      rw [h0, h1]
      change 0 < (star (star (t₂.points 0)) * star (t₂.points 1)).im
      rw [star_star, hu, hv]
      have hconj : (((u₁ : ℂ) + (u₂ : ℂ) * eisensteinOmega) *
          star ((v₁ : ℂ) + (v₂ : ℂ) * eisensteinOmega)).im =
          -(star ((u₁ : ℂ) + (u₂ : ℂ) * eisensteinOmega) *
            ((v₁ : ℂ) + (v₂ : ℂ) * eisensteinOmega)).im := by
        simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hconj, im_star_mul_int_add_int_mul_omega]
      have hneg_r : (u₁ : ℝ) * v₂ - (u₂ : ℝ) * v₁ < 0 := by exact_mod_cast hneg
      have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      nlinarith
    · rw [← ht₂_pts 0, ← ht₂_pts 1, hu, hv]
      change 0 < (star ((u₁ : ℂ) + (u₂ : ℂ) * eisensteinOmega) *
        ((v₁ : ℂ) + (v₂ : ℂ) * eisensteinOmega)).im
      rw [im_star_mul_int_add_int_mul_omega]
      have hpos_i : 0 < u₁ * v₂ - u₂ * v₁ := lt_of_le_of_ne (not_lt.mp hneg) him_ne.symm
      have hpos_r : (0 : ℝ) < (u₁ : ℝ) * v₂ - (u₂ : ℝ) * v₁ := by exact_mod_cast hpos_i
      positivity
  obtain ⟨x, y, hx⟩ := mem_eisensteinLattice_iff.mp ht₃_0_mem
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : t₃.points 0 = 0 := by rw [hx, hboth.1, hboth.2]; simp
    exact t₃.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2) (h0.trans ht₃_2.symm)
  obtain ⟨k, a₁, a₂, ha_eq, ha_sec⟩ := exists_rot_fundamental_sector x y hxy_ne
  let f_final : ℂ ≃ᵃⁱ[ℝ] ℂ := f_orient.trans (eisensteinRotIso k)
  let t' : Affine.Triangle ℝ ℂ := t₁.map f_final.toAffineMap f_final.injective
  have ht'_pts : ∀ i : Fin 3, t'.points i = eisensteinRotIso k (t₃.points i) := fun _ ↦ rfl
  have ht'_0 : t'.points 0 = (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega := by
    rw [ht'_pts 0, hx]
    exact ha_eq
  have ht'_2 : t'.points 2 = 0 := by
    rw [ht'_pts 2, ht₃_2]
    change eisensteinRotZeta ^ k * 0 = 0
    simp
  have ht'_1_mem : t'.points 1 ∈ eisensteinLattice := by
    rw [ht'_pts 1]
    exact eisensteinRotZeta_pow_mul_mem k ht₃_1_mem
  obtain ⟨b₁, b₂, hb_eq⟩ := mem_eisensteinLattice_iff.mp ht'_1_mem
  have him_pos' : 0 < (star (t'.points 0) * t'.points 1).im := by
    rw [ht'_pts 0, ht'_pts 1]
    change 0 < (star (eisensteinRotZeta ^ k * t₃.points 0) *
      (eisensteinRotZeta ^ k * t₃.points 1)).im
    rw [star_mul]
    have hnsq : Complex.normSq eisensteinRotZeta = 1 := by
      rw [← Complex.sq_norm, norm_eisensteinRotZeta, one_pow]
    have hunit : star (eisensteinRotZeta ^ k) * eisensteinRotZeta ^ k = 1 := by
      change (starRingEnd ℂ) (eisensteinRotZeta ^ k) * eisensteinRotZeta ^ k = 1
      rw [← Complex.normSq_eq_conj_mul_self, map_pow, hnsq, one_pow, Complex.ofReal_one]
    calc
      0 < (star (t₃.points 0) * t₃.points 1).im := him_pos₃
      _ = (star (t₃.points 0) * (star (eisensteinRotZeta ^ k) * eisensteinRotZeta ^ k) *
          t₃.points 1).im := by rw [hunit, mul_one]
      _ = (star (t₃.points 0) * star (eisensteinRotZeta ^ k) *
          (eisensteinRotZeta ^ k * t₃.points 1)).im := by ring_nf
  have horient' : a₂ * b₁ < a₁ * b₂ := by
    rw [ht'_0, hb_eq, im_star_mul_int_add_int_mul_omega] at him_pos'
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    have hreal : (0 : ℝ) < (a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁ :=
      pos_of_mul_pos_right him_pos' hsqrt_pos.le
    exact_mod_cast sub_pos.mp hreal
  have hang' : ∠ (t'.points 0) 0 (t'.points 1) ≤ Real.pi / 3 := by
    have hp2 : (0 : ℂ) = (eisensteinRotIso k).toAffineIsometry 0 := by
      change (0 : ℂ) = eisensteinRotZeta ^ k * 0
      simp
    rw [ht'_pts 0, ht'_pts 1, hp2]
    change ∠ ((eisensteinRotIso k).toAffineIsometry (t₃.points 0))
      ((eisensteinRotIso k).toAffineIsometry 0)
      ((eisensteinRotIso k).toAffineIsometry (t₃.points 1)) ≤ Real.pi / 3
    rw [(eisensteinRotIso k).toAffineIsometry.angle_map]
    exact hang₃
  have hz0_ne : t'.points 0 ≠ 0 := by
    rw [← ht'_2]
    exact t'.independent.injective.ne (by decide)
  have hz1_ne : t'.points 1 ≠ 0 := by
    rw [← ht'_2]
    exact t'.independent.injective.ne (by decide)
  rw [ht'_0] at hz0_ne hang'
  rw [hb_eq] at hz1_ne hang'
  have hangle_ineq := angle_le_pi_div_three_implies_ineq hz0_ne hz1_ne horient' hang'
  obtain ⟨hb1_pos, hb2_pos⟩ := sector_cone_pos_coords ha_sec horient' hangle_ineq
  have ha1_nonneg : 0 ≤ a₁ := by omega
  have ha2_nonneg : 0 ≤ a₂ := ha_sec.1
  have hb1_nonneg : 0 ≤ b₁ := hb1_pos.le
  have hb2_nonneg : 0 ≤ b₂ := hb2_pos.le
  have ha1_cast : ((a₁.toNat : ℕ) : ℂ) = (a₁ : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg ha1_nonneg
  have ha2_cast : ((a₂.toNat : ℕ) : ℂ) = (a₂ : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg ha2_nonneg
  have hb1_cast : ((b₁.toNat : ℕ) : ℂ) = (b₁ : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hb1_nonneg
  have hb2_cast : ((b₂.toNat : ℕ) : ℂ) = (b₂ : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hb2_nonneg
  refine ⟨t', a₁.toNat, a₂.toNat, b₁.toNat, b₂.toNat, ?_, ?_, ?_, ht'_2, ?_⟩
  · refine ⟨f_final, σ₀⁻¹, fun i ↦ ?_⟩
    have hpt : t'.points (σ₀⁻¹ i) = f_final (t₁.points (σ₀⁻¹ i)) := rfl
    rw [hpt, ht₁_pts (σ₀⁻¹ i)]
    simp
  · rw [ht'_0, ha1_cast, ha2_cast]
  · rw [hb_eq, hb1_cast, hb2_cast]
  · have ha1_i : ((a₁.toNat : ℕ) : ℤ) = a₁ := Int.toNat_of_nonneg ha1_nonneg
    have ha2_i : ((a₂.toNat : ℕ) : ℤ) = a₂ := Int.toNat_of_nonneg ha2_nonneg
    have hb1_i : ((b₁.toNat : ℕ) : ℤ) = b₁ := Int.toNat_of_nonneg hb1_nonneg
    have hb2_i : ((b₂.toNat : ℕ) : ℤ) = b₂ := Int.toNat_of_nonneg hb2_nonneg
    rw [ha1_i, ha2_i, hb1_i, hb2_i]
    exact horient'

end Papers.arxiv_2309_04476
