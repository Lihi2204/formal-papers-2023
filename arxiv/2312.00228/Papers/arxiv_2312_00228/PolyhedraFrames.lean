module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Alan Freed, "Multi-Axis and
   Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate
   Gradients of Real Functions", arXiv:2312.00228, https://arxiv.org/abs/2312.00228v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00228.MultiVector
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Regular Polygons & 3D Polyhedral Isotropic Frames

This module formalizes Section 5 of Akleman and Freed (`arXiv:2312.00228`), analyzing 2D regular
polygons and 3D regular and semiregular polyhedra as candidate direction sets for multi-axis and
multi-vector gradient estimation:

1. **2D Regular $K$-gons**:
   - `regularPolygonVec`: unit vertices $(\cos(2\pi k/K), \sin(2\pi k/K))$.
   - `norm_regularPolygonVec` and `isIsotropicFrame_regularPolygonVec`: unit norms and isotropy
     for every $K \ge 3$.
   - `regularPolygonVec_not_orth_of_mod_four_eq_two`: whenever $K \equiv 2 \pmod 4$ (e.g. a
     regular hexagon $K = 6$ or regular decagon $K = 10$), no two vertices are orthogonal, so the
     full regular $K$-gon cannot be partitioned into orthogonal axes.
2. **3D Platonic Solids & Semiregular Truncated Octahedron**:
   - `octahedronVecs` ($K = 6$, $K/n = 2$), `tetrahedronVecs` ($K = 4$, $K/n = 4/3$),
     `cubeVecs` ($K = 8$, $K/n = 8/3$), `icosahedronVecs` ($K = 12$, $K/n = 4$),
     `dodecahedronVecs` ($K = 20$, $K/n = 20/3$), and `truncatedOctahedronVecs` ($K = 24$,
     $K/n = 8$): unit norms and `IsIsotropicFrame` proofs in $\mathbb{R}^3$.
   - `tetrahedronVecs_not_orth`: no two vertices of the regular tetrahedron are orthogonal.
   - `truncatedOctahedronVecs_no_orth_triple`: no three vertices of the truncated octahedron are
     mutually orthogonal (clarifying the Section 5 remark about orthogonal axis triples).

## Main declarations

- `Papers.arxiv_2312_00228.regularPolygonVec`,
  `Papers.arxiv_2312_00228.norm_regularPolygonVec`,
  `Papers.arxiv_2312_00228.isIsotropicFrame_regularPolygonVec`,
  `Papers.arxiv_2312_00228.regularPolygonVec_not_orth_of_mod_four_eq_two`
- `Papers.arxiv_2312_00228.vec3`,
  `Papers.arxiv_2312_00228.octahedronVecs`, `Papers.arxiv_2312_00228.tetrahedronVecs`,
  `Papers.arxiv_2312_00228.cubeVecs`, `Papers.arxiv_2312_00228.icosahedronVecs`,
  `Papers.arxiv_2312_00228.dodecahedronVecs`,
  `Papers.arxiv_2312_00228.truncatedOctahedronVecs`,
  `Papers.arxiv_2312_00228.truncatedOctahedronVecs_no_orth_triple`

## Source correspondence

- `main.tex`:
  - Section 5 (lines 305–365): `regularPolygonVec`, `norm_regularPolygonVec`,
    `isIsotropicFrame_regularPolygonVec`, `regularPolygonVec_not_orth_of_mod_four_eq_two`,
    `octahedronVecs`, `tetrahedronVecs`, `cubeVecs`, `icosahedronVecs`, `dodecahedronVecs`,
    `truncatedOctahedronVecs`, `truncatedOctahedronVecs_no_orth_triple`.

## Formalization Notes

- Section 5 (`main.tex:311`) states that the 24 unit vertices of the truncated octahedron consist
  of four distinct sets of perpendicular directions and can therefore be used for multi-axis
  gradient estimation in $\mathbb{R}^3$. While its 24 vertices form an isotropic spherical frame
  for multi-vector estimation (`isIsotropicFrame_truncatedOctahedronVecs`) and partition into
  orthogonal pairs within each coordinate plane, no three vertices are mutually orthogonal
  (`truncatedOctahedronVecs_no_orth_triple`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_00228

section PolygonsAndPolyhedra

/-- Vertex unit vector of a regular $K$-gon inscribed in the unit circle:
$\vec{\mathbf{n}}_k = (\cos(2\pi k / K), \sin(2\pi k / K))$. -/
noncomputable def regularPolygonVec (K : ℕ) (k : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)),
    Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ))]

/-- Coordinate $0$ of `regularPolygonVec K k`. -/
@[simp, grind =]
theorem regularPolygonVec_apply_zero (K : ℕ) (k : Fin K) :
    regularPolygonVec K k 0 = Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) :=
  rfl

/-- Coordinate $1$ of `regularPolygonVec K k`. -/
@[simp, grind =]
theorem regularPolygonVec_apply_one (K : ℕ) (k : Fin K) :
    regularPolygonVec K k 1 = Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) :=
  rfl

/-- Every vertex vector of a regular $K$-gon has Euclidean norm $1$. -/
theorem norm_regularPolygonVec (K : ℕ) (k : Fin K) : ‖regularPolygonVec K k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, regularPolygonVec_apply_zero, regularPolygonVec_apply_one,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every regular $K$-gon with $K \ge 3$ forms an isotropic unit frame in $\mathbb{R}^2$
(Section 5). -/
theorem isIsotropicFrame_regularPolygonVec {K : ℕ} (hK : 3 ≤ K) :
    IsIsotropicFrame (regularPolygonVec K) := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hnot2pi : ∀ m : ℤ, 4 * Real.pi / (K : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := fun m hm ↦ by
    have h1 : (4 * Real.pi / (K : ℝ)) * (K : ℝ) = ((m : ℝ) * (2 * Real.pi)) * (K : ℝ) :=
      congrArg (· * (K : ℝ)) hm
    rw [div_mul_cancel₀ _ hKne] at h1
    have h2 : (2 : ℝ) * (2 * Real.pi) = ((m : ℝ) * (K : ℝ)) * (2 * Real.pi) := by linarith
    have h3 : (2 : ℝ) = (m : ℝ) * (K : ℝ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2
    have hZ : (2 : ℤ) = m * (K : ℤ) := by exact_mod_cast h3
    have hK_Z : (3 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
    rcases le_or_gt m 0 with hm0 | hm1
    · nlinarith
    · nlinarith
  have hcos_sum :
      ∑ k ∈ Finset.range K, Real.cos ((4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0) = 0 := by
    rw [Real.sum_cos K hnot2pi 0]
    have hnum : Real.sin ((K : ℝ) * (4 * Real.pi / (K : ℝ)) / 2) = 0 := by
      have hang : (K : ℝ) * (4 * Real.pi / (K : ℝ)) / 2 = (2 : ℕ) * Real.pi := by
        field_simp [hKne]
        ring
      rw [hang, Real.sin_nat_mul_pi]
    rw [hnum, zero_mul, zero_div]
  have hsin_sum :
      ∑ k ∈ Finset.range K, Real.sin ((4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0) = 0 := by
    rw [Real.sum_sin K hnot2pi 0]
    have hnum : Real.sin ((K : ℝ) * (4 * Real.pi / (K : ℝ)) / 2) = 0 := by
      have hang : (K : ℝ) * (4 * Real.pi / (K : ℝ)) / 2 = (2 : ℕ) * Real.pi := by
        field_simp [hKne]
        ring
      rw [hang, Real.sin_nat_mul_pi]
    rw [hnum, zero_mul, zero_div]
  have hcos_sq :
      ∑ k ∈ Finset.range K, Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2 := by
    have hterm : ∀ k ∈ Finset.range K,
        Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 =
          (1 + Real.cos ((4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0)) / 2 := fun k _ ↦ by
      have hang : (4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0 =
          2 * (2 * Real.pi * (k : ℝ) / (K : ℝ)) := by ring
      rw [hang, Real.cos_two_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib, hcos_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, add_zero]
  have hsin_sq :
      ∑ k ∈ Finset.range K, Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2 := by
    have hterm : ∀ k ∈ Finset.range K,
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 =
          (1 - Real.cos ((4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0)) / 2 := fun k _ ↦ by
      have hang : (4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0 =
          2 * (2 * Real.pi * (k : ℝ) / (K : ℝ)) := by ring
      rw [hang, Real.cos_two_mul']
      linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℝ) / (K : ℝ))
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hcos_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero]
  have hsin_cos :
      ∑ k ∈ Finset.range K,
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) = 0 := by
    have hterm : ∀ k ∈ Finset.range K,
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) =
          Real.sin ((4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0) / 2 := fun k _ ↦ by
      have hang : (4 * Real.pi / (K : ℝ)) * (k : ℝ) + 0 =
          2 * (2 * Real.pi * (k : ℝ) / (K : ℝ)) := by ring
      rw [hang, Real.sin_two_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsin_sum, zero_div]
  intro v
  have hcoord : ∀ idx : Fin 2, ∀ (s : Finset (Fin K)) (f : Fin K → EuclideanSpace ℝ (Fin 2)),
      (∑ k ∈ s, f k) idx = ∑ k ∈ s, f k idx := by
    intro idx s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, hcoord 0, PiLp.smul_apply, smul_eq_mul]
    simp_rw [PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_two, regularPolygonVec_apply_zero,
      regularPolygonVec_apply_one, RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
    have hterms : ∀ k : Fin K,
        (Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) * v 0 +
         Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) * v 1) *
        Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) =
        v 0 * Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
        v 1 * (Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))) := fun _ ↦ by ring
    simp_rw [hterms]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))),
      hcos_sq, hsin_cos]
    push_cast
    ring
  · rw [Fin.mk_one, hcoord 1, PiLp.smul_apply, smul_eq_mul]
    simp_rw [PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_two, regularPolygonVec_apply_zero,
      regularPolygonVec_apply_one, RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
    have hterms : ∀ k : Fin K,
        (Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) * v 0 +
         Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) * v 1) *
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) =
        v 1 * Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
        v 0 * (Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))) := fun _ ↦ by ring
    simp_rw [hterms]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) ^ 2),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))),
      hsin_sq, hsin_cos]
    push_cast
    ring

/-- When $K \equiv 2 \pmod 4$ (such as a regular hexagon $K = 6$ or regular decagon $K = 10$,
Section 5), no two vertices of the regular $K$-gon are orthogonal, so the full regular $K$-gon
cannot be partitioned into orthogonal axes. -/
theorem regularPolygonVec_not_orth_of_mod_four_eq_two {K : ℕ} (hK : K % 4 = 2) (j k : Fin K) :
    ⟪regularPolygonVec K j, regularPolygonVec K k⟫ ≠ 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ⟪regularPolygonVec K j, regularPolygonVec K k⟫ =
      Real.cos (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (K : ℝ)) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, regularPolygonVec_apply_zero,
      regularPolygonVec_apply_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    have hang : 2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (K : ℝ) =
        2 * Real.pi * (j : ℝ) / (K : ℝ) - 2 * Real.pi * (k : ℝ) / (K : ℝ) := by ring
    rw [hang, Real.cos_sub]
    ring
  rw [hinner]
  intro hcos
  rcases Real.cos_eq_zero_iff.mp hcos with ⟨m, hm⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (K : ℝ)) * (2 * (K : ℝ)) =
      ((2 * (m : ℝ) + 1) * Real.pi / 2) * (2 * (K : ℝ)) :=
    congrArg (· * (2 * (K : ℝ))) hm
  have hlin : (4 * ((j : ℝ) - (k : ℝ))) * Real.pi = ((2 * (m : ℝ) + 1) * (K : ℝ)) * Real.pi := by
    calc
      (4 * ((j : ℝ) - (k : ℝ))) * Real.pi
        = (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / (K : ℝ)) * (2 * (K : ℝ)) := by
          field_simp [hKne]
          ring
      _ = ((2 * (m : ℝ) + 1) * Real.pi / 2) * (2 * (K : ℝ)) := hmul
      _ = ((2 * (m : ℝ) + 1) * (K : ℝ)) * Real.pi := by ring
  have hint_real : 4 * ((j : ℝ) - (k : ℝ)) = (2 * (m : ℝ) + 1) * (K : ℝ) :=
    mul_right_cancel₀ hpi hlin
  have hint : 4 * ((j.1 : ℤ) - (k.1 : ℤ)) = (2 * m + 1) * (K : ℤ) := by
    exact_mod_cast hint_real
  have hK4 : (K : ℤ) = 4 * ((K / 4 : ℕ) : ℤ) + 2 := by omega
  rw [hK4] at hint
  have hlin2 :
      4 * ((j.1 : ℤ) - (k.1 : ℤ)) = 4 * ((2 * m + 1) * ((K / 4 : ℕ) : ℤ) + m) + 2 := by
    linarith
  omega

/-- Constructor for a vector $(x, y, z) \in \mathbb{R}^3$. -/
noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Coordinate $0$ of `vec3 x y z`. -/
@[simp, grind =]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x :=
  rfl

/-- Coordinate $1$ of `vec3 x y z`. -/
@[simp, grind =]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y :=
  rfl

/-- Coordinate $2$ of `vec3 x y z`. -/
@[simp, grind =]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z :=
  rfl

private lemma norm_vec3_of_sq {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖vec3 x y z‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

/-- The $6$ unit vertices $\pm e_0, \pm e_1, \pm e_2$ of the regular octahedron in
$\mathbb{R}^3$. -/
noncomputable def octahedronVecs : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 1 0 0
  | 1 => vec3 (-1) 0 0
  | 2 => vec3 0 1 0
  | 3 => vec3 0 (-1) 0
  | 4 => vec3 0 0 1
  | 5 => vec3 0 0 (-1)

/-- Every vertex vector of the regular octahedron has norm $1$. -/
theorem norm_octahedronVecs (k : Fin 6) : ‖octahedronVecs k‖ = 1 := by
  fin_cases k <;> exact norm_vec3_of_sq (by norm_num)

/-- The $6$ vertices of the regular octahedron form an isotropic frame in $\mathbb{R}^3$
($K/n = 2$). -/
theorem isIsotropicFrame_octahedronVecs : IsIsotropicFrame octahedronVecs := by
  intro v
  ext i
  fin_cases i <;>
  · simp only [Fin.sum_univ_six, octahedronVecs, vec3, PiLp.add_apply, PiLp.smul_apply,
      PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    norm_num
    ring

/-- The $4$ unit vertices $\frac{1}{\sqrt{3}}(\pm 1, \pm 1, \pm 1)$ (even sign parity) of the
regular tetrahedron in $\mathbb{R}^3$. -/
noncomputable def tetrahedronVecs : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 1 => vec3 (1 / Real.sqrt 3) (-1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 2 => vec3 (-1 / Real.sqrt 3) (1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 3 => vec3 (-1 / Real.sqrt 3) (-1 / Real.sqrt 3) (1 / Real.sqrt 3)

/-- Every vertex vector of the regular tetrahedron has norm $1$. -/
theorem norm_tetrahedronVecs (k : Fin 4) : ‖tetrahedronVecs k‖ = 1 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;>
  · apply norm_vec3_of_sq
    field_simp [hsq]
    norm_num

/-- The $4$ vertices of the regular tetrahedron form an isotropic frame in $\mathbb{R}^3$
($K/n = 4/3$), so they succeed for multi-vector gradient estimation. -/
theorem isIsotropicFrame_tetrahedronVecs : IsIsotropicFrame tetrahedronVecs := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  intro v
  ext i
  fin_cases i <;>
  · simp [Fin.sum_univ_four, tetrahedronVecs, vec3, PiLp.add_apply, PiLp.smul_apply,
      PiLp.inner_apply, Fin.sum_univ_three]
    field_simp [hne, hsq]
    rw [hsq]
    ring

/-- No two vertices of the regular tetrahedron are orthogonal, so the tetrahedron cannot be used
for multi-axis gradient estimation. -/
theorem tetrahedronVecs_not_orth (j k : Fin 4) : ⟪tetrahedronVecs j, tetrahedronVecs k⟫ ≠ 0 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases j <;> fin_cases k <;>
  · simp only [tetrahedronVecs, vec3, PiLp.inner_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    field_simp [hne, hsq]
    norm_num

/-- The $8$ unit vertices $\frac{1}{\sqrt{3}}(\pm 1, \pm 1, \pm 1)$ of the cube in
$\mathbb{R}^3$. -/
noncomputable def cubeVecs : Fin 8 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 1 => vec3 (1 / Real.sqrt 3) (1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 2 => vec3 (1 / Real.sqrt 3) (-1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 3 => vec3 (1 / Real.sqrt 3) (-1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 4 => vec3 (-1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 5 => vec3 (-1 / Real.sqrt 3) (1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 6 => vec3 (-1 / Real.sqrt 3) (-1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 7 => vec3 (-1 / Real.sqrt 3) (-1 / Real.sqrt 3) (-1 / Real.sqrt 3)

/-- Every vertex vector of the cube has norm $1$. -/
theorem norm_cubeVecs (k : Fin 8) : ‖cubeVecs k‖ = 1 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;>
  · apply norm_vec3_of_sq
    field_simp [hsq]
    norm_num

/-- The $8$ vertices of the cube form an isotropic frame in $\mathbb{R}^3$ ($K/n = 8/3$),
though $6 \nmid 8$ and no two vertices are orthogonal. -/
theorem isIsotropicFrame_cubeVecs : IsIsotropicFrame cubeVecs := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  intro v
  ext i
  fin_cases i <;>
  · simp [Fin.sum_univ_eight, cubeVecs, vec3, PiLp.add_apply, PiLp.smul_apply,
      PiLp.inner_apply, Fin.sum_univ_three]
    field_simp [hne, hsq]
    rw [hsq]
    ring

private lemma sum_sign_flips_yz (b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (⟪v, vec3 0 b c⟫ • vec3 0 b c) +
    (⟪v, vec3 0 b (-c)⟫ • vec3 0 b (-c)) +
    (⟪v, vec3 0 (-b) c⟫ • vec3 0 (-b) c) +
    (⟪v, vec3 0 (-b) (-c)⟫ • vec3 0 (-b) (-c)) =
      vec3 0 (4 * b ^ 2 * v 1) (4 * c ^ 2 * v 2) := by
  ext i
  fin_cases i <;>
    simp [vec3, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals ring

private lemma sum_sign_flips_xz (a c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (⟪v, vec3 a 0 c⟫ • vec3 a 0 c) +
    (⟪v, vec3 a 0 (-c)⟫ • vec3 a 0 (-c)) +
    (⟪v, vec3 (-a) 0 c⟫ • vec3 (-a) 0 c) +
    (⟪v, vec3 (-a) 0 (-c)⟫ • vec3 (-a) 0 (-c)) =
      vec3 (4 * a ^ 2 * v 0) 0 (4 * c ^ 2 * v 2) := by
  ext i
  fin_cases i <;>
    simp [vec3, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals ring

private lemma sum_sign_flips_xy (a b : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (⟪v, vec3 a b 0⟫ • vec3 a b 0) +
    (⟪v, vec3 a (-b) 0⟫ • vec3 a (-b) 0) +
    (⟪v, vec3 (-a) b 0⟫ • vec3 (-a) b 0) +
    (⟪v, vec3 (-a) (-b) 0⟫ • vec3 (-a) (-b) 0) =
      vec3 (4 * a ^ 2 * v 0) (4 * b ^ 2 * v 1) 0 := by
  ext i
  fin_cases i <;>
    simp [vec3, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals ring

/-- The $12$ unit vertices of the regular icosahedron in $\mathbb{R}^3$:
$\frac{1}{\sqrt{1 + \varphi^2}}(0, \pm 1, \pm \varphi)$ and cyclic permutations, where
$\varphi = \frac{1 + \sqrt{5}}{2}$ is the golden ratio. -/
noncomputable def icosahedronVecs : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  let φ := Real.goldenRatio
  let s := Real.sqrt (1 + φ ^ 2)
  fun k ↦ match k with
  | 0 => vec3 0 (1 / s) (φ / s)
  | 1 => vec3 0 (1 / s) (-φ / s)
  | 2 => vec3 0 (-1 / s) (φ / s)
  | 3 => vec3 0 (-1 / s) (-φ / s)
  | 4 => vec3 (φ / s) 0 (1 / s)
  | 5 => vec3 (-φ / s) 0 (1 / s)
  | 6 => vec3 (φ / s) 0 (-1 / s)
  | 7 => vec3 (-φ / s) 0 (-1 / s)
  | 8 => vec3 (1 / s) (φ / s) 0
  | 9 => vec3 (1 / s) (-φ / s) 0
  | 10 => vec3 (-1 / s) (φ / s) 0
  | 11 => vec3 (-1 / s) (-φ / s) 0

/-- Every vertex vector of the regular icosahedron has norm $1$. -/
theorem norm_icosahedronVecs (k : Fin 12) : ‖icosahedronVecs k‖ = 1 := by
  have hpos : 0 < 1 + Real.goldenRatio ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + Real.goldenRatio ^ 2)) ^ 2 = 1 + Real.goldenRatio ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + Real.goldenRatio ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  fin_cases k <;>
  · apply norm_vec3_of_sq
    field_simp [hne, hsq]
    rw [Real.sq_sqrt (by positivity)]
    ring

/-- The $12$ vertices of the regular icosahedron form an isotropic frame in $\mathbb{R}^3$
($K/n = 4$). -/
theorem isIsotropicFrame_icosahedronVecs : IsIsotropicFrame icosahedronVecs := by
  have hpos : 0 < 1 + Real.goldenRatio ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + Real.goldenRatio ^ 2)) ^ 2 = 1 + Real.goldenRatio ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 + Real.goldenRatio ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsplit : ∀ f : Fin 12 → EuclideanSpace ℝ (Fin 3),
      (∑ k : Fin 12, f k) =
        (f 0 + f 1 + f 2 + f 3) +
        (f 4 + f 6 + f 5 + f 7) +
        (f 8 + f 9 + f 10 + f 11) := fun f ↦ by
    ext i
    simp [Fin.sum_univ_succ]
    ring
  intro v
  rw [hsplit]
  let φ := Real.goldenRatio
  let s := Real.sqrt (1 + φ ^ 2)
  have h0 : icosahedronVecs 0 = vec3 0 (1 / s) (φ / s) := rfl
  have h1 : icosahedronVecs 1 = vec3 0 (1 / s) (-(φ / s)) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h2 : icosahedronVecs 2 = vec3 0 (-(1 / s)) (φ / s) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h3 : icosahedronVecs 3 = vec3 0 (-(1 / s)) (-(φ / s)) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h4 : icosahedronVecs 4 = vec3 (φ / s) 0 (1 / s) := rfl
  have h5 : icosahedronVecs 5 = vec3 (-(φ / s)) 0 (1 / s) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h6 : icosahedronVecs 6 = vec3 (φ / s) 0 (-(1 / s)) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h7 : icosahedronVecs 7 = vec3 (-(φ / s)) 0 (-(1 / s)) := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h8 : icosahedronVecs 8 = vec3 (1 / s) (φ / s) 0 := rfl
  have h9 : icosahedronVecs 9 = vec3 (1 / s) (-(φ / s)) 0 := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h10 : icosahedronVecs 10 = vec3 (-(1 / s)) (φ / s) 0 := by
    simp [icosahedronVecs, φ, s, neg_div]
  have h11 : icosahedronVecs 11 = vec3 (-(1 / s)) (-(φ / s)) 0 := by
    simp [icosahedronVecs, φ, s, neg_div]
  rw [h0, h1, h2, h3, h4, h6, h5, h7, h8, h9, h10, h11,
    sum_sign_flips_yz, sum_sign_flips_xz, sum_sign_flips_xy]
  ext i
  fin_cases i <;>
  · simp [vec3, PiLp.add_apply, PiLp.smul_apply, s, φ]
    field_simp [hne, hsq]
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring

private lemma sum_sign_flips_cube (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ((⟪v, vec3 a a a⟫ • vec3 a a a) +
     (⟪v, vec3 a a (-a)⟫ • vec3 a a (-a)) +
     (⟪v, vec3 a (-a) a⟫ • vec3 a (-a) a) +
     (⟪v, vec3 a (-a) (-a)⟫ • vec3 a (-a) (-a))) +
    ((⟪v, vec3 (-a) a a⟫ • vec3 (-a) a a) +
     (⟪v, vec3 (-a) a (-a)⟫ • vec3 (-a) a (-a)) +
     (⟪v, vec3 (-a) (-a) a⟫ • vec3 (-a) (-a) a) +
     (⟪v, vec3 (-a) (-a) (-a)⟫ • vec3 (-a) (-a) (-a))) =
      vec3 (8 * a ^ 2 * v 0) (8 * a ^ 2 * v 1) (8 * a ^ 2 * v 2) := by
  ext i
  fin_cases i <;>
  · simp [vec3, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring

/-- The $20$ unit vertices of the regular dodecahedron in $\mathbb{R}^3$: the $8$ cube vertices
$\frac{1}{\sqrt{3}}(\pm 1, \pm 1, \pm 1)$ together with the $12$ cyclic golden-ratio vertices
$\frac{1}{\sqrt{3}}(0, \pm \varphi^{-1}, \pm \varphi)$. -/
noncomputable def dodecahedronVecs (k : Fin 20) : EuclideanSpace ℝ (Fin 3) :=
  let φ := Real.goldenRatio
  let s := Real.sqrt 3
  match k.1 with
  | 0 => vec3 (1 / s) (1 / s) (1 / s)
  | 1 => vec3 (1 / s) (1 / s) (-1 / s)
  | 2 => vec3 (1 / s) (-1 / s) (1 / s)
  | 3 => vec3 (1 / s) (-1 / s) (-1 / s)
  | 4 => vec3 (-1 / s) (1 / s) (1 / s)
  | 5 => vec3 (-1 / s) (1 / s) (-1 / s)
  | 6 => vec3 (-1 / s) (-1 / s) (1 / s)
  | 7 => vec3 (-1 / s) (-1 / s) (-1 / s)
  | 8 => vec3 0 (φ⁻¹ / s) (φ / s)
  | 9 => vec3 0 (φ⁻¹ / s) (-φ / s)
  | 10 => vec3 0 (-φ⁻¹ / s) (φ / s)
  | 11 => vec3 0 (-φ⁻¹ / s) (-φ / s)
  | 12 => vec3 (φ / s) 0 (φ⁻¹ / s)
  | 13 => vec3 (-φ / s) 0 (φ⁻¹ / s)
  | 14 => vec3 (φ / s) 0 (-φ⁻¹ / s)
  | 15 => vec3 (-φ / s) 0 (-φ⁻¹ / s)
  | 16 => vec3 (φ⁻¹ / s) (φ / s) 0
  | 17 => vec3 (φ⁻¹ / s) (-φ / s) 0
  | 18 => vec3 (-φ⁻¹ / s) (φ / s) 0
  | _ => vec3 (-φ⁻¹ / s) (-φ / s) 0

/-- Every vertex vector of the regular dodecahedron has norm $1$. -/
theorem norm_dodecahedronVecs (k : Fin 20) : ‖dodecahedronVecs k‖ = 1 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by linear_combination (Real.sqrt 5) * hsq5
  have h4 : (Real.sqrt 5) ^ 4 = 25 := by linear_combination ((Real.sqrt 5) ^ 2 + 5) * hsq5
  fin_cases k <;>
    (apply norm_vec3_of_sq; field_simp [hne, hsq]; ring_nf; simp only [hsq, hsq5, h3, h4])
  all_goals ring

/-- The $20$ vertices of the regular dodecahedron form an isotropic frame in $\mathbb{R}^3$
($K/n = 20/3$). -/
theorem isIsotropicFrame_dodecahedronVecs : IsIsotropicFrame dodecahedronVecs := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsinv : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
    rw [inv_pow, hsq]
    norm_num
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by linear_combination (Real.sqrt 5) * hsq5
  have h4 : (Real.sqrt 5) ^ 4 = 25 := by linear_combination ((Real.sqrt 5) ^ 2 + 5) * hsq5
  have hne5 : 1 + Real.sqrt 5 ≠ 0 := by positivity
  have hsplit : ∀ f : Fin 20 → EuclideanSpace ℝ (Fin 3),
      (∑ k : Fin 20, f k) =
        ((f 0 + f 1 + f 2 + f 3) + (f 4 + f 5 + f 6 + f 7)) +
        (f 8 + f 9 + f 10 + f 11) +
        (f 12 + f 14 + f 13 + f 15) +
        (f 16 + f 17 + f 18 + f 19) := fun f ↦ by
    ext i
    simp [Fin.sum_univ_succ]
    ring
  intro v
  rw [hsplit]
  let φ := Real.goldenRatio
  let s := Real.sqrt 3
  have h0 : dodecahedronVecs 0 = vec3 (1 / s) (1 / s) (1 / s) := rfl
  have h1 : dodecahedronVecs 1 = vec3 (1 / s) (1 / s) (-(1 / s)) := by
    simp [dodecahedronVecs, s, neg_div]
  have h2 : dodecahedronVecs 2 = vec3 (1 / s) (-(1 / s)) (1 / s) := by
    simp [dodecahedronVecs, s, neg_div]
  have h3' : dodecahedronVecs 3 = vec3 (1 / s) (-(1 / s)) (-(1 / s)) := by
    simp [dodecahedronVecs, s, neg_div]
  have h4' : dodecahedronVecs 4 = vec3 (-(1 / s)) (1 / s) (1 / s) := by
    simp [dodecahedronVecs, s, neg_div]
  have h5 : dodecahedronVecs 5 = vec3 (-(1 / s)) (1 / s) (-(1 / s)) := by
    simp [dodecahedronVecs, s, neg_div]
  have h6 : dodecahedronVecs 6 = vec3 (-(1 / s)) (-(1 / s)) (1 / s) := by
    simp [dodecahedronVecs, s, neg_div]
  have h7 : dodecahedronVecs 7 = vec3 (-(1 / s)) (-(1 / s)) (-(1 / s)) := by
    simp [dodecahedronVecs, s, neg_div]
  have h8 : dodecahedronVecs 8 = vec3 0 (φ⁻¹ / s) (φ / s) := rfl
  have h9 : dodecahedronVecs 9 = vec3 0 (φ⁻¹ / s) (-(φ / s)) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h10 : dodecahedronVecs 10 = vec3 0 (-(φ⁻¹ / s)) (φ / s) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h11 : dodecahedronVecs 11 = vec3 0 (-(φ⁻¹ / s)) (-(φ / s)) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h12 : dodecahedronVecs 12 = vec3 (φ / s) 0 (φ⁻¹ / s) := rfl
  have h13 : dodecahedronVecs 13 = vec3 (-(φ / s)) 0 (φ⁻¹ / s) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h14 : dodecahedronVecs 14 = vec3 (φ / s) 0 (-(φ⁻¹ / s)) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h15 : dodecahedronVecs 15 = vec3 (-(φ / s)) 0 (-(φ⁻¹ / s)) := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h16 : dodecahedronVecs 16 = vec3 (φ⁻¹ / s) (φ / s) 0 := rfl
  have h17 : dodecahedronVecs 17 = vec3 (φ⁻¹ / s) (-(φ / s)) 0 := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h18 : dodecahedronVecs 18 = vec3 (-(φ⁻¹ / s)) (φ / s) 0 := by
    simp [dodecahedronVecs, φ, s, neg_div]
  have h19 : dodecahedronVecs 19 = vec3 (-(φ⁻¹ / s)) (-(φ / s)) 0 := by
    simp [dodecahedronVecs, φ, s, neg_div]
  rw [h0, h1, h2, h3', h4', h5, h6, h7, h8, h9, h10, h11, h12, h14, h13, h15, h16, h17, h18, h19,
    sum_sign_flips_cube, sum_sign_flips_yz, sum_sign_flips_xz, sum_sign_flips_xy]
  ext i
  fin_cases i <;>
  · simp [vec3, PiLp.add_apply, PiLp.smul_apply, s, φ, div_eq_mul_inv, mul_pow, hsinv]
    field_simp [hne5]
    ring_nf
    simp only [hsq5, h3, h4]
    ring

/-- The $24$ unit vertices of the semiregular truncated octahedron in $\mathbb{R}^3$: all signed
permutations $\frac{1}{\sqrt{5}}(\pm \sigma(0, 1, 2))$. -/
noncomputable def truncatedOctahedronVecs (k : Fin 24) : EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt 5
  match k.1 with
  | 0 => vec3 0 (1 / s) (2 / s)
  | 1 => vec3 0 (1 / s) (-2 / s)
  | 2 => vec3 0 (-1 / s) (2 / s)
  | 3 => vec3 0 (-1 / s) (-2 / s)
  | 4 => vec3 0 (2 / s) (1 / s)
  | 5 => vec3 0 (2 / s) (-1 / s)
  | 6 => vec3 0 (-2 / s) (1 / s)
  | 7 => vec3 0 (-2 / s) (-1 / s)
  | 8 => vec3 (1 / s) 0 (2 / s)
  | 9 => vec3 (1 / s) 0 (-2 / s)
  | 10 => vec3 (-1 / s) 0 (2 / s)
  | 11 => vec3 (-1 / s) 0 (-2 / s)
  | 12 => vec3 (2 / s) 0 (1 / s)
  | 13 => vec3 (2 / s) 0 (-1 / s)
  | 14 => vec3 (-2 / s) 0 (1 / s)
  | 15 => vec3 (-2 / s) 0 (-1 / s)
  | 16 => vec3 (1 / s) (2 / s) 0
  | 17 => vec3 (1 / s) (-2 / s) 0
  | 18 => vec3 (-1 / s) (2 / s) 0
  | 19 => vec3 (-1 / s) (-2 / s) 0
  | 20 => vec3 (2 / s) (1 / s) 0
  | 21 => vec3 (2 / s) (-1 / s) 0
  | 22 => vec3 (-2 / s) (1 / s) 0
  | _ => vec3 (-2 / s) (-1 / s) 0

/-- Every vertex vector of the truncated octahedron has norm $1$. -/
theorem norm_truncatedOctahedronVecs (k : Fin 24) : ‖truncatedOctahedronVecs k‖ = 1 := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases k <;>
  · apply norm_vec3_of_sq
    field_simp [hne, hsq]
    linarith

/-- The $24$ vertices of the truncated octahedron form an isotropic frame in $\mathbb{R}^3$
($K/n = 8$). -/
theorem isIsotropicFrame_truncatedOctahedronVecs : IsIsotropicFrame truncatedOctahedronVecs := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsplit : ∀ f : Fin 24 → EuclideanSpace ℝ (Fin 3),
      (∑ k : Fin 24, f k) =
        (f 0 + f 1 + f 2 + f 3) +
        (f 4 + f 5 + f 6 + f 7) +
        (f 8 + f 9 + f 10 + f 11) +
        (f 12 + f 13 + f 14 + f 15) +
        (f 16 + f 17 + f 18 + f 19) +
        (f 20 + f 21 + f 22 + f 23) := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    repeat rw [add_assoc]
    rfl
  intro v
  rw [hsplit]
  have h0 : truncatedOctahedronVecs 0 = vec3 0 (1 / Real.sqrt 5) (2 / Real.sqrt 5) := rfl
  have h1 : truncatedOctahedronVecs 1 = vec3 0 (1 / Real.sqrt 5) (-(2 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h2 : truncatedOctahedronVecs 2 = vec3 0 (-(1 / Real.sqrt 5)) (2 / Real.sqrt 5) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h3 : truncatedOctahedronVecs 3 = vec3 0 (-(1 / Real.sqrt 5)) (-(2 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h4 : truncatedOctahedronVecs 4 = vec3 0 (2 / Real.sqrt 5) (1 / Real.sqrt 5) := rfl
  have h5 : truncatedOctahedronVecs 5 = vec3 0 (2 / Real.sqrt 5) (-(1 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h6 : truncatedOctahedronVecs 6 = vec3 0 (-(2 / Real.sqrt 5)) (1 / Real.sqrt 5) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h7 : truncatedOctahedronVecs 7 = vec3 0 (-(2 / Real.sqrt 5)) (-(1 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h8 : truncatedOctahedronVecs 8 = vec3 (1 / Real.sqrt 5) 0 (2 / Real.sqrt 5) := rfl
  have h9 : truncatedOctahedronVecs 9 = vec3 (1 / Real.sqrt 5) 0 (-(2 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h10 : truncatedOctahedronVecs 10 = vec3 (-(1 / Real.sqrt 5)) 0 (2 / Real.sqrt 5) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h11 : truncatedOctahedronVecs 11 = vec3 (-(1 / Real.sqrt 5)) 0 (-(2 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h12 : truncatedOctahedronVecs 12 = vec3 (2 / Real.sqrt 5) 0 (1 / Real.sqrt 5) := rfl
  have h13 : truncatedOctahedronVecs 13 = vec3 (2 / Real.sqrt 5) 0 (-(1 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h14 : truncatedOctahedronVecs 14 = vec3 (-(2 / Real.sqrt 5)) 0 (1 / Real.sqrt 5) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h15 : truncatedOctahedronVecs 15 = vec3 (-(2 / Real.sqrt 5)) 0 (-(1 / Real.sqrt 5)) := by
    simp [truncatedOctahedronVecs, neg_div]
  have h16 : truncatedOctahedronVecs 16 = vec3 (1 / Real.sqrt 5) (2 / Real.sqrt 5) 0 := rfl
  have h17 : truncatedOctahedronVecs 17 = vec3 (1 / Real.sqrt 5) (-(2 / Real.sqrt 5)) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  have h18 : truncatedOctahedronVecs 18 = vec3 (-(1 / Real.sqrt 5)) (2 / Real.sqrt 5) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  have h19 : truncatedOctahedronVecs 19 = vec3 (-(1 / Real.sqrt 5)) (-(2 / Real.sqrt 5)) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  have h20 : truncatedOctahedronVecs 20 = vec3 (2 / Real.sqrt 5) (1 / Real.sqrt 5) 0 := rfl
  have h21 : truncatedOctahedronVecs 21 = vec3 (2 / Real.sqrt 5) (-(1 / Real.sqrt 5)) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  have h22 : truncatedOctahedronVecs 22 = vec3 (-(2 / Real.sqrt 5)) (1 / Real.sqrt 5) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  have h23 : truncatedOctahedronVecs 23 = vec3 (-(2 / Real.sqrt 5)) (-(1 / Real.sqrt 5)) 0 := by
    simp [truncatedOctahedronVecs, neg_div]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23,
    sum_sign_flips_yz, sum_sign_flips_yz,
    sum_sign_flips_xz, sum_sign_flips_xz,
    sum_sign_flips_xy, sum_sign_flips_xy]
  ext i
  fin_cases i <;>
  · simp only [vec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hne, hsq]
    norm_num
    ring

/-- No three vertices of the truncated octahedron are mutually orthogonal (Section 5 erratum
clarification): each vertex has one zero coordinate and two coordinates from $\{\pm 1, \pm 2\}$,
so any two orthogonal vertices share the same zero coordinate and span a coordinate plane, leaving
no third vertex orthogonal to both. -/
theorem truncatedOctahedronVecs_no_orth_triple (i j k : Fin 24)
    (hij : ⟪truncatedOctahedronVecs i, truncatedOctahedronVecs j⟫ = 0)
    (hik : ⟪truncatedOctahedronVecs i, truncatedOctahedronVecs k⟫ = 0) :
    ⟪truncatedOctahedronVecs j, truncatedOctahedronVecs k⟫ ≠ 0 := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdot : ∀ a b : Fin 24,
      ⟪truncatedOctahedronVecs a, truncatedOctahedronVecs b⟫ = 0 ↔
        (truncatedOctahedronVecs a 0 * Real.sqrt 5) *
          (truncatedOctahedronVecs b 0 * Real.sqrt 5) +
        (truncatedOctahedronVecs a 1 * Real.sqrt 5) *
          (truncatedOctahedronVecs b 1 * Real.sqrt 5) +
        (truncatedOctahedronVecs a 2 * Real.sqrt 5) *
          (truncatedOctahedronVecs b 2 * Real.sqrt 5) = 0 := fun a b ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      starRingEnd_apply, star_trivial]
    constructor
    · intro h
      linear_combination (Real.sqrt 5) ^ 2 * h
    · intro h
      have h5 : (Real.sqrt 5) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      apply mul_right_cancel₀ h5
      linear_combination h
  let zCoord : Fin 24 → Fin 3 := fun a ↦
    if a.1 < 8 then 0 else if a.1 < 16 then 1 else 2
  have hz_eq : ∀ a : Fin 24, truncatedOctahedronVecs a (zCoord a) = 0 := fun a ↦ by
    fin_cases a <;>
    · dsimp only [zCoord, truncatedOctahedronVecs, vec3]
      norm_num
  have hnz_eq : ∀ a : Fin 24, ∀ c : Fin 3, c ≠ zCoord a →
      |truncatedOctahedronVecs a c * Real.sqrt 5| = 1 ∨
      |truncatedOctahedronVecs a c * Real.sqrt 5| = 2 := fun a c hc ↦ by
    fin_cases a <;> fin_cases c <;>
      simp [zCoord, truncatedOctahedronVecs, vec3] at hc ⊢
  have hsame_z : ∀ a b : Fin 24,
      ⟪truncatedOctahedronVecs a, truncatedOctahedronVecs b⟫ = 0 → zCoord a = zCoord b := by
    intro a b hab
    by_contra hne_z
    have h0 := (hdot a b).mp hab
    have hza : truncatedOctahedronVecs a (zCoord a) * Real.sqrt 5 = 0 := by rw [hz_eq a, zero_mul]
    have hzb : truncatedOctahedronVecs b (zCoord b) * Real.sqrt 5 = 0 := by rw [hz_eq b, zero_mul]
    have h3 : zCoord a = 0 ∨ zCoord a = 1 ∨ zCoord a = 2 := by
      generalize zCoord a = x; fin_cases x <;> simp
    have h3b : zCoord b = 0 ∨ zCoord b = 1 ∨ zCoord b = 2 := by
      generalize zCoord b = x; fin_cases x <;> simp
    rcases h3 with ha0 | ha1 | ha2 <;> rcases h3b with hb0 | hb1 | hb2
    · exact hne_z (ha0.trans hb0.symm)
    · rw [ha0] at hza; rw [hb1] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, zero_add] at h0
      rcases mul_eq_zero.mp h0 with h2a | h2b
      · rcases hnz_eq a 2 (by simp [ha0]) with h | h <;> simp [h2a] at h
      · rcases hnz_eq b 2 (by simp [hb1]) with h | h <;> simp [h2b] at h
    · rw [ha0] at hza; rw [hb2] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, zero_add, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h1a | h1b
      · rcases hnz_eq a 1 (by simp [ha0]) with h | h <;> simp [h1a] at h
      · rcases hnz_eq b 1 (by simp [hb2]) with h | h <;> simp [h1b] at h
    · rw [ha1] at hza; rw [hb0] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, zero_add] at h0
      rcases mul_eq_zero.mp h0 with h2a | h2b
      · rcases hnz_eq a 2 (by simp [ha1]) with h | h <;> simp [h2a] at h
      · rcases hnz_eq b 2 (by simp [hb0]) with h | h <;> simp [h2b] at h
    · exact hne_z (ha1.trans hb1.symm)
    · rw [ha1] at hza; rw [hb2] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h0a | h0b
      · rcases hnz_eq a 0 (by simp [ha1]) with h | h <;> simp [h0a] at h
      · rcases hnz_eq b 0 (by simp [hb2]) with h | h <;> simp [h0b] at h
    · rw [ha2] at hza; rw [hb0] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, zero_add, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h1a | h1b
      · rcases hnz_eq a 1 (by simp [ha2]) with h | h <;> simp [h1a] at h
      · rcases hnz_eq b 1 (by simp [hb0]) with h | h <;> simp [h1b] at h
    · rw [ha2] at hza; rw [hb1] at hzb
      simp only [hza, hzb, zero_mul, mul_zero, add_zero] at h0
      rcases mul_eq_zero.mp h0 with h0a | h0b
      · rcases hnz_eq a 0 (by simp [ha2]) with h | h <;> simp [h0a] at h
      · rcases hnz_eq b 0 (by simp [hb1]) with h | h <;> simp [h0b] at h
    · exact hne_z (ha2.trans hb2.symm)
  have hzij : zCoord i = zCoord j := hsame_z i j hij
  have hzik : zCoord i = zCoord k := hsame_z i k hik
  have h1 := (hdot i j).mp hij
  have h2 := (hdot i k).mp hik
  intro hjk
  have h3 := (hdot j k).mp hjk
  have hzc : zCoord i = 0 ∨ zCoord i = 1 ∨ zCoord i = 2 := by
    generalize zCoord i = x; fin_cases x <;> simp
  rcases hzc with hc0 | hc1 | hc2
  · have hzi0 := hz_eq i; rw [hc0] at hzi0
    have hzj0 := hz_eq j; rw [← hzij, hc0] at hzj0
    have hzk0 := hz_eq k; rw [← hzik, hc0] at hzk0
    simp only [hzi0, hzj0, zero_mul, zero_add] at h1
    simp only [hzi0, hzk0, zero_mul, zero_add] at h2
    simp only [hzj0, hzk0, zero_mul, zero_add] at h3
    have hi1 : truncatedOctahedronVecs i 1 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq i 1 (by simp [hc0]) with h | h <;> intro hz <;> simp [hz] at h
    have hj1 : truncatedOctahedronVecs j 1 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq j 1 (by simp [← hzij, hc0]) with h | h <;> intro hz <;> simp [hz] at h
    have hk1 : truncatedOctahedronVecs k 1 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq k 1 (by simp [← hzik, hc0]) with h | h <;> intro hz <;> simp [hz] at h
    have hdet :
        ((truncatedOctahedronVecs i 1 * Real.sqrt 5) ^ 2 +
          (truncatedOctahedronVecs i 2 * Real.sqrt 5) ^ 2) *
        ((truncatedOctahedronVecs j 1 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 1 * Real.sqrt 5)) = 0 := by
      linear_combination
        (truncatedOctahedronVecs i 2 * Real.sqrt 5) ^ 2 * h3 -
        (truncatedOctahedronVecs i 2 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 2 * Real.sqrt 5) * h1 +
        (truncatedOctahedronVecs i 1 * Real.sqrt 5) *
          (truncatedOctahedronVecs j 1 * Real.sqrt 5) * h2
    exact mul_ne_zero (by positivity) (mul_ne_zero hj1 hk1) hdet
  · have hzi1 := hz_eq i; rw [hc1] at hzi1
    have hzj1 := hz_eq j; rw [← hzij, hc1] at hzj1
    have hzk1 := hz_eq k; rw [← hzik, hc1] at hzk1
    simp only [hzi1, hzj1, zero_mul, mul_zero, add_zero] at h1
    simp only [hzi1, hzk1, zero_mul, mul_zero, add_zero] at h2
    simp only [hzj1, hzk1, zero_mul, mul_zero, add_zero] at h3
    have hi0 : truncatedOctahedronVecs i 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq i 0 (by simp [hc1]) with h | h <;> intro hz <;> simp [hz] at h
    have hj0 : truncatedOctahedronVecs j 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq j 0 (by simp [← hzij, hc1]) with h | h <;> intro hz <;> simp [hz] at h
    have hk0 : truncatedOctahedronVecs k 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq k 0 (by simp [← hzik, hc1]) with h | h <;> intro hz <;> simp [hz] at h
    have hdet :
        ((truncatedOctahedronVecs i 0 * Real.sqrt 5) ^ 2 +
          (truncatedOctahedronVecs i 2 * Real.sqrt 5) ^ 2) *
        ((truncatedOctahedronVecs j 0 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 0 * Real.sqrt 5)) = 0 := by
      linear_combination
        (truncatedOctahedronVecs i 2 * Real.sqrt 5) ^ 2 * h3 -
        (truncatedOctahedronVecs i 2 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 2 * Real.sqrt 5) * h1 +
        (truncatedOctahedronVecs i 0 * Real.sqrt 5) *
          (truncatedOctahedronVecs j 0 * Real.sqrt 5) * h2
    exact mul_ne_zero (by positivity) (mul_ne_zero hj0 hk0) hdet
  · have hzi2 := hz_eq i; rw [hc2] at hzi2
    have hzj2 := hz_eq j; rw [← hzij, hc2] at hzj2
    have hzk2 := hz_eq k; rw [← hzik, hc2] at hzk2
    simp only [hzi2, hzj2, zero_mul, add_zero] at h1
    simp only [hzi2, hzk2, zero_mul, add_zero] at h2
    simp only [hzj2, hzk2, zero_mul, add_zero] at h3
    have hi0 : truncatedOctahedronVecs i 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq i 0 (by simp [hc2]) with h | h <;> intro hz <;> simp [hz] at h
    have hj0 : truncatedOctahedronVecs j 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq j 0 (by simp [← hzij, hc2]) with h | h <;> intro hz <;> simp [hz] at h
    have hk0 : truncatedOctahedronVecs k 0 * Real.sqrt 5 ≠ 0 := by
      rcases hnz_eq k 0 (by simp [← hzik, hc2]) with h | h <;> intro hz <;> simp [hz] at h
    have hdet :
        ((truncatedOctahedronVecs i 0 * Real.sqrt 5) ^ 2 +
          (truncatedOctahedronVecs i 1 * Real.sqrt 5) ^ 2) *
        ((truncatedOctahedronVecs j 0 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 0 * Real.sqrt 5)) = 0 := by
      linear_combination
        (truncatedOctahedronVecs i 1 * Real.sqrt 5) ^ 2 * h3 -
        (truncatedOctahedronVecs i 1 * Real.sqrt 5) *
          (truncatedOctahedronVecs k 1 * Real.sqrt 5) * h1 +
        (truncatedOctahedronVecs i 0 * Real.sqrt 5) *
          (truncatedOctahedronVecs j 0 * Real.sqrt 5) * h2
    exact mul_ne_zero (by positivity) (mul_ne_zero hj0 hk0) hdet

end PolygonsAndPolyhedra

end Papers.arxiv_2312_00228

end
