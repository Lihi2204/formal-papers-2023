module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuele Santoprete, "Some Polynomial
   Conditions of Cyclic Quadrilaterals, Tilted Kites and Other Quadrilaterals",
   arXiv:2302.10071, https://arxiv.org/abs/2302.10071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Ptolemy
public import Papers.arxiv_2302_10071.PlanarConfiguration
public import Papers.arxiv_2302_10071.Polynomials

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Cyclic Quadrilaterals, Ptolemy's Theorem, Converse, and Supplementary-Angle Configurations

This module formalizes Section 3 (`Some Polynomial Expressions and Cyclic Quadrilaterals`) of
Manuele Santoprete, *"Some Polynomial Conditions of Cyclic Quadrilaterals, Tilted Kites and Other
Quadrilaterals"* (`arXiv:2302.10071`), covering:

* **Planar Pech identities and Heron/complex bridges**: specializations of the three Pech
  identities to `EuclideanSpace ℝ (Fin 2)`, the Heron–determinant identity
  `heronPoly (dist A B) (dist B C) (dist A C) = 4 * triDet A B C ^ 2`, and the complex
  cross-ratio bridge linking `pechPPts`, `concyclicDet`, and signed triangle areas `triDet`
  (yielding Ptolemy's inequality `0 ≤ pechPPts A B C D` unconditionally in `ℝ²`).
* **Ptolemy's theorem**: `pechPPts A B C D = 0` for four sequentially ordered cospherical points
  and for four points ordered along a line (both `Wbtw` and scalar-parameterized forms).
* **Converse of Ptolemy's theorem**: Brahmagupta elimination identities for `hullN` and `hullM`
  when `pechPPts A B C D = 0`, unconditional nonnegativity `0 ≤ hullN` and `0 ≤ hullM`, the
  unconditional cospherical-or-collinear and non-concavity result, the sharp non-collinear
  converse for pairwise distinct points, and the collinear counterexample documenting why the
  literal convexity conclusion fails on collinear configurations.
* **Equivalence `(K = 0 ∧ S = 0) ↔ P = 0`**: Pech's equivalence proved directly from the first
  and second planar Pech identities.
* **Characterization of `R = 0`**: supplementary opposite angles `∠ C D A + ∠ C B A = π`,
  `hullN ≤ 0` via diagonal reflection, full non-degenerate convex-hull classification and
  three-way degenerate classification (`Collinear ℝ {A, B, C, D}`, `Collinear ℝ {A, B, D}` with
  `|BC| = |CD|`, or `Collinear ℝ {B, C, D}` with `|AB| = |DA|`), the two diagonal-midpoint
  distance formulas, and a non-degenerate witness with `pechRPts = 0` and `pechPPts ≠ 0`.

## Main declarations

* `pech_identity1_fin_two`, `pech_identity2_fin_two`, `pech_identity3_fin_two`,
  `heronPoly_dist_eq_four_mul_triDet_sq`.
* `complex_cross_add`, `ptolemy_ineq`, `complex_cross_mul_conj_im`, `complex_cross_triDet_acd`,
  `complex_cross_triDet_abd`, `complex_cross_triDet_bcd`.
* `ptolemy_circle`, `ptolemy_line`, `ptolemy_line_param`, `ptolemy_theorem`.
* `brahmaguptaFactor_dist_nonneg`, `four_mul_sq_mul_hullN_of_pechP_eq_zero`,
  `four_mul_sq_mul_hullM_of_pechP_eq_zero`, `hullN_nonneg_of_pechP_eq_zero`,
  `hullM_nonneg_of_pechP_eq_zero`, `converse_ptolemy_cospherical_or_collinear`,
  `converse_ptolemy`, `converse_ptolemy_collinear_not_isConvex4`.
* `pechP_eq_zero_of_pechK_and_pechS_eq_zero`, `pechK_and_pechS_eq_zero_iff_pechP_eq_zero`.
* `pechK_eq_zero_of_pechR_eq_zero`, `supplementary_angles_of_pechR_eq_zero`,
  `hullN_nonpos_of_pechR_eq_zero`, `thm_R_eq_zero_nondegenerate`, `thm_R_eq_zero_degenerate`,
  `dist_midpoint_diagonals_of_pechR_eq_zero`, `pechR_nondegenerate_witness`.

## Source correspondence

* `cyclic-reorganized.tex` (`arXiv:2302.10071`, Section 3,
  lines 268–505):
  - Polynomial identities (lines 282–288): `pech_identity1_fin_two`, `pech_identity2_fin_two`,
    `pech_identity3_fin_two`.
  - Ptolemy's Theorem (lines 300–303): `ptolemy_circle`, `ptolemy_line`, `ptolemy_line_param`,
    `ptolemy_theorem`.
  - Converse of Ptolemy's Theorem (lines 305–342): `four_mul_sq_mul_hullN_of_pechP_eq_zero`,
    `four_mul_sq_mul_hullM_of_pechP_eq_zero`, `hullN_nonneg_of_pechP_eq_zero`,
    `hullM_nonneg_of_pechP_eq_zero`, `converse_ptolemy_cospherical_or_collinear`,
    `converse_ptolemy`, `converse_ptolemy_collinear_not_isConvex4`.
  - Equivalence `(K = 0 ∧ S = 0) ↔ P = 0` (lines 351–360):
    `pechK_and_pechS_eq_zero_iff_pechP_eq_zero`.
  - Characterization of `R = 0` (lines 373–468) and Remark (lines 478–505):
    `supplementary_angles_of_pechR_eq_zero`, `hullN_nonpos_of_pechR_eq_zero`,
    `thm_R_eq_zero_nondegenerate`, `thm_R_eq_zero_degenerate`,
    `dist_midpoint_diagonals_of_pechR_eq_zero`, `pechR_nondegenerate_witness`.

## Formalization Notes

* **Erratum 3** (`thm:Converse-Ptolemy`, lines 305–307 of `cyclic-reorganized.tex`): the stated
  converse asserts that `P = 0` implies the four points form a convex configuration (no point in
  the convex hull of the other three). On pairwise distinct collinear points `A = (0, 0)`,
  `B = (1, 0)`, `C = (2, 0)`, `D = (3, 0)`, one has `pechPPts A B C D = 0` yet `B` lies in
  `convexHull ℝ {A, C, D}`, so `¬ IsConvex4 A B C D` (`converse_ptolemy_collinear_not_isConvex4`).
  Removing collinearity (with `PairwiseDistinct4`) yields `Cospherical`, `IsConvex4`, and
  `OrderedSequentially4` (`converse_ptolemy`), while the unrestricted theorem yields
  `Cospherical ∨ Collinear` and `¬ IsConcave4` (`converse_ptolemy_cospherical_or_collinear`).
-/

@[expose] public section

open EuclideanGeometry Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2302_10071

/-! ### Section 1: Planar Pech Identities, Heron Bridge, and Complex Cross-Ratio -/

section PlanarIdentities

private lemma dist_sq_fin_two (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma inner_vsub_fin_two (X Y Z W : EuclideanSpace ℝ (Fin 2)) :
    ⟪X -ᵥ Y, Z -ᵥ W⟫ = (X 0 - Y 0) * (Z 0 - W 0) + (X 1 - Y 1) * (Z 1 - W 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, vsub_eq_sub, PiLp.sub_apply]
  ring

/-- First Pech identity specialized to four points in `EuclideanSpace ℝ (Fin 2)`:
`-P * W + S ^ 2 = 0`. -/
theorem pech_identity1_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    -pechPPts A B C D * pechWPts A B C D + pechSPts A B C D ^ 2 = 0 := by
  rw [pechPPts_def, pechWPts_def, pechSPts_def]
  have h1 := pech_identity1_div_two (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)
    (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  linarith

/-- Second Pech identity specialized to four points in `EuclideanSpace ℝ (Fin 2)`:
`-e * S + K + (b * c + a * d) * P = 0`. -/
theorem pech_identity2_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    -dist A C * pechSPts A B C D + pechKPts A B C D +
      (dist B C * dist C D + dist A B * dist D A) * pechPPts A B C D = 0 := by
  rw [pechSPts_def, pechKPts_def, pechPPts_def]
  exact pech_identity2 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Third Pech identity specialized to four points in `EuclideanSpace ℝ (Fin 2)`:
`K ^ 2 = P * Q * R`. -/
theorem pech_identity3_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    pechKPts A B C D ^ 2 = pechPPts A B C D * pechQPts A B C D * pechRPts A B C D := by
  rw [pechKPts_def, pechPPts_def, pechQPts_def, pechRPts_def]
  have h3 := pech_identity3 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  rw [hcm, mul_zero, add_zero] at h3
  linarith

/-- Heron polynomial identity for three planar points:
`heronPoly (dist A B) (dist B C) (dist A C) = 4 * triDet A B C ^ 2`. -/
theorem heronPoly_dist_eq_four_mul_triDet_sq (A B C : EuclideanSpace ℝ (Fin 2)) :
    heronPoly (dist A B) (dist B C) (dist A C) = 4 * triDet A B C ^ 2 := by
  rw [heronPoly_def, triDet_def, dist_sq_fin_two A B, dist_sq_fin_two B C, dist_sq_fin_two A C]
  ring

end PlanarIdentities

section ComplexBridge

private lemma norm_planeToComplexL2_sub (X Y : EuclideanSpace ℝ (Fin 2)) :
    ‖planeToComplexL2 X - planeToComplexL2 Y‖ = dist X Y := by
  rw [← map_sub, planeToComplexL2.norm_map, dist_eq_norm]

private lemma star_complex_re (z : ℂ) : (star z).re = z.re := by
  change (starRingEnd ℂ z).re = z.re
  exact Complex.conj_re z

private lemma star_complex_im (z : ℂ) : (star z).im = -z.im := by
  change (starRingEnd ℂ z).im = -z.im
  exact Complex.conj_im z

/-- Complex cross-ratio sum identity:
`(zA - zB) * (zC - zD) + (zB - zC) * (zA - zD) = (zA - zC) * (zB - zD)`. -/
theorem complex_cross_add (zA zB zC zD : ℂ) :
    (zA - zB) * (zC - zD) + (zB - zC) * (zA - zD) = (zA - zC) * (zB - zD) := by
  ring

/-- **Ptolemy's inequality** in `EuclideanSpace ℝ (Fin 2)`:
`dist A C * dist B D ≤ dist A B * dist C D + dist B C * dist D A`, i.e., `0 ≤ pechPPts A B C D`. -/
theorem ptolemy_ineq (A B C D : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pechPPts A B C D := by
  let zA := planeToComplexL2 A
  let zB := planeToComplexL2 B
  let zC := planeToComplexL2 C
  let zD := planeToComplexL2 D
  let z1 := (zA - zB) * (zC - zD)
  let z2 := (zB - zC) * (zA - zD)
  have hsum : z1 + z2 = (zA - zC) * (zB - zD) := complex_cross_add zA zB zC zD
  have h1 : ‖z1‖ = dist A B * dist C D := by
    rw [norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
  have h2 : ‖z2‖ = dist B C * dist D A := by
    rw [norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub, dist_comm A D]
  have h12 : ‖z1 + z2‖ = dist A C * dist B D := by
    rw [hsum, norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
  have htri : ‖z1 + z2‖ ≤ ‖z1‖ + ‖z2‖ := norm_add_le z1 z2
  rw [h12, h1, h2] at htri
  rw [pechPPts_def, pechP_def]
  linarith

/-- Exact identity equating the imaginary part of `z1 * star z2` to `concyclicDet A B C D`. -/
theorem complex_cross_mul_conj_im (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ((planeToComplexL2 A - planeToComplexL2 B) * (planeToComplexL2 C - planeToComplexL2 D) *
      star ((planeToComplexL2 B - planeToComplexL2 C) *
        (planeToComplexL2 A - planeToComplexL2 D))).im = concyclicDet A B C D := by
  rw [concyclicDet_eq_cofactor, triDet_def, triDet_def, triDet_def, triDet_def]
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

/-- Complex cross-ratio bridge relating `triDet A C D` and `triDet A B C`. -/
theorem complex_cross_triDet_acd (A B C D : EuclideanSpace ℝ (Fin 2)) :
    let z1 := (planeToComplexL2 A - planeToComplexL2 B) * (planeToComplexL2 C - planeToComplexL2 D)
    let z2 := (planeToComplexL2 B - planeToComplexL2 C) * (planeToComplexL2 A - planeToComplexL2 D)
    ‖z1‖ ^ 2 * dist B C ^ 2 * triDet A C D =
      (z1 * star z2).re * dist C D ^ 2 * triDet A B C +
        (z1 * star z2).im * dist C D ^ 2 * ⟪B -ᵥ C, A -ᵥ B⟫ := by
  dsimp only
  have hz1 : ‖(planeToComplexL2 A - planeToComplexL2 B) *
      (planeToComplexL2 C - planeToComplexL2 D)‖ ^ 2 =
      ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) * ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) := by
    rw [norm_mul, mul_pow, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub,
      dist_sq_fin_two A B, dist_sq_fin_two C D]
  rw [hz1, dist_sq_fin_two B C, dist_sq_fin_two C D, triDet_def, triDet_def, inner_vsub_fin_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

/-- Complex cross-ratio bridge relating `triDet A B D` and `triDet B C D`. -/
theorem complex_cross_triDet_abd (A B C D : EuclideanSpace ℝ (Fin 2)) :
    let z1 := (planeToComplexL2 A - planeToComplexL2 B) * (planeToComplexL2 C - planeToComplexL2 D)
    let z2 := (planeToComplexL2 B - planeToComplexL2 C) * (planeToComplexL2 A - planeToComplexL2 D)
    ‖z1‖ ^ 2 * dist B C ^ 2 * triDet A B D =
      (z1 * star z2).re * dist A B ^ 2 * triDet B C D -
        (z1 * star z2).im * dist A B ^ 2 * ⟪C -ᵥ D, B -ᵥ C⟫ := by
  dsimp only
  have hz1 : ‖(planeToComplexL2 A - planeToComplexL2 B) *
      (planeToComplexL2 C - planeToComplexL2 D)‖ ^ 2 =
      ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) * ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) := by
    rw [norm_mul, mul_pow, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub,
      dist_sq_fin_two A B, dist_sq_fin_two C D]
  rw [hz1, dist_sq_fin_two B C, dist_sq_fin_two A B, triDet_def, triDet_def, inner_vsub_fin_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

/-- Complex cross-ratio bridge relating `triDet B C D` and `triDet A B D`. -/
theorem complex_cross_triDet_bcd (A B C D : EuclideanSpace ℝ (Fin 2)) :
    let z1 := (planeToComplexL2 A - planeToComplexL2 B) * (planeToComplexL2 C - planeToComplexL2 D)
    let z2 := (planeToComplexL2 B - planeToComplexL2 C) * (planeToComplexL2 A - planeToComplexL2 D)
    ‖z2‖ ^ 2 * dist A B ^ 2 * triDet B C D =
      (z1 * star z2).re * dist B C ^ 2 * triDet A B D +
        (z1 * star z2).im * dist B C ^ 2 * ⟪B -ᵥ A, D -ᵥ A⟫ := by
  dsimp only
  have hz2 : ‖(planeToComplexL2 B - planeToComplexL2 C) *
      (planeToComplexL2 A - planeToComplexL2 D)‖ ^ 2 =
      ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2) * ((A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2) := by
    rw [norm_mul, mul_pow, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub,
      dist_sq_fin_two B C, dist_sq_fin_two A D]
  rw [hz2, dist_sq_fin_two A B, dist_sq_fin_two B C, triDet_def, triDet_def, inner_vsub_fin_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
  ring

end ComplexBridge

/-! ### Section 2: Ptolemy's Theorem -/

section PtolemyTheorem

private lemma ptolemy_of_hasConvexHullQuad {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (hc : Cospherical ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2))))
    (hq : HasConvexHullQuad P Q R S) :
    pechPPts P Q R S = 0 := by
  rw [hasConvexHullQuad_iff_triDet_pos] at hq
  obtain ⟨hPQR, hPQS, hQRS, hPRS⟩ := hq
  let t₁ := triDet P Q R
  let t₂ := triDet P R S
  let u₁ := triDet P Q S
  let u₂ := triDet Q R S
  let d := t₁ + t₂
  have hd_pos : 0 < d := add_pos hPQR hPRS
  have hsum_u : u₂ + u₁ = d := by
    have hb := triDet_barycentric_sum P Q R S
    dsimp [t₁, t₂, u₁, u₂, d]
    linarith
  have hbar : t₁ • S + t₂ • Q = u₂ • P + u₁ • R := by
    have hb := triDet_smul_eq_barycentric P Q R S
    change t₁ • S = u₂ • P + (-t₂) • Q + u₁ • R at hb
    rw [neg_smul] at hb
    rw [hb]
    abel
  let p : EuclideanSpace ℝ (Fin 2) := (t₁ / d) • S + (t₂ / d) • Q
  have hp_qs : p = AffineMap.lineMap Q S (t₁ / d) := by
    rw [AffineMap.lineMap_apply_module]
    dsimp [p]
    have hcoeff : 1 - t₁ / d = t₂ / d := by
      field_simp [hd_pos.ne']
      dsimp [d]
      ring
    rw [hcoeff, add_comm]
  have hp_pr : p = AffineMap.lineMap P R (u₁ / d) := by
    have hp_eq : d • p = u₂ • P + u₁ • R := by
      dsimp [p]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd_pos.ne',
        mul_div_cancel₀ _ hd_pos.ne', hbar]
    have hp_div : p = (u₂ / d) • P + (u₁ / d) • R := by
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hd_pos.ne'
      dsimp only
      rw [hp_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd_pos.ne',
        mul_div_cancel₀ _ hd_pos.ne']
    rw [hp_div, AffineMap.lineMap_apply_module]
    have hcoeff : 1 - u₁ / d = u₂ / d := by
      field_simp [hd_pos.ne']
      linarith [hsum_u]
    rw [hcoeff]
  have hQneS : Q ≠ S := by
    intro hQS
    subst hQS
    rw [triDet_self_right] at hPQS
    exact lt_irrefl 0 hPQS
  have hPneR : P ≠ R := by
    intro hPR
    subst hPR
    rw [triDet_self_outer] at hPQR
    exact lt_irrefl 0 hPQR
  have hsbtw_qs : Sbtw ℝ Q p S := by
    refine ⟨⟨t₁ / d, ⟨div_nonneg hPQR.le hd_pos.le,
      (div_le_one hd_pos).mpr (by linarith [hPRS])⟩, hp_qs.symm⟩, ?_, ?_⟩
    · intro hEq
      have h0 : (t₁ / d) • (S -ᵥ Q) = p -ᵥ Q := by
        rw [hp_qs, AffineMap.lineMap_apply, vadd_vsub]
      rw [hEq, vsub_self] at h0
      rcases smul_eq_zero.mp h0 with ht | hvec
      · have hpos : 0 < t₁ / d := div_pos hPQR hd_pos
        exact hpos.ne' ht
      · exact hQneS (vsub_eq_zero_iff_eq.mp hvec).symm
    · intro hEq
      have h1 : p -ᵥ S = -((1 - t₁ / d) • (S -ᵥ Q)) := by
        rw [hp_qs, AffineMap.lineMap_apply_module, vsub_eq_sub, vsub_eq_sub]
        module
      rw [hEq, vsub_self, eq_comm, neg_eq_zero] at h1
      rcases smul_eq_zero.mp h1 with ht | hvec
      · have hpos : 0 < t₂ / d := div_pos hPRS hd_pos
        have hc2 : 1 - t₁ / d = t₂ / d := by field_simp [hd_pos.ne']; dsimp [d]; ring
        rw [hc2] at ht
        exact hpos.ne' ht
      · exact hQneS (vsub_eq_zero_iff_eq.mp hvec).symm
  have hsbtw_pr : Sbtw ℝ P p R := by
    refine ⟨⟨u₁ / d, ⟨div_nonneg hPQS.le hd_pos.le,
      (div_le_one hd_pos).mpr (by linarith [hsum_u, hQRS])⟩, hp_pr.symm⟩, ?_, ?_⟩
    · intro hEq
      have h0 : (u₁ / d) • (R -ᵥ P) = p -ᵥ P := by
        rw [hp_pr, AffineMap.lineMap_apply, vadd_vsub]
      rw [hEq, vsub_self] at h0
      rcases smul_eq_zero.mp h0 with hu | hvec
      · have hpos : 0 < u₁ / d := div_pos hPQS hd_pos
        exact hpos.ne' hu
      · exact hPneR (vsub_eq_zero_iff_eq.mp hvec).symm
    · intro hEq
      have h1 : p -ᵥ R = -((1 - u₁ / d) • (R -ᵥ P)) := by
        rw [hp_pr, AffineMap.lineMap_apply_module, vsub_eq_sub, vsub_eq_sub]
        module
      rw [hEq, vsub_self, eq_comm, neg_eq_zero] at h1
      rcases smul_eq_zero.mp h1 with hu | hvec
      · have hpos : 0 < u₂ / d := div_pos hQRS hd_pos
        have hc2 : 1 - u₁ / d = u₂ / d := by field_simp [hd_pos.ne']; linarith [hsum_u]
        rw [hc2] at hu
        exact hpos.ne' hu
      · exact hPneR (vsub_eq_zero_iff_eq.mp hvec).symm
  have hpt := EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hc
    hsbtw_pr.angle₁₂₃_eq_pi hsbtw_qs.angle₁₂₃_eq_pi
  rw [pechPPts_def, pechP_def]
  linarith

/-- **Ptolemy's Theorem (circle case)**: four sequentially ordered cospherical points in
`EuclideanSpace ℝ (Fin 2)` satisfy `pechPPts A B C D = 0`. -/
theorem ptolemy_circle {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hc : Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hord : OrderedSequentially4 A B C D) :
    pechPPts A B C D = 0 := by
  rw [orderedSequentially4_def] at hord
  rcases hord with h1 | h2
  · exact ptolemy_of_hasConvexHullQuad hc h1
  · have hc' : Cospherical ({A, D, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hset : ({A, D, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C, D} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset]
    have h0 := ptolemy_of_hasConvexHullQuad hc' h2
    rw [pechPPts_def, pechP_def, dist_comm D C, dist_comm C B, dist_comm B A, dist_comm D B,
      dist_comm A D] at h0
    rw [pechPPts_def, pechP_def]
    linarith

/-- **Ptolemy's Theorem (collinear case)**: four ordered collinear points (`Wbtw ℝ A B C`,
`Wbtw ℝ B C D`, and `Wbtw ℝ A C D`) satisfy `pechPPts A B C D = 0`. -/
theorem ptolemy_line {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {A B C D : P}
    (h1 : Wbtw ℝ A B C) (h2 : Wbtw ℝ B C D) (h3 : Wbtw ℝ A C D) :
    pechPPts A B C D = 0 := by
  have d1 := h1.dist_add_dist
  have d2 := h2.dist_add_dist
  have d3 := h3.dist_add_dist
  rw [pechPPts_def, pechP_def, dist_comm D A, ← d3, ← d1, ← d2]
  ring

private lemma wbtw_smul_vadd {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddTorsor V P]
    {p₀ : P} {v : V} {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    Wbtw ℝ (t₁ • v +ᵥ p₀) (t₂ • v +ᵥ p₀) (t₃ • v +ᵥ p₀) := by
  by_cases h13 : t₁ = t₃
  · have ht : t₂ = t₁ := le_antisymm (h23.trans h13.symm.le) h12
    subst h13; subst ht
    exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_zero _ _⟩
  · have hlt : t₁ < t₃ := lt_of_le_of_ne (h12.trans h23) h13
    have hpos : 0 < t₃ - t₁ := sub_pos.mpr hlt
    refine ⟨(t₂ - t₁) / (t₃ - t₁), ⟨div_nonneg (sub_nonneg.mpr h12) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vadd_vsub, ← sub_smul, smul_smul,
      div_mul_cancel₀ _ hpos.ne', vadd_vadd, ← add_smul, sub_add_cancel]

/-- **Ptolemy's Theorem (scalar-parameterized line case)**: four points `tᵢ • v +ᵥ p₀` with
`t₁ ≤ t₂ ≤ t₃ ≤ t₄` satisfy `pechPPts A B C D = 0`. -/
theorem ptolemy_line_param {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (p₀ : P) (v : V) {t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ ≤ t₄) :
    pechPPts (t₁ • v +ᵥ p₀) (t₂ • v +ᵥ p₀) (t₃ • v +ᵥ p₀) (t₄ • v +ᵥ p₀) = 0 :=
  ptolemy_line (wbtw_smul_vadd h12 h23) (wbtw_smul_vadd h23 h34)
    (wbtw_smul_vadd (h12.trans h23) h34)

/-- **Ptolemy's Theorem**: four points in `EuclideanSpace ℝ (Fin 2)` lying sequentially on a
circle or in order on a line satisfy `pechPPts A B C D = 0`. -/
theorem ptolemy_theorem {A B C D : EuclideanSpace ℝ (Fin 2)}
    (h : (Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        OrderedSequentially4 A B C D) ∨
      (Wbtw ℝ A B C ∧ Wbtw ℝ B C D ∧ Wbtw ℝ A C D)) :
    pechPPts A B C D = 0 := by
  rcases h with ⟨hc, hord⟩ | ⟨h1, h2, h3⟩
  · exact ptolemy_circle hc hord
  · exact ptolemy_line h1 h2 h3

end PtolemyTheorem

/-! ### Section 3: Converse of Ptolemy's Theorem and Elimination Identities -/

section ConversePtolemy

/-- Unconditional nonnegativity of the Brahmagupta side-length discriminant for any four points
in a pseudometric space. -/
theorem brahmaguptaFactor_dist_nonneg {P : Type*} [PseudoMetricSpace P] (A B C D : P) :
    0 ≤ brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A) := by
  rw [brahmaguptaFactor_def]
  have h1 : 0 ≤ -dist A B + dist B C + dist C D + dist D A := by
    have ht1 := dist_triangle A D B
    have ht2 := dist_triangle D C B
    rw [dist_comm A D] at ht1
    rw [dist_comm D C, dist_comm C B] at ht2
    linarith
  have h2 : 0 ≤ dist A B - dist B C + dist C D + dist D A := by
    have ht1 := dist_triangle B A C
    have ht2 := dist_triangle A D C
    rw [dist_comm B A] at ht1
    rw [dist_comm A D, dist_comm D C] at ht2
    linarith
  have h3 : 0 ≤ dist A B + dist B C - dist C D + dist D A := by
    have ht1 := dist_triangle C B D
    have ht2 := dist_triangle B A D
    rw [dist_comm C B] at ht1
    rw [dist_comm B A, dist_comm A D] at ht2
    linarith
  have h4 : 0 ≤ dist A B + dist B C + dist C D - dist D A := by
    have ht1 := dist_triangle D C A
    have ht2 := dist_triangle C B A
    rw [dist_comm D C] at ht1
    rw [dist_comm C B, dist_comm B A] at ht2
    linarith
  positivity

private lemma pechS_and_pechK_eq_zero_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    pechSPts A B C D = 0 ∧ pechKPts A B C D = 0 := by
  have h1 := pech_identity1_fin_two A B C D
  rw [hP, neg_zero, zero_mul, zero_add] at h1
  have hS : pechSPts A B C D = 0 := sq_eq_zero_iff.mp h1
  have h2 := pech_identity2_fin_two A B C D
  rw [hP, hS, mul_zero, mul_zero, zero_add, add_zero] at h2
  exact ⟨hS, h2⟩

private lemma symK1_eq_zero_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    symK1Pts A B C D = 0 := by
  have hS : pechSPts A B C D = 0 := (pechS_and_pechK_eq_zero_of_pechP_eq_zero hP).1
  have h2 := sym_identity2 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  rw [← pechSPts_def, ← symK1Pts_def, ← pechPPts_def, hS, hP, mul_zero, mul_zero, zero_add,
    add_zero] at h2
  exact h2

private lemma complex_cross_conj_parts_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    let z1 := (planeToComplexL2 A - planeToComplexL2 B) * (planeToComplexL2 C - planeToComplexL2 D)
    let z2 := (planeToComplexL2 B - planeToComplexL2 C) * (planeToComplexL2 A - planeToComplexL2 D)
    (z1 * star z2).re = dist A B * dist C D * (dist B C * dist D A) ∧ (z1 * star z2).im = 0 := by
  dsimp only
  set zA := planeToComplexL2 A
  set zB := planeToComplexL2 B
  set zC := planeToComplexL2 C
  set zD := planeToComplexL2 D
  set z1 := (zA - zB) * (zC - zD)
  set z2 := (zB - zC) * (zA - zD)
  have hz1 : ‖z1‖ = dist A B * dist C D := by
    rw [norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
  have hz2 : ‖z2‖ = dist B C * dist D A := by
    rw [norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub, dist_comm A D]
  have hz12 : ‖z1 + z2‖ = dist A C * dist B D := by
    rw [complex_cross_add zA zB zC zD, norm_mul, norm_planeToComplexL2_sub,
      norm_planeToComplexL2_sub]
  have hadd_norm : ‖z1 + z2‖ = ‖z1‖ + ‖z2‖ := by
    rw [pechPPts_def, pechP_def] at hP
    rw [hz12, hz1, hz2]
    linarith
  have hsq : ‖z1 + z2‖ ^ 2 = (‖z1‖ + ‖z2‖) ^ 2 := by rw [hadd_norm]
  have hnorm_sum : ‖z1 + z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 + 2 * (z1 * star z2).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      star_complex_re, star_complex_im]
    ring
  have hre : (z1 * star z2).re = ‖z1‖ * ‖z2‖ := by linarith
  have hprod_sq : (z1 * star z2).re ^ 2 + (z1 * star z2).im ^ 2 = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by
    have hns : Complex.normSq (z1 * star z2) = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_star]
    rw [Complex.normSq_apply] at hns
    linarith
  rw [hre, mul_pow] at hprod_sq
  have him_sq : (z1 * star z2).im ^ 2 = 0 := by linarith
  have him : (z1 * star z2).im = 0 := sq_eq_zero_iff.mp him_sq
  rw [hz1, hz2] at hre
  exact ⟨hre, him⟩

/-- Elimination identity for `hullN` whenever `pechPPts A B C D = 0`:
`4 * (a * b + c * d) ^ 2 * hullN A B C D = a * b * c * d * brahmaguptaFactor a b c d`. -/
theorem four_mul_sq_mul_hullN_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 * hullN A B C D =
      dist A B * dist B C * dist C D * dist D A *
        brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A) := by
  by_cases hzero : dist A B = 0 ∨ dist B C = 0 ∨ dist C D = 0 ∨ dist D A = 0
  · rcases hzero with hab | hbc | hcd | hda
    · have heq : A = B := dist_eq_zero.mp hab
      subst heq
      simp [hullN_def, triDet_self_left, dist_self]
    · have heq : B = C := dist_eq_zero.mp hbc
      subst heq
      simp [hullN_def, triDet_self_right, dist_self]
    · have heq : C = D := dist_eq_zero.mp hcd
      subst heq
      simp [hullN_def, triDet_self_right, dist_self]
    · have heq : D = A := dist_eq_zero.mp hda
      subst heq
      simp [hullN_def, triDet_self_outer, dist_self]
  · push Not at hzero
    obtain ⟨hab, hbc, hcd, hda⟩ := hzero
    obtain ⟨hre, him⟩ := complex_cross_conj_parts_of_pechP_eq_zero hP
    have hbridge := complex_cross_triDet_acd A B C D
    dsimp only at hre him hbridge
    have hz1 : ‖(planeToComplexL2 A - planeToComplexL2 B) *
        (planeToComplexL2 C - planeToComplexL2 D)‖ ^ 2 = dist A B ^ 2 * dist C D ^ 2 := by
      rw [norm_mul, mul_pow, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
    rw [hz1, hre, him] at hbridge
    simp only [zero_mul, add_zero] at hbridge
    have hprop : dist A B * dist B C * triDet A C D = dist C D * dist D A * triDet A B C := by
      have hmul : (dist A B * dist B C * dist C D ^ 2) * (dist A B * dist B C * triDet A C D) =
          (dist A B * dist B C * dist C D ^ 2) * (dist C D * dist D A * triDet A B C) := by
        linear_combination hbridge
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hab hbc) (pow_ne_zero 2 hcd)) hmul
    have hK : pechKPts A B C D = 0 := (pechS_and_pechK_eq_zero_of_pechP_eq_zero hP).2
    have hher := heronPoly_mod_pechK_left (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)
    rw [← pechKPts_def, hK, zero_mul, sub_eq_zero, heronPoly_dist_eq_four_mul_triDet_sq] at hher
    have hfinal : (dist A B * dist B C) *
        (4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 * hullN A B C D) =
        (dist A B * dist B C) * (dist A B * dist B C * dist C D * dist D A *
          brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by
      rw [hullN_def]
      calc
        (dist A B * dist B C) *
            (4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 *
              (triDet A B C * triDet A C D))
            = 4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 * triDet A B C *
                (dist A B * dist B C * triDet A C D) := by ring
        _ = 4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 * triDet A B C *
                (dist C D * dist D A * triDet A B C) := by rw [hprop]
        _ = dist C D * dist D A *
                ((dist A B * dist B C + dist C D * dist D A) ^ 2 * (4 * triDet A B C ^ 2)) := by
              ring
        _ = dist C D * dist D A * ((dist A B * dist B C) ^ 2 *
                brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by
              rw [hher]
        _ = (dist A B * dist B C) * (dist A B * dist B C * dist C D * dist D A *
                brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hab hbc) hfinal

/-- Elimination identity for `hullM` whenever `pechPPts A B C D = 0`:
`4 * (b * c + d * a) ^ 2 * hullM A B C D = a * b * c * d * brahmaguptaFactor a b c d`. -/
theorem four_mul_sq_mul_hullM_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 * hullM A B C D =
      dist A B * dist B C * dist C D * dist D A *
        brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A) := by
  by_cases hzero : dist A B = 0 ∨ dist B C = 0 ∨ dist C D = 0 ∨ dist D A = 0
  · rcases hzero with hab | hbc | hcd | hda
    · have heq : A = B := dist_eq_zero.mp hab
      subst heq
      simp [hullM_def, triDet_self_left, dist_self]
    · have heq : B = C := dist_eq_zero.mp hbc
      subst heq
      simp [hullM_def, triDet_self_left, dist_self]
    · have heq : C = D := dist_eq_zero.mp hcd
      subst heq
      simp [hullM_def, triDet_self_right, dist_self]
    · have heq : D = A := dist_eq_zero.mp hda
      subst heq
      simp [hullM_def, triDet_self_outer, dist_self]
  · push Not at hzero
    obtain ⟨hab, hbc, hcd, hda⟩ := hzero
    obtain ⟨hre, him⟩ := complex_cross_conj_parts_of_pechP_eq_zero hP
    have hbridge := complex_cross_triDet_abd A B C D
    dsimp only at hre him hbridge
    have hz1 : ‖(planeToComplexL2 A - planeToComplexL2 B) *
        (planeToComplexL2 C - planeToComplexL2 D)‖ ^ 2 = dist A B ^ 2 * dist C D ^ 2 := by
      rw [norm_mul, mul_pow, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
    rw [hz1, hre, him] at hbridge
    simp only [zero_mul, sub_zero] at hbridge
    have hprop : dist B C * dist C D * triDet A B D = dist A B * dist D A * triDet B C D := by
      have hmul : (dist A B ^ 2 * dist B C * dist C D) * (dist B C * dist C D * triDet A B D) =
          (dist A B ^ 2 * dist B C * dist C D) * (dist A B * dist D A * triDet B C D) := by
        linear_combination hbridge
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hab) hbc) hcd) hmul
    have hK1 : symK1Pts A B C D = 0 := symK1_eq_zero_of_pechP_eq_zero hP
    have hher := heronPoly_mod_symK1_right (dist A B) (dist B C) (dist C D) (dist D A) (dist B D)
    rw [← symK1Pts_def, hK1, zero_mul, sub_eq_zero, heronPoly_dist_eq_four_mul_triDet_sq] at hher
    have hfinal : (dist B C * dist C D) *
        (4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 * hullM A B C D) =
        (dist B C * dist C D) * (dist A B * dist B C * dist C D * dist D A *
          brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by
      rw [hullM_def]
      calc
        (dist B C * dist C D) *
            (4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 *
              (triDet A B D * triDet B C D))
            = 4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 * triDet B C D *
                (dist B C * dist C D * triDet A B D) := by ring
        _ = 4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 * triDet B C D *
                (dist A B * dist D A * triDet B C D) := by rw [hprop]
        _ = dist A B * dist D A *
                ((dist B C * dist C D + dist A B * dist D A) ^ 2 * (4 * triDet B C D ^ 2)) := by
              ring
        _ = dist A B * dist D A * ((dist B C * dist C D) ^ 2 *
                brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by
              rw [hher]
        _ = (dist B C * dist C D) * (dist A B * dist B C * dist C D * dist D A *
                brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A)) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hbc hcd) hfinal

/-- Unconditional nonnegativity `0 ≤ hullN A B C D` whenever `pechPPts A B C D = 0`. -/
theorem hullN_nonneg_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) : 0 ≤ hullN A B C D := by
  by_cases hden : dist A B * dist B C + dist C D * dist D A = 0
  · have hsum := add_eq_zero_iff_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)
      (mul_nonneg dist_nonneg dist_nonneg) |>.mp hden
    rcases mul_eq_zero.mp hsum.1 with hab | hbc
    · rw [dist_eq_zero.mp hab, hullN_def, triDet_self_left, zero_mul]
    · rw [dist_eq_zero.mp hbc, hullN_def, triDet_self_right, zero_mul]
  · have hpos : 0 < 4 * (dist A B * dist B C + dist C D * dist D A) ^ 2 := by positivity
    have heq := four_mul_sq_mul_hullN_of_pechP_eq_zero hP
    have hbrah := brahmaguptaFactor_dist_nonneg A B C D
    have hrhs : 0 ≤ dist A B * dist B C * dist C D * dist D A *
        brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A) := by positivity
    rw [← heq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hpos

/-- Unconditional nonnegativity `0 ≤ hullM A B C D` whenever `pechPPts A B C D = 0`. -/
theorem hullM_nonneg_of_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) : 0 ≤ hullM A B C D := by
  by_cases hden : dist B C * dist C D + dist D A * dist A B = 0
  · have hsum := add_eq_zero_iff_of_nonneg (mul_nonneg dist_nonneg dist_nonneg)
      (mul_nonneg dist_nonneg dist_nonneg) |>.mp hden
    rcases mul_eq_zero.mp hsum.1 with hbc | hcd
    · rw [dist_eq_zero.mp hbc, hullM_def, triDet_self_left, mul_zero]
    · rw [dist_eq_zero.mp hcd, hullM_def, triDet_self_right, mul_zero]
  · have hpos : 0 < 4 * (dist B C * dist C D + dist D A * dist A B) ^ 2 := by positivity
    have heq := four_mul_sq_mul_hullM_of_pechP_eq_zero hP
    have hbrah := brahmaguptaFactor_dist_nonneg A B C D
    have hrhs : 0 ≤ dist A B * dist B C * dist C D * dist D A *
        brahmaguptaFactor (dist A B) (dist B C) (dist C D) (dist D A) := by positivity
    rw [← heq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hpos

/-- **Unconditional Converse of Ptolemy's Theorem**: for arbitrary planar points `A, B, C, D`
satisfying `pechPPts A B C D = 0`, the points lie on a circle or line and cannot form a concave
configuration (`¬ IsConcave4 A B C D`). -/
theorem converse_ptolemy_cospherical_or_collinear {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP : pechPPts A B C D = 0) :
    (Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsConcave4 A B C D := by
  have him : ((planeToComplexL2 A - planeToComplexL2 B) *
      (planeToComplexL2 C - planeToComplexL2 D) *
      star ((planeToComplexL2 B - planeToComplexL2 C) *
        (planeToComplexL2 A - planeToComplexL2 D))).im = 0 :=
    (complex_cross_conj_parts_of_pechP_eq_zero hP).2
  have hdet : concyclicDet A B C D = 0 := by
    rw [← complex_cross_mul_conj_im]
    exact him
  refine ⟨(concyclicDet_eq_zero_iff A B C D).mp hdet, ?_⟩
  rw [not_isConcave4_iff]
  exact Or.inl ⟨hullN_nonneg_of_pechP_eq_zero hP, hullM_nonneg_of_pechP_eq_zero hP⟩

private lemma not_isDegenerate4_of_cospherical_of_pairwiseDistinct4
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hc : Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hdist : PairwiseDistinct4 A B C D) :
    ¬ IsDegenerate4 A B C D := by
  rw [not_isDegenerate4_iff_triDet_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (triDet_ne_zero_iff_affineIndependent A B C).mpr
      (hc.affineIndependent_of_mem_of_ne (by simp) (by simp) (by simp)
        hdist.ne_ab hdist.ne_ac hdist.ne_bc)
  · exact (triDet_ne_zero_iff_affineIndependent A B D).mpr
      (hc.affineIndependent_of_mem_of_ne (by simp) (by simp) (by simp)
        hdist.ne_ab hdist.ne_ad hdist.ne_bd)
  · exact (triDet_ne_zero_iff_affineIndependent B C D).mpr
      (hc.affineIndependent_of_mem_of_ne (by simp) (by simp) (by simp)
        hdist.ne_bc hdist.ne_bd hdist.ne_cd)
  · exact (triDet_ne_zero_iff_affineIndependent A C D).mpr
      (hc.affineIndependent_of_mem_of_ne (by simp) (by simp) (by simp)
        hdist.ne_ac hdist.ne_ad hdist.ne_cd)

/-- **Converse of Ptolemy's Theorem (non-collinear case)**: four pairwise distinct,
non-collinear planar points satisfying `pechPPts A B C D = 0` are cospherical, convex
(`IsConvex4 A B C D`), and sequentially ordered (`OrderedSequentially4 A B C D`). -/
theorem converse_ptolemy {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D)
    (hncol : ¬ Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hP : pechPPts A B C D = 0) :
    Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConvex4 A B C D ∧ OrderedSequentially4 A B C D := by
  have hc : Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (converse_ptolemy_cospherical_or_collinear hP).1.resolve_right hncol
  have hnd : ¬ IsDegenerate4 A B C D :=
    not_isDegenerate4_of_cospherical_of_pairwiseDistinct4 hc hdist
  have hconv := (isConvex4_and_orderedSequentially4_iff_of_not_isDegenerate4 hnd).mpr
    ⟨hullN_nonneg_of_pechP_eq_zero hP, hullM_nonneg_of_pechP_eq_zero hP⟩
  exact ⟨hc, hconv.1, hconv.2⟩

/-- **Erratum 3 witness** for the converse of Ptolemy's theorem: the pairwise distinct collinear
points `A = (0, 0), B = (1, 0), C = (2, 0), D = (3, 0)` satisfy `pechPPts A B C D = 0`, yet
`¬ IsConvex4 A B C D` since `B` lies in `convexHull ℝ {A, C, D}`. -/
theorem converse_ptolemy_collinear_not_isConvex4 :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    PairwiseDistinct4 A B C D ∧ pechPPts A B C D = 0 ∧
      Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧ ¬ IsConvex4 A B C D := by
  intro A B C D
  have hne : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x 0 ≠ y 0 → x ≠ y :=
    fun h heq ↦ h (congrArg (fun z ↦ z 0) heq)
  have hpd : PairwiseDistinct4 A B C D := by
    rw [pairwiseDistinct4_iff]
    refine ⟨hne ?_, hne ?_, hne ?_, hne ?_, hne ?_, hne ?_⟩ <;>
      simp [A, B, C, D]
  have hP : pechPPts A B C D = 0 := by
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := 0
    have h0 : pechPPts ((0 : ℝ) • v +ᵥ z) ((1 : ℝ) • v +ᵥ z) ((2 : ℝ) • v +ᵥ z)
        ((3 : ℝ) • v +ᵥ z) = 0 :=
      ptolemy_line_param z v (by norm_num) (by norm_num) (by norm_num)
    have hA : A = (0 : ℝ) • v +ᵥ z := by ext i; fin_cases i <;> simp [A, v, z]
    have hB : B = (1 : ℝ) • v +ᵥ z := by ext i; fin_cases i <;> simp [B, v, z]
    have hC : C = (2 : ℝ) • v +ᵥ z := by ext i; fin_cases i <;> simp [C, v, z]
    have hD : D = (3 : ℝ) • v +ᵥ z := by ext i; fin_cases i <;> simp [D, v, z]
    rw [hA, hB, hC, hD]
    exact h0
  have hcol : Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, !₂[1, 0], ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by ext i; fin_cases i <;> simp [A]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [B]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [C]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [D]⟩
  have hnc : ¬ IsConvex4 A B C D := by
    rw [isConvex4_def]
    intro hc
    have hseg : B ∈ segment ℝ A C := by
      refine ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      fin_cases i <;> simp [A, B, C]
    exact hc.2.2.2 (segment_subset_convexHull (by simp) (by simp) hseg)
  exact ⟨hpd, hP, hcol, hnc⟩

end ConversePtolemy

/-! ### Section 4: Equivalence `(K = 0 ∧ S = 0) ↔ P = 0` -/

section PechEquivalence

/-- Under the minimal positivity condition `0 < dist B C * dist C D + dist A B * dist D A`,
`pechKPts A B C D = 0 ∧ pechSPts A B C D = 0` implies `pechPPts A B C D = 0`. -/
theorem pechP_eq_zero_of_pechK_and_pechS_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < dist B C * dist C D + dist A B * dist D A)
    (hK : pechKPts A B C D = 0) (hS : pechSPts A B C D = 0) :
    pechPPts A B C D = 0 := by
  have h2 := pech_identity2_fin_two A B C D
  rw [hS, hK, mul_zero, zero_add, zero_add] at h2
  exact (mul_eq_zero.mp h2).resolve_left hpos.ne'

/-- **Pech equivalence**: for four pairwise distinct points in `EuclideanSpace ℝ (Fin 2)`,
`pechKPts A B C D = 0 ∧ pechSPts A B C D = 0 ↔ pechPPts A B C D = 0`. -/
theorem pechK_and_pechS_eq_zero_iff_pechP_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) :
    (pechKPts A B C D = 0 ∧ pechSPts A B C D = 0) ↔ pechPPts A B C D = 0 := by
  constructor
  · rintro ⟨hK, hS⟩
    have hpos : 0 < dist B C * dist C D + dist A B * dist D A := by
      have h1 := hdist.dist_bc_pos
      have h2 := hdist.dist_cd_pos
      have h3 := hdist.dist_ab_pos
      have h4 := hdist.dist_da_pos
      positivity
    exact pechP_eq_zero_of_pechK_and_pechS_eq_zero hpos hK hS
  · intro hP
    have ⟨hS, hK⟩ := pechS_and_pechK_eq_zero_of_pechP_eq_zero hP
    exact ⟨hK, hS⟩

end PechEquivalence

/-! ### Section 5: Characterization of `R = 0` and Midpoint Distance Formulas -/

section PechRZero

private lemma pairwiseDistinct4_dist_pos {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) :
    0 < dist A B ∧ 0 < dist B C ∧ 0 < dist C D ∧ 0 < dist D A ∧ 0 < dist A C ∧ 0 < dist B D :=
  ⟨hdist.dist_ab_pos, hdist.dist_bc_pos, hdist.dist_cd_pos, hdist.dist_da_pos,
    hdist.dist_ac_pos, hdist.dist_bd_pos⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, `pechRPts A B C D = 0` forces `pechKPts A B C D = 0`. -/
theorem pechK_eq_zero_of_pechR_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hR : pechRPts A B C D = 0) : pechKPts A B C D = 0 := by
  have h3 := pech_identity3_fin_two A B C D
  rw [hR, mul_zero] at h3
  exact sq_eq_zero_iff.mp h3

/-- For four pairwise distinct planar points satisfying `pechRPts A B C D = 0`, the opposite
angles `∠ C D A` and `∠ C B A` are supplementary (`∠ C D A + ∠ C B A = π`). -/
theorem supplementary_angles_of_pechR_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : pechRPts A B C D = 0) :
    ∠ C D A + ∠ C B A = π := by
  have hK := pechK_eq_zero_of_pechR_eq_zero hR
  rw [pechKPts_def, pechK_def] at hK
  have hloc1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle C D A
  have hloc2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle C B A
  rw [dist_comm C A, dist_comm A D] at hloc1
  rw [dist_comm C A, dist_comm C B] at hloc2
  have he1 : dist A C ^ 2 - (dist C D ^ 2 + dist D A ^ 2) =
      -2 * dist C D * dist D A * Real.cos (∠ C D A) := by
    linarith [hloc1]
  have he2 : dist A C ^ 2 - (dist A B ^ 2 + dist B C ^ 2) =
      -2 * dist A B * dist B C * Real.cos (∠ C B A) := by
    linarith [hloc2]
  have hcos_mul : -2 * (dist A B * dist B C * dist C D * dist D A) *
      (Real.cos (∠ C D A) + Real.cos (∠ C B A)) = 0 := by
    calc
      -2 * (dist A B * dist B C * dist C D * dist D A) *
          (Real.cos (∠ C D A) + Real.cos (∠ C B A))
          = (dist A B * dist B C) * (-2 * dist C D * dist D A * Real.cos (∠ C D A)) +
              (dist C D * dist D A) * (-2 * dist A B * dist B C * Real.cos (∠ C B A)) := by
            ring
      _ = (dist A B * dist B C) * (dist A C ^ 2 - (dist C D ^ 2 + dist D A ^ 2)) +
              (dist C D * dist D A) * (dist A C ^ 2 - (dist A B ^ 2 + dist B C ^ 2)) := by
            rw [he1, he2]
      _ = dist A C ^ 2 * (dist A B * dist B C + dist C D * dist D A) -
            (dist A B ^ 2 + dist B C ^ 2) * (dist C D * dist D A) -
            (dist C D ^ 2 + dist D A ^ 2) * (dist A B * dist B C) := by ring
      _ = 0 := hK
  have hne : -2 * (dist A B * dist B C * dist C D * dist D A) ≠ 0 := by
    obtain ⟨ha, hb, hc, hd, _⟩ := pairwiseDistinct4_dist_pos hdist
    positivity
  have hcos_sum : Real.cos (∠ C D A) + Real.cos (∠ C B A) = 0 :=
    (mul_eq_zero.mp hcos_mul).resolve_left hne
  have hcos_eq : Real.cos (∠ C D A) = Real.cos (π - ∠ C B A) := by
    rw [Real.cos_pi_sub]
    linarith
  have hmem1 : ∠ C D A ∈ Set.Icc 0 π := ⟨angle_nonneg C D A, angle_le_pi C D A⟩
  have hmem2 : π - ∠ C B A ∈ Set.Icc 0 π :=
    ⟨sub_nonneg.mpr (angle_le_pi C B A), sub_le_self π (angle_nonneg C B A)⟩
  have hangle := Real.injOn_cos hmem1 hmem2 hcos_eq
  linarith

/-- For four pairwise distinct planar points satisfying `pechRPts A B C D = 0`, we have
`hullN A B C D ≤ 0`. -/
theorem hullN_nonpos_of_pechR_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : pechRPts A B C D = 0) :
    hullN A B C D ≤ 0 := by
  by_contra hgt
  push Not at hgt
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {A, C}
  let B' : EuclideanSpace ℝ (Fin 2) := reflection L B
  have hA_mem : A ∈ L := left_mem_affineSpan_pair ℝ A C
  have hC_mem : C ∈ L := right_mem_affineSpan_pair ℝ A C
  have : Nonempty L := ⟨⟨A, hA_mem⟩⟩
  have hAB' : dist A B' = dist A B := dist_reflection_eq_of_mem L hA_mem B
  have hB'C : dist B' C = dist B C := by
    rw [dist_comm B' C, dist_reflection_eq_of_mem L hC_mem B, dist_comm C B]
  have hK' : pechKPts A B' C D = 0 := by
    rw [pechKPts_def, hAB', hB'C, ← pechKPts_def]
    exact pechK_eq_zero_of_pechR_eq_zero hR
  have h3' := pech_identity3_fin_two A B' C D
  rw [hK', zero_pow two_ne_zero, eq_comm] at h3'
  have hP'_ne : pechPPts A B' C D ≠ 0 := by
    intro hP0
    have hn' := hullN_nonneg_of_pechP_eq_zero hP0
    have href : hullN A B' C D = -hullN A B C D := hullN_reflection_mid A B C D
    linarith
  have hQ'_pos : 0 < pechQPts A B' C D := by
    rw [pechQPts_def, pechQ_def, hAB', hB'C]
    obtain ⟨ha, hb, hc, hd, he, _⟩ := pairwiseDistinct4_dist_pos hdist
    have hf : 0 ≤ dist B' D := dist_nonneg
    positivity
  have hR' : pechRPts A B' C D = 0 := by
    rcases mul_eq_zero.mp h3' with hPQ | hR0
    · rcases mul_eq_zero.mp hPQ with hP0 | hQ0
      · exact absurd hP0 hP'_ne
      · exact absurd hQ0 hQ'_pos.ne'
    · exact hR0
  have hR_sub : pechRPts A B' C D - pechRPts A B C D =
      dist A C ^ 2 * (dist B' D ^ 2 - dist B D ^ 2) := by
    rw [pechRPts_def, pechRPts_def, pechR_def, pechR_def, hAB', hB'C]
    ring
  have hfour := four_mul_hullN_eq_dist_sq_mul_sub A B C D
  change 4 * hullN A B C D = dist A C ^ 2 * (dist B D ^ 2 - dist B' D ^ 2) at hfour
  rw [hR', hR, sub_zero] at hR_sub
  linarith

/-- **Non-degenerate classification for `R = 0`**: when `PairwiseDistinct4 A B C D`,
`pechRPts A B C D = 0`, and `¬ IsDegenerate4 A B C D`, the convex hull is determined by the sign
of `triDet A B C` as one of four realizations (`ACB, CDA, ACDB, ACBD` when `triDet A B C < 0`,
and `ABC, CAD, ABDC, ADBC` when `0 < triDet A B C`). -/
theorem thm_R_eq_zero_nondegenerate {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : pechRPts A B C D = 0)
    (hnd : ¬ IsDegenerate4 A B C D) :
    (triDet A B C < 0 →
      HasConvexHullTri A C B D ∨ HasConvexHullTri C D A B ∨
        HasConvexHullQuad A C D B ∨ HasConvexHullQuad A C B D) ∧
    (0 < triDet A B C →
      HasConvexHullTri A B C D ∨ HasConvexHullTri C A D B ∨
        HasConvexHullQuad A B D C ∨ HasConvexHullQuad A D B C) := by
  have hN : hullN A B C D ≤ 0 := hullN_nonpos_of_pechR_eq_zero hdist hR
  rw [not_isDegenerate4_iff_triDet_ne_zero] at hnd
  obtain ⟨hABC, hABD, hBCD, hACD⟩ := hnd
  rw [hullN_def] at hN
  constructor
  · intro hABC_n
    have hACD_p : 0 < triDet A C D := by
      rcases hACD.lt_or_gt with h_n | h_p
      · exfalso; linarith [mul_pos_of_neg_of_neg hABC_n h_n]
      · exact h_p
    rcases thm_hulls_table_neg hABC_n hABD hBCD hACD with
      ⟨_, _, h3, _⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq⟩ |
      ⟨_, _, _, ht⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, _, ht⟩
    · exfalso; linarith
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))
    · exact Or.inl ht
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr (Or.inl ht)
  · intro hABC_p
    have hACD_n : triDet A C D < 0 := by
      rcases hACD.lt_or_gt with h_n | h_p
      · exact h_n
      · exfalso; linarith [mul_pos hABC_p h_p]
    rcases thm_hulls_table_pos hABC_p hABD hBCD hACD with
      ⟨_, _, h3, _⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq⟩ |
      ⟨_, _, _, ht⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨_, _, _, ht⟩
    · exfalso; linarith
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))
    · exact Or.inl ht
    · exfalso; linarith
    · exfalso; linarith
    · exact Or.inr (Or.inl ht)

private lemma collinear4_of_ne_of_triDet_eq_zero {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (hpq : P ≠ Q) (hpqr : triDet P Q R = 0) (hpqs : triDet P Q S = 0) :
    Collinear ℝ ({P, Q, R, S} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcolR : Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (triDet_eq_zero_iff_collinear P Q R).mp hpqr
  have hcolS : Collinear ℝ ({P, Q, S} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (triDet_eq_zero_iff_collinear P Q S).mp hpqs
  have hR_mem : R ∈ line[ℝ, P, Q] := hcolR.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
    (by simp) hpq
  have hS_mem : S ∈ line[ℝ, P, Q] := hcolS.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
    (by simp) hpq
  exact (collinear_insert_insert_of_mem_affineSpan_pair hR_mem hS_mem).subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-- **Degenerate classification for `R = 0`**: when `PairwiseDistinct4 A B C D`,
`pechRPts A B C D = 0`, and `IsDegenerate4 A B C D`, either all four points are collinear, or
`A, B, D` are collinear with `dist B C = dist C D`, or `B, C, D` are collinear with
`dist A B = dist D A`. -/
theorem thm_R_eq_zero_degenerate {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : pechRPts A B C D = 0)
    (hdeg : IsDegenerate4 A B C D) :
    Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      (Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧ dist B C = dist C D) ∨
      (Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧ dist A B = dist D A) := by
  obtain ⟨ha, hb, hc, hd, he, _⟩ := pairwiseDistinct4_dist_pos hdist
  have hK : pechKPts A B C D = 0 := pechK_eq_zero_of_pechR_eq_zero hR
  let a := dist A B; let b := dist B C; let c := dist C D
  let d := dist D A; let e := dist A C; let f := dist B D
  have habcd_pos1 : 0 < a * b + c * d := by positivity
  have habcd_pos2 : 0 < a * c + b * d := by positivity
  have hhl := heronPoly_mod_pechK_left a b c d e
  have hhr := heronPoly_mod_pechK_right a b c d e
  rw [← pechKPts_def, hK, zero_mul, sub_eq_zero] at hhl hhr
  have hher_abc : heronPoly a b e = 4 * triDet A B C ^ 2 :=
    heronPoly_dist_eq_four_mul_triDet_sq A B C
  have hher_acd : heronPoly c d e = 4 * triDet A C D ^ 2 := by
    have hcd_eq := heronPoly_dist_eq_four_mul_triDet_sq C D A
    rw [dist_comm C A, triDet_cycle A C D] at hcd_eq
    exact hcd_eq
  rw [hher_abc] at hhl
  rw [hher_acd] at hhr
  have hf_elim := f_sq_mul_pechK_pechR a b c d e f
  rw [← pechRPts_def, ← pechKPts_def, hR, hK, mul_zero, zero_mul, add_zero] at hf_elim
  have hF : (a * b + c * d) * (a * c + b * d) * f ^ 2 = pechRFactorF a b c d := by
    have hsub := (mul_eq_zero.mp hf_elim).resolve_left (pow_ne_zero 2 he.ne')
    linarith
  have h_abd := heron_ABD_brah a b c d
  have h_bcd := heron_BCD_brah a b c d
  rw [← hF] at h_abd h_bcd
  have hher_abd : heronPoly a d f = 4 * triDet A B D ^ 2 := by
    have hbad := heronPoly_dist_eq_four_mul_triDet_sq B A D
    rw [dist_comm B A, dist_comm A D, triDet_swap_left] at hbad
    linarith [show (-triDet A B D) ^ 2 = triDet A B D ^ 2 by ring]
  have hher_bcd : heronPoly b c f = 4 * triDet B C D ^ 2 :=
    heronPoly_dist_eq_four_mul_triDet_sq B C D
  have h_abd' : 4 * (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * triDet A B D ^ 2 =
      ((b ^ 2 - c ^ 2) * d * a) ^ 2 * brahmaguptaFactor a b c d := by
    have h1 : (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * heronPoly a d f =
        ((b ^ 2 - c ^ 2) * d * a) ^ 2 * brahmaguptaFactor a b c d := by
      rw [heronPoly_def]
      linear_combination h_abd
    rw [hher_abd] at h1
    linear_combination h1
  have h_bcd' : 4 * (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * triDet B C D ^ 2 =
      ((a ^ 2 - d ^ 2) * c * b) ^ 2 * brahmaguptaFactor a b c d := by
    have h1 : (a * b + c * d) ^ 2 * (a * c + b * d) ^ 2 * heronPoly b c f =
        ((a ^ 2 - d ^ 2) * c * b) ^ 2 * brahmaguptaFactor a b c d := by
      rw [heronPoly_def]
      linear_combination h_bcd
    rw [hher_bcd] at h1
    linear_combination h1
  by_cases hbrah0 : brahmaguptaFactor a b c d = 0
  · left
    rw [hbrah0, mul_zero] at hhl hhr
    have hdet_abc : triDet A B C = 0 := by
      have h4 : 4 * triDet A B C ^ 2 = 0 :=
        (mul_eq_zero.mp hhl).resolve_left (pow_ne_zero 2 habcd_pos1.ne')
      have hsq : triDet A B C ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hdet_acd : triDet A C D = 0 := by
      have h4 : 4 * triDet A C D ^ 2 = 0 :=
        (mul_eq_zero.mp hhr).resolve_left (pow_ne_zero 2 habcd_pos1.ne')
      have hsq : triDet A C D ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hdet_acb : triDet A C B = 0 := by
      rw [triDet_swap_right]
      linarith [hdet_abc]
    have hcol4 := collinear4_of_ne_of_triDet_eq_zero hdist.ne_ac hdet_acb hdet_acd
    have hset : ({A, C, B, D} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C, D} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [← hset]
  · have hdet_abc_ne : triDet A B C ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, eq_comm] at hhl
      rcases mul_eq_zero.mp hhl with h1 | h2
      · exact (pow_ne_zero 2 (mul_pos ha hb).ne') h1
      · exact hbrah0 h2
    have hdet_acd_ne : triDet A C D ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, eq_comm] at hhr
      rcases mul_eq_zero.mp hhr with h1 | h2
      · exact (pow_ne_zero 2 (mul_pos hc hd).ne') h1
      · exact hbrah0 h2
    rw [isDegenerate4_iff_triDet_eq_zero] at hdeg
    rcases hdeg with h0 | h0 | h0 | h0
    · exact absurd h0 hdet_abc_ne
    · right; left
      refine ⟨(triDet_eq_zero_iff_collinear A B D).mp h0, ?_⟩
      rw [h0, zero_pow two_ne_zero, mul_zero, eq_comm] at h_abd'
      have hsq : ((b ^ 2 - c ^ 2) * d * a) ^ 2 = 0 :=
        (mul_eq_zero.mp h_abd').resolve_right hbrah0
      have hlin := sq_eq_zero_iff.mp hsq
      have hb2c2 : b ^ 2 = c ^ 2 := by
        have h1 : (b ^ 2 - c ^ 2) * (d * a) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_pos hd ha).ne')
      exact (sq_eq_sq₀ hb.le hc.le).mp hb2c2
    · right; right
      refine ⟨(triDet_eq_zero_iff_collinear B C D).mp h0, ?_⟩
      rw [h0, zero_pow two_ne_zero, mul_zero, eq_comm] at h_bcd'
      have hsq : ((a ^ 2 - d ^ 2) * c * b) ^ 2 = 0 :=
        (mul_eq_zero.mp h_bcd').resolve_right hbrah0
      have hlin := sq_eq_zero_iff.mp hsq
      have ha2d2 : a ^ 2 = d ^ 2 := by
        have h1 : (a ^ 2 - d ^ 2) * (c * b) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_pos hc hb).ne')
      exact (sq_eq_sq₀ ha.le hd.le).mp ha2d2
    · exact absurd h0 hdet_acd_ne

/-- **Remark formulas for diagonal midpoint distance**: for four pairwise distinct planar points
satisfying `pechRPts A B C D = 0`, the distance between diagonal midpoints satisfies both
`v = (1 / 2) * √((b * c + a * d) ^ 2 / e ^ 2)` and
`v = (1 / 2) * √((b * c + a * d) * (a * b + c * d) / (a * c + b * d))`. -/
theorem dist_midpoint_diagonals_of_pechR_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : pechRPts A B C D = 0) :
    dist (midpoint ℝ A C) (midpoint ℝ B D) =
      (1 / 2 : ℝ) * √((dist B C * dist C D + dist A B * dist D A) ^ 2 / dist A C ^ 2) ∧
    dist (midpoint ℝ A C) (midpoint ℝ B D) =
      (1 / 2 : ℝ) * √((dist B C * dist C D + dist A B * dist D A) *
        (dist A B * dist B C + dist C D * dist D A) /
        (dist A B * dist C D + dist B C * dist D A)) := by
  obtain ⟨ha, hb, hc, hd, he, _⟩ := pairwiseDistinct4_dist_pos hdist
  have hK := pechK_eq_zero_of_pechR_eq_zero hR
  have heul := euler_quadrilateral_law (V := EuclideanSpace ℝ (Fin 2)) A B C D
  rw [pechRPts_def, pechR_def] at hR
  have hR' : dist A C ^ 2 * (dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 -
      dist A C ^ 2 - dist B D ^ 2) =
      (dist B C * dist C D + dist A B * dist D A) ^ 2 := by linarith
  have heul' : 4 * dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2 =
      (dist B C * dist C D + dist A B * dist D A) ^ 2 / dist A C ^ 2 := by
    rw [← heul]
    field_simp [he.ne']
    linarith [hR']
  have hv1 : dist (midpoint ℝ A C) (midpoint ℝ B D) =
      (1 / 2 : ℝ) * √((dist B C * dist C D + dist A B * dist D A) ^ 2 / dist A C ^ 2) := by
    have hsq : dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2 =
        ((1 / 2 : ℝ) * √((dist B C * dist C D + dist A B * dist D A) ^ 2 / dist A C ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [heul']
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hK_eq := pechK_eq_sub (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)
  rw [← pechKPts_def, hK] at hK_eq
  have hratio : (dist B C * dist C D + dist A B * dist D A) ^ 2 / dist A C ^ 2 =
      (dist B C * dist C D + dist A B * dist D A) *
        (dist A B * dist B C + dist C D * dist D A) /
        (dist A B * dist C D + dist B C * dist D A) := by
    have hden1 : dist A C ^ 2 ≠ 0 := pow_ne_zero 2 he.ne'
    have hden2 : dist A B * dist C D + dist B C * dist D A ≠ 0 := by positivity
    field_simp [hden1, hden2]
    linarith [hK_eq]
  refine ⟨hv1, ?_⟩
  rw [hv1, hratio]

/-- Non-degenerate intended-domain witness for `pechRPts A B C D = 0`: the convex quadrilateral
`A = (0, 0), B = (1, -3), C = (10, 0), D = (8, -4)` satisfies `PairwiseDistinct4`,
`¬ IsDegenerate4`, `pechRPts A B C D = 0`, `pechPPts A B C D ≠ 0`,
`∠ C D A + ∠ C B A = π`, and `HasConvexHullQuad A B D C`. -/
theorem pechR_nondegenerate_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, -3]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[10, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[8, -4]
    PairwiseDistinct4 A B C D ∧ ¬ IsDegenerate4 A B C D ∧ pechRPts A B C D = 0 ∧
      pechPPts A B C D ≠ 0 ∧ ∠ C D A + ∠ C B A = π ∧ HasConvexHullQuad A B D C := by
  intro A B C D
  have hABC : 0 < triDet A B C := by simp [triDet_def, A, B, C]
  have hABD : 0 < triDet A B D := by simp [triDet_def, A, B, D]; norm_num
  have hBCD : triDet B C D < 0 := by simp [triDet_def, B, C, D]; norm_num
  have hACD : triDet A C D < 0 := by simp [triDet_def, A, C, D]
  have hnd : ¬ IsDegenerate4 A B C D := by
    rw [not_isDegenerate4_iff_triDet_ne_zero]
    exact ⟨hABC.ne', hABD.ne', hBCD.ne, hACD.ne⟩
  have hpd : PairwiseDistinct4 A B C D := not_isDegenerate4_pairwiseDistinct4 hnd
  have hq : HasConvexHullQuad A B D C := by
    rw [hasConvexHullQuad_iff_triDet_pos]
    refine ⟨hABD, hABC, ?_, ?_⟩
    · linarith [triDet_swap_right B C D]
    · linarith [triDet_swap_right A C D]
  have ha2 : dist A B ^ 2 = 10 := by rw [dist_sq_fin_two]; simp [A, B]; norm_num
  have hb2 : dist B C ^ 2 = 90 := by rw [dist_sq_fin_two]; simp [B, C]; norm_num
  have hc2 : dist C D ^ 2 = 20 := by rw [dist_sq_fin_two]; simp [C, D]; norm_num
  have hd2 : dist D A ^ 2 = 80 := by rw [dist_sq_fin_two]; simp [D, A]; norm_num
  have he2 : dist A C ^ 2 = 100 := by rw [dist_sq_fin_two]; simp [A, C]; norm_num
  have hf2 : dist B D ^ 2 = 50 := by rw [dist_sq_fin_two]; simp [B, D]; norm_num
  have hbc : dist B C = 3 * dist A B := by
    have hsq : dist B C ^ 2 = (3 * dist A B) ^ 2 := by rw [hb2]; linarith [ha2]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hda : dist D A = 2 * dist C D := by
    have hsq : dist D A ^ 2 = (2 * dist C D) ^ 2 := by rw [hd2]; linarith [hc2]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hcd_ab : dist A B * dist C D = 10 * √2 := by
    have hsq : (dist A B * dist C D) ^ 2 = (10 * √2) ^ 2 := by
      rw [mul_pow, ha2, hc2, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have he : dist A C = 10 := by
    have hsq : dist A C ^ 2 = 10 ^ 2 := by rw [he2]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hf : dist B D = 5 * √2 := by
    have hsq : dist B D ^ 2 = (5 * √2) ^ 2 := by
      rw [hf2, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hR : pechRPts A B C D = 0 := by
    rw [pechRPts_def, pechR_def]
    have hbcad : dist B C * dist C D + dist A B * dist D A = 50 * √2 := by
      rw [hbc, hda]
      linarith [hcd_ab]
    rw [hbcad, mul_pow, Real.sq_sqrt (by positivity), ha2, hb2, hc2, hd2, he2, hf2]
    norm_num
  have hP : pechPPts A B C D ≠ 0 := by
    rw [pechPPts_def, pechP_def]
    have hval : dist A B * dist C D + dist B C * dist D A - dist A C * dist B D = 20 * √2 := by
      rw [hbc, hda, he, hf]
      linarith [hcd_ab]
    rw [hval]
    positivity
  exact ⟨hpd, hnd, hR, hP, supplementary_angles_of_pechR_eq_zero hpd hR, hq⟩

end PechRZero

end Papers.arxiv_2302_10071
