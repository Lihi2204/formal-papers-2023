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
public import Papers.arxiv_2302_10071.CyclicQuadrilaterals
public import Papers.arxiv_2302_10071.PlanarConfiguration
public import Papers.arxiv_2302_10071.Polynomials

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tilted Kites, Reflection Equivalence, and Additional Polynomial Conditions

This module formalizes Sections 4 and 5 of Manuele Santoprete, *"Some Polynomial Conditions of
Cyclic Quadrilaterals, Tilted Kites and Other Quadrilaterals"* (`arXiv:2302.10071`), in Lean with
standard axioms:

* **Planar tilted kite identities**: specializations of the fundamental `K_T, P_T, Q_T, R_T`
  identity, the linear `S_T` syzygy, and the corrected `W_T^{corr}` identity to
  `EuclideanSpace ℝ (Fin 2)`.
* **Cases `Q_T = 0` and `P_T = 0`**: exact identification of `tiltedQTPts` and `tiltedPTPts` with
  permuted Pech Ptolemy polynomials (`-pechPPts A C B D` and `pechPPts A C D B`), yielding both
  unconditional cospherical-or-collinear and non-concavity conclusions and the sharp non-collinear
  convex cyclic quadrilateral classifications (`ACBD`/`ADBC` and `ACDB`/`ABDC`).
* **Reflection equivalence**: the unconditional planar identity
  `tiltedRTPts A B C D - tiltedPTPts A B C D * tiltedQTPts A B C D = 4 * hullM A B C D`, showing
  that reflecting `C` across the diagonal line `B D` carries `tiltedRTPts` to
  `tiltedPTPts * tiltedQTPts` while preserving `tiltedKTPts`, whence `tiltedRTPts A B C' D = 0 ↔
  tiltedPTPts A B C D * tiltedQTPts A B C D = 0`.
* **Characterization of `R_T = 0` and Erratum 2**: vanishing of `tiltedKTPts`, equality of opposite
  angles `∠ B A D = ∠ B C D`, full analysis of the boundary case `a * d - b * c = 0` (parallelogram
  or symmetric kite `C = reflection (line B D) A`, with rhombus characterization `a = c` and an
  explicit strict kite counterexample refuting the source's parallelogram-or-rhombus claim),
  unconditional nonnegativity `0 ≤ hullM A B C D` via complex numbers, and the non-degenerate and
  three-way degenerate convex-hull classifications alongside a non-degenerate tilted kite witness.
* **Symmetric and Gröbner-derived planar identities**: specializations of the Section 5
  identities for `symK1Pts`, `symR1Pts`, `groebnerKGPts`, `groebnerQGPts`, and `groebnerRGPts` to
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `tilted_identityT_fin_two`, `tilted_identity_S_fin_two`, `tilted_identity_WCorr_fin_two`.
* `tiltedQTPts_eq_neg_pechPPts`, `tiltedPTPts_eq_pechPPts`,
  `tiltedQT_eq_zero_classification`, `tiltedPT_eq_zero_classification`.
* `tiltedRTPts_sub_tiltedPT_mul_tiltedQT`, `tiltedRTPts_reflection_bd`,
  `tiltedKTPts_reflection_bd`, `tiltedRT_reflection_iff`.
* `tiltedKT_eq_zero_of_tiltedRT_eq_zero`, `equal_angles_of_tiltedKT_eq_zero`,
  `equal_angles_of_tiltedRT_eq_zero`, `tiltedRT_eq_zero_of_ad_eq_bc`,
  `tiltedRT_ad_eq_bc_kite_counterexample`, `hullM_nonneg_of_tiltedRT_eq_zero`,
  `thm_RT_eq_zero_nondegenerate`, `thm_RT_eq_zero_degenerate`, `tiltedRT_nondegenerate_witness`.
* `sym_identity1_fin_two`, `sym_identity2_fin_two`, `sym_identity_add_fin_two`,
  `sym_identity_sum_sq_fin_two`, `groebner_identity_fin_two`.

## Source correspondence

* `cyclic-reorganized.tex` (`arXiv:2302.10071`):
  - Section 4 (`\label{sec:equalangles}`, lines 568–774): planar tilted kite identities
    (lines 591–620), Cases 1–2 `Q_T = 0` and `P_T = 0` (lines 649–653), characterization of
    `R_T = 0` (`\label{thm:RT=0}`, lines 662–748), and reflection equivalence (lines 821–870).
  - Section 5 (`Finding Additional Polynomial conditions`, lines 943–988): planar `K₁, R₁` and
    Gröbner-derived `K_G, Q_G, R_G` identities.

## Formalization Notes

* **Erratum 2** (`thm:RT=0`, lines 669 and 724–727 of `cyclic-reorganized.tex`): when
  `tiltedRTPts A B C D = 0` and `a d - b c = 0`, the case `a = b` and `c = d` yields a symmetric
  kite `C = reflection (line B D) A`, which need not satisfy the parallelogram law
  `2 a² + 2 b² - e² - f² = 0` or be a rhombus (`tiltedRT_ad_eq_bc_kite_counterexample` on
  `A = (0, 12), B = (-5, 0), C = (0, -12), D = (9, 0)`). The repaired statement
  `tiltedRT_eq_zero_of_ad_eq_bc` yields a parallelogram or a symmetric kite (which is a rhombus
  iff `a = c`). See `Polynomials.lean` for **Erratum 1** concerning `W_T`.
-/

@[expose] public section

open EuclideanGeometry Set
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2302_10071

/-! ### Section 1: Planar Tilted Kite Identities -/

section PlanarTiltedIdentities

private lemma dist_sq_fin_two (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma pairwiseDistinct4_dist_pos {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) :
    0 < dist A B ∧ 0 < dist B C ∧ 0 < dist C D ∧ 0 < dist D A ∧ 0 < dist A C ∧ 0 < dist B D :=
  ⟨hdist.dist_ab_pos, hdist.dist_bc_pos, hdist.dist_cd_pos, hdist.dist_da_pos,
    hdist.dist_ac_pos, hdist.dist_bd_pos⟩

private lemma star_complex_re (z : ℂ) : (star z).re = z.re := by
  change (starRingEnd ℂ z).re = z.re
  exact Complex.conj_re z

private lemma star_complex_im (z : ℂ) : (star z).im = -z.im := by
  change (starRingEnd ℂ z).im = -z.im
  exact Complex.conj_im z

private lemma norm_planeToComplexL2_sub (X Y : EuclideanSpace ℝ (Fin 2)) :
    ‖planeToComplexL2 X - planeToComplexL2 Y‖ = dist X Y := by
  rw [← map_sub, planeToComplexL2.norm_map, dist_eq_norm]

/-- Fundamental tilted kite polynomial identity specialized to `EuclideanSpace ℝ (Fin 2)`:
`P_T * Q_T * R_T = K_T ^ 2`. -/
theorem tilted_identityT_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    tiltedPTPts A B C D * tiltedQTPts A B C D * tiltedRTPts A B C D =
      tiltedKTPts A B C D ^ 2 := by
  rw [tiltedPTPts_def, tiltedQTPts_def, tiltedRTPts_def, tiltedKTPts_def]
  have h := tilted_identityT (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  rw [hcm, mul_zero] at h
  linarith

/-- Linear syzygy among `S_T`, `K_T`, and `P_T` specialized to `EuclideanSpace ℝ (Fin 2)`:
`-f * S_T + K_T - (c * d - a * b) * P_T = 0`. -/
theorem tilted_identity_S_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    -dist B D * tiltedSTPts A B C D + tiltedKTPts A B C D -
      (dist C D * dist D A - dist A B * dist B C) * tiltedPTPts A B C D = 0 := by
  rw [tiltedSTPts_def, tiltedKTPts_def, tiltedPTPts_def]
  exact tilted_identity_S (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Corrected tilted kite identity for `tiltedWTCorrPts` in `EuclideanSpace ℝ (Fin 2)`:
`-P_T * W_T^{corr} + S_T ^ 2 = 0`. -/
theorem tilted_identity_WCorr_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    -tiltedPTPts A B C D * tiltedWTCorrPts A B C D + tiltedSTPts A B C D ^ 2 = 0 := by
  rw [tiltedPTPts_def, tiltedWTCorrPts_def, tiltedSTPts_def]
  have h := tilted_identity_WCorr (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)
    (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  linarith

end PlanarTiltedIdentities

/-! ### Section 2: Cases `Q_T = 0` and `P_T = 0` -/

section TiltedQTAndPTZero

/-- Point-evaluated identification `tiltedQTPts A B C D = -pechPPts A C B D` in any pseudometric
space. -/
theorem tiltedQTPts_eq_neg_pechPPts {P : Type*} [PseudoMetricSpace P] (A B C D : P) :
    tiltedQTPts A B C D = -pechPPts A C B D := by
  rw [tiltedQTPts_def, tiltedQT_def, pechPPts_def, pechP_def, dist_comm C B]
  ring

/-- Point-evaluated identification `tiltedPTPts A B C D = pechPPts A C D B` in any pseudometric
space. -/
theorem tiltedPTPts_eq_pechPPts {P : Type*} [PseudoMetricSpace P] (A B C D : P) :
    tiltedPTPts A B C D = pechPPts A C D B := by
  rw [tiltedPTPts_def, tiltedPT_def, pechPPts_def, pechP_def, dist_comm D B, dist_comm B A,
    dist_comm A D, dist_comm C B]
  ring

private lemma set_acbd_eq (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ({A, C, B, D} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C, D} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set_acdb_eq (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ({A, C, D, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C, D} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma pairwiseDistinct4_acbd {α : Type*} {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    PairwiseDistinct4 A C B D := by
  rw [pairwiseDistinct4_iff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

private lemma pairwiseDistinct4_acdb {α : Type*} {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    PairwiseDistinct4 A C D B := by
  rw [pairwiseDistinct4_iff] at h ⊢
  exact ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.2, h.2.2.2.1.symm, h.2.2.2.2.1.symm⟩

/-- Classification when `tiltedQTPts A B C D = 0`: unconditionally `tiltedKTPts A B C D = 0`, the
four points are cospherical or collinear, and they are not concave; when pairwise distinct and
non-collinear, they are cospherical in cyclic order `A C B D` or `A D B C`. -/
theorem tiltedQT_eq_zero_classification {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hQ : tiltedQTPts A B C D = 0) :
    (tiltedKTPts A B C D = 0 ∧
      (Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
        Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsConcave4 A B C D) ∧
    (PairwiseDistinct4 A B C D →
      ¬ Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) →
      Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (HasConvexHullQuad A C B D ∨ HasConvexHullQuad A D B C)) := by
  have hK : tiltedKTPts A B C D = 0 := by
    have hT := tilted_identityT_fin_two A B C D
    rw [hQ, mul_zero, zero_mul] at hT
    exact sq_eq_zero_iff.mp hT.symm
  have hP : pechPPts A C B D = 0 := by
    have hq := tiltedQTPts_eq_neg_pechPPts A B C D
    linarith
  have hunc := converse_ptolemy_cospherical_or_collinear hP
  rw [set_acbd_eq, ← isConcave4_swap23 A B C D] at hunc
  refine ⟨⟨hK, hunc.1, hunc.2⟩, fun hdist hncol ↦ ?_⟩
  have hncol' : ¬ Collinear ℝ ({A, C, B, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rwa [set_acbd_eq]
  have hconv := converse_ptolemy (pairwiseDistinct4_acbd hdist) hncol' hP
  rw [set_acbd_eq] at hconv
  rw [orderedSequentially4_def] at hconv
  exact ⟨hconv.1, hconv.2.2⟩

/-- Classification when `tiltedPTPts A B C D = 0`: unconditionally `tiltedKTPts A B C D = 0`, the
four points are cospherical or collinear, and they are not concave; when pairwise distinct and
non-collinear, they are cospherical in cyclic order `A C D B` or `A B D C`. -/
theorem tiltedPT_eq_zero_classification {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hP_T : tiltedPTPts A B C D = 0) :
    (tiltedKTPts A B C D = 0 ∧
      (Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
        Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ IsConcave4 A B C D) ∧
    (PairwiseDistinct4 A B C D →
      ¬ Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) →
      Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (HasConvexHullQuad A C D B ∨ HasConvexHullQuad A B D C)) := by
  have hK : tiltedKTPts A B C D = 0 := by
    have hT := tilted_identityT_fin_two A B C D
    rw [hP_T, zero_mul, zero_mul] at hT
    exact sq_eq_zero_iff.mp hT.symm
  have hP : pechPPts A C D B = 0 := by
    have hp := tiltedPTPts_eq_pechPPts A B C D
    linarith
  have hunc := converse_ptolemy_cospherical_or_collinear hP
  rw [set_acdb_eq, ← isConcave4_swap34 A C B D, ← isConcave4_swap23 A B C D] at hunc
  refine ⟨⟨hK, hunc.1, hunc.2⟩, fun hdist hncol ↦ ?_⟩
  have hncol' : ¬ Collinear ℝ ({A, C, D, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rwa [set_acdb_eq]
  have hconv := converse_ptolemy (pairwiseDistinct4_acdb hdist) hncol' hP
  rw [set_acdb_eq] at hconv
  rw [orderedSequentially4_def] at hconv
  exact ⟨hconv.1, hconv.2.2⟩

end TiltedQTAndPTZero

/-! ### Section 3: Reflection Equivalence -/

section ReflectionEquivalence

/-- Exact planar identity linking `tiltedRTPts`, `tiltedPTPts * tiltedQTPts`, and `hullM`:
`tiltedRTPts A B C D - tiltedPTPts A B C D * tiltedQTPts A B C D = 4 * hullM A B C D`. -/
theorem tiltedRTPts_sub_tiltedPT_mul_tiltedQT (A B C D : EuclideanSpace ℝ (Fin 2)) :
    tiltedRTPts A B C D - tiltedPTPts A B C D * tiltedQTPts A B C D = 4 * hullM A B C D := by
  rw [tiltedRTPts_def, tiltedPTPts_def, tiltedQTPts_def, tiltedRT_def, tiltedPT_def, tiltedQT_def,
    hullM_def, triDet_def, triDet_def]
  have halg :
      ((dist A B * dist B C - dist C D * dist D A) ^ 2 -
          dist B D ^ 2 * (dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 -
            dist A C ^ 2 - dist B D ^ 2)) -
        (dist A B * dist C D - dist B C * dist D A + dist A C * dist B D) *
          (dist A B * dist C D - dist B C * dist D A - dist A C * dist B D) =
      dist A B ^ 2 * dist B C ^ 2 + dist C D ^ 2 * dist D A ^ 2 -
        dist A B ^ 2 * dist C D ^ 2 - dist B C ^ 2 * dist D A ^ 2 -
        dist B D ^ 2 * (dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 -
          2 * dist A C ^ 2 - dist B D ^ 2) := by ring
  rw [halg, dist_sq_fin_two A B, dist_sq_fin_two B C, dist_sq_fin_two C D,
    dist_sq_fin_two D A, dist_sq_fin_two A C, dist_sq_fin_two B D]
  ring

/-- Reflecting `C` across the line through `B` and `D` transforms `tiltedRTPts` into
`tiltedPTPts * tiltedQTPts`. -/
theorem tiltedRTPts_reflection_bd (A B C D : EuclideanSpace ℝ (Fin 2)) :
    tiltedRTPts A B
      (reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) D =
      tiltedPTPts A B C D * tiltedQTPts A B C D := by
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {B, D}
  let C' : EuclideanSpace ℝ (Fin 2) := reflection L C
  have : Nonempty L := ⟨⟨B, left_mem_affineSpan_pair ℝ B D⟩⟩
  have hBC' : dist B C' = dist B C :=
    dist_reflection_eq_of_mem L (left_mem_affineSpan_pair ℝ B D) C
  have hC'D : dist C' D = dist C D := by
    rw [dist_comm C' D, dist_reflection_eq_of_mem L (right_mem_affineSpan_pair ℝ B D) C,
      dist_comm D C]
  have hdiff : tiltedRTPts A B C' D - tiltedRTPts A B C D =
      dist B D ^ 2 * (dist A C' ^ 2 - dist A C ^ 2) := by
    rw [tiltedRTPts_def, tiltedRTPts_def, tiltedRT_def, tiltedRT_def, hBC', hC'D]
    ring
  have hfour := four_mul_hullM_eq_dist_sq_mul_sub A B C D
  have hsub := tiltedRTPts_sub_tiltedPT_mul_tiltedQT A B C D
  change 4 * hullM A B C D = dist B D ^ 2 * (dist A C ^ 2 - dist A C' ^ 2) at hfour
  linarith

/-- Reflecting `C` across the line through `B` and `D` preserves `tiltedKTPts`. -/
theorem tiltedKTPts_reflection_bd (A B C D : EuclideanSpace ℝ (Fin 2)) :
    tiltedKTPts A B
      (reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) D =
      tiltedKTPts A B C D := by
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {B, D}
  have : Nonempty L := ⟨⟨B, left_mem_affineSpan_pair ℝ B D⟩⟩
  have hBC' : dist B (reflection L C) = dist B C :=
    dist_reflection_eq_of_mem L (left_mem_affineSpan_pair ℝ B D) C
  have hC'D : dist (reflection L C) D = dist C D := by
    rw [dist_comm (reflection L C) D,
      dist_reflection_eq_of_mem L (right_mem_affineSpan_pair ℝ B D) C, dist_comm D C]
  rw [tiltedKTPts_def, tiltedKTPts_def, hBC', hC'D]

/-- Reflection equivalence: `tiltedRTPts A B C' D = 0` holds iff
`tiltedPTPts A B C D * tiltedQTPts A B C D = 0`, where `C'` is the reflection of `C` across the
line `B D`. -/
theorem tiltedRT_reflection_iff (A B C D : EuclideanSpace ℝ (Fin 2)) :
    tiltedRTPts A B
      (reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) D = 0 ↔
      tiltedPTPts A B C D * tiltedQTPts A B C D = 0 := by
  rw [tiltedRTPts_reflection_bd]

end ReflectionEquivalence

/-! ### Section 4: Characterization of `R_T = 0` and Erratum 2 -/

section TiltedRTZero

/-- In `EuclideanSpace ℝ (Fin 2)`, `tiltedRTPts A B C D = 0` forces `tiltedKTPts A B C D = 0`. -/
theorem tiltedKT_eq_zero_of_tiltedRT_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hR : tiltedRTPts A B C D = 0) : tiltedKTPts A B C D = 0 := by
  have hT := tilted_identityT_fin_two A B C D
  rw [hR, mul_zero] at hT
  exact sq_eq_zero_iff.mp hT.symm

/-- For four pairwise distinct planar points satisfying `tiltedKTPts A B C D = 0`, the opposite
angles `∠ B A D` and `∠ B C D` are equal. -/
theorem equal_angles_of_tiltedKT_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hK : tiltedKTPts A B C D = 0) :
    ∠ B A D = ∠ B C D := by
  rw [tiltedKTPts_def, tiltedKT_def] at hK
  have hloc1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B A D
  have hloc2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
  rw [dist_comm B A] at hloc1
  rw [dist_comm D C] at hloc2
  simp_rw [← sq] at hloc1 hloc2
  have he1 : dist B D ^ 2 - (dist A B ^ 2 + dist D A ^ 2) =
      -2 * dist A B * dist D A * Real.cos (∠ B A D) := by linarith
  have he2 : dist B D ^ 2 - (dist B C ^ 2 + dist C D ^ 2) =
      -2 * dist B C * dist C D * Real.cos (∠ B C D) := by linarith
  have hcos_mul : -2 * (dist A B * dist B C * dist C D * dist D A) *
      (Real.cos (∠ B A D) - Real.cos (∠ B C D)) = 0 := by
    calc
      -2 * (dist A B * dist B C * dist C D * dist D A) *
          (Real.cos (∠ B A D) - Real.cos (∠ B C D))
          = (dist B C * dist C D) * (-2 * dist A B * dist D A * Real.cos (∠ B A D)) -
              (dist A B * dist D A) * (-2 * dist B C * dist C D * Real.cos (∠ B C D)) := by
            ring
      _ = (dist B C * dist C D) * (dist B D ^ 2 - (dist A B ^ 2 + dist D A ^ 2)) -
              (dist A B * dist D A) * (dist B D ^ 2 - (dist B C ^ 2 + dist C D ^ 2)) := by
            rw [he1, he2]
      _ = dist B D ^ 2 * (dist B C * dist C D - dist A B * dist D A) -
            dist B C * dist C D * (dist A B ^ 2 + dist D A ^ 2) +
            dist A B * dist D A * (dist B C ^ 2 + dist C D ^ 2) := by ring
      _ = 0 := hK
  have hne : -2 * (dist A B * dist B C * dist C D * dist D A) ≠ 0 := by
    obtain ⟨ha, hb, hc, hd, _⟩ := pairwiseDistinct4_dist_pos hdist
    positivity
  have hcos_sub : Real.cos (∠ B A D) - Real.cos (∠ B C D) = 0 :=
    (mul_eq_zero.mp hcos_mul).resolve_left hne
  have hcos_eq : Real.cos (∠ B A D) = Real.cos (∠ B C D) := sub_eq_zero.mp hcos_sub
  exact Real.injOn_cos ⟨angle_nonneg B A D, angle_le_pi B A D⟩
    ⟨angle_nonneg B C D, angle_le_pi B C D⟩ hcos_eq

/-- For four pairwise distinct planar points satisfying `tiltedRTPts A B C D = 0`, the opposite
angles `∠ B A D` and `∠ B C D` are equal. -/
theorem equal_angles_of_tiltedRT_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : tiltedRTPts A B C D = 0) :
    ∠ B A D = ∠ B C D :=
  equal_angles_of_tiltedKT_eq_zero hdist (tiltedKT_eq_zero_of_tiltedRT_eq_zero hR)

private lemma reflection_bd_eq_of_kite_dists {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hbd : B ≠ D) (hac : A ≠ C)
    (hab : dist A B = dist B C) (hcd : dist C D = dist D A) :
    C = reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) A := by
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ {B, D}
  let C' := reflection L A
  have : Nonempty L := ⟨⟨B, left_mem_affineSpan_pair ℝ B D⟩⟩
  let u := D -ᵥ B; let x := A -ᵥ B; let y := C -ᵥ B; let y' := C' -ᵥ B
  have hu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hbd.symm))
  have hxy_norm : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hab, dist_comm B C]
  have hxy_diff : ‖x - u‖ ^ 2 = ‖y - u‖ ^ 2 := by
    have hxu : x - u = A -ᵥ D := by change (A - B) - (D - B) = A - D; abel
    have hyu : y - u = C -ᵥ D := by change (C - B) - (D - B) = C - D; abel
    rw [hxu, hyu, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hcd, dist_comm D A]
  have hinner_xy : ⟪u, x⟫ = ⟪u, y⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hxy_norm] at hxy_diff
    have h1 : ⟪x, u⟫ = ⟪y, u⟫ := by linarith
    rw [real_inner_comm, h1, real_inner_comm]
  have hy'_norm : ‖y'‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub]
    have h1 : dist C' B = dist A B := by
      rw [dist_comm C' B, dist_comm A B]
      exact dist_reflection_eq_of_mem L (left_mem_affineSpan_pair ℝ B D) A
    rw [h1]
  have hy'_diff : ‖y' - u‖ ^ 2 = ‖x - u‖ ^ 2 := by
    have hyu : y' - u = C' -ᵥ D := by change (C' - B) - (D - B) = C' - D; abel
    have hxu : x - u = A -ᵥ D := by change (A - B) - (D - B) = A - D; abel
    rw [hyu, hxu, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm C' D, dist_comm A D]
    rw [dist_reflection_eq_of_mem L (right_mem_affineSpan_pair ℝ B D) A]
  have hinner_xy' : ⟪u, y'⟫ = ⟪u, x⟫ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, hy'_norm] at hy'_diff
    have h1 : ⟪y', u⟫ = ⟪x, u⟫ := by linarith
    rw [real_inner_comm, h1, real_inner_comm]
  have hgram_x := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u x x
  have hgram_y := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u y y
  rw [real_inner_self_eq_norm_sq, ← sq, ← sq] at hgram_x hgram_y
  have harea_sq : stdPlaneOrientation.areaForm u y ^ 2 = stdPlaneOrientation.areaForm u x ^ 2 := by
    rw [hinner_xy, hxy_norm] at hgram_x
    linarith
  have harea_y' : stdPlaneOrientation.areaForm u y' = -stdPlaneOrientation.areaForm u x := by
    have htr := triDet_reflection_pair B D A
    rw [triDet_eq_areaForm, triDet_eq_areaForm] at htr
    exact htr
  have hzero_vec : ∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪u, z⟫ = 0 → stdPlaneOrientation.areaForm u z = 0 → z = 0 := by
    intro z hiz haz
    have hgz := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u z z
    rw [real_inner_self_eq_norm_sq, hiz, haz, mul_zero, zero_add, eq_comm, mul_eq_zero] at hgz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hgz.resolve_left hu))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp harea_sq with hpos | hneg
  · have hw := hzero_vec (y - x) (by rw [inner_sub_right, hinner_xy, sub_self])
      (by rw [map_sub, hpos, sub_self])
    exact absurd (vsub_left_cancel (sub_eq_zero.mp hw)).symm hac
  · have hw := hzero_vec (y - y') (by rw [inner_sub_right, ← hinner_xy, hinner_xy', sub_self])
      (by rw [map_sub, hneg, harea_y', sub_self])
    exact vsub_left_cancel (sub_eq_zero.mp hw)

private lemma triDet_eq_of_midpoint_eq {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hmid : midpoint ℝ A C = midpoint ℝ B D) :
    triDet A B D = triDet A B C ∧ triDet B C D = triDet A B C ∧ triDet A C D = triDet A B C := by
  have hsum : A + C = B + D := by
    rw [← midpoint_add_self ℝ A C, ← midpoint_add_self ℝ B D, hmid]
  have hD0 : D 0 = A 0 + C 0 - B 0 := by
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hsum
    simp only [PiLp.add_apply] at hc0
    linarith
  have hD1 : D 1 = A 1 + C 1 - B 1 := by
    have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hsum
    simp only [PiLp.add_apply] at hc1
    linarith
  have h1 : triDet A B D = triDet A B C := by
    rw [triDet_def, triDet_def, hD0, hD1]; ring
  have h2 : triDet B C D = triDet A B C := by
    rw [triDet_def, triDet_def, hD0, hD1]; ring
  have h3 : triDet A C D = triDet A B C := by
    linarith [triDet_barycentric_sum A B C D, h1, h2]
  exact ⟨h1, h2, h3⟩

/-- Repaired classification for the boundary case `a * d - b * c = 0` under `tiltedRTPts = 0`:
either the quadrilateral is a parallelogram (`a = c`, `b = d`, equal diagonal midpoints, and
parallelogram law `2 a² + 2 b² - e² - f² = 0`, with `hullM = triDet A B C ^ 2 ≥ 0`), or it is a
symmetric kite (`a = b`, `c = d`, and `C` is the reflection of `A` across the line `B D`, with
`hullM = triDet A B D ^ 2 ≥ 0`, and it is a rhombus iff `a = c`). -/
theorem tiltedRT_eq_zero_of_ad_eq_bc {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : tiltedRTPts A B C D = 0)
    (hadbc : dist A B * dist D A - dist B C * dist C D = 0) :
    (dist A B = dist C D ∧ dist B C = dist D A ∧ midpoint ℝ A C = midpoint ℝ B D ∧
      2 * dist A B ^ 2 + 2 * dist B C ^ 2 - dist A C ^ 2 - dist B D ^ 2 = 0 ∧
      hullM A B C D = triDet A B C ^ 2 ∧ 0 ≤ hullM A B C D) ∨
    (dist A B = dist B C ∧ dist C D = dist D A ∧
      C = reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) A ∧
      hullM A B C D = triDet A B D ^ 2 ∧ 0 ≤ hullM A B C D ∧
      ((dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A) ↔
        dist A B = dist C D)) := by
  obtain ⟨ha, hb, hc, hd, _, hf⟩ := pairwiseDistinct4_dist_pos hdist
  have hK : tiltedKTPts A B C D = 0 := tiltedKT_eq_zero_of_tiltedRT_eq_zero hR
  let a := dist A B; let b := dist B C; let c := dist C D
  let d := dist D A; let e := dist A C; let f := dist B D
  have hbc_ad : b * c - a * d = 0 := by linarith
  have hfac := tiltedKT_bc_sub_ad_factor a b c d f
  rw [← tiltedKTPts_def, hK, hbc_ad, mul_zero, sub_zero, mul_zero, zero_mul, add_zero] at hfac
  have hprod : (a ^ 2 - c ^ 2) * (a ^ 2 - b ^ 2) = 0 := by
    have hmul : (b * c ^ 2) * ((a ^ 2 - c ^ 2) * (a ^ 2 - b ^ 2)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hb (pow_pos hc 2)).ne'
  rcases mul_eq_zero.mp hprod with hac_sq | hab_sq
  · left
    have hac : a = c := (sq_eq_sq₀ ha.le hc.le).mp (sub_eq_zero.mp hac_sq)
    have hbd : b = d := by
      have hmul : a * b = a * d := by nlinarith [hac, hbc_ad]
      exact mul_left_cancel₀ ha.ne' hmul
    rw [tiltedRTPts_def] at hR
    have hpar_mul : f ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 - e ^ 2 - f ^ 2) = 0 := by
      calc
        f ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 - e ^ 2 - f ^ 2)
            = f ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2) - (a * b - c * d) ^ 2 := by
              rw [hac, hbd]; ring
        _ = -tiltedRT a b c d e f := by rw [tiltedRT_def]; ring
        _ = 0 := by dsimp [a, b, c, d, e, f]; rw [hR, neg_zero]
    have hpar : 2 * a ^ 2 + 2 * b ^ 2 - e ^ 2 - f ^ 2 = 0 :=
      (mul_eq_zero.mp hpar_mul).resolve_left (pow_ne_zero 2 hf.ne')
    have heul := euler_quadrilateral_law (V := EuclideanSpace ℝ (Fin 2)) A B C D
    have hmid_dist : dist (midpoint ℝ A C) (midpoint ℝ B D) = 0 := by
      have h4 : 4 * dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2 = 0 := by
        change a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - e ^ 2 - f ^ 2 = _ at heul
        rw [← hac, ← hbd] at heul
        linarith
      have hsq : dist (midpoint ℝ A C) (midpoint ℝ B D) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have hmid : midpoint ℝ A C = midpoint ℝ B D := dist_eq_zero.mp hmid_dist
    obtain ⟨h1, h2, _⟩ := triDet_eq_of_midpoint_eq hmid
    have hM : hullM A B C D = triDet A B C ^ 2 := by
      rw [hullM_def, h1, h2, sq]
    exact ⟨hac, hbd, hmid, hpar, hM, by rw [hM]; positivity⟩
  · right
    have hab : a = b := (sq_eq_sq₀ ha.le hb.le).mp (sub_eq_zero.mp hab_sq)
    have hcd : c = d := by
      have hmul : b * c = b * d := by nlinarith [hab, hbc_ad]
      exact mul_left_cancel₀ hb.ne' hmul
    have href : C = reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) A :=
      reflection_bd_eq_of_kite_dists hdist.ne_bd hdist.ne_ac hab hcd
    have hdet : triDet B C D = triDet A B D := by
      have h1 := triDet_reflection_pair B D A
      rw [← href] at h1
      linarith [triDet_swap_right B C D, triDet_cycle A B D]
    have hM : hullM A B C D = triDet A B D ^ 2 := by
      rw [hullM_def, hdet, sq]
    refine ⟨hab, hcd, href, hM, by rw [hM]; positivity, ?_⟩
    constructor
    · rintro ⟨_, hbc, _⟩; exact hab.trans hbc
    · intro hac; exact ⟨hab, hab.symm.trans hac, hcd⟩

/-- **Erratum 2 witness**: the non-rhombus convex kite
`A = (0, 12), B = (-5, 0), C = (0, -12), D = (9, 0)` satisfies `PairwiseDistinct4`,
`¬ IsDegenerate4`, `HasConvexHullQuad A B C D`, `tiltedRTPts A B C D = 0`, and
`dist A B * dist D A - dist B C * dist C D = 0`, yet `midpoint ℝ A C ≠ midpoint ℝ B D`,
`2 * dist A B ^ 2 + 2 * dist B C ^ 2 - dist A C ^ 2 - dist B D ^ 2 ≠ 0`, and the kite is not a
rhombus. -/
theorem tiltedRT_ad_eq_bc_kite_counterexample :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 12]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[-5, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, -12]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[9, 0]
    PairwiseDistinct4 A B C D ∧ ¬ IsDegenerate4 A B C D ∧ HasConvexHullQuad A B C D ∧
      tiltedRTPts A B C D = 0 ∧ dist A B * dist D A - dist B C * dist C D = 0 ∧
      midpoint ℝ A C ≠ midpoint ℝ B D ∧
      2 * dist A B ^ 2 + 2 * dist B C ^ 2 - dist A C ^ 2 - dist B D ^ 2 ≠ 0 ∧
      ¬ (dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A) := by
  intro A B C D
  have hABC : 0 < triDet A B C := by simp [triDet_def, A, B, C]; norm_num
  have hABD : 0 < triDet A B D := by simp [triDet_def, A, B, D]; norm_num
  have hBCD : 0 < triDet B C D := by simp [triDet_def, B, C, D]; norm_num
  have hACD : 0 < triDet A C D := by simp [triDet_def, A, C, D]; norm_num
  have hnd : ¬ IsDegenerate4 A B C D := by
    rw [not_isDegenerate4_iff_triDet_ne_zero]
    exact ⟨hABC.ne', hABD.ne', hBCD.ne', hACD.ne'⟩
  have hpd : PairwiseDistinct4 A B C D := not_isDegenerate4_pairwiseDistinct4 hnd
  have hq : HasConvexHullQuad A B C D :=
    hasConvexHullQuad_iff_triDet_pos.mpr ⟨hABC, hABD, hBCD, hACD⟩
  have ha : dist A B = 13 := by
    have hsq : dist A B ^ 2 = 13 ^ 2 := by rw [dist_sq_fin_two]; simp [A, B]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hb : dist B C = 13 := by
    have hsq : dist B C ^ 2 = 13 ^ 2 := by rw [dist_sq_fin_two]; simp [B, C]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hc : dist C D = 15 := by
    have hsq : dist C D ^ 2 = 15 ^ 2 := by rw [dist_sq_fin_two]; simp [C, D]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hd : dist D A = 15 := by
    have hsq : dist D A ^ 2 = 15 ^ 2 := by rw [dist_sq_fin_two]; simp [D, A]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have he : dist A C = 24 := by
    have hsq : dist A C ^ 2 = 24 ^ 2 := by rw [dist_sq_fin_two]; simp [A, C]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hf : dist B D = 14 := by
    have hsq : dist B D ^ 2 = 14 ^ 2 := by rw [dist_sq_fin_two]; simp [B, D]; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hR : tiltedRTPts A B C D = 0 := by
    rw [tiltedRTPts_def, tiltedRT_def, ha, hb, hc, hd, he, hf]; norm_num
  have hadbc : dist A B * dist D A - dist B C * dist C D = 0 := by
    rw [ha, hb, hc, hd]; norm_num
  have hmid : midpoint ℝ A C ≠ midpoint ℝ B D := by
    intro hm
    have hsum : A + C = B + D := by
      rw [← midpoint_add_self ℝ A C, ← midpoint_add_self ℝ B D, hm]
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hsum
    simp only [PiLp.add_apply, A, B, C, D, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hpar : 2 * dist A B ^ 2 + 2 * dist B C ^ 2 - dist A C ^ 2 - dist B D ^ 2 ≠ 0 := by
    rw [ha, hb, he, hf]; norm_num
  have hnrh : ¬ (dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A) := by
    rintro ⟨-, hbc, -⟩
    rw [hb, hc] at hbc
    norm_num at hbc
  exact ⟨hpd, hnd, hq, hR, hadbc, hmid, hpar, hnrh⟩

/-- Unconditional nonnegativity `0 ≤ hullM A B C D` for pairwise distinct planar points
satisfying `tiltedRTPts A B C D = 0`. -/
theorem hullM_nonneg_of_tiltedRT_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : tiltedRTPts A B C D = 0) :
    0 ≤ hullM A B C D := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ha, hb, hc, hd, _, _⟩ := pairwiseDistinct4_dist_pos hdist
  have hK : tiltedKTPts A B C D = 0 := tiltedKT_eq_zero_of_tiltedRT_eq_zero hR
  let a := dist A B; let b := dist B C; let c := dist C D
  let d := dist D A; let e := dist A C; let f := dist B D
  let pA := planeToComplexL2 A; let pB := planeToComplexL2 B
  let pC := planeToComplexL2 C; let pD := planeToComplexL2 D
  let zA := (pB - pA) * star (pD - pA); let zC := (pB - pC) * star (pD - pC)
  have hzA_im : zA.im = -triDet A B D := by
    rw [triDet_def]
    simp only [zA, pA, pB, pD, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have hzC_im : zC.im = triDet B C D := by
    rw [triDet_def]
    simp only [zC, pB, pC, pD, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have hfA : f ^ 2 = a ^ 2 + d ^ 2 - 2 * zA.re := by
    change dist B D ^ 2 = dist A B ^ 2 + dist D A ^ 2 - 2 * zA.re
    rw [dist_sq_fin_two B D, dist_sq_fin_two A B, dist_sq_fin_two D A]
    simp only [zA, pA, pB, pD, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have hfC : f ^ 2 = b ^ 2 + c ^ 2 - 2 * zC.re := by
    change dist B D ^ 2 = dist B C ^ 2 + dist C D ^ 2 - 2 * zC.re
    rw [dist_sq_fin_two B D, dist_sq_fin_two B C, dist_sq_fin_two C D]
    simp only [zC, pB, pC, pD, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have hre : b * c * zA.re = a * d * zC.re := by
    rw [tiltedKTPts_def, tiltedKT_def] at hK
    have hK' : b * c * (f ^ 2 - (a ^ 2 + d ^ 2)) - a * d * (f ^ 2 - (b ^ 2 + c ^ 2)) = 0 := by
      change f ^ 2 * (b * c - a * d) - b * c * (a ^ 2 + d ^ 2) + a * d * (b ^ 2 + c ^ 2) = 0
        at hK
      linarith
    have hsub1 : f ^ 2 - (a ^ 2 + d ^ 2) = -2 * zA.re := by linarith [hfA]
    have hsub2 : f ^ 2 - (b ^ 2 + c ^ 2) = -2 * zC.re := by linarith [hfC]
    rw [hsub1, hsub2] at hK'
    linarith
  have hzA_sq : zA.re ^ 2 + zA.im ^ 2 = a ^ 2 * d ^ 2 := by
    change _ = dist A B ^ 2 * dist D A ^ 2
    rw [dist_sq_fin_two A B, dist_sq_fin_two D A]
    simp only [zA, pA, pB, pD, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have hzC_sq : zC.re ^ 2 + zC.im ^ 2 = b ^ 2 * c ^ 2 := by
    change _ = dist B C ^ 2 * dist C D ^ 2
    rw [dist_sq_fin_two B C, dist_sq_fin_two C D]
    simp only [zC, pB, pC, pD, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
    ring
  have him_sq : (b * c * zA.im) ^ 2 = (a * d * zC.im) ^ 2 := by
    linear_combination (b * c) ^ 2 * hzA_sq - (a * d) ^ 2 * hzC_sq -
      (b * c * zA.re + a * d * zC.re) * hre
  have him : b * c * zA.im = a * d * zC.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with hpos | hneg
    · exact hpos
    · exfalso
      have him_prod : 0 < (b * c * zA.im) * (a * d * zC.im) := by
        have hm : hullM A B C D = -(zA.im * zC.im) := by
          rw [hullM_def, hzA_im, hzC_im]; ring
        have hpos_m : 0 < zA.im * zC.im := by linarith
        have habcd : 0 < a * b * c * d := by positivity
        nlinarith
      nlinarith [hneg]
  have hz_eq : ((b * c : ℝ) : ℂ) * zA = ((a * d : ℝ) : ℂ) * zC := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
  let w1 := (pB - pA) * (pD - pC); let w2 := (pB - pC) * (pD - pA)
  have hstarA : star (pD - pA) * (pD - pA) = ((d ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change _ = dist D A ^ 2
      rw [dist_sq_fin_two D A]
      simp only [pA, pD, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
      ring
    · simp only [pA, pD, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        star_complex_re, star_complex_im, Complex.ofReal_im]
      ring
  have hstarC : star (pD - pC) * (pD - pC) = ((c ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · change _ = dist C D ^ 2
      rw [dist_sq_fin_two C D]
      simp only [pC, pD, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        star_complex_re, star_complex_im, planeToComplexL2_re, planeToComplexL2_im]
      ring
    · simp only [pC, pD, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        star_complex_re, star_complex_im, Complex.ofReal_im]
      ring
  have hmul : ((b * c * d ^ 2 : ℝ) : ℂ) * w1 = ((a * d * c ^ 2 : ℝ) : ℂ) * w2 := by
    calc
      ((b * c * d ^ 2 : ℝ) : ℂ) * w1
          = ((b * c : ℝ) : ℂ) * (pB - pA) * (star (pD - pA) * (pD - pA)) * (pD - pC) := by
            rw [hstarA]; dsimp [w1]; push_cast; ring
      _ = ((b * c : ℝ) : ℂ) * zA * ((pD - pA) * (pD - pC)) := by dsimp [zA]; ring
      _ = ((a * d : ℝ) : ℂ) * zC * ((pD - pA) * (pD - pC)) := by rw [hz_eq]
      _ = ((a * d : ℝ) : ℂ) * (pB - pC) * (star (pD - pC) * (pD - pC)) * (pD - pA) := by
            dsimp [zC]; ring
      _ = ((a * d * c ^ 2 : ℝ) : ℂ) * w2 := by rw [hstarC]; dsimp [w2]; push_cast; ring
  have hw_eq : ((b * d : ℝ) : ℂ) * w1 = ((a * c : ℝ) : ℂ) * w2 := by
    have hcd_ne : ((c * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hd).ne'
    apply mul_left_cancel₀ hcd_ne
    calc
      ((c * d : ℝ) : ℂ) * (((b * d : ℝ) : ℂ) * w1)
          = ((b * c * d ^ 2 : ℝ) : ℂ) * w1 := by push_cast; ring
      _ = ((a * d * c ^ 2 : ℝ) : ℂ) * w2 := hmul
      _ = ((c * d : ℝ) : ℂ) * (((a * c : ℝ) : ℂ) * w2) := by push_cast; ring
  have hw_sub : ((a * c : ℝ) : ℂ) * (w1 - w2) = ((a * c - b * d : ℝ) : ℂ) * w1 := by
    calc
      ((a * c : ℝ) : ℂ) * (w1 - w2) = ((a * c : ℝ) : ℂ) * w1 - ((a * c : ℝ) : ℂ) * w2 := by ring
      _ = ((a * c : ℝ) : ℂ) * w1 - ((b * d : ℝ) : ℂ) * w1 := by rw [hw_eq]
      _ = ((a * c - b * d : ℝ) : ℂ) * w1 := by push_cast; ring
  have hw1_norm : ‖w1‖ = a * c := by
    dsimp [w1]
    rw [norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub, dist_comm B A,
      dist_comm D C]
  have hw12_norm : ‖w1 - w2‖ = e * f := by
    have hcross : w1 - w2 = (pA - pC) * (pB - pD) := by dsimp [w1, w2]; ring
    rw [hcross, norm_mul, norm_planeToComplexL2_sub, norm_planeToComplexL2_sub]
  have hnorm := congrArg norm hw_sub
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos ha hc).le, Real.norm_eq_abs, hw12_norm, hw1_norm,
    mul_comm |a * c - b * d| (a * c)] at hnorm
  change (a * c) * (e * f) = (a * c) * |a * c - b * d| at hnorm
  have hef : e * f = |a * c - b * d| := mul_left_cancel₀ (mul_pos ha hc).ne' hnorm
  have hsq : (e * f) ^ 2 = (a * c - b * d) ^ 2 := by rw [hef, sq_abs]
  have hPQ0 : tiltedPTPts A B C D * tiltedQTPts A B C D = 0 := by
    rw [tiltedPTPts_def, tiltedQTPts_def, tiltedPT_def, tiltedQT_def]
    change (a * c - b * d + e * f) * (a * c - b * d - e * f) = 0
    linear_combination -hsq
  have hsub := tiltedRTPts_sub_tiltedPT_mul_tiltedQT A B C D
  rw [hR, hPQ0, sub_zero] at hsub
  linarith

/-- **Non-degenerate classification for `R_T = 0`**: when `PairwiseDistinct4 A B C D`,
`tiltedRTPts A B C D = 0`, and `¬ IsDegenerate4 A B C D`, the convex hull is determined by the sign
of `triDet A B C` as one of three realizations (`ADCB, ACB, CDA` when `triDet A B C < 0`, and
`ABCD, ABC, CAD` when `0 < triDet A B C`). -/
theorem thm_RT_eq_zero_nondegenerate {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : tiltedRTPts A B C D = 0)
    (hnd : ¬ IsDegenerate4 A B C D) :
    (triDet A B C < 0 →
      HasConvexHullQuad A D C B ∨ HasConvexHullTri A C B D ∨ HasConvexHullTri C D A B) ∧
    (0 < triDet A B C →
      HasConvexHullQuad A B C D ∨ HasConvexHullTri A B C D ∨ HasConvexHullTri C A D B) := by
  have hM : 0 ≤ hullM A B C D := hullM_nonneg_of_tiltedRT_eq_zero hdist hR
  rw [not_isDegenerate4_iff_triDet_ne_zero] at hnd
  obtain ⟨hABC, hABD, hBCD, hACD⟩ := hnd
  rw [hullM_def] at hM
  constructor
  · intro hABC_n
    rcases thm_hulls_table_neg hABC_n hABD hBCD hACD with
      ⟨_, _, _, hq⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ |
      ⟨_, _, _, ht⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, _, ht⟩
    · exact Or.inl hq
    · exfalso; linarith [mul_neg_of_neg_of_pos h1 h2]
    · exfalso; linarith [mul_neg_of_pos_of_neg h1 h2]
    · exact Or.inr (Or.inl ht)
    · exfalso; linarith [mul_neg_of_neg_of_pos h1 h2]
    · exfalso; linarith [mul_neg_of_pos_of_neg h1 h2]
    · exact Or.inr (Or.inr ht)
  · intro hABC_p
    rcases thm_hulls_table_pos hABC_p hABD hBCD hACD with
      ⟨_, _, _, hq⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ |
      ⟨_, _, _, ht⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, _, ht⟩
    · exact Or.inl hq
    · exfalso; linarith [mul_neg_of_pos_of_neg h1 h2]
    · exfalso; linarith [mul_neg_of_neg_of_pos h1 h2]
    · exact Or.inr (Or.inl ht)
    · exfalso; linarith [mul_neg_of_pos_of_neg h1 h2]
    · exfalso; linarith [mul_neg_of_neg_of_pos h1 h2]
    · exact Or.inr (Or.inr ht)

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

/-- **Degenerate classification for `R_T = 0`**: when `PairwiseDistinct4 A B C D`,
`tiltedRTPts A B C D = 0`, and `IsDegenerate4 A B C D`, either all four points are collinear, or
`A, B, C` are collinear with `dist C D = dist D A`, or `A, C, D` are collinear with
`dist A B = dist B C`. -/
theorem thm_RT_eq_zero_degenerate {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hdist : PairwiseDistinct4 A B C D) (hR : tiltedRTPts A B C D = 0)
    (hdeg : IsDegenerate4 A B C D) :
    Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      (Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧ dist C D = dist D A) ∨
      (Collinear ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧ dist A B = dist B C) := by
  by_cases hadbc : dist A B * dist D A - dist B C * dist C D = 0
  · rcases tiltedRT_eq_zero_of_ad_eq_bc hdist hR hadbc with
      ⟨_, _, hmid, _, _, _⟩ | ⟨hab, hcd, href, _, _, _⟩
    · left
      obtain ⟨h1, h2, h3⟩ := triDet_eq_of_midpoint_eq hmid
      have hABC : triDet A B C = 0 := by
        rw [isDegenerate4_iff_triDet_eq_zero] at hdeg
        rcases hdeg with h0 | h0 | h0 | h0 <;> linarith
      exact collinear4_of_ne_of_triDet_eq_zero hdist.ne_ab hABC (by linarith)
    · have hABD_ne : triDet A B D ≠ 0 := by
        intro h0
        have href_eq : reflection (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) A = A :=
          (reflection_pair_eq_self_iff_triDet_eq_zero hdist.ne_bd A).mpr
            (by linarith [triDet_cycle A B D])
        exact hdist.ne_ac (href.trans href_eq).symm
      have hBCD_ne : triDet B C D ≠ 0 := by
        have h1 := triDet_reflection_pair B D A
        rw [← href] at h1
        intro h0
        apply hABD_ne
        linarith [triDet_swap_right B C D, triDet_cycle A B D]
      rw [isDegenerate4_iff_triDet_eq_zero] at hdeg
      rcases hdeg with h0 | h0 | h0 | h0
      · exact Or.inr (Or.inl ⟨(triDet_eq_zero_iff_collinear A B C).mp h0, hcd⟩)
      · exact absurd h0 hABD_ne
      · exact absurd h0 hBCD_ne
      · exact Or.inr (Or.inr ⟨(triDet_eq_zero_iff_collinear A C D).mp h0, hab⟩)
  · obtain ⟨ha, hb, hc, hd, _, hf⟩ := pairwiseDistinct4_dist_pos hdist
    have hK : tiltedKTPts A B C D = 0 := tiltedKT_eq_zero_of_tiltedRT_eq_zero hR
    let a := dist A B; let b := dist B C; let c := dist C D
    let d := dist D A; let e := dist A C; let f := dist B D
    have hbc_ad_ne : b * c - a * d ≠ 0 := by
      intro h0; exact hadbc (by linarith)
    have hac_bd_ne : a * c - b * d ≠ 0 := by
      have hsub := tiltedKT_eq_sub a b c d f
      rw [← tiltedKTPts_def, hK] at hsub
      intro h0
      rw [h0, zero_mul, sub_zero] at hsub
      have hne0 : f ^ 2 * (b * c - a * d) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf.ne') hbc_ad_ne
      exact hne0 hsub.symm
    have hhl := heronPoly_mod_tiltedKT_left a b c d f
    have hhr := heronPoly_mod_tiltedKT_right a b c d f
    rw [← tiltedKTPts_def, hK, zero_mul] at hhl hhr
    have hher_abd : heronPoly a d f = 4 * triDet A B D ^ 2 := by
      have hbad := heronPoly_dist_eq_four_mul_triDet_sq B A D
      rw [dist_comm B A, dist_comm A D, triDet_swap_left] at hbad
      linarith [show (-triDet A B D) ^ 2 = triDet A B D ^ 2 by ring]
    have hher_bcd : heronPoly b c f = 4 * triDet B C D ^ 2 :=
      heronPoly_dist_eq_four_mul_triDet_sq B C D
    rw [hher_abd] at hhl
    rw [hher_bcd] at hhr
    have he_elim := e_sq_mul_tiltedKT_tiltedRT a b c d e f
    rw [← tiltedRTPts_def, ← tiltedKTPts_def, hR, hK, mul_zero, zero_mul, sub_zero] at he_elim
    have hE : (a * c - b * d) * (b * c - a * d) * e ^ 2 = tiltedRTFactorE a b c d := by
      have hsub := (mul_eq_zero.mp he_elim).resolve_left (pow_ne_zero 2 hf.ne')
      linarith
    have h_abc := heron_ABC_tiltedGamma a b c d
    have h_acd := heron_ACD_tiltedGamma a b c d
    rw [← hE] at h_abc h_acd
    have hher_abc : heronPoly a b e = 4 * triDet A B C ^ 2 :=
      heronPoly_dist_eq_four_mul_triDet_sq A B C
    have hher_acd : heronPoly c d e = 4 * triDet A C D ^ 2 := by
      have hcda := heronPoly_dist_eq_four_mul_triDet_sq C D A
      rw [dist_comm C A, ← triDet_cycle' C D A] at hcda
      exact hcda
    have h_abc' : (a * c - b * d) ^ 2 * (b * c - a * d) ^ 2 * (4 * triDet A B C ^ 2) =
        -((c ^ 2 - d ^ 2) * b * a) ^ 2 * tiltedGamma a b c d := by
      rw [← hher_abc, heronPoly_def]
      linear_combination h_abc
    have h_acd' : (a * c - b * d) ^ 2 * (b * c - a * d) ^ 2 * (4 * triDet A C D ^ 2) =
        -((a ^ 2 - b ^ 2) * d * c) ^ 2 * tiltedGamma a b c d := by
      rw [← hher_acd, heronPoly_def]
      linear_combination h_acd
    by_cases hgam0 : tiltedGamma a b c d = 0
    · left
      rw [hgam0, mul_zero] at hhl h_abc'
      have hdet_abd : triDet A B D = 0 := by
        have h4 : 4 * triDet A B D ^ 2 = 0 := by
          have hs : (b * c - a * d) ^ 2 * (4 * triDet A B D ^ 2) = 0 := by linarith
          exact (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hbc_ad_ne)
        exact sq_eq_zero_iff.mp (by linarith)
      have hdet_abc : triDet A B C = 0 := by
        have h4 : 4 * triDet A B C ^ 2 = 0 :=
          (mul_eq_zero.mp h_abc').resolve_left
            (mul_ne_zero (pow_ne_zero 2 hac_bd_ne) (pow_ne_zero 2 hbc_ad_ne))
        exact sq_eq_zero_iff.mp (by linarith)
      exact collinear4_of_ne_of_triDet_eq_zero hdist.ne_ab hdet_abc hdet_abd
    · have hdet_abd_ne : triDet A B D ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, zero_add] at hhl
        rcases mul_eq_zero.mp hhl with h1 | h2
        · exact (pow_ne_zero 2 (mul_pos ha hd).ne') h1
        · exact hgam0 h2
      have hdet_bcd_ne : triDet B C D ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, zero_add] at hhr
        rcases mul_eq_zero.mp hhr with h1 | h2
        · exact (pow_ne_zero 2 (mul_pos hb hc).ne') h1
        · exact hgam0 h2
      rw [isDegenerate4_iff_triDet_eq_zero] at hdeg
      rcases hdeg with h0 | h0 | h0 | h0
      · right; left
        refine ⟨(triDet_eq_zero_iff_collinear A B C).mp h0, ?_⟩
        rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, eq_comm, mul_eq_zero] at h_abc'
        have hsq : -((c ^ 2 - d ^ 2) * b * a) ^ 2 = 0 := h_abc'.resolve_right hgam0
        have hc2d2 : c ^ 2 = d ^ 2 := by
          have hlin := sq_eq_zero_iff.mp (neg_eq_zero.mp hsq)
          have h1 : (c ^ 2 - d ^ 2) * (b * a) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_pos hb ha).ne')
        exact (sq_eq_sq₀ hc.le hd.le).mp hc2d2
      · exact absurd h0 hdet_abd_ne
      · exact absurd h0 hdet_bcd_ne
      · right; right
        refine ⟨(triDet_eq_zero_iff_collinear A C D).mp h0, ?_⟩
        rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, eq_comm, mul_eq_zero] at h_acd'
        have hsq : -((a ^ 2 - b ^ 2) * d * c) ^ 2 = 0 := h_acd'.resolve_right hgam0
        have ha2b2 : a ^ 2 = b ^ 2 := by
          have hlin := sq_eq_zero_iff.mp (neg_eq_zero.mp hsq)
          have h1 : (a ^ 2 - b ^ 2) * (d * c) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_pos hd hc).ne')
        exact (sq_eq_sq₀ ha.le hb.le).mp ha2b2

/-- Non-degenerate intended-domain witness for `tiltedRTPts A B C D = 0`: the convex tilted kite
`A = (2, 4), B = (1, -3), C = (10, -6), D = (9, -3)` satisfies `PairwiseDistinct4`,
`¬ IsDegenerate4`, `HasConvexHullQuad A B C D`, `tiltedRTPts A B C D = 0`,
`dist A B * dist D A - dist B C * dist C D ≠ 0`, `pechPPts A B C D ≠ 0`, and
`∠ B A D = ∠ B C D`. -/
theorem tiltedRT_nondegenerate_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[2, 4]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, -3]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[10, -6]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[9, -3]
    PairwiseDistinct4 A B C D ∧ ¬ IsDegenerate4 A B C D ∧ HasConvexHullQuad A B C D ∧
      tiltedRTPts A B C D = 0 ∧ dist A B * dist D A - dist B C * dist C D ≠ 0 ∧
      pechPPts A B C D ≠ 0 ∧ ∠ B A D = ∠ B C D := by
  intro A B C D
  have hABC : 0 < triDet A B C := by simp [triDet_def, A, B, C]; norm_num
  have hABD : 0 < triDet A B D := by simp [triDet_def, A, B, D]; norm_num
  have hBCD : 0 < triDet B C D := by simp [triDet_def, B, C, D]; norm_num
  have hACD : 0 < triDet A C D := by simp [triDet_def, A, C, D]; norm_num
  have hnd : ¬ IsDegenerate4 A B C D := by
    rw [not_isDegenerate4_iff_triDet_ne_zero]
    exact ⟨hABC.ne', hABD.ne', hBCD.ne', hACD.ne'⟩
  have hpd : PairwiseDistinct4 A B C D := not_isDegenerate4_pairwiseDistinct4 hnd
  have hq : HasConvexHullQuad A B C D :=
    hasConvexHullQuad_iff_triDet_pos.mpr ⟨hABC, hABD, hBCD, hACD⟩
  have ha2 : dist A B ^ 2 = 50 := by rw [dist_sq_fin_two]; simp [A, B]; norm_num
  have hb2 : dist B C ^ 2 = 90 := by rw [dist_sq_fin_two]; simp [B, C]; norm_num
  have hc2 : dist C D ^ 2 = 10 := by rw [dist_sq_fin_two]; simp [C, D]; norm_num
  have hd2 : dist D A ^ 2 = 98 := by rw [dist_sq_fin_two]; simp [D, A]; norm_num
  have he2 : dist A C ^ 2 = 164 := by rw [dist_sq_fin_two]; simp [A, C]; norm_num
  have hf2 : dist B D ^ 2 = 64 := by rw [dist_sq_fin_two]; simp [B, D]; norm_num
  have had : dist A B * dist D A = 70 := by
    have hsq : (dist A B * dist D A) ^ 2 = 70 ^ 2 := by
      rw [mul_pow, ha2, hd2]; norm_num
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp hsq
  have hbc : dist B C * dist C D = 30 := by
    have hsq : (dist B C * dist C D) ^ 2 = 30 ^ 2 := by
      rw [mul_pow, hb2, hc2]; norm_num
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp hsq
  have habcd : dist A B * dist B C * dist C D * dist D A = 2100 := by
    have hsq : (dist A B * dist B C * dist C D * dist D A) ^ 2 = 2100 ^ 2 := by
      calc
        (dist A B * dist B C * dist C D * dist D A) ^ 2
            = dist A B ^ 2 * dist B C ^ 2 * dist C D ^ 2 * dist D A ^ 2 := by ring
        _ = 2100 ^ 2 := by rw [ha2, hb2, hc2, hd2]; norm_num
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp hsq
  have hR : tiltedRTPts A B C D = 0 := by
    rw [tiltedRTPts_def, tiltedRT_def]
    have hsub_sq : (dist A B * dist B C - dist C D * dist D A) ^ 2 = 1280 := by
      calc
        (dist A B * dist B C - dist C D * dist D A) ^ 2
            = dist A B ^ 2 * dist B C ^ 2 + dist C D ^ 2 * dist D A ^ 2 -
                2 * (dist A B * dist B C * dist C D * dist D A) := by ring
        _ = 1280 := by rw [ha2, hb2, hc2, hd2, habcd]; norm_num
    rw [hsub_sq, ha2, hb2, hc2, hd2, he2, hf2]
    norm_num
  have hadbc : dist A B * dist D A - dist B C * dist C D ≠ 0 := by
    rw [had, hbc]; norm_num
  have hP : pechPPts A B C D ≠ 0 := by
    rw [pechPPts_def, pechP_def]
    intro h0
    have heq : dist A B * dist C D + dist B C * dist D A = dist A C * dist B D := by linarith
    have hlhs : (dist A B * dist C D + dist B C * dist D A) ^ 2 = 13520 := by
      calc
        (dist A B * dist C D + dist B C * dist D A) ^ 2
            = dist A B ^ 2 * dist C D ^ 2 + dist B C ^ 2 * dist D A ^ 2 +
                2 * (dist A B * dist B C * dist C D * dist D A) := by ring
        _ = 13520 := by rw [ha2, hc2, hb2, hd2, habcd]; norm_num
    have hrhs : (dist A C * dist B D) ^ 2 = 10496 := by
      rw [mul_pow, he2, hf2]; norm_num
    have hsq := congrArg (· ^ 2) heq
    linarith
  exact ⟨hpd, hnd, hq, hR, hadbc, hP, equal_angles_of_tiltedRT_eq_zero hpd hR⟩

end TiltedRTZero

/-! ### Section 5: Symmetric and Gröbner-Derived Planar Identities -/

section AdditionalPlanarIdentities

/-- First symmetric companion identity specialized to `EuclideanSpace ℝ (Fin 2)`:
`K₁ ^ 2 - P * Q * R₁ = 0`. -/
theorem sym_identity1_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    symK1Pts A B C D ^ 2 - pechPPts A B C D * pechQPts A B C D * symR1Pts A B C D = 0 := by
  rw [symK1Pts_def, pechPPts_def, pechQPts_def, symR1Pts_def]
  have h := sym_identity1 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  rw [hcm, mul_zero, add_zero] at h
  linarith

/-- Linear syzygy for `symK1Pts` specialized to `EuclideanSpace ℝ (Fin 2)`:
`f * S + K₁ + (a * b + c * d) * P = 0`. -/
theorem sym_identity2_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    dist B D * pechSPts A B C D + symK1Pts A B C D +
      (dist A B * dist B C + dist C D * dist D A) * pechPPts A B C D = 0 := by
  rw [pechSPts_def, symK1Pts_def, pechPPts_def]
  exact sym_identity2 (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)

/-- Symmetrized linear syzygy specialized to `EuclideanSpace ℝ (Fin 2)`:
`(f - e) * S + K + K₁ + (a * b + c * d + b * c + d * a) * P = 0`. -/
theorem sym_identity_add_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    (dist B D - dist A C) * pechSPts A B C D + pechKPts A B C D + symK1Pts A B C D +
      (dist A B * dist B C + dist C D * dist D A + dist B C * dist C D +
        dist D A * dist A B) * pechPPts A B C D = 0 := by
  rw [pechSPts_def, pechKPts_def, symK1Pts_def, pechPPts_def]
  have h := sym_identity_add (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  linear_combination h

/-- Symmetrized quartic identity specialized to `EuclideanSpace ℝ (Fin 2)`:
`K ^ 2 + K₁ ^ 2 - P * Q * (R + R₁) = 0`. -/
theorem sym_identity_sum_sq_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    pechKPts A B C D ^ 2 + symK1Pts A B C D ^ 2 -
      pechPPts A B C D * pechQPts A B C D * (pechRPts A B C D + symR1Pts A B C D) = 0 := by
  rw [pechKPts_def, symK1Pts_def, pechPPts_def, pechQPts_def, pechRPts_def, symR1Pts_def]
  have h := sym_identity_sum_sq (dist A B) (dist B C) (dist C D) (dist D A) (dist A C) (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  rw [hcm, mul_zero, add_zero] at h
  linarith

/-- Gröbner-derived identity specialized to `EuclideanSpace ℝ (Fin 2)`:
`P * Q_G * R_G - K_G ^ 2 = 0`. -/
theorem groebner_identity_fin_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    pechPPts A B C D * groebnerQGPts A B C D * groebnerRGPts A B C D -
      groebnerKGPts A B C D ^ 2 = 0 := by
  rw [pechPPts_def, groebnerQGPts_def, groebnerRGPts_def, groebnerKGPts_def]
  have h := groebner_identity_ring (dist A B) (dist B C) (dist C D) (dist D A) (dist A C)
    (dist B D)
  have hcm := cayleyMengerPoly_eq_zero_of_fin_two A B C D
  rw [hcm, zero_mul, eq_comm] at h
  linarith

end AdditionalPlanarIdentities

end Papers.arxiv_2302_10071
