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


public import Papers.arxiv_2304_02745.BisectorConics

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Three-Edge Hilbert Bisectors: Projection, Lines, and Conics (`arXiv:2304.02745`)

Formalizes Observation 2 (`3edgeProjection`, `main.tex:292-307`), Lemma `3edgeLine`
(`main.tex:309-322`), and the general algebraic classification of Lemma `lem:3edgeAllConics`
(`main.tex:325-333`) of Bumpus et al., *"Analysis of Dynamic Voronoi Diagrams in the Hilbert
Metric"* (`arXiv:2304.02745`).

## Main results

- **Observation 2 (`3edgeProjection`, `main.tex:292-307`)**:
  `triangleAffineMatrix_inv_maps_vertices` and `threeEdge_projective_to_unitSimplex`.
- **Lemma `3edgeLine` (`main.tex:309-322`)**: `threeEdge_sharedFront_bisector_line`,
  `threeEdge_sharedFront_ray_mem_bisector`, and `threeEdge_sharedBehind_bisector_line`.
- **Lemma `lem:3edgeAllConics` (`main.tex:325-333`)**: `threeEdge_mixed_discr_eq`,
  `threeEdge_mixed_det_eq`, `threeEdge_mixed_isNondegenerate`, `unitSimplex_threeEdge_allConics`,
  and `threeEdge_mixed_separating_line`.
-/

public section

open scoped Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section ThreeEdgeProjection

/-- The $3 \times 3$ affine triangle matrix $T$ from Observation 2 (`main.tex:299-305`) whose
inverse sends row homogeneous points from triangle `(p, q, r)` to the unit simplex
`{(1, 0), (0, 1), (0, 0)}`. -/
def triangleAffineMatrix (p q r : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![p 0 - r 0, p 1 - r 1, 0],
      ![q 0 - r 0, q 1 - r 1, 0],
      ![r 0, r 1, 1]]

/-- Determinant of `triangleAffineMatrix p q r`. -/
theorem triangleAffineMatrix_det (p q r : EuclideanSpace ℝ (Fin 2)) :
    (triangleAffineMatrix p q r).det =
      (p 0 - r 0) * (q 1 - r 1) - (p 1 - r 1) * (q 0 - r 0) := by
  simp only [triangleAffineMatrix, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Observation 2 (`3edgeProjection`, `main.tex:292-307`, affine form)**: For any non-collinear
triangle vertices `p, q, r`, `triangleAffineMatrix p q r` is invertible and right-multiplication by
`T⁻¹` maps `affineToProj p`, `affineToProj q`, `affineToProj r` to the unit simplex vertices
`(1, 0)`, `(0, 1)`, `(0, 0)`, and maps any affine combination `a • p + b • q + (1 - a - b) • r` to
`(a, b)`. -/
theorem triangleAffineMatrix_inv_maps_vertices {p q r : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let T := triangleAffineMatrix p q r
    T.det ≠ 0 ∧
    Matrix.vecMul (affineToProj p) T⁻¹ = affineToProj (pt2 1 0) ∧
    Matrix.vecMul (affineToProj q) T⁻¹ = affineToProj (pt2 0 1) ∧
    Matrix.vecMul (affineToProj r) T⁻¹ = affineToProj (pt2 0 0) ∧
    ∀ a b : ℝ,
      Matrix.vecMul (affineToProj (a • p + b • q + (1 - a - b) • r)) T⁻¹ =
        affineToProj (pt2 a b) := by
  intro T
  have hdet : T.det ≠ 0 := by
    intro h0
    apply hnc
    rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]
    have hT := triangleAffineMatrix_det p q r
    change T.det = _ at hT
    linarith
  have hcomb : ∀ a b : ℝ,
      Matrix.vecMul (affineToProj (pt2 a b)) T =
        affineToProj (a • p + b • q + (1 - a - b) • r) := by
    intro a b
    ext i
    fin_cases i <;>
      simp [T, triangleAffineMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring
  have hinv_comb : ∀ a b : ℝ,
      Matrix.vecMul (affineToProj (a • p + b • q + (1 - a - b) • r)) T⁻¹ =
        affineToProj (pt2 a b) := by
    intro a b
    rw [← hcomb a b, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  refine ⟨hdet, ?_, ?_, ?_, hinv_comb⟩
  · simpa using hinv_comb 1 0
  · simpa using hinv_comb 0 1
  · simpa using hinv_comb 0 0

/-- **Observation 2 (`3edgeProjection`, `main.tex:292-307`, projective form)**: For any three
distinct edges `iA, iB, iD` of a convex polygon `P` (even if two of the supporting lines are
parallel), there is an invertible projective matrix `T ∈ GL₃(ℝ)` with strictly positive denominator
on all of `P.carrier`, mapping `P.strictInt` into `unitSimplexPolygon.strictInt`, sending the three
edge lines `E_A, E_B, E_D` to `y = 0`, `1 - x - y = 0`, `x = 0`, and preserving the 3-edge bisector
equation for all three shared-edge configurations (`E_B = E_C`, `E_B = E_D`, `E_A = E_C`). -/
theorem threeEdge_projective_to_unitSimplex (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iD : Fin P.numEdges} (hAB : iA ≠ iB) (hAD : iA ≠ iD) (hBD : iB ≠ iD) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.det ≠ 0 ∧
      (∀ q ∈ P.carrier, 0 < projDenom T q) ∧
      (∀ q ∈ P.strictInt, projApply T q ∈ unitSimplexPolygon.strictInt) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iA) q = 0 ↔
        lineEval (unitSimplexLines 0) (projApply T q) = 0) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iB) q = 0 ↔
        lineEval (unitSimplexLines 1) (projApply T q) = 0) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iD) q = 0 ↔
        lineEval (unitSimplexLines 2) (projApply T q) = 0) ∧
      (∀ q ∈ P.strictInt,
        (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t).eval q = 0 ↔
        (sectorBisectorCoeffs (unitSimplexLines 0) (unitSimplexLines 1) (unitSimplexLines 1)
          (unitSimplexLines 2) (projApply T s) (projApply T t)).eval (projApply T q) = 0) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![P.lines iD, P.lines iA, P.lines iA + P.lines iB + P.lines iD]
  have hT_mul : ∀ q : EuclideanSpace ℝ (Fin 2),
      T.mulVec (homog q) 0 = lineEval (P.lines iD) q ∧
      T.mulVec (homog q) 1 = lineEval (P.lines iA) q ∧
      projDenom T q =
        lineEval (P.lines iA) q + lineEval (P.lines iB) q + lineEval (P.lines iD) q := by
    intro q
    have h0 : T.mulVec (homog q) 0 = lineEval (P.lines iD) q := by
      rw [homog_eq_affineToProj, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : T.mulVec (homog q) 1 = lineEval (P.lines iA) q := by
      rw [homog_eq_affineToProj, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : projDenom T q =
        lineEval (P.lines iA) q + lineEval (P.lines iB) q + lineEval (P.lines iD) q := by
      rw [projDenom_eq, homog_eq_affineToProj, lineEval_eq, lineEval_eq, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    exact ⟨h0, h1, h2⟩
  have hT_det : T.det ≠ 0 := by
    have hdet_eq : T.det = Matrix.det ![P.lines iD, P.lines iA, P.lines iB] := by
      change T.det = (Matrix.of ![P.lines iD, P.lines iA, P.lines iB]).det
      simp only [T, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply]
      ring
    rw [hdet_eq]
    exact P.det_triple_lines_ne_zero hAD.symm hBD.symm hAB
  have hden_pos : ∀ q ∈ P.carrier, 0 < projDenom T q := by
    intro q hq
    have hq' := ConvexPolygon.mem_carrier_iff.mp hq
    obtain ⟨_, _, hd⟩ := hT_mul q
    have hge : 0 ≤ projDenom T q := by rw [hd]; linarith [hq' iA, hq' iB, hq' iD]
    rcases hge.lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      have hA0 : lineEval (P.lines iA) q = 0 := by linarith [hq' iA, hq' iB, hq' iD, hd]
      have hB0 : lineEval (P.lines iB) q = 0 := by linarith [hq' iA, hq' iB, hq' iD, hd]
      have hD0 : lineEval (P.lines iD) q = 0 := by linarith [hq' iA, hq' iB, hq' iD, hd]
      apply P.det_triple_lines_ne_zero hAB hAD hBD
      exact det_eq_zero_of_concurrent_affine
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
  have hsimp_evals : ∀ q ∈ P.carrier,
      lineEval (unitSimplexLines 0) (projApply T q) =
        lineEval (P.lines iA) q / projDenom T q ∧
      lineEval (unitSimplexLines 1) (projApply T q) =
        lineEval (P.lines iB) q / projDenom T q ∧
      lineEval (unitSimplexLines 2) (projApply T q) =
        lineEval (P.lines iD) q / projDenom T q := by
    intro q hq
    obtain ⟨h0, h1, hd⟩ := hT_mul q
    have hdne : projDenom T q ≠ 0 := (hden_pos q hq).ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [lineEval_eq, unitSimplexLines_zero]
      simp only [projApply_apply, Fin.castSucc_one, h1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [lineEval_eq, unitSimplexLines_one]
      simp only [projApply_apply, Fin.castSucc_zero, Fin.castSucc_one, h0, h1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hdne]
      linarith
    · rw [lineEval_eq, unitSimplexLines_two]
      simp only [projApply_apply, Fin.castSucc_zero, h0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  refine ⟨T, hT_det, hden_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i
    have hq' := ConvexPolygon.mem_strictInt_iff.mp hq
    obtain ⟨e0, e1, e2⟩ := hsimp_evals q (P.strictInt_subset_carrier hq)
    have hdp := hden_pos q (P.strictInt_subset_carrier hq)
    fin_cases i
    · change 0 < lineEval (unitSimplexLines 0) (projApply T q)
      rw [e0]; exact div_pos (hq' iA) hdp
    · change 0 < lineEval (unitSimplexLines 1) (projApply T q)
      rw [e1]; exact div_pos (hq' iB) hdp
    · change 0 < lineEval (unitSimplexLines 2) (projApply T q)
      rw [e2]; exact div_pos (hq' iD) hdp
  · intro q hq
    rw [(hsimp_evals q hq).1, div_eq_zero_iff]
    simp [(hden_pos q hq).ne']
  · intro q hq
    rw [(hsimp_evals q hq).2.1, div_eq_zero_iff]
    simp [(hden_pos q hq).ne']
  · intro q hq
    rw [(hsimp_evals q hq).2.2, div_eq_zero_iff]
    simp [(hden_pos q hq).ne']
  · intro q hq
    obtain ⟨s0, s1, _⟩ := hsimp_evals s (P.strictInt_subset_carrier hs)
    obtain ⟨_, t1, t2⟩ := hsimp_evals t (P.strictInt_subset_carrier ht)
    obtain ⟨q0, q1, q2⟩ := hsimp_evals q (P.strictInt_subset_carrier hq)
    have hds := (hden_pos s (P.strictInt_subset_carrier hs)).ne'
    have hdt := (hden_pos t (P.strictInt_subset_carrier ht)).ne'
    have hdq := (hden_pos q (P.strictInt_subset_carrier hq)).ne'
    have hsA : lineEval (P.lines iA) s ≠ 0 := (ConvexPolygon.mem_strictInt_iff.mp hs iA).ne'
    have htD : lineEval (P.lines iD) t ≠ 0 := (ConvexPolygon.mem_strictInt_iff.mp ht iD).ne'
    rw [sectorBisectorCoeffs_eval, sectorBisectorCoeffs_eval, bisectorK_eq, bisectorK_eq,
      s0, s1, t1, t2, q0, q1, q2]
    have hscale : (lineEval (P.lines iB) q / projDenom T q) *
          (lineEval (P.lines iB) q / projDenom T q) -
        ((lineEval (P.lines iB) s / projDenom T s) *
          (lineEval (P.lines iB) t / projDenom T t)) /
        ((lineEval (P.lines iA) s / projDenom T s) *
          (lineEval (P.lines iD) t / projDenom T t)) *
        ((lineEval (P.lines iA) q / projDenom T q) *
          (lineEval (P.lines iD) q / projDenom T q)) =
        (1 / (projDenom T q) ^ 2) *
          (lineEval (P.lines iB) q * lineEval (P.lines iB) q -
            (lineEval (P.lines iB) s * lineEval (P.lines iB) t) /
              (lineEval (P.lines iA) s * lineEval (P.lines iD) t) *
              (lineEval (P.lines iA) q * lineEval (P.lines iD) q)) := by
      field_simp [hds, hdt, hdq, hsA, htD]
    rw [hscale, mul_eq_zero]
    simp [hdq]

end ThreeEdgeProjection

section ThreeEdgeLine

/-- Helper: for any two distinct edge lines `P.lines i`, `P.lines j` and any strictly positive
scalar `k > 0`, the linear combination `P.lines j - k • P.lines i` has a nonzero normal vector
(defines a genuine affine line in $\mathbb{R}^2$, even when the two edges are parallel). -/
private lemma line_sub_pos_smul_normal_ne_zero (P : ConvexPolygon)
    {i j : Fin P.numEdges} (hij : i ≠ j) {k : ℝ} (hk : 0 < k) :
    let l : Fin 3 → ℝ := P.lines j - k • P.lines i
    l 0 ≠ 0 ∨ l 1 ≠ 0 := by
  intro l
  by_contra h0
  push Not at h0
  obtain ⟨hl0, hl1⟩ := h0
  have hconst : ∀ q : EuclideanSpace ℝ (Fin 2),
      lineEval (P.lines j) q - k * lineEval (P.lines i) q = l 2 := by
    intro q
    have h1 : lineEval l q = lineEval (P.lines j) q - k * lineEval (P.lines i) q := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← h1, lineEval_eq, hl0, hl1]
    ring
  obtain ⟨pi, hpi0, hpij⟩ := P.irredundant i
  obtain ⟨pj, hpj0, hpji⟩ := P.irredundant j
  have hci : 0 < l 2 := by
    have := hconst pi
    rw [hpi0, mul_zero, sub_zero] at this
    linarith [hpij j hij.symm]
  have hcj : l 2 < 0 := by
    have := hconst pj
    rw [hpj0, zero_sub] at this
    have hpos : 0 < k * lineEval (P.lines i) pj := mul_pos hk (hpji i hij)
    linarith
  linarith

/-- **Lemma `3edgeLine` (`main.tex:309-322`, shared edge in front)**: In a three-edge sector
`S(s, t, E_A, E_B, E_C, E_B)` with distinct non-shared edges `E_A ≠ E_C`, the Hilbert bisector is
an affine straight line `l = l_C - k • l_A` (with nonzero normal `(l 0, l 1) ≠ (0, 0)`) passing
through the projective vanishing point `P.projVanishingPoint iA iC` (and through any finite
intersection point `O` of `E_A` and `E_C`). -/
theorem threeEdge_sharedFront_bisector_line (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iC : Fin P.numEdges} (hAC : iA ≠ iC) :
    ∃ l : Fin 3 → ℝ,
      (l 0 ≠ 0 ∨ l 1 ≠ 0) ∧
      dotProduct l (P.projVanishingPoint iA iC) = 0 ∧
      (∀ O : EuclideanSpace ℝ (Fin 2),
        lineEval (P.lines iA) O = 0 → lineEval (P.lines iC) O = 0 → lineEval l O = 0) ∧
      ∀ p ∈ P.sector s t iA iB iC iB,
        p ∈ hilbertBisector P.toFullConvexBody s t ↔ lineEval l p = 0 := by
  let k : ℝ := bisectorK (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iB) s t
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hk : 0 < k := by
    rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
    exact div_pos (mul_pos (hs' iB) (ht' iC)) (mul_pos (hs' iA) (ht' iB))
  let l : Fin 3 → ℝ := P.lines iC - k • P.lines iA
  refine ⟨l, line_sub_pos_smul_normal_ne_zero P hAC hk, ?_, ?_, ?_⟩
  · simp only [l, ConvexPolygon.projVanishingPoint_eq, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, dot_cross_self, dot_self_cross, mul_zero, sub_self]
  · intro O hOA hOC
    have hl : lineEval l O = lineEval (P.lines iC) O - k * lineEval (P.lines iA) O := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hl, hOA, hOC]
    ring
  · intro p hp
    rw [sector_bisector_eq_zero_iff P hs ht hp, sectorBisectorCoeffs_eval]
    have hpB : 0 < lineEval (P.lines iB) p :=
      ConvexPolygon.mem_strictInt_iff.mp (ConvexPolygon.mem_sector_iff.mp hp).1 iB
    have hfac : lineEval (P.lines iB) p * lineEval (P.lines iC) p -
          k * (lineEval (P.lines iA) p * lineEval (P.lines iB) p) =
        lineEval (P.lines iB) p * lineEval l p := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change lineEval (P.lines iB) p * lineEval (P.lines iC) p -
        k * (lineEval (P.lines iA) p * lineEval (P.lines iB) p) = 0 ↔ _
    rw [hfac, mul_eq_zero]
    simp [hpB.ne']

/-- Geometric ray invariance from the proof of Lemma `3edgeLine` (`main.tex:319`): if `p` lies on
the bisector in `S(s, t, E_A, E_B, E_C, E_B)` and `O` is the vanishing point of `E_A` and `E_C`,
then every point `q` on the line `Op` inside the same sector also lies on the bisector. -/
theorem threeEdge_sharedFront_ray_mem_bisector (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iC : Fin P.numEdges} (hAC : iA ≠ iC)
    {O p q : EuclideanSpace ℝ (Fin 2)}
    (hOA : lineEval (P.lines iA) O = 0) (hOC : lineEval (P.lines iC) O = 0)
    (hp : p ∈ P.sector s t iA iB iC iB) (hp_bis : p ∈ hilbertBisector P.toFullConvexBody s t)
    (hq : q ∈ P.sector s t iA iB iC iB) {r : ℝ} (hqr : q = O + r • (p - O)) :
    q ∈ hilbertBisector P.toFullConvexBody s t := by
  obtain ⟨l, _, _, hO, hiff⟩ := threeEdge_sharedFront_bisector_line P hs ht hAC
  rw [hiff q hq, hqr, lineEval_ray, hO O hOA hOC, (hiff p hp).mp hp_bis]
  ring

/-- **Lemma `3edgeLine` (`main.tex:309-322`, shared edge behind)**: In a three-edge sector
`S(s, t, E_A, E_B, E_A, E_D)` with distinct non-shared edges `E_B ≠ E_D`, the Hilbert bisector is
an affine straight line `l = l_B - k • l_D` (with nonzero normal) passing through the projective
vanishing point `P.projVanishingPoint iB iD` (and through any finite intersection point `O` of
`E_B` and `E_D`). -/
theorem threeEdge_sharedBehind_bisector_line (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iD : Fin P.numEdges} (hBD : iB ≠ iD) :
    ∃ l : Fin 3 → ℝ,
      (l 0 ≠ 0 ∨ l 1 ≠ 0) ∧
      dotProduct l (P.projVanishingPoint iB iD) = 0 ∧
      (∀ O : EuclideanSpace ℝ (Fin 2),
        lineEval (P.lines iB) O = 0 → lineEval (P.lines iD) O = 0 → lineEval l O = 0) ∧
      ∀ p ∈ P.sector s t iA iB iA iD,
        p ∈ hilbertBisector P.toFullConvexBody s t ↔ lineEval l p = 0 := by
  let k : ℝ := bisectorK (P.lines iA) (P.lines iB) (P.lines iA) (P.lines iD) s t
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hk : 0 < k := by
    rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
    exact div_pos (mul_pos (hs' iB) (ht' iA)) (mul_pos (hs' iA) (ht' iD))
  let l : Fin 3 → ℝ := P.lines iB - k • P.lines iD
  refine ⟨l, line_sub_pos_smul_normal_ne_zero P hBD.symm hk, ?_, ?_, ?_⟩
  · simp only [l, ConvexPolygon.projVanishingPoint_eq, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, dot_self_cross, dot_cross_self, mul_zero, sub_self]
  · intro O hOB hOD
    have hl : lineEval l O = lineEval (P.lines iB) O - k * lineEval (P.lines iD) O := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hl, hOB, hOD]
    ring
  · intro p hp
    rw [sector_bisector_eq_zero_iff P hs ht hp, sectorBisectorCoeffs_eval]
    have hpA : 0 < lineEval (P.lines iA) p :=
      ConvexPolygon.mem_strictInt_iff.mp (ConvexPolygon.mem_sector_iff.mp hp).1 iA
    have hfac : lineEval (P.lines iB) p * lineEval (P.lines iA) p -
          k * (lineEval (P.lines iA) p * lineEval (P.lines iD) p) =
        lineEval (P.lines iA) p * lineEval l p := by
      rw [lineEval_eq, lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [l, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change lineEval (P.lines iB) p * lineEval (P.lines iA) p -
        k * (lineEval (P.lines iA) p * lineEval (P.lines iD) p) = 0 ↔ _
    rw [hfac, mul_eq_zero]
    simp [hpA.ne']

end ThreeEdgeLine

section ThreeEdgeAllConics

/-- Universal discriminant identity for a mixed three-edge sector (`E_B = E_C`):
`B^2 - 4AC = k * (k * Δ(l_A, l_D)^2 + 4 * Δ(l_B, l_A) * Δ(l_B, l_D))`. -/
theorem threeEdge_mixed_discr_eq (lA lB lD : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    let k := bisectorK lA lB lB lD s t
    (sectorBisectorCoeffs lA lB lB lD s t).discr =
      k * (k * (lineNormalDet lA lD) ^ 2 +
        4 * lineNormalDet lB lA * lineNormalDet lB lD) := by
  intro k
  rw [ConicCoeffs.discr_eq, sectorBisectorCoeffs_eq, lineNormalDet_eq, lineNormalDet_eq,
    lineNormalDet_eq]
  dsimp only
  ring

/-- Universal determinant identity for a mixed three-edge sector (`E_B = E_C`):
`det M = -(k^2 / 4) * (det ![l_A, l_B, l_D])^2`, showing non-degeneracy whenever `k ≠ 0` and
the three supporting edge lines are non-concurrent. -/
theorem threeEdge_mixed_det_eq (lA lB lD : Fin 3 → ℝ) (s t : EuclideanSpace ℝ (Fin 2)) :
    let k := bisectorK lA lB lB lD s t
    (sectorBisectorCoeffs lA lB lB lD s t).toMatrix.det =
      -(k ^ 2 / 4) * (Matrix.det ![lA, lB, lD]) ^ 2 := by
  intro k
  rw [ConicCoeffs.toMatrix_eq, sectorBisectorCoeffs_eq]
  change _ = -(k ^ 2 / 4) * ((Matrix.of ![lA, lB, lD]).det) ^ 2
  simp only [Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Every mixed three-edge bisector (`E_B = E_C`) on three distinct edges of a `ConvexPolygon`
with interior sites `s, t` is a **non-degenerate** conic. -/
theorem threeEdge_mixed_isNondegenerate (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iD : Fin P.numEdges} (hAB : iA ≠ iB) (hAD : iA ≠ iD) (hBD : iB ≠ iD) :
    (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t).IsNondegenerate
      := by
  rw [ConicCoeffs.isNondegenerate_iff, threeEdge_mixed_det_eq]
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hk : 0 < bisectorK (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t := by
    rw [bisectorK_eq]
    exact div_pos (mul_pos (hs' iB) (ht' iB)) (mul_pos (hs' iA) (ht' iD))
  have hdet := P.det_triple_lines_ne_zero hAB hAD hBD
  have h1 : -(bisectorK (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t ^ 2 / 4) ≠ 0 := by
    have : 0 < bisectorK (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t ^ 2 / 4 := by
      positivity
    linarith
  exact mul_ne_zero h1 (pow_ne_zero 2 hdet)

/-- **Lemma `lem:3edgeAllConics` (`main.tex:325-333`) in the unit simplex**: With `E_A = {y = 0}`,
`E_B = E_C = {x + y = 1}`, `E_D = {x = 0}` and interior sites `s, t` in `unitSimplexPolygon`,
the bisector equation is `x^2 + (2 - k) x y + y^2 - 2 x - 2 y + 1 = 0` with
`k = ((1 - s_x - s_y) * (1 - t_x - t_y)) / (s_y * t_x) > 0`, discriminant `k * (k - 4)`, and
non-degeneracy `det M = -k^2 / 4 ≠ 0`. Its conic type (ellipse / parabola / hyperbola) is
determined by the sign of the exact linear separator
`sep(s, t) = (1 - s_x - s_y) * (1 - t_x - t_y) - 4 * s_y * t_x` (fixing the proof typo `4 s_x t_x`
at `main.tex:332`), which is affine-linear in `t` for fixed `s` (with nonzero normal) and in `s`
for fixed `t` (with nonzero normal). -/
theorem unitSimplex_threeEdge_allConics {s t : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ unitSimplexPolygon.strictInt) (ht : t ∈ unitSimplexPolygon.strictInt) :
    let Q := sectorBisectorCoeffs (unitSimplexLines 0) (unitSimplexLines 1)
      (unitSimplexLines 1) (unitSimplexLines 2) s t
    let k := bisectorK (unitSimplexLines 0) (unitSimplexLines 1)
      (unitSimplexLines 1) (unitSimplexLines 2) s t
    let sep := (1 - s 0 - s 1) * (1 - t 0 - t 1) - 4 * s 1 * t 0
    0 < k ∧
    k = ((1 - s 0 - s 1) * (1 - t 0 - t 1)) / (s 1 * t 0) ∧
    Q = ⟨1, 2 - k, 1, -2, -2, 1⟩ ∧
    Q.discr = k * (k - 4) ∧
    Q.IsNondegenerate ∧
    (Q.IsEllipse ↔ sep < 0) ∧
    (Q.IsParabola ↔ sep = 0) ∧
    (Q.IsHyperbola ↔ 0 < sep) := by
  intro Q k sep
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hsy : 0 < s 1 := by simpa [lineEval_eq] using hs' 0
  have hs1 : 0 < 1 - s 0 - s 1 := by
    have := hs' 1; simp [lineEval_eq] at this; linarith
  have htx : 0 < t 0 := by simpa [lineEval_eq] using ht' 2
  have ht1 : 0 < 1 - t 0 - t 1 := by
    have := ht' 1; simp [lineEval_eq] at this; linarith
  have hk_eq : k = ((1 - s 0 - s 1) * (1 - t 0 - t 1)) / (s 1 * t 0) := by
    rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
    simp only [lineEval_eq, unitSimplexLines_zero, unitSimplexLines_one, unitSimplexLines_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hk_pos : 0 < k := by rw [hk_eq]; positivity
  have hQ : Q = ⟨1, 2 - k, 1, -2, -2, 1⟩ := by
    change sectorBisectorCoeffs _ _ _ _ s t = _
    rw [sectorBisectorCoeffs_eq]
    ext <;> simp [k, unitSimplexLines_zero, unitSimplexLines_one, unitSimplexLines_two] <;> ring
  have hdiscr : Q.discr = k * (k - 4) := by
    rw [hQ, ConicCoeffs.discr_eq]; ring
  have hnd : Q.IsNondegenerate :=
    threeEdge_mixed_isNondegenerate unitSimplexPolygon hs ht
      (by intro h; exact absurd (congrArg Fin.val h) (by decide))
      (by intro h; exact absurd (congrArg Fin.val h) (by decide))
      (by intro h; exact absurd (congrArg Fin.val h) (by decide))
  have hden : 0 < s 1 * t 0 := mul_pos hsy htx
  have hk_sub : k - 4 = sep / (s 1 * t 0) := by
    rw [hk_eq]
    simp only [sep]
    field_simp [hden.ne']
  refine ⟨hk_pos, hk_eq, hQ, hdiscr, hnd, ?_, ?_, ?_⟩
  · rw [ConicCoeffs.isEllipse_iff, and_iff_right hnd, hdiscr, hk_sub,
      mul_neg_iff, div_neg_iff, div_pos_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith
        · exact h1
      · linarith
    · intro hsep
      left; exact ⟨hk_pos, Or.inr ⟨hsep, hden⟩⟩
  · rw [ConicCoeffs.isParabola_iff, and_iff_right hnd, hdiscr, hk_sub,
      mul_eq_zero, div_eq_zero_iff]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact h
      · linarith
    · intro hsep; right; left; exact hsep
  · rw [ConicCoeffs.isHyperbola_iff, and_iff_right hnd, hdiscr, hk_sub,
      mul_pos_iff, div_pos_iff, div_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      · linarith
    · intro hsep
      left; exact ⟨hk_pos, Or.inl ⟨hsep, hden⟩⟩

/-- **Sharp general-polygon version of Lemma `lem:3edgeAllConics` (`main.tex:325-333`)**: For any
three distinct edges `iA, iB, iD` of a `ConvexPolygon` `P` satisfying the normal-cone condition
`Δ(l_A, l_D) ≠ 0 ∧ Δ(l_B, l_A) * Δ(l_B, l_D) < 0` (automatic for triangles), fixing
`s ∈ P.strictInt` yields a genuine affine separating line `l_sep` in `t` (with nonzero normal) such
that for all `t ∈ P.strictInt`, the mixed 3-edge bisector is an ellipse iff `lineEval l_sep t < 0`,
a parabola iff `lineEval l_sep t = 0`, and a hyperbola iff `lineEval l_sep t > 0` (and
symmetrically when `t` is fixed and `s` varies). -/
theorem threeEdge_mixed_separating_line (P : ConvexPolygon)
    {iA iB iD : Fin P.numEdges} (hAB : iA ≠ iB) (hAD : iA ≠ iD) (hBD : iB ≠ iD)
    (hnonpar : lineNormalDet (P.lines iA) (P.lines iD) ≠ 0)
    (hcone : lineNormalDet (P.lines iB) (P.lines iA) *
      lineNormalDet (P.lines iB) (P.lines iD) < 0)
    {s : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) :
    ∃ l_sep : Fin 3 → ℝ,
      (l_sep 0 ≠ 0 ∨ l_sep 1 ≠ 0) ∧
      ∀ t ∈ P.strictInt,
        let Q := sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t
        (Q.IsEllipse ↔ lineEval l_sep t < 0) ∧
        (Q.IsParabola ↔ lineEval l_sep t = 0) ∧
        (Q.IsHyperbola ↔ 0 < lineEval l_sep t) := by
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  let α : ℝ := (lineNormalDet (P.lines iA) (P.lines iD)) ^ 2
  let β : ℝ := -(4 * lineNormalDet (P.lines iB) (P.lines iA) *
    lineNormalDet (P.lines iB) (P.lines iD))
  have hα : 0 < α := sq_pos_of_ne_zero hnonpar
  have hβ : 0 < β := by dsimp only [β]; linarith
  let cB : ℝ := α * lineEval (P.lines iB) s
  let cD : ℝ := β * lineEval (P.lines iA) s
  have hcB : 0 < cB := mul_pos hα (hs' iB)
  have hcD : 0 < cD := mul_pos hβ (hs' iA)
  let l_sep : Fin 3 → ℝ := cB • P.lines iB - cD • P.lines iD
  have hnorm : l_sep 0 ≠ 0 ∨ l_sep 1 ≠ 0 := by
    have hraw := line_sub_pos_smul_normal_ne_zero P hBD.symm (div_pos hcD hcB)
    have hsmul : l_sep = cB • (P.lines iB - (cD / cB) • P.lines iD) := by
      ext r
      simp only [l_sep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hcB.ne']
    rcases hraw with h0 | h1
    · left; rw [hsmul]; exact mul_ne_zero hcB.ne' h0
    · right; rw [hsmul]; exact mul_ne_zero hcB.ne' h1
  refine ⟨l_sep, hnorm, fun t ht ↦ ?_⟩
  intro Q
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hnd : Q.IsNondegenerate := threeEdge_mixed_isNondegenerate P hs ht hAB hAD hBD
  let k := bisectorK (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t
  have hk : 0 < k := by
    rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
    exact div_pos (mul_pos (hs' iB) (ht' iB)) (mul_pos (hs' iA) (ht' iD))
  have hden : 0 < lineEval (P.lines iA) s * lineEval (P.lines iD) t := mul_pos (hs' iA) (ht' iD)
  have heval_sep : lineEval l_sep t =
      cB * lineEval (P.lines iB) t - cD * lineEval (P.lines iD) t := by
    rw [lineEval_eq, lineEval_eq, lineEval_eq]
    simp only [l_sep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiscr : Q.discr =
      k * (lineEval l_sep t / (lineEval (P.lines iA) s * lineEval (P.lines iD) t)) := by
    change (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iB) (P.lines iD) s t).discr = _
    rw [threeEdge_mixed_discr_eq, heval_sep]
    have hk_eq : k = (lineEval (P.lines iB) s * lineEval (P.lines iB) t) /
        (lineEval (P.lines iA) s * lineEval (P.lines iD) t) := bisectorK_eq _ _ _ _ s t
    change k * (k * (lineNormalDet (P.lines iA) (P.lines iD)) ^ 2 +
        4 * lineNormalDet (P.lines iB) (P.lines iA) * lineNormalDet (P.lines iB) (P.lines iD)) = _
    rw [hk_eq]
    simp only [cB, cD, α, β]
    field_simp [(hs' iA).ne', (ht' iD).ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ConicCoeffs.isEllipse_iff, and_iff_right hnd, hdiscr, mul_neg_iff, div_neg_iff, div_pos_iff]
    constructor
    · rintro (⟨_, (⟨_, h2⟩ | ⟨h1, _⟩)⟩ | ⟨h, _⟩)
      · linarith
      · exact h1
      · linarith
    · intro hlt; left; exact ⟨hk, Or.inr ⟨hlt, hden⟩⟩
  · rw [ConicCoeffs.isParabola_iff, and_iff_right hnd, hdiscr, mul_eq_zero, div_eq_zero_iff]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact h
      · linarith
    · intro h0; right; left; exact h0
  · rw [ConicCoeffs.isHyperbola_iff, and_iff_right hnd, hdiscr, mul_pos_iff, div_pos_iff,
      div_neg_iff]
    constructor
    · rintro (⟨_, (⟨h1, _⟩ | ⟨_, h2⟩)⟩ | ⟨h, _⟩)
      · exact h1
      · linarith
      · linarith
    · intro hgt; left; exact ⟨hk, Or.inl ⟨hgt, hden⟩⟩

end ThreeEdgeAllConics

end Papers.arxiv_2304_02745
