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

public import Papers.arxiv_2304_02745.PolygonHilbert

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General Hilbert Bisector Equation and Four-Edge Sector Analysis (`arXiv:2304.02745`)

Formalizes Theorem 1 (`GeneralEquation`, `main.tex:166-203`), Observation 1 (`4EdgeProjection`,
`main.tex:212-278`), and Lemma 1 (`4EdgeHyperbola`, `main.tex:282-288`) of Bumpus et al.,
*"Analysis of Dynamic Voronoi Diagrams in the Hilbert Metric"* (`arXiv:2304.02745`).

## Main results

- **Theorem 1 (`GeneralEquation`, `main.tex:166-203`)**: `sector_bisector_eq_zero_iff` proves
  that in any sector `S(s, t, E_A, E_B, E_C, E_D)`, the Hilbert bisector is given by the exact
  quadratic equation `A x^2 + B x y + C y^2 + D x + E y + F = 0` with the coefficients of
  `main.tex:194-199`, and `sector_bisector_symmetry` establishes the sector-reversal invariance
  of `main.tex:202`.
- **Observation 1 (`4EdgeProjection`, `main.tex:212-278`)**: `fourEdge_projective_to_unitSquare`
  constructs an explicit invertible projective transformation `T ∈ GL₃(ℝ)` mapping any nonempty
  open 4-edge sector's four supporting edge lines to the unit square `{x = 0, x = 1, y = 0,
  y = 1}`, preserving positivity on the entire closed polygon and preserving the sector bisector
  equation. `homographyMatrix_mulVec_iff` verifies the exact $8 \times 8$ linear system
  $M V = Q$ from `main.tex:243-274`.
- **Lemma 1 (`4EdgeHyperbola`, `main.tex:282-288`)**:
  - `fourEdge_bisector_ellipse_counterexample` refutes the general 4-edge claim as stated: in
    the strictly convex kite `kitePolygon` with general-position interior sites `s = (-2, 4)`
    and `t = (-2, 0)`, the bisector in the nonempty open 4-edge sector `S(s, t, E_A, E_B, E_C,
    E_D)` is a non-degenerate ellipse (`3 x^2 + 5 y^2 + 140 y - 300 = 0`, discriminant `-60 < 0`)
    containing a smooth open arc around `(0, 2)`.
  - `unitSquare_fourEdge_bisector_classification` and `parallelogram_fourEdge_discr_nonneg`
    prove the exact classification in the unit square and for parallelograms: discriminant
    `(1 - k)^2 ≥ 0`, giving a non-degenerate hyperbola for `k ≠ 1` and a straight line `y = x`
    (degenerate conic, not a parabola) for `k = 1`, witnessed by
    `unitSquare_fourEdge_linear_witness`.
-/

public section

open scoped Matrix
open EuclideanGeometry

namespace Papers.arxiv_2304_02745

section GeneralEquation

/-- **Theorem 1 (`GeneralEquation`, `main.tex:166-200`)**: In any sector
`S(s, t, E_A, E_B, E_C, E_D)` of a convex polygon `P`, an interior point `p ∈ S` belongs to the
Hilbert bisector of `s` and `t` if and only if it satisfies the quadratic equation
`A p_x^2 + B p_x p_y + C p_y^2 + D p_x + E p_y + F = 0` with the coefficients
`sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iD) s t`. -/
theorem sector_bisector_eq_zero_iff (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iC iD : Fin P.numEdges} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ P.sector s t iA iB iC iD) :
    p ∈ hilbertBisector P.toFullConvexBody s t ↔
      (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iD) s t).eval p =
        0 := by
  obtain ⟨hp_int, hps, hpt, hA, hB, hC, hD⟩ := ConvexPolygon.mem_sector_iff.mp hp
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hp' := ConvexPolygon.mem_strictInt_iff.mp hp_int
  have hsA : 0 < lineEval (P.lines iA) s := hs' iA
  have hsB : 0 < lineEval (P.lines iB) s := hs' iB
  have htC : 0 < lineEval (P.lines iC) t := ht' iC
  have htD : 0 < lineEval (P.lines iD) t := ht' iD
  have hpA : 0 < lineEval (P.lines iA) p := hp' iA
  have hpB : 0 < lineEval (P.lines iB) p := hp' iB
  have hpC : 0 < lineEval (P.lines iC) p := hp' iC
  have hpD : 0 < lineEval (P.lines iD) p := hp' iD
  have hds := P.hilbertDist_of_exit_edges hs hp_int hps.symm hA hB
  have hdt := P.hilbertDist_of_exit_edges ht hp_int hpt.symm hC hD
  rw [mem_hilbertBisector_iff, P.toFullConvexBody_int, and_iff_right hp_int,
    hds, hdt, sectorBisectorCoeffs_eval, bisectorK_eq]
  have hr1 : 0 < (lineEval (P.lines iA) p * lineEval (P.lines iB) s) /
      (lineEval (P.lines iA) s * lineEval (P.lines iB) p) := by positivity
  have hr2 : 0 < (lineEval (P.lines iC) p * lineEval (P.lines iD) t) /
      (lineEval (P.lines iC) t * lineEval (P.lines iD) p) := by positivity
  constructor
  · intro heq
    have hlog : Real.log ((lineEval (P.lines iA) p * lineEval (P.lines iB) s) /
          (lineEval (P.lines iA) s * lineEval (P.lines iB) p)) =
        Real.log ((lineEval (P.lines iC) p * lineEval (P.lines iD) t) /
          (lineEval (P.lines iC) t * lineEval (P.lines iD) p)) := by linarith
    have hrat := Real.log_injOn_pos hr1 hr2 hlog
    have hcross : (lineEval (P.lines iA) p * lineEval (P.lines iB) s) *
          (lineEval (P.lines iC) t * lineEval (P.lines iD) p) =
        (lineEval (P.lines iC) p * lineEval (P.lines iD) t) *
          (lineEval (P.lines iA) s * lineEval (P.lines iB) p) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hrat
    have hden : lineEval (P.lines iA) s * lineEval (P.lines iD) t ≠ 0 := by positivity
    field_simp [hden]
    linarith
  · intro heq
    have hden : lineEval (P.lines iA) s * lineEval (P.lines iD) t ≠ 0 := by positivity
    have hcross : lineEval (P.lines iB) p * lineEval (P.lines iC) p *
          (lineEval (P.lines iA) s * lineEval (P.lines iD) t) =
        lineEval (P.lines iB) s * lineEval (P.lines iC) t *
          (lineEval (P.lines iA) p * lineEval (P.lines iD) p) := by
      have heq' : lineEval (P.lines iB) p * lineEval (P.lines iC) p =
          (lineEval (P.lines iB) s * lineEval (P.lines iC) t) /
            (lineEval (P.lines iA) s * lineEval (P.lines iD) t) *
            (lineEval (P.lines iA) p * lineEval (P.lines iD) p) := sub_eq_zero.mp heq
      rw [heq']
      field_simp [hden]
    have hrat : (lineEval (P.lines iA) p * lineEval (P.lines iB) s) /
          (lineEval (P.lines iA) s * lineEval (P.lines iB) p) =
        (lineEval (P.lines iC) p * lineEval (P.lines iD) t) /
          (lineEval (P.lines iC) t * lineEval (P.lines iD) p) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith
    rw [hrat]

/-- Sector-reversal symmetry of the bisector equation (`main.tex:202`): the bisector conic in
`S(s, t, E_A, E_B, E_C, E_D)` has the exact same zero locus as in
`S(s, t, E_B, E_A, E_D, E_C)`. -/
theorem sector_bisector_symmetry {lA lB lC lD : Fin 3 → ℝ}
    {s t : EuclideanSpace ℝ (Fin 2)}
    (hsA : lineEval lA s ≠ 0) (hsB : lineEval lB s ≠ 0)
    (htC : lineEval lC t ≠ 0) (htD : lineEval lD t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (sectorBisectorCoeffs lA lB lC lD s t).eval p = 0 ↔
      (sectorBisectorCoeffs lB lA lD lC s t).eval p = 0 := by
  rw [sectorBisectorCoeffs_eval, sectorBisectorCoeffs_eval, bisectorK_eq, bisectorK_eq]
  have hd1 : lineEval lA s * lineEval lD t ≠ 0 := mul_ne_zero hsA htD
  have hd2 : lineEval lB s * lineEval lC t ≠ 0 := mul_ne_zero hsB htC
  have h1 : lineEval lB p * lineEval lC p -
        (lineEval lB s * lineEval lC t) / (lineEval lA s * lineEval lD t) *
          (lineEval lA p * lineEval lD p) = 0 ↔
      lineEval lB p * lineEval lC p * (lineEval lA s * lineEval lD t) =
        lineEval lB s * lineEval lC t * (lineEval lA p * lineEval lD p) := by
    constructor
    · intro h
      have h' := sub_eq_zero.mp h
      rw [h']; field_simp [hd1]
    · intro h
      field_simp [hd1]
      linarith
  have h2 : lineEval lA p * lineEval lD p -
        (lineEval lA s * lineEval lD t) / (lineEval lB s * lineEval lC t) *
          (lineEval lB p * lineEval lC p) = 0 ↔
      lineEval lA p * lineEval lD p * (lineEval lB s * lineEval lC t) =
        lineEval lA s * lineEval lD t * (lineEval lB p * lineEval lC p) := by
    constructor
    · intro h
      have h' := sub_eq_zero.mp h
      rw [h']; field_simp [hd2]
    · intro h
      field_simp [hd2]
      linarith
  rw [h1, h2]
  constructor <;> intro h <;> linarith

end GeneralEquation

section FourEdgeProjection

/-- The $8 \times 8$ homography linear system matrix $M$ from Observation 1 (`main.tex:245-254`)
mapping four source corners `p 0, p 1, p 2, p 3` to four target corners `q 0, q 1, q 2, q 3`. -/
def homographyMatrix (p q : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    let idx : Fin 4 := ⟨r.1 / 2, by omega⟩
    if r.1 % 2 = 0 then
      match c.1 with
      | 0 => p idx 0
      | 1 => p idx 1
      | 2 => 1
      | 6 => -(p idx 0 * q idx 0)
      | 7 => -(p idx 1 * q idx 0)
      | _ => 0
    else
      match c.1 with
      | 3 => p idx 0
      | 4 => p idx 1
      | 5 => 1
      | 6 => -(p idx 0 * q idx 1)
      | 7 => -(p idx 1 * q idx 1)
      | _ => 0

/-- The $8$-entry target vector $Q = [q_{1,x}, q_{1,y}, \dots, q_{4,x}, q_{4,y}]^\top$ from
Observation 1 (`main.tex:219`, `main.tex:243`). -/
def homographyRHS (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Fin 8 → ℝ :=
  fun r ↦
    let idx : Fin 4 := ⟨r.1 / 2, by omega⟩
    if r.1 % 2 = 0 then q idx 0 else q idx 1

/-- The $3 \times 3$ projective matrix $T$ with bottom-right entry normalized to `1`
(`main.tex:231-235`) assembled from `V = [t₁₁, t₁₂, t₁₃, t₂₁, t₂₂, t₂₃, t₃₁, t₃₂]`. -/
def homographyOfVec (V : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![V 0, V 1, V 2],
      ![V 3, V 4, V 5],
      ![V 6, V 7, 1]]

/-- Equivalence between the $8 \times 8$ linear system $M V = Q$ (`main.tex:243-254`) and the
projective point equations $T (p_i, 1)^\top = w_i (q_i, 1)^\top$ for all $i \in \mathrm{Fin}\,4$. -/
theorem homographyMatrix_mulVec_iff (p q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (V : Fin 8 → ℝ) :
    (homographyMatrix p q).mulVec V = homographyRHS q ↔
      ∀ i : Fin 4,
        (homographyOfVec V).mulVec (homog (p i)) 0 =
          projDenom (homographyOfVec V) (p i) * q i 0 ∧
        (homographyOfVec V).mulVec (homog (p i)) 1 =
          projDenom (homographyOfVec V) (p i) * q i 1 := by
  have hrow0 : ∀ i : Fin 4,
      (homographyMatrix p q).mulVec V ⟨2 * i.1, by omega⟩ =
        p i 0 * V 0 + p i 1 * V 1 + V 2 - (p i 0 * q i 0) * V 6 - (p i 1 * q i 0) * V 7 := by
    intro i
    have hdiv : (2 * i.1) / 2 = i.1 := by omega
    have hmod : (2 * i.1) % 2 = 0 := by omega
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, homographyMatrix, Matrix.of_apply,
      hmod, ↓reduceIte, hdiv, Fin.eta]
    norm_num
    ring
  have hrow1 : ∀ i : Fin 4,
      (homographyMatrix p q).mulVec V ⟨2 * i.1 + 1, by omega⟩ =
        p i 0 * V 3 + p i 1 * V 4 + V 5 - (p i 0 * q i 1) * V 6 - (p i 1 * q i 1) * V 7 := by
    intro i
    have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
    have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, homographyMatrix, Matrix.of_apply,
      hmod, ↓reduceIte, hdiv, Fin.eta]
    norm_num
    ring
  have hproj : ∀ i : Fin 4,
      (homographyOfVec V).mulVec (homog (p i)) 0 = V 0 * p i 0 + V 1 * p i 1 + V 2 ∧
      (homographyOfVec V).mulVec (homog (p i)) 1 = V 3 * p i 0 + V 4 * p i 1 + V 5 ∧
      projDenom (homographyOfVec V) (p i) = V 6 * p i 0 + V 7 * p i 1 + 1 := by
    intro i
    rw [projDenom_eq, homog_eq_affineToProj]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [homographyOfVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  constructor
  · intro heq i
    have h0 := congrFun heq ⟨2 * i.1, by omega⟩
    have h1 := congrFun heq ⟨2 * i.1 + 1, by omega⟩
    rw [hrow0 i] at h0
    rw [hrow1 i] at h1
    have hrhs0 : homographyRHS q ⟨2 * i.1, by omega⟩ = q i 0 := by
      simp [homographyRHS, show (2 * i.1) % 2 = 0 by omega, show (2 * i.1) / 2 = i.1 by omega]
    have hrhs1 : homographyRHS q ⟨2 * i.1 + 1, by omega⟩ = q i 1 := by
      simp [homographyRHS, show (2 * i.1 + 1) / 2 = i.1 by omega]
    rw [hrhs0] at h0
    rw [hrhs1] at h1
    obtain ⟨hp0, hp1, hpd⟩ := hproj i
    rw [hp0, hp1, hpd]
    constructor <;> linarith
  · intro hall
    ext r
    have hidx : r = ⟨2 * (r.1 / 2), by omega⟩ ∨ r = ⟨2 * (r.1 / 2) + 1, by omega⟩ := by
      by_cases hpar : r.1 % 2 = 0
      · left; exact Fin.ext (show r.1 = 2 * (r.1 / 2) by omega)
      · right; exact Fin.ext (show r.1 = 2 * (r.1 / 2) + 1 by omega)
    let i : Fin 4 := ⟨r.1 / 2, by omega⟩
    obtain ⟨h0, h1⟩ := hall i
    obtain ⟨hp0, hp1, hpd⟩ := hproj i
    rw [hp0, hpd] at h0
    rw [hp1, hpd] at h1
    rcases hidx with hr | hr
    · rw [hr]
      change (homographyMatrix p q).mulVec V ⟨2 * i.1, by omega⟩ =
        homographyRHS q ⟨2 * i.1, by omega⟩
      rw [hrow0 i]
      have hrhs0 : homographyRHS q ⟨2 * i.1, by omega⟩ = q i 0 := by
        simp [homographyRHS, show (2 * i.1) % 2 = 0 by omega, show (2 * i.1) / 2 = i.1 by omega]
      rw [hrhs0]
      linarith
    · rw [hr]
      change (homographyMatrix p q).mulVec V ⟨2 * i.1 + 1, by omega⟩ =
        homographyRHS q ⟨2 * i.1 + 1, by omega⟩
      rw [hrow1 i]
      have hrhs1 : homographyRHS q ⟨2 * i.1 + 1, by omega⟩ = q i 1 := by
        simp [homographyRHS, show (2 * i.1 + 1) / 2 = i.1 by omega]
      rw [hrhs1]
      linarith

/-- Helper: in any nonempty open 4-edge sector with pairwise distinct edges `iA, iB, iC, iD`,
there exist strictly positive weights `α, β, γ, δ > 0` such that
`α • lA + β • lB = γ • lC + δ • lD`. -/
private lemma fourEdge_positive_relation (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iC iD : Fin P.numEdges}
    (hAB : iA ≠ iB) (hAC : iA ≠ iC) (hAD : iA ≠ iD)
    (hBC : iB ≠ iC) (hBD : iB ≠ iD) (hCD : iC ≠ iD)
    (hne : (P.openSector s t iA iB iC iD).Nonempty) :
    ∃ α β γ δ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      α • P.lines iA + β • P.lines iB = γ • P.lines iC + δ • P.lines iD := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![P.lines iA, P.lines iB, P.lines iC])ᵀ
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact P.det_triple_lines_ne_zero hAB hAC hBC
  let c : Fin 3 → ℝ := M⁻¹.mulVec (-(P.lines iD))
  have hrel : c 0 • P.lines iA + c 1 • P.lines iB + c 2 • P.lines iC + P.lines iD = 0 := by
    have hmul : M.mulVec c = -(P.lines iD) := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet),
        Matrix.one_mulVec]
    ext k
    have hk := congrFun hmul k
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply] at hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  have heval : ∀ q : EuclideanSpace ℝ (Fin 2),
      c 0 * lineEval (P.lines iA) q + c 1 * lineEval (P.lines iB) q +
        c 2 * lineEval (P.lines iC) q + lineEval (P.lines iD) q = 0 := by
    intro q
    have h0 := congrArg (fun l ↦ lineEval l q) hrel
    rw [lineEval_add, lineEval_add, lineEval_add, lineEval_smul, lineEval_smul, lineEval_smul,
      lineEval_zero] at h0
    exact h0
  have hc0 : c 0 ≠ 0 := by
    intro h0
    apply P.det_triple_lines_ne_zero hBC hBD hCD
    have hlin : (Matrix.of ![P.lines iB, P.lines iC, P.lines iD])ᵀ.mulVec ![c 1, c 2, 1] = 0 := by
      ext k
      have hk := congrFun hrel k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, zero_mul,
        zero_add] at hk
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      linarith
    change (Matrix.of ![P.lines iB, P.lines iC, P.lines iD]).det = 0
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨![c 1, c 2, 1], by
      intro hz; have := congrFun hz 2; simp at this, hlin⟩
  have hc1 : c 1 ≠ 0 := by
    intro h1
    apply P.det_triple_lines_ne_zero hAC hAD hCD
    have hlin : (Matrix.of ![P.lines iA, P.lines iC, P.lines iD])ᵀ.mulVec ![c 0, c 2, 1] = 0 := by
      ext k
      have hk := congrFun hrel k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1, zero_mul,
        add_zero] at hk
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      linarith
    change (Matrix.of ![P.lines iA, P.lines iC, P.lines iD]).det = 0
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨![c 0, c 2, 1], by
      intro hz; have := congrFun hz 2; simp at this, hlin⟩
  have hc2 : c 2 ≠ 0 := by
    intro h2
    apply P.det_triple_lines_ne_zero hAB hAD hBD
    have hlin : (Matrix.of ![P.lines iA, P.lines iB, P.lines iD])ᵀ.mulVec ![c 0, c 1, 1] = 0 := by
      ext k
      have hk := congrFun hrel k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, zero_mul,
        add_zero] at hk
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      linarith
    change (Matrix.of ![P.lines iA, P.lines iB, P.lines iD]).det = 0
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨![c 0, c 1, 1], by
      intro hz; have := congrFun hz 2; simp at this, hlin⟩
  obtain ⟨p, hp_mem⟩ := hne
  obtain ⟨hp_int, hps, hpt, hA_mem, hB_mem, hC_mem, hD_mem⟩ :=
    ConvexPolygon.mem_openSector_iff.mp hp_mem
  have hA := ConvexPolygon.mem_openEdge_iff.mp hA_mem
  have hB := ConvexPolygon.mem_openEdge_iff.mp hB_mem
  have hC := ConvexPolygon.mem_openEdge_iff.mp hC_mem
  have hD := ConvexPolygon.mem_openEdge_iff.mp hD_mem
  have hs_int' : s ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have ht_int' : t ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  have hp_int' : p ∈ P.toFullConvexBody.int := by rwa [P.toFullConvexBody_int]
  let a := rayExitPoint P.toFullConvexBody p s
  let b := rayExitPoint P.toFullConvexBody s p
  let qc := rayExitPoint P.toFullConvexBody p t
  let qd := rayExitPoint P.toFullConvexBody t p
  have hp_ab : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ p = (1 - θ) • a + θ • b := by
    set ra := rayExitTime P.toFullConvexBody p s
    set rb := rayExitTime P.toFullConvexBody s p
    have hra : 1 < ra := one_lt_rayExitTime P.toFullConvexBody hs_int' hps
    have hrb : 1 < rb := one_lt_rayExitTime P.toFullConvexBody hp_int' hps.symm
    let θ : ℝ := ra / (ra + rb - 1)
    refine ⟨θ, div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    have ha_eq : a = p + ra • (s - p) := rayExitPoint_eq_add_smul P.toFullConvexBody p s
    have hb_eq : b = s + rb • (p - s) := rayExitPoint_eq_add_smul P.toFullConvexBody s p
    have hden : ra + rb - 1 ≠ 0 := by linarith
    ext k
    simp only [ha_eq, hb_eq, θ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hden]
    ring
  have hp_cd : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ p = (1 - θ) • qc + θ • qd := by
    set rc := rayExitTime P.toFullConvexBody p t
    set rd := rayExitTime P.toFullConvexBody t p
    have hrc : 1 < rc := one_lt_rayExitTime P.toFullConvexBody ht_int' hpt
    have hrd : 1 < rd := one_lt_rayExitTime P.toFullConvexBody hp_int' hpt.symm
    let θ : ℝ := rc / (rc + rd - 1)
    refine ⟨θ, div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    have hc_eq : qc = p + rc • (t - p) := rayExitPoint_eq_add_smul P.toFullConvexBody p t
    have hd_eq : qd = t + rd • (p - t) := rayExitPoint_eq_add_smul P.toFullConvexBody t p
    have hden : rc + rd - 1 ≠ 0 := by linarith
    ext k
    simp only [hc_eq, hd_eq, θ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hden]
    ring
  obtain ⟨θ₁, hθ₁0, hθ₁1, hp1⟩ := hp_ab
  obtain ⟨θ₂, hθ₂0, hθ₂1, hp2⟩ := hp_cd
  have haA : lineEval (P.lines iA) a = 0 := hA.1
  have haB : 0 < lineEval (P.lines iB) a := hA.2 iB hAB.symm
  have haC : 0 < lineEval (P.lines iC) a := hA.2 iC hAC.symm
  have haD : 0 < lineEval (P.lines iD) a := hA.2 iD hAD.symm
  have hbA : 0 < lineEval (P.lines iA) b := hB.2 iA hAB
  have hbB : lineEval (P.lines iB) b = 0 := hB.1
  have hbC : 0 < lineEval (P.lines iC) b := hB.2 iC hBC.symm
  have hbD : 0 < lineEval (P.lines iD) b := hB.2 iD hBD.symm
  have hcA : 0 < lineEval (P.lines iA) qc := hC.2 iA hAC
  have hcB : 0 < lineEval (P.lines iB) qc := hC.2 iB hBC
  have hcC : lineEval (P.lines iC) qc = 0 := hC.1
  have hcD : 0 < lineEval (P.lines iD) qc := hC.2 iD hCD.symm
  have hdA : 0 < lineEval (P.lines iA) qd := hD.2 iA hAD
  have hdB : 0 < lineEval (P.lines iB) qd := hD.2 iB hBD
  have hdC : 0 < lineEval (P.lines iC) qd := hD.2 iC hCD
  have hdD : lineEval (P.lines iD) qd = 0 := hD.1
  have hev_a := heval a; rw [haA, mul_zero, zero_add] at hev_a
  have hev_b := heval b; rw [hbB, mul_zero, add_zero] at hev_b
  have hev_c := heval qc; rw [hcC, mul_zero, add_zero] at hev_c
  have hev_d := heval qd; rw [hdD, add_zero] at hev_d
  have hev_p := heval p
  have hp_pos := ConvexPolygon.mem_strictInt_iff.mp hp_int
  have hpA : 0 < lineEval (P.lines iA) p := hp_pos iA
  have hpB : 0 < lineEval (P.lines iB) p := hp_pos iB
  have hpC : 0 < lineEval (P.lines iC) p := hp_pos iC
  have hpD : 0 < lineEval (P.lines iD) p := hp_pos iD
  rcases lt_or_gt_of_ne hc0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hc1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hc2 with h2 | h2
  · exfalso; nlinarith only [hev_d, h0, h1, h2, hdA, hdB, hdC]
  · refine ⟨-c 0, -c 1, c 2, 1, by linarith, by linarith, h2, one_pos, ?_⟩
    ext k
    have hk := congrFun hrel k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith
  · exfalso
    let ldiff : Fin 3 → ℝ := (-c 0) • P.lines iA - P.lines iD
    have hL_eq : ∀ q, lineEval ldiff q =
        (-c 0) * lineEval (P.lines iA) q - lineEval (P.lines iD) q := fun q ↦ by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [ldiff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hLa : lineEval ldiff a < 0 := by rw [hL_eq, haA]; linarith only [haD]
    have hLb : lineEval ldiff b < 0 := by rw [hL_eq]; nlinarith only [hev_b, h2, hbC]
    have hLc : 0 < lineEval ldiff qc := by rw [hL_eq]; nlinarith only [hev_c, h1, hcB]
    have hLd : 0 < lineEval ldiff qd := by rw [hL_eq, hdD]; nlinarith only [h0, hdA]
    have hLp1 : lineEval ldiff p < 0 := by
      rw [hp1, lineEval_affine_combo]; nlinarith only [hθ₁0, hθ₁1, hLa, hLb]
    have hLp2 : 0 < lineEval ldiff p := by
      rw [hp2, lineEval_affine_combo]; nlinarith only [hθ₂0, hθ₂1, hLc, hLd]
    linarith
  · exfalso; nlinarith only [hev_a, h1, h2, haB, haC, haD]
  · exfalso
    let ldiff : Fin 3 → ℝ := (-c 1) • P.lines iB - P.lines iD
    have hL_eq : ∀ q, lineEval ldiff q =
        (-c 1) * lineEval (P.lines iB) q - lineEval (P.lines iD) q := fun q ↦ by
      rw [lineEval_eq, lineEval_eq, lineEval_eq]
      simp only [ldiff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hLa : lineEval ldiff a < 0 := by rw [hL_eq]; nlinarith only [hev_a, h2, haC]
    have hLb : lineEval ldiff b < 0 := by rw [hL_eq, hbB]; linarith only [hbD]
    have hLc : 0 < lineEval ldiff qc := by rw [hL_eq]; nlinarith only [hev_c, h0, hcA]
    have hLd : 0 < lineEval ldiff qd := by rw [hL_eq, hdD]; nlinarith only [h1, hdB]
    have hLp1 : lineEval ldiff p < 0 := by
      rw [hp1, lineEval_affine_combo]; nlinarith only [hθ₁0, hθ₁1, hLa, hLb]
    have hLp2 : 0 < lineEval ldiff p := by
      rw [hp2, lineEval_affine_combo]; nlinarith only [hθ₂0, hθ₂1, hLc, hLd]
    linarith
  · exfalso; nlinarith only [hev_b, h0, h2, hbA, hbC, hbD]
  · exfalso; nlinarith only [hev_c, h0, h1, hcA, hcB, hcD]
  · exfalso; nlinarith only [hev_p, h0, h1, h2, hpA, hpB, hpC, hpD]

/-- **Observation 1 (`4EdgeProjection`, `main.tex:212-278`)**: For any nonempty open 4-edge sector
`S(s, t, E_A, E_B, E_C, E_D)` with four distinct edges, there exists an invertible projective
transformation `T : Matrix (Fin 3) (Fin 3) ℝ` (`T.det ≠ 0`) whose denominator is strictly
positive throughout the entire closed polygon `P.carrier`, mapping `P.strictInt` into the open
unit square `(0, 1)^2`, sending the four edge lines `E_A, E_B, E_C, E_D` to
`x = 0, x = 1, y = 0, y = 1`, and transforming the sector bisector equation directly into the
unit-square bisector equation. -/
theorem fourEdge_projective_to_unitSquare (P : ConvexPolygon)
    {s t : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ P.strictInt) (ht : t ∈ P.strictInt)
    {iA iB iC iD : Fin P.numEdges}
    (hAB : iA ≠ iB) (hAC : iA ≠ iC) (hAD : iA ≠ iD)
    (hBC : iB ≠ iC) (hBD : iB ≠ iD) (hCD : iC ≠ iD)
    (hne : (P.openSector s t iA iB iC iD).Nonempty) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.det ≠ 0 ∧
      (∀ q ∈ P.carrier, 0 < projDenom T q) ∧
      (∀ q ∈ P.strictInt, projApply T q ∈ unitSquarePolygon.strictInt) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iA) q = 0 ↔
        lineEval (unitSquareLines 0) (projApply T q) = 0) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iB) q = 0 ↔
        lineEval (unitSquareLines 1) (projApply T q) = 0) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iC) q = 0 ↔
        lineEval (unitSquareLines 2) (projApply T q) = 0) ∧
      (∀ q ∈ P.carrier, lineEval (P.lines iD) q = 0 ↔
        lineEval (unitSquareLines 3) (projApply T q) = 0) ∧
      (∀ q ∈ P.strictInt,
        (sectorBisectorCoeffs (P.lines iA) (P.lines iB) (P.lines iC) (P.lines iD) s t).eval q = 0 ↔
        (sectorBisectorCoeffs (unitSquareLines 0) (unitSquareLines 1) (unitSquareLines 2)
          (unitSquareLines 3) (projApply T s) (projApply T t)).eval (projApply T q) = 0) := by
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hrel⟩ :=
    fourEdge_positive_relation P hs ht hAB hAC hAD hBC hBD hCD hne
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![α • P.lines iA, γ • P.lines iC, α • P.lines iA + β • P.lines iB]
  have hT_mul : ∀ q : EuclideanSpace ℝ (Fin 2),
      T.mulVec (homog q) 0 = α * lineEval (P.lines iA) q ∧
      T.mulVec (homog q) 1 = γ * lineEval (P.lines iC) q ∧
      projDenom T q = α * lineEval (P.lines iA) q + β * lineEval (P.lines iB) q ∧
      projDenom T q = γ * lineEval (P.lines iC) q + δ * lineEval (P.lines iD) q := by
    intro q
    have hq_rel : α * lineEval (P.lines iA) q + β * lineEval (P.lines iB) q =
        γ * lineEval (P.lines iC) q + δ * lineEval (P.lines iD) q := by
      have h0 := congrArg (fun l ↦ lineEval l q) hrel
      rw [lineEval_add, lineEval_add, lineEval_smul, lineEval_smul, lineEval_smul,
        lineEval_smul] at h0
      exact h0
    have h0 : T.mulVec (homog q) 0 = α * lineEval (P.lines iA) q := by
      rw [homog_eq_affineToProj, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have h1 : T.mulVec (homog q) 1 = γ * lineEval (P.lines iC) q := by
      rw [homog_eq_affineToProj, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have h2 : projDenom T q = α * lineEval (P.lines iA) q + β * lineEval (P.lines iB) q := by
      rw [projDenom_eq, homog_eq_affineToProj, lineEval_eq, lineEval_eq]
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    exact ⟨h0, h1, h2, h2.trans hq_rel⟩
  have hT_det : T.det ≠ 0 := by
    have hdet_eq : T.det = α * γ * β * Matrix.det ![P.lines iA, P.lines iC, P.lines iB] := by
      change T.det = α * γ * β * (Matrix.of ![P.lines iA, P.lines iC, P.lines iB]).det
      simp only [T, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα.ne' hγ.ne') hβ.ne')
      (P.det_triple_lines_ne_zero hAC hAB hBC.symm)
  have hden_pos : ∀ q ∈ P.carrier, 0 < projDenom T q := by
    intro q hq
    have hq' := ConvexPolygon.mem_carrier_iff.mp hq
    obtain ⟨_, _, hd1, hd2⟩ := hT_mul q
    have hge : 0 ≤ projDenom T q := by rw [hd1]; nlinarith [hq' iA, hq' iB]
    rcases hge.lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      have hA0 : lineEval (P.lines iA) q = 0 := by nlinarith [hq' iA, hq' iB, hd1]
      have hB0 : lineEval (P.lines iB) q = 0 := by nlinarith [hq' iA, hq' iB, hd1]
      have hC0 : lineEval (P.lines iC) q = 0 := by nlinarith [hq' iC, hq' iD, hd2]
      apply P.det_triple_lines_ne_zero hAB hAC hBC
      exact det_eq_zero_of_concurrent_affine
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
        (by rwa [← lineEval_eq_dotProduct_affineToProj])
  have hsq_evals : ∀ q ∈ P.carrier,
      lineEval (unitSquareLines 0) (projApply T q) =
        α * lineEval (P.lines iA) q / projDenom T q ∧
      lineEval (unitSquareLines 1) (projApply T q) =
        β * lineEval (P.lines iB) q / projDenom T q ∧
      lineEval (unitSquareLines 2) (projApply T q) =
        γ * lineEval (P.lines iC) q / projDenom T q ∧
      lineEval (unitSquareLines 3) (projApply T q) =
        δ * lineEval (P.lines iD) q / projDenom T q := by
    intro q hq
    obtain ⟨h0, h1, hd1, hd2⟩ := hT_mul q
    have hdne : projDenom T q ≠ 0 := (hden_pos q hq).ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lineEval_eq, unitSquareLines_zero]
      simp only [projApply_apply, Fin.castSucc_zero, h0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [lineEval_eq, unitSquareLines_one]
      simp only [projApply_apply, Fin.castSucc_zero, h0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hdne]
      linarith
    · rw [lineEval_eq, unitSquareLines_two]
      simp only [projApply_apply, Fin.castSucc_one, h1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [lineEval_eq, unitSquareLines_three]
      simp only [projApply_apply, Fin.castSucc_one, h1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hdne]
      linarith
  refine ⟨T, hT_det, hden_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i
    have hq' := ConvexPolygon.mem_strictInt_iff.mp hq
    obtain ⟨e0, e1, e2, e3⟩ := hsq_evals q (P.strictInt_subset_carrier hq)
    have hdp := hden_pos q (P.strictInt_subset_carrier hq)
    fin_cases i
    · change 0 < lineEval (unitSquareLines 0) (projApply T q)
      rw [e0]; exact div_pos (mul_pos hα (hq' iA)) hdp
    · change 0 < lineEval (unitSquareLines 1) (projApply T q)
      rw [e1]; exact div_pos (mul_pos hβ (hq' iB)) hdp
    · change 0 < lineEval (unitSquareLines 2) (projApply T q)
      rw [e2]; exact div_pos (mul_pos hγ (hq' iC)) hdp
    · change 0 < lineEval (unitSquareLines 3) (projApply T q)
      rw [e3]; exact div_pos (mul_pos hδ (hq' iD)) hdp
  · intro q hq
    rw [(hsq_evals q hq).1, div_eq_zero_iff]
    simp [hα.ne', (hden_pos q hq).ne']
  · intro q hq
    rw [(hsq_evals q hq).2.1, div_eq_zero_iff]
    simp [hβ.ne', (hden_pos q hq).ne']
  · intro q hq
    rw [(hsq_evals q hq).2.2.1, div_eq_zero_iff]
    simp [hγ.ne', (hden_pos q hq).ne']
  · intro q hq
    rw [(hsq_evals q hq).2.2.2, div_eq_zero_iff]
    simp [hδ.ne', (hden_pos q hq).ne']
  · intro q hq
    obtain ⟨s0, s1, s2, s3⟩ := hsq_evals s (P.strictInt_subset_carrier hs)
    obtain ⟨t0, t1, t2, t3⟩ := hsq_evals t (P.strictInt_subset_carrier ht)
    obtain ⟨q0, q1, q2, q3⟩ := hsq_evals q (P.strictInt_subset_carrier hq)
    have hds := (hden_pos s (P.strictInt_subset_carrier hs)).ne'
    have hdt := (hden_pos t (P.strictInt_subset_carrier ht)).ne'
    have hdq := (hden_pos q (P.strictInt_subset_carrier hq)).ne'
    rw [sectorBisectorCoeffs_eval, sectorBisectorCoeffs_eval, bisectorK_eq, bisectorK_eq,
      s0, s1, t2, t3, q0, q1, q2, q3]
    have hsA : lineEval (P.lines iA) s ≠ 0 := (ConvexPolygon.mem_strictInt_iff.mp hs iA).ne'
    have htD : lineEval (P.lines iD) t ≠ 0 := (ConvexPolygon.mem_strictInt_iff.mp ht iD).ne'
    have hscale : (β * lineEval (P.lines iB) q / projDenom T q) *
          (γ * lineEval (P.lines iC) q / projDenom T q) -
        ((β * lineEval (P.lines iB) s / projDenom T s) *
          (γ * lineEval (P.lines iC) t / projDenom T t)) /
        ((α * lineEval (P.lines iA) s / projDenom T s) *
          (δ * lineEval (P.lines iD) t / projDenom T t)) *
        ((α * lineEval (P.lines iA) q / projDenom T q) *
          (δ * lineEval (P.lines iD) q / projDenom T q)) =
        (β * γ / (projDenom T q) ^ 2) *
          (lineEval (P.lines iB) q * lineEval (P.lines iC) q -
            (lineEval (P.lines iB) s * lineEval (P.lines iC) t) /
              (lineEval (P.lines iA) s * lineEval (P.lines iD) t) *
              (lineEval (P.lines iA) q * lineEval (P.lines iD) q)) := by
      field_simp [hα.ne', hβ.ne', hγ.ne', hδ.ne', hds, hdt, hdq, hsA, htD]
    rw [hscale, mul_eq_zero]
    have hfac : β * γ / (projDenom T q) ^ 2 ≠ 0 := by positivity
    simp [hfac]

end FourEdgeProjection

section FourEdgeClassificationAndRefutation

/-- Exact bisector coefficients and discriminant `(1 - k)^2` in the unit square
(`main.tex:282-288`): for any `s, t ∈ (0, 1)^2`, the bisector in the 4-edge sector
`(x = 0, x = 1, y = 0, y = 1)` has `A = 0`, `B = k - 1`, `C = 0`, `D = -k`, `E = 1`, `F = 0`,
and discriminant `(1 - k)^2 ≥ 0`. It is a non-degenerate hyperbola when `k ≠ 1`, and a straight
line `y = x` (degenerate conic, not a non-degenerate parabola) when `k = 1`. -/
theorem unitSquare_fourEdge_bisector_classification {s t : EuclideanSpace ℝ (Fin 2)}
    (hs : s ∈ unitSquarePolygon.strictInt) (ht : t ∈ unitSquarePolygon.strictInt) :
    let Q := sectorBisectorCoeffs (unitSquareLines 0) (unitSquareLines 1)
      (unitSquareLines 2) (unitSquareLines 3) s t
    let k := bisectorK (unitSquareLines 0) (unitSquareLines 1)
      (unitSquareLines 2) (unitSquareLines 3) s t
    0 < k ∧
    Q = ⟨0, k - 1, 0, -k, 1, 0⟩ ∧
    Q.discr = (1 - k) ^ 2 ∧
    0 ≤ Q.discr ∧
    (k ≠ 1 → Q.IsHyperbola) ∧
    (k = 1 → Q.IsLinear ∧ ¬ Q.IsNondegenerate) := by
  intro Q k
  have hs' := ConvexPolygon.mem_strictInt_iff.mp hs
  have ht' := ConvexPolygon.mem_strictInt_iff.mp ht
  have hk_pos : 0 < k := by
    rw [show k = bisectorK _ _ _ _ s t from rfl, bisectorK_eq]
    exact div_pos (mul_pos (hs' 1) (ht' 2)) (mul_pos (hs' 0) (ht' 3))
  have hQ : Q = ⟨0, k - 1, 0, -k, 1, 0⟩ := by
    change sectorBisectorCoeffs _ _ _ _ s t = _
    rw [sectorBisectorCoeffs_eq]
    ext <;> simp [k, unitSquareLines_zero, unitSquareLines_one, unitSquareLines_two,
      unitSquareLines_three]
    ring
  have hdiscr : Q.discr = (1 - k) ^ 2 := by
    rw [hQ, ConicCoeffs.discr_eq]; ring
  have hdet : Q.toMatrix.det = k * (1 - k) / 4 := by
    rw [hQ, ConicCoeffs.toMatrix_eq]
    simp only [Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨hk_pos, hQ, hdiscr, by rw [hdiscr]; positivity, ?_, ?_⟩
  · intro hk1
    rw [ConicCoeffs.isHyperbola_iff, ConicCoeffs.isNondegenerate_iff, hdet, hdiscr]
    exact ⟨div_ne_zero (mul_ne_zero hk_pos.ne' (sub_ne_zero.mpr hk1.symm)) (by norm_num),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hk1.symm)⟩
  · intro hk1
    rw [ConicCoeffs.isLinear_iff, ConicCoeffs.isNondegenerate_iff, hdet, hQ]
    refine ⟨by simp [hk1], ?_⟩
    rw [hk1]
    norm_num

/-- Concrete unit-square witness showing that even inside the unit square, the `k = 1` case of
Lemma `4EdgeHyperbola` (`main.tex:282-288`) is a straight line (`y = x`, degenerate conic) rather
than a non-degenerate parabola: `s = (1/4, 1/2)`, `t = (1/2, 1/4)`, with `(1/2, 1/2)` strictly in
the open 4-edge sector and on the bisector. -/
theorem unitSquare_fourEdge_linear_witness :
    let s := pt2 (1 / 4) (1 / 2)
    let t := pt2 (1 / 2) (1 / 4)
    let p := pt2 (1 / 2) (1 / 2)
    let Q := sectorBisectorCoeffs (unitSquareLines 0) (unitSquareLines 1)
      (unitSquareLines 2) (unitSquareLines 3) s t
    s ∈ unitSquarePolygon.strictInt ∧
    t ∈ unitSquarePolygon.strictInt ∧
    p ∈ unitSquarePolygon.openSector s t 0 1 2 3 ∧
    p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t ∧
    Q.IsLinear ∧ ¬ Q.IsNondegenerate := by
  intro s t p Q
  have hs : s ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [s, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have ht : t ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [t, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have hp : p ∈ unitSquarePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [p, lineEval_eq, unitSquarePolygon_lines_val] <;> norm_num
  have hps : p ≠ s := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p, s] at this
  have hpt : p ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    simp [p, t] at this
  have hp_sec : p ∈ unitSquarePolygon.openSector s t 0 1 2 3 := by
    rw [ConvexPolygon.mem_openSector_iff]
    refine ⟨hp, hps, hpt, ?_, ?_, ?_, ?_⟩
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp hs hps 0]
      refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hs hp hps.symm 1]
      refine ⟨by simp [p, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, s, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff hp ht hpt 2]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
    · rw [unitSquarePolygon.rayExitPoint_mem_openEdge_iff ht hp hpt.symm 3]
      refine ⟨by simp [p, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first
        | exact (hj rfl).elim
        | (simp [p, t, lineEval_eq, unitSquarePolygon_lines_val]; norm_num)
  have hk1 : bisectorK (unitSquareLines 0) (unitSquareLines 1)
      (unitSquareLines 2) (unitSquareLines 3) s t = 1 := by
    rw [bisectorK_eq]
    simp [lineEval_eq, unitSquareLines_zero, unitSquareLines_one, unitSquareLines_two,
      unitSquareLines_three, s, t]
    norm_num
  have hclass := unitSquare_fourEdge_bisector_classification hs ht
  have hp_bis : p ∈ hilbertBisector unitSquarePolygon.toFullConvexBody s t := by
    rw [sector_bisector_eq_zero_iff unitSquarePolygon hs ht
      (unitSquarePolygon.openSector_subset_sector s t 0 1 2 3 hp_sec)]
    change Q.eval p = 0
    dsimp only [Q]
    rw [hclass.2.1, hk1, ConicCoeffs.eval_eq]
    simp [p]
  exact ⟨hs, ht, hp_sec, hp_bis, (hclass.2.2.2.2.2 hk1).1, (hclass.2.2.2.2.2 hk1).2⟩

/-- Affine parallelogram generalization of Lemma `4EdgeHyperbola`: whenever opposite edges are
parallel (`lB = (-c₁) • lA` in normal part and `lD = (-c₂) • lC` in normal part), the bisector
discriminant is nonnegative (`0 ≤ Q.discr`). -/
theorem parallelogram_fourEdge_discr_nonneg {lA lB lC lD : Fin 3 → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : lB 0 = -c₁ * lA 0 ∧ lB 1 = -c₁ * lA 1)
    (hc₂ : lD 0 = -c₂ * lC 0 ∧ lD 1 = -c₂ * lC 1)
    (s t : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (sectorBisectorCoeffs lA lB lC lD s t).discr := by
  have heq : (sectorBisectorCoeffs lA lB lC lD s t).discr =
      ((c₁ - c₂ * bisectorK lA lB lC lD s t) * lineNormalDet lA lC) ^ 2 := by
    rw [ConicCoeffs.discr_eq, sectorBisectorCoeffs_eq, lineNormalDet_eq]
    simp only [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
    ring
  rw [heq]
  positivity

/-- **Refutation of Lemma `4EdgeHyperbola` (`main.tex:282-288`)**: In the strictly convex kite
`kitePolygon` (whose four edges lie on four distinct, pairwise non-parallel lines) with interior
sites `s = (-2, 4)` and `t = (-2, 0)` in general position:
1. The open 4-edge sector `S°(s, t, E_A, E_B, E_C, E_D)` is nonempty and contains `p₀ = (0, 2)`
   on the Hilbert bisector.
2. The bisector equation in this sector is `3 x^2 + 5 y^2 + 140 y - 300 = 0`, whose discriminant
   is `-60 < 0` and whose $3 \times 3$ matrix determinant is `-19200 ≠ 0`.
3. Consequently, the bisector is a **non-degenerate ellipse** (neither a hyperbola nor a
   parabola), containing a continuous arc inside the open 4-edge sector around `(0, 2)`. -/
theorem fourEdge_bisector_ellipse_counterexample :
    let s := pt2 (-2) 4
    let t := pt2 (-2) 0
    let p₀ := pt2 0 2
    let Q := sectorBisectorCoeffs (kiteLines 0) (kiteLines 1) (kiteLines 2) (kiteLines 3) s t
    s ∈ kitePolygon.strictInt ∧
    t ∈ kitePolygon.strictInt ∧
    kitePolygon.SitesInGeneralPosition s t ∧
    (∀ i j : Fin 4, i ≠ j → lineNormalDet (kiteLines i) (kiteLines j) ≠ 0) ∧
    p₀ ∈ kitePolygon.openSector s t 0 1 2 3 ∧
    p₀ ∈ hilbertBisector kitePolygon.toFullConvexBody s t ∧
    Q = ⟨3, 0, 5, 0, 140, -300⟩ ∧
    Q.discr = -60 ∧
    Q.IsEllipse ∧ ¬ Q.IsHyperbola ∧ ¬ Q.IsParabola ∧
    ∃ δ > 0, ∀ x : ℝ, |x| < δ →
      ∃ y : ℝ, pt2 x y ∈ kitePolygon.openSector s t 0 1 2 3 ∧
        pt2 x y ∈ hilbertBisector kitePolygon.toFullConvexBody s t := by
  intro s t p₀ Q
  have hs : s ∈ kitePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [s, lineEval_eq, kitePolygon_lines_val] <;> norm_num
  have ht : t ∈ kitePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [t, lineEval_eq, kitePolygon_lines_val] <;> norm_num
  have hp₀ : p₀ ∈ kitePolygon.strictInt := by
    rw [ConvexPolygon.mem_strictInt_iff]
    intro i; fin_cases i <;>
      simp [p₀, lineEval_eq, kitePolygon_lines_val] <;> norm_num
  have hst : s ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    simp [s, t] at this
  have hgp : kitePolygon.SitesInGeneralPosition s t := by
    rw [ConvexPolygon.sitesInGeneralPosition_iff]
    refine ⟨hst, fun i j hij hvan ↦ ?_⟩
    rw [ConvexPolygon.onVanishingLine_iff] at hvan
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | (simp [lineEval_eq, kitePolygon_lines_val, s, t] at hvan; norm_num at hvan)
  have hnonpar : ∀ i j : Fin 4, i ≠ j → lineNormalDet (kiteLines i) (kiteLines j) ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (simp [lineNormalDet_eq]; done)
      | (simp [lineNormalDet_eq]; norm_num)
  have hps : p₀ ≠ s := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p₀, s] at this
  have hpt : p₀ ≠ t := by
    intro h; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [p₀, t] at this
  have hp₀_sec : p₀ ∈ kitePolygon.openSector s t 0 1 2 3 := by
    rw [ConvexPolygon.mem_openSector_iff]
    refine ⟨hp₀, hps, hpt, ?_, ?_, ?_, ?_⟩
    · rw [kitePolygon.rayExitPoint_mem_openEdge_iff hp₀ hs hps 0]
      refine ⟨by simp [p₀, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first | exact (hj rfl).elim | (simp [p₀, s, lineEval_eq, kitePolygon_lines_val]; norm_num)
    · rw [kitePolygon.rayExitPoint_mem_openEdge_iff hs hp₀ hps.symm 1]
      refine ⟨by simp [p₀, s, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first | exact (hj rfl).elim | (simp [p₀, s, lineEval_eq, kitePolygon_lines_val]; norm_num)
    · rw [kitePolygon.rayExitPoint_mem_openEdge_iff hp₀ ht hpt 2]
      refine ⟨by simp [p₀, t, lineEval_eq]; norm_num, fun j hj ↦ ?_⟩
      fin_cases j <;>
        first | exact (hj rfl).elim | (simp [p₀, t, lineEval_eq, kitePolygon_lines_val]; norm_num)
    · rw [kitePolygon.rayExitPoint_mem_openEdge_iff ht hp₀ hpt.symm 3]
      refine ⟨by simp [p₀, t, lineEval_eq], fun j hj ↦ ?_⟩
      fin_cases j <;>
        first | exact (hj rfl).elim | (simp [p₀, t, lineEval_eq, kitePolygon_lines_val]; norm_num)
  have hk4 : bisectorK (kiteLines 0) (kiteLines 1) (kiteLines 2) (kiteLines 3) s t = 4 := by
    rw [bisectorK_eq]
    simp [lineEval_eq, kiteLines_zero, kiteLines_one, kiteLines_two, kiteLines_three, s, t]
    norm_num
  have hQ : Q = ⟨3, 0, 5, 0, 140, -300⟩ := by
    change sectorBisectorCoeffs _ _ _ _ s t = _
    rw [sectorBisectorCoeffs_eq, hk4]
    ext <;> simp [kiteLines_zero, kiteLines_one, kiteLines_two, kiteLines_three] <;> norm_num
  have hdiscr : Q.discr = -60 := by rw [hQ, ConicCoeffs.discr_eq]; norm_num
  have hdet : Q.toMatrix.det = -19200 := by
    rw [hQ, ConicCoeffs.toMatrix_eq]
    simp only [Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hell : Q.IsEllipse := by
    rw [ConicCoeffs.isEllipse_iff, ConicCoeffs.isNondegenerate_iff, hdet, hdiscr]
    norm_num
  have hnot_hyp : ¬ Q.IsHyperbola := fun h ↦ by
    have := (ConicCoeffs.isHyperbola_iff Q).mp h; linarith [this.2]
  have hnot_par : ¬ Q.IsParabola := fun h ↦ by
    have := (ConicCoeffs.isParabola_iff Q).mp h; linarith [this.2]
  have hp₀_bis : p₀ ∈ hilbertBisector kitePolygon.toFullConvexBody s t := by
    rw [sector_bisector_eq_zero_iff kitePolygon hs ht
      (kitePolygon.openSector_subset_sector s t 0 1 2 3 hp₀_sec)]
    change Q.eval p₀ = 0
    rw [hQ, ConicCoeffs.eval_eq]
    simp [p₀]
    norm_num
  have hopen := kitePolygon.isOpen_openSector hs ht 0 1 2 3
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_sec
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦
    pt2 x ((-140 + Real.sqrt (25600 - 60 * x ^ 2)) / 10)
  have hγ0 : γ 0 = p₀ := by
    ext i; fin_cases i
    · simp [γ, p₀]
    · simp only [γ, p₀, sq, mul_zero, sub_zero]
      have hsq : Real.sqrt 25600 = 160 := by
        rw [show (25600 : ℝ) = 160 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
  have hcont : ContinuousAt γ 0 := by
    have h1 : ContinuousAt (fun x : ℝ ↦ (-140 + Real.sqrt (25600 - 60 * x ^ 2)) / 10) 0 := by
      fun_prop
    have h2 : ContinuousAt (fun x : ℝ ↦
        (![x, (-140 + Real.sqrt (25600 - 60 * x ^ 2)) / 10] : Fin 2 → ℝ)) 0 := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact continuousAt_id
      · exact h1
    have hγ_eq : γ = fun x ↦ WithLp.toLp 2
        (![x, (-140 + Real.sqrt (25600 - 60 * x ^ 2)) / 10] : Fin 2 → ℝ) := by
      ext x i; fin_cases i <;> simp [γ]
    rw [hγ_eq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp h2
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  refine ⟨hs, ht, hgp, hnonpar, hp₀_sec, hp₀_bis, hQ, hdiscr, hell, hnot_hyp, hnot_par,
    δ, hδ, fun x hx ↦ ?_⟩
  let y : ℝ := (-140 + Real.sqrt (25600 - 60 * x ^ 2)) / 10
  have hx_lt1 : |x| < 1 := lt_of_lt_of_le hx (min_le_right δ₀ 1)
  have hx_ltδ₀ : |x| < δ₀ := lt_of_lt_of_le hx (min_le_left δ₀ 1)
  have hsec : pt2 x y ∈ kitePolygon.openSector s t 0 1 2 3 := by
    apply hball
    have hdist : dist (γ x) (γ 0) < ε := hδ₀_ball (by simpa [Real.dist_eq] using hx_ltδ₀)
    rwa [hγ0] at hdist
  have hbis : pt2 x y ∈ hilbertBisector kitePolygon.toFullConvexBody s t := by
    rw [sector_bisector_eq_zero_iff kitePolygon hs ht
      (kitePolygon.openSector_subset_sector s t 0 1 2 3 hsec)]
    change Q.eval (pt2 x y) = 0
    rw [hQ, ConicCoeffs.eval_eq]
    simp only [pt2_zero, pt2_one, y]
    have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx_lt1]
    have hrad : 0 ≤ 25600 - 60 * x ^ 2 := by linarith
    have hsq := Real.sq_sqrt hrad
    nlinarith
  exact ⟨y, hsec, hbis⟩

end FourEdgeClassificationAndRefutation

end Papers.arxiv_2304_02745
