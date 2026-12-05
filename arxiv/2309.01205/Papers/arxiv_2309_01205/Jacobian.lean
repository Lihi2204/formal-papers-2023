module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity and
   deformation of generalized sphere packings on 3-dimensional manifolds with boundary",
   arXiv:2309.01205, https://arxiv.org/abs/2309.01205. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01205.ConvexAnalysis
public import Papers.arxiv_2309_01205.DihedralVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Vertex-Triangle Area Variations, Negative-Definite Tetrahedron Jacobian, and Collar Area Bounds

This module formalizes the vertex-triangle area partial derivatives, coordinatewise monotonicity,
strict diagonal dominance, negative-definite single-tetrahedron area Jacobian, and uniform/collar
vertex-triangle area lower bounds from Sections 3 and 5 of Xu Xu and Chao Zheng, *Rigidity and
deformation of generalized sphere packings on 3-dimensional manifolds with boundary*
(`tangential_sphere_packing.tex`).

## Main declarations

- `Papers.arxiv_2309_01205.polyO`, `Papers.arxiv_2309_01205.polyO_def`,
  `Papers.arxiv_2309_01205.polyO_pos`, `Papers.arxiv_2309_01205.spAreaPartialOffDiag`,
  `Papers.arxiv_2309_01205.spAreaPartialOffDiag_def`,
  `Papers.arxiv_2309_01205.spAreaPartialDiag`, `Papers.arxiv_2309_01205.spAreaPartialDiag_def`,
  `Papers.arxiv_2309_01205.hasDerivAt_spVertexTriangleArea_second`,
  `Papers.arxiv_2309_01205.hasDerivAt_spVertexTriangleArea_third`,
  `Papers.arxiv_2309_01205.hasDerivAt_spVertexTriangleArea_fourth`,
  `Papers.arxiv_2309_01205.hasDerivAt_spVertexTriangleArea_first`: closed-form off-diagonal and
  diagonal partial derivatives of `spVertexTriangleArea`.
- `Papers.arxiv_2309_01205.deriv_spVertexTriangleArea_comm`,
  `Papers.arxiv_2309_01205.strictAntiOn_spVertexTriangleArea_first`,
  `Papers.arxiv_2309_01205.strictAntiOn_spVertexTriangleArea_second`,
  `Papers.arxiv_2309_01205.strictAntiOn_spVertexTriangleArea_third`,
  `Papers.arxiv_2309_01205.strictAntiOn_spVertexTriangleArea_fourth`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_le_of_le`: reciprocity, negativity, and strict
  decreasingness of `spVertexTriangleArea` in each radius on `(0, ∞)`.
- `Papers.arxiv_2309_01205.neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg`,
  `Papers.arxiv_2309_01205.spAreaPartialOffDiag_sum_sub_diag_pos`,
  `Papers.arxiv_2309_01205.sum_offDiag_sub_diag_deriv_spVertexTriangleArea_pos`,
  `Papers.arxiv_2309_01205.hasFDerivAt_spVertexTriangleArea_comp`,
  `Papers.arxiv_2309_01205.hasFDerivAt_spVertexTriangleArea_coordLinearForm`,
  `Papers.arxiv_2309_01205.spVertexTriangleAreaVec`,
  `Papers.arxiv_2309_01205.tetraAreaJacobian`,
  `Papers.arxiv_2309_01205.hasFDerivAt_spVertexTriangleAreaVec`,
  `Papers.arxiv_2309_01205.tetraAreaJacobian_isSymm`,
  `Papers.arxiv_2309_01205.neg_tetraAreaJacobian_posDef`: strict row diagonal dominance,
  compositional Fréchet derivatives, and symmetry + negative definiteness of the single-tetrahedron
  area Jacobian `Λ_σ`.
- `Papers.arxiv_2309_01205.areaLowerBoundSharp`,
  `Papers.arxiv_2309_01205.areaLowerBoundCollar`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_ge_areaLowerBoundSharp`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_gt_areaLowerBound`,
  `Papers.arxiv_2309_01205.exists_pos_lt_spVertexTriangleArea_of_le`,
  `Papers.arxiv_2309_01205.areaLowerBoundSharp_lt_areaLowerBoundCollar`,
  `Papers.arxiv_2309_01205.spVertexTriangleArea_gt_areaLowerBoundCollar`,
  `Papers.arxiv_2309_01205.exists_pos_lt_spVertexTriangleArea_and_collar`: uniform and collar
  lower bounds on `spVertexTriangleArea`.
- `Papers.arxiv_2309_01205.neg_tetraAreaJacobian_const_one_posDef`,
  `Papers.arxiv_2309_01205.collar_area_bounds_witness`: concrete non-vacuity witnesses.

## Source correspondence

Read against `tangential_sphere_packing.tex`:
- `\label{Eq: variation 3}`: `polyO`, `polyO_def`, `spAreaPartialOffDiag`,
  `spAreaPartialOffDiag_def`, `spAreaPartialDiag`, `spAreaPartialDiag_def`,
  `hasDerivAt_spVertexTriangleArea_second`, `hasDerivAt_spVertexTriangleArea_third`,
  `hasDerivAt_spVertexTriangleArea_fourth`, `hasDerivAt_spVertexTriangleArea_first`.
- `\label{Rmk: 2}`: `polyO_pos`, `spAreaPartialOffDiag_neg`, `spAreaPartialDiag_neg`,
  `deriv_spVertexTriangleArea_second_neg`, `deriv_spVertexTriangleArea_third_neg`,
  `deriv_spVertexTriangleArea_fourth_neg`, `deriv_spVertexTriangleArea_first_neg`,
  `deriv_spVertexTriangleArea_comm`, `strictAntiOn_spVertexTriangleArea_first`,
  `strictAntiOn_spVertexTriangleArea_second`, `strictAntiOn_spVertexTriangleArea_third`,
  `strictAntiOn_spVertexTriangleArea_fourth`, `spVertexTriangleArea_le_of_le`.
- `\label{Eq: F14}`: `neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg`,
  `spAreaPartialOffDiag_sum_sub_diag_pos`, `sum_offDiag_sub_diag_deriv_spVertexTriangleArea_pos`.
- `\label{Thm: negative matrix}`: `spVertexTriangleAreaVec`, `tetraAreaJacobian`,
  `hasFDerivAt_spVertexTriangleAreaVec`, `tetraAreaJacobian_isSymm`,
  `neg_tetraAreaJacobian_posDef`, `hasFDerivAt_spVertexTriangleArea_comp`,
  `hasFDerivAt_spVertexTriangleArea_coordLinearForm`.
- `\label{Lem: key estimate}`: `areaLowerBoundSharp`, `areaLowerBoundSharp_def`,
  `areaLowerBoundCollar`, `areaLowerBoundCollar_def`, `spVertexTriangleArea_const_eq`,
  `areaLowerBoundSharp_pos`, `spVertexTriangleArea_ge_areaLowerBoundSharp`,
  `spVertexTriangleArea_gt_areaLowerBoundSharp_of_lt`, `spVertexTriangleArea_gt_areaLowerBound`,
  `exists_pos_lt_spVertexTriangleArea_of_le`, `spVertexTriangleArea_collar_eq`,
  `areaLowerBoundCollar_pos`, `areaLowerBoundSharp_lt_areaLowerBoundCollar`,
  `spVertexTriangleArea_gt_areaLowerBoundCollar`,
  `Papers.arxiv_2309_01205.exists_pos_lt_spVertexTriangleArea_and_collar`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2309_01205

/-! ### 1. Vertex-Triangle Area Partial Derivatives and Monotonicity -/

section AreaPartialDerivatives

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa only [Real.tanh_zero] using Real.tanh_strictMono hx

private lemma tanh_mem_Ioo_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x ∈ Set.Ioo 0 1 :=
  ⟨tanh_pos_of_pos hx, Real.tanh_lt_one x⟩

private lemma cosh_sq_mul_one_sub_tanh_sq (x : ℝ) :
    Real.cosh x ^ 2 * (1 - Real.tanh x ^ 2) = 1 := by
  rw [Real.one_sub_tanh_sq]
  exact mul_one_div_cancel (pow_ne_zero 2 (Real.cosh_pos x).ne')

private lemma cosh_add_three_eq_mul_tanh (ri rj rk : ℝ) :
    Real.cosh (ri + rj + rk) = Real.cosh ri * Real.cosh rj * Real.cosh rk *
      (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
        Real.tanh rj * Real.tanh rk + 1) := by
  rw [Real.cosh_add, Real.cosh_add, Real.sinh_add,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne']
  ring

/-- The quadratic polynomial `O_j(t_i, t_j, t_k, t_h)` governing `∂Area(△_i)/∂r_j`. -/
def polyO (ti tj tk th : ℝ) : ℝ :=
  2 - (tk - th) ^ 2 + ti * (tj + tk + th) + tj * (ti + tk + th)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.polyO`. -/
lemma polyO_def (ti tj tk th : ℝ) :
    polyO ti tj tk th = 2 - (tk - th) ^ 2 + ti * (tj + tk + th) + tj * (ti + tk + th) := rfl

private lemma polyO_comm_12 (ti tj tk th : ℝ) : polyO ti tj tk th = polyO tj ti tk th := by
  rw [polyO_def, polyO_def]; ring

private lemma polyO_comm_34 (ti tj tk th : ℝ) : polyO ti tj tk th = polyO ti tj th tk := by
  rw [polyO_def, polyO_def]; ring

/-- Closed-form off-diagonal partial derivative expression `∂Area(△_i)/∂r_j`. -/
noncomputable def spAreaPartialOffDiag (ri rj rk rh : ℝ) : ℝ :=
  -(Real.cosh rk * Real.cosh rh) /
    (Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh)) *
    polyO (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.spAreaPartialOffDiag`. -/
lemma spAreaPartialOffDiag_def (ri rj rk rh : ℝ) :
    spAreaPartialOffDiag ri rj rk rh =
      -(Real.cosh rk * Real.cosh rh) /
        (Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
          Real.cosh (ri + rj + rh)) *
        polyO (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh) := rfl

/-- Symmetry of `spAreaPartialOffDiag` in its first two arguments `ri` and `rj`. -/
theorem spAreaPartialOffDiag_comm_front (ri rj rk rh : ℝ) :
    spAreaPartialOffDiag ri rj rk rh = spAreaPartialOffDiag rj ri rk rh := by
  rw [spAreaPartialOffDiag_def, spAreaPartialOffDiag_def, tetraQ2_comm_12, add_comm ri rj,
    polyO_comm_12]

/-- Closed-form diagonal partial derivative expression `∂Area(△_i)/∂r_i`. -/
noncomputable def spAreaPartialDiag (ri rj rk rh : ℝ) : ℝ :=
  -(Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh /
      (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh)) *
      polyH (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh) +
    Real.cosh rk ^ 2 * Real.cosh rj * Real.cosh rh /
      (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) * Real.cosh (ri + rk + rh)) *
      polyH (Real.tanh ri) (Real.tanh rk) (Real.tanh rj) (Real.tanh rh) +
    Real.cosh rh ^ 2 * Real.cosh rj * Real.cosh rk /
      (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rh) * Real.cosh (ri + rk + rh)) *
      polyH (Real.tanh ri) (Real.tanh rh) (Real.tanh rj) (Real.tanh rk))

/-- Definitional unfolding of `Papers.arxiv_2309_01205.spAreaPartialDiag`. -/
lemma spAreaPartialDiag_def (ri rj rk rh : ℝ) :
    spAreaPartialDiag ri rj rk rh =
      -(Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh /
          (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
            Real.cosh (ri + rj + rh)) *
          polyH (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh) +
        Real.cosh rk ^ 2 * Real.cosh rj * Real.cosh rh /
          (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
            Real.cosh (ri + rk + rh)) *
          polyH (Real.tanh ri) (Real.tanh rk) (Real.tanh rj) (Real.tanh rh) +
        Real.cosh rh ^ 2 * Real.cosh rj * Real.cosh rk /
          (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rh) *
            Real.cosh (ri + rk + rh)) *
          polyH (Real.tanh ri) (Real.tanh rh) (Real.tanh rj) (Real.tanh rk)) := rfl

/-- **Off-diagonal partial derivative `∂Area(△_i)/∂r_j` of the vertex-triangle area** for positive
radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spVertexTriangleArea_second {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea ri x rk rh)
      (-(Real.cosh rk * Real.cosh rh) /
        (Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
          Real.cosh (ri + rj + rh)) *
        polyO (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh)) rj := by
  rw [funext fun x ↦ spVertexTriangleArea_def ri x rk rh]
  have hd1 := hasDerivAt_spDihedralAngle_second hi hj hk hh
  have hd2 := hasDerivAt_spDihedralAngle_third hi hk hj hh
  have hd3 := hasDerivAt_spDihedralAngle_third hi hh hj hk
  refine ((hd1.add hd2).add hd3).const_sub Real.pi |>.congr_deriv ?_
  have hq24 : tetraQ2 ri rh rj rk = tetraQ2 ri rj rk rh := by
    rw [tetraQ2_comm_23, tetraQ2_comm_34, tetraQ2_comm_23]
  rw [tetraQ2_comm_23 ri rk rj rh, hq24, show ri + rk + rj = ri + rj + rk by ring,
    show ri + rh + rj = ri + rj + rh by ring,
    cosh_add_three_eq_mul_tanh ri rj rk, cosh_add_three_eq_mul_tanh ri rj rh]
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have htk := tanh_pos_of_pos hk; have hth := tanh_pos_of_pos hh
  have hL1 : 0 < Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
      Real.tanh rj * Real.tanh rk + 1 := by positivity
  have hL2 : 0 < Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
      Real.tanh rj * Real.tanh rh + 1 := by positivity
  field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne',
    (Real.cosh_pos rh).ne', (Real.sqrt_pos.mpr (tetraQ2_pos hi hj hk hh)).ne', hL1.ne', hL2.ne']
  rw [polyH_def, polyO_def]
  linear_combination -2 * (2 - (Real.tanh rk - Real.tanh rh) ^ 2 +
    Real.tanh ri * (Real.tanh rj + Real.tanh rk + Real.tanh rh) +
    Real.tanh rj * (Real.tanh ri + Real.tanh rk + Real.tanh rh)) * cosh_sq_mul_one_sub_tanh_sq ri

/-- **Off-diagonal partial derivative `∂Area(△_i)/∂r_k` of the vertex-triangle area** for positive
radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spVertexTriangleArea_third {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea ri rj x rh)
      (-(Real.cosh rj * Real.cosh rh) /
        (Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
          Real.cosh (ri + rk + rh)) *
        polyO (Real.tanh ri) (Real.tanh rk) (Real.tanh rj) (Real.tanh rh)) rk := by
  rw [funext fun x ↦ spVertexTriangleArea_comm_23 ri rj x rh]
  refine (hasDerivAt_spVertexTriangleArea_second hi hk hj hh).congr_deriv ?_
  rw [tetraQ2_comm_23 ri rk rj rh, show ri + rk + rj = ri + rj + rk by ring]

/-- **Off-diagonal partial derivative `∂Area(△_i)/∂r_h` of the vertex-triangle area** for positive
radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spVertexTriangleArea_fourth {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea ri rj rk x)
      (-(Real.cosh rj * Real.cosh rk) /
        (Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rh) *
          Real.cosh (ri + rk + rh)) *
        polyO (Real.tanh ri) (Real.tanh rh) (Real.tanh rj) (Real.tanh rk)) rh := by
  rw [funext fun x ↦ spVertexTriangleArea_comm_24 ri rj rk x]
  refine (hasDerivAt_spVertexTriangleArea_second hi hh hk hj).congr_deriv ?_
  have hq : tetraQ2 ri rh rk rj = tetraQ2 ri rj rk rh := by
    rw [tetraQ2_comm_23, tetraQ2_comm_34, tetraQ2_comm_23]
  rw [hq, show ri + rh + rk = ri + rk + rh by ring, show ri + rh + rj = ri + rj + rh by ring,
    polyO_comm_34]; ring

/-- **Diagonal partial derivative `∂Area(△_i)/∂r_i` of the vertex-triangle area** for positive radii
`ri, rj, rk, rh`. -/
theorem hasDerivAt_spVertexTriangleArea_first {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea x rj rk rh) (spAreaPartialDiag ri rj rk rh) ri := by
  rw [funext fun x ↦ spVertexTriangleArea_def x rj rk rh, spAreaPartialDiag_def]
  have hd1 := hasDerivAt_spDihedralAngle_first hi hj hk hh
  have hd2 := hasDerivAt_spDihedralAngle_first hi hk hj hh
  have hd3 := hasDerivAt_spDihedralAngle_first hi hh hj hk
  refine ((hd1.add hd2).add hd3).const_sub Real.pi |>.congr_deriv ?_
  have hq24 : tetraQ2 ri rh rj rk = tetraQ2 ri rj rk rh := by
    rw [tetraQ2_comm_23, tetraQ2_comm_34, tetraQ2_comm_23]
  rw [tetraQ2_comm_23 ri rk rj rh, hq24, show ri + rk + rj = ri + rj + rk by ring,
    show ri + rh + rj = ri + rj + rh by ring, show ri + rh + rk = ri + rk + rh by ring]

private lemma hasDerivAt_spVertexTriangleArea_third_offDiag {ri rj rk rh : ℝ} (hi : 0 < ri)
    (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea ri rj x rh) (spAreaPartialOffDiag ri rk rj rh) rk := by
  refine (hasDerivAt_spVertexTriangleArea_third hi hj hk hh).congr_deriv ?_
  rw [spAreaPartialOffDiag_def, tetraQ2_comm_23 ri rk rj rh,
    show ri + rk + rj = ri + rj + rk by ring]

private lemma hasDerivAt_spVertexTriangleArea_fourth_offDiag {ri rj rk rh : ℝ} (hi : 0 < ri)
    (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spVertexTriangleArea ri rj rk x) (spAreaPartialOffDiag ri rh rj rk) rh := by
  refine (hasDerivAt_spVertexTriangleArea_fourth hi hj hk hh).congr_deriv ?_
  have hq : tetraQ2 ri rh rj rk = tetraQ2 ri rj rk rh := by
    rw [tetraQ2_comm_23, tetraQ2_comm_34, tetraQ2_comm_23]
  rw [spAreaPartialOffDiag_def, hq, show ri + rh + rj = ri + rj + rh by ring,
    show ri + rh + rk = ri + rk + rh by ring]

/-- Strict positivity of `polyO` on `(0, 1)⁴`. -/
theorem polyO_pos {ti tj tk th : ℝ} (hti : ti ∈ Set.Ioo 0 1) (htj : tj ∈ Set.Ioo 0 1)
    (htk : tk ∈ Set.Ioo 0 1) (hth : th ∈ Set.Ioo 0 1) :
    0 < polyO ti tj tk th := by
  have hti0 := hti.1; have htj0 := htj.1
  have htk0 := htk.1; have htk1 := htk.2; have hth0 := hth.1; have hth1 := hth.2
  rw [polyO_def]
  nlinarith [show (tk - th) ^ 2 < 1 by nlinarith,
    mul_pos hti0 (add_pos (add_pos htj0 htk0) hth0),
    mul_pos htj0 (add_pos (add_pos hti0 htk0) hth0)]

/-- Strict negativity of `spAreaPartialOffDiag` for positive radii. -/
theorem spAreaPartialOffDiag_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : spAreaPartialOffDiag ri rj rk rh < 0 := by
  rw [spAreaPartialOffDiag_def, neg_div, neg_mul]
  have := polyO_pos (tanh_mem_Ioo_of_pos hi) (tanh_mem_Ioo_of_pos hj)
    (tanh_mem_Ioo_of_pos hk) (tanh_mem_Ioo_of_pos hh)
  have := Real.cosh_pos rk; have := Real.cosh_pos rh
  have := Real.cosh_pos (ri + rj + rk); have := Real.cosh_pos (ri + rj + rh)
  have := tetraQ2_pos hi hj hk hh
  exact neg_neg_of_pos (by positivity)

/-- Strict negativity of `spAreaPartialDiag` for positive radii. -/
theorem spAreaPartialDiag_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : spAreaPartialDiag ri rj rk rh < 0 := by
  rw [spAreaPartialDiag_def]
  have := polyH_pos (tanh_mem_Ioo_of_pos hi) (tanh_mem_Ioo_of_pos hj)
    (tanh_mem_Ioo_of_pos hk) (tanh_mem_Ioo_of_pos hh)
  have := polyH_pos (tanh_mem_Ioo_of_pos hi) (tanh_mem_Ioo_of_pos hk)
    (tanh_mem_Ioo_of_pos hj) (tanh_mem_Ioo_of_pos hh)
  have := polyH_pos (tanh_mem_Ioo_of_pos hi) (tanh_mem_Ioo_of_pos hh)
    (tanh_mem_Ioo_of_pos hj) (tanh_mem_Ioo_of_pos hk)
  have := Real.cosh_pos rj; have := Real.cosh_pos rk; have := Real.cosh_pos rh
  have := Real.cosh_pos (ri + rj + rk); have := Real.cosh_pos (ri + rj + rh)
  have := Real.cosh_pos (ri + rk + rh); have := tetraQ2_pos hi hj hk hh
  exact neg_neg_of_pos (by positivity)

/-- Strict negativity of `∂Area(△_i)/∂r_j` for positive radii. -/
theorem deriv_spVertexTriangleArea_second_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : deriv (fun x ↦ spVertexTriangleArea ri x rk rh) rj < 0 := by
  rw [(hasDerivAt_spVertexTriangleArea_second hi hj hk hh).deriv, ← spAreaPartialOffDiag_def]
  exact spAreaPartialOffDiag_neg hi hj hk hh

/-- Strict negativity of `∂Area(△_i)/∂r_k` for positive radii. -/
theorem deriv_spVertexTriangleArea_third_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : deriv (fun x ↦ spVertexTriangleArea ri rj x rh) rk < 0 := by
  rw [(hasDerivAt_spVertexTriangleArea_third_offDiag hi hj hk hh).deriv]
  exact spAreaPartialOffDiag_neg hi hk hj hh

/-- Strict negativity of `∂Area(△_i)/∂r_h` for positive radii. -/
theorem deriv_spVertexTriangleArea_fourth_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : deriv (fun x ↦ spVertexTriangleArea ri rj rk x) rh < 0 := by
  rw [(hasDerivAt_spVertexTriangleArea_fourth_offDiag hi hj hk hh).deriv]
  exact spAreaPartialOffDiag_neg hi hh hj hk

/-- Strict negativity of `∂Area(△_i)/∂r_i` for positive radii. -/
theorem deriv_spVertexTriangleArea_first_neg {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) : deriv (fun x ↦ spVertexTriangleArea x rj rk rh) ri < 0 := by
  rw [(hasDerivAt_spVertexTriangleArea_first hi hj hk hh).deriv]
  exact spAreaPartialDiag_neg hi hj hk hh

/-- Reciprocity `∂Area(△_i)/∂r_j = ∂Area(△_j)/∂r_i` for positive radii. -/
theorem deriv_spVertexTriangleArea_comm {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    deriv (fun x ↦ spVertexTriangleArea ri x rk rh) rj =
      deriv (fun x ↦ spVertexTriangleArea rj x rk rh) ri := by
  rw [(hasDerivAt_spVertexTriangleArea_second hi hj hk hh).deriv,
    (hasDerivAt_spVertexTriangleArea_second hj hi hk hh).deriv,
    ← spAreaPartialOffDiag_def, ← spAreaPartialOffDiag_def, spAreaPartialOffDiag_comm_front]

private lemma strictAntiOn_Ioi_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hd : ∀ x > 0, HasDerivAt f (f' x) x) (hneg : ∀ x > 0, f' x < 0) :
    StrictAntiOn f (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hd x hx).deriv]; exact hneg x hx

/-- `spVertexTriangleArea` is strictly decreasing in its first radius on `(0, ∞)`. -/
theorem strictAntiOn_spVertexTriangleArea_first {rj rk rh : ℝ} (hj : 0 < rj) (hk : 0 < rk)
    (hh : 0 < rh) : StrictAntiOn (fun x ↦ spVertexTriangleArea x rj rk rh) (Set.Ioi 0) :=
  strictAntiOn_Ioi_of_hasDerivAt_neg
    (fun _ hx ↦ hasDerivAt_spVertexTriangleArea_first hx hj hk hh)
    (fun _ hx ↦ spAreaPartialDiag_neg hx hj hk hh)

/-- `spVertexTriangleArea` is strictly decreasing in its second radius on `(0, ∞)`. -/
theorem strictAntiOn_spVertexTriangleArea_second {ri rk rh : ℝ} (hi : 0 < ri) (hk : 0 < rk)
    (hh : 0 < rh) : StrictAntiOn (fun x ↦ spVertexTriangleArea ri x rk rh) (Set.Ioi 0) :=
  strictAntiOn_Ioi_of_hasDerivAt_neg
    (fun _ hx ↦ (spAreaPartialOffDiag_def ri _ rk rh).symm ▸
      hasDerivAt_spVertexTriangleArea_second hi hx hk hh)
    (fun _ hx ↦ spAreaPartialOffDiag_neg hi hx hk hh)

/-- `spVertexTriangleArea` is strictly decreasing in its third radius on `(0, ∞)`. -/
theorem strictAntiOn_spVertexTriangleArea_third {ri rj rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hh : 0 < rh) : StrictAntiOn (fun x ↦ spVertexTriangleArea ri rj x rh) (Set.Ioi 0) :=
  strictAntiOn_Ioi_of_hasDerivAt_neg
    (fun _ hx ↦ hasDerivAt_spVertexTriangleArea_third_offDiag hi hj hx hh)
    (fun _ hx ↦ spAreaPartialOffDiag_neg hi hx hj hh)

/-- `spVertexTriangleArea` is strictly decreasing in its fourth radius on `(0, ∞)`. -/
theorem strictAntiOn_spVertexTriangleArea_fourth {ri rj rk : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) : StrictAntiOn (fun x ↦ spVertexTriangleArea ri rj rk x) (Set.Ioi 0) :=
  strictAntiOn_Ioi_of_hasDerivAt_neg
    (fun _ hx ↦ hasDerivAt_spVertexTriangleArea_fourth_offDiag hi hj hk hx)
    (fun _ hx ↦ spAreaPartialOffDiag_neg hi hx hj hk)

/-- Coordinatewise monotonicity of `spVertexTriangleArea` on `(0, ∞)⁴`: increasing any of the four
positive radii decreases `spVertexTriangleArea`. -/
theorem spVertexTriangleArea_le_of_le {ri₁ rj₁ rk₁ rh₁ ri₂ rj₂ rk₂ rh₂ : ℝ}
    (hi₁ : 0 < ri₁) (hj₁ : 0 < rj₁) (hk₁ : 0 < rk₁) (hh₁ : 0 < rh₁)
    (hi : ri₁ ≤ ri₂) (hj : rj₁ ≤ rj₂) (hk : rk₁ ≤ rk₂) (hh : rh₁ ≤ rh₂) :
    spVertexTriangleArea ri₂ rj₂ rk₂ rh₂ ≤ spVertexTriangleArea ri₁ rj₁ rk₁ rh₁ := by
  have hi₂ := hi₁.trans_le hi; have hj₂ := hj₁.trans_le hj
  have hk₂ := hk₁.trans_le hk; have hh₂ := hh₁.trans_le hh
  exact (((strictAntiOn_spVertexTriangleArea_first hj₂ hk₂ hh₂).antitoneOn hi₁ hi₂ hi).trans
    ((strictAntiOn_spVertexTriangleArea_second hi₁ hk₂ hh₂).antitoneOn hj₁ hj₂ hj)).trans
    (((strictAntiOn_spVertexTriangleArea_third hi₁ hj₁ hh₂).antitoneOn hk₁ hk₂ hk).trans
      ((strictAntiOn_spVertexTriangleArea_fourth hi₁ hj₁ hk₁).antitoneOn hh₁ hh₂ hh))

end AreaPartialDerivatives

/-! ### 2. Single-Tetrahedron Area Jacobian and Strict Diagonal Dominance -/

section AreaJacobian

/-- Key polynomial diagonal-dominance inequality `-H_j + 2 O_j (1 - t_j²) < 0` on `(0, 1)⁴`. -/
theorem neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg {ti tj tk th : ℝ}
    (hti : ti ∈ Set.Ioo 0 1) (htj : tj ∈ Set.Ioo 0 1)
    (htk : tk ∈ Set.Ioo 0 1) (hth : th ∈ Set.Ioo 0 1) :
    -polyH ti tj tk th + 2 * polyO ti tj tk th * (1 - tj ^ 2) < 0 := by
  have hti0 := hti.1; have htj0 := htj.1; have htj1 := htj.2
  have htk0 := htk.1; have htk1 := htk.2; have hth0 := hth.1; have hth1 := hth.2
  rw [show -polyH ti tj tk th + 2 * polyO ti tj tk th * (1 - tj ^ 2) =
      -((tk - th) ^ 2 + tj * tk * (1 - tj * tk) + tj * th * (1 - tj * th) +
        2 * ti ^ 2 * tj ^ 2 + 2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th +
        2 * ti ^ 2 * tk * th + 3 * ti * tj ^ 2 * tk + 3 * ti * tj ^ 2 * th +
        4 * tj ^ 2 * tk * th + 2 * ti * tj ^ 3 + tj ^ 3 * tk + tj ^ 3 * th +
        4 * ti * tj * tk * th + 2 * tj ^ 2 + 2 * ti * tj + ti * tk + ti * th) by
    rw [polyH_def, polyO_def]; ring]
  have hrest : 0 < 2 * ti ^ 2 * tj ^ 2 + 2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th +
      2 * ti ^ 2 * tk * th + 3 * ti * tj ^ 2 * tk + 3 * ti * tj ^ 2 * th +
      4 * tj ^ 2 * tk * th + 2 * ti * tj ^ 3 + tj ^ 3 * tk + tj ^ 3 * th +
      4 * ti * tj * tk * th + 2 * tj ^ 2 + 2 * ti * tj + ti * tk + ti * th := by positivity
  linarith [sq_nonneg (tk - th),
    mul_pos (mul_pos htj0 htk0) (show 0 < 1 - tj * tk by nlinarith),
    mul_pos (mul_pos htj0 hth0) (show 0 < 1 - tj * th by nlinarith)]

/-- Closed-form row diagonal dominance `∂_j Area + ∂_k Area + ∂_h Area - ∂_i Area > 0` in terms of
`spAreaPartialOffDiag` and `spAreaPartialDiag`. -/
theorem spAreaPartialOffDiag_sum_sub_diag_pos {ri rj rk rh : ℝ} (hi : 0 < ri) (hj : 0 < rj)
    (hk : 0 < rk) (hh : 0 < rh) :
    0 < spAreaPartialOffDiag ri rj rk rh + spAreaPartialOffDiag ri rk rj rh +
      spAreaPartialOffDiag ri rh rj rk - spAreaPartialDiag ri rj rk rh := by
  have hti_mem := tanh_mem_Ioo_of_pos hi; have htj_mem := tanh_mem_Ioo_of_pos hj
  have htk_mem := tanh_mem_Ioo_of_pos hk; have hth_mem := tanh_mem_Ioo_of_pos hh
  let ti := Real.tanh ri; let tj := Real.tanh rj
  let tk := Real.tanh rk; let th := Real.tanh rh
  have hti := hti_mem.1; have htj := htj_mem.1; have htk := htk_mem.1; have hth := hth_mem.1
  let L1 := ti * tj + ti * tk + tj * tk + 1
  let L2 := ti * tj + ti * th + tj * th + 1
  let L3 := ti * tk + ti * th + tk * th + 1
  have hL1 : 0 < L1 := by positivity
  have hL2 : 0 < L2 := by positivity
  have hL3 : 0 < L3 := by positivity
  have hdom_j : 0 < polyH ti tj tk th - 2 * polyO ti tj tk th * (1 - tj ^ 2) := by
    linarith [neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg hti_mem htj_mem htk_mem hth_mem]
  have hdom_k : 0 < polyH ti tk tj th - 2 * polyO ti tk tj th * (1 - tk ^ 2) := by
    linarith [neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg hti_mem htk_mem htj_mem hth_mem]
  have hdom_h : 0 < polyH ti th tj tk - 2 * polyO ti th tj tk * (1 - th ^ 2) := by
    linarith [neg_polyH_add_two_mul_polyO_mul_one_sub_sq_neg hti_mem hth_mem htj_mem htk_mem]
  have hq2 := tetraQ2_pos hi hj hk hh
  have hq24 : tetraQ2 ri rh rj rk = tetraQ2 ri rj rk rh := by
    rw [tetraQ2_comm_23, tetraQ2_comm_34, tetraQ2_comm_23]
  have heq :
      spAreaPartialOffDiag ri rj rk rh + spAreaPartialOffDiag ri rk rj rh +
          spAreaPartialOffDiag ri rh rj rk - spAreaPartialDiag ri rj rk rh =
        Real.cosh ri * Real.cosh rj ^ 2 * Real.cosh rk ^ 2 * Real.cosh rh ^ 2 /
          (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
            Real.cosh (ri + rj + rh) * Real.cosh (ri + rk + rh)) *
          ((polyH ti tj tk th - 2 * polyO ti tj tk th * (1 - tj ^ 2)) * L3 +
            (polyH ti tk tj th - 2 * polyO ti tk tj th * (1 - tk ^ 2)) * L2 +
            (polyH ti th tj tk - 2 * polyO ti th tj tk * (1 - th ^ 2)) * L1) := by
    dsimp only [L1, L2, L3, ti, tj, tk, th] at hL1 hL2 hL3 ⊢
    rw [spAreaPartialOffDiag_def, spAreaPartialOffDiag_def, spAreaPartialOffDiag_def,
      spAreaPartialDiag_def, tetraQ2_comm_23 ri rk rj rh, hq24,
      show ri + rk + rj = ri + rj + rk by ring, show ri + rh + rj = ri + rj + rh by ring,
      show ri + rh + rk = ri + rk + rh by ring,
      cosh_add_three_eq_mul_tanh ri rj rk, cosh_add_three_eq_mul_tanh ri rj rh,
      cosh_add_three_eq_mul_tanh ri rk rh,
      Real.one_sub_tanh_sq rj, Real.one_sub_tanh_sq rk, Real.one_sub_tanh_sq rh]
    field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne',
      (Real.cosh_pos rh).ne', (Real.sqrt_pos.mpr hq2).ne', hL1.ne', hL2.ne', hL3.ne']
    ring
  rw [heq]
  have := Real.cosh_pos ri; have := Real.cosh_pos rj
  have := Real.cosh_pos rk; have := Real.cosh_pos rh
  have := Real.cosh_pos (ri + rj + rk); have := Real.cosh_pos (ri + rj + rh)
  have := Real.cosh_pos (ri + rk + rh)
  positivity

/-- **Strict diagonal-dominance inequality for the vertex-triangle area partial derivatives**:
`∂Area(△_i)/∂r_j + ∂Area(△_i)/∂r_k + ∂Area(△_i)/∂r_h - ∂Area(△_i)/∂r_i > 0` for positive radii. -/
theorem sum_offDiag_sub_diag_deriv_spVertexTriangleArea_pos {ri rj rk rh : ℝ} (hi : 0 < ri)
    (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < deriv (fun x ↦ spVertexTriangleArea ri x rk rh) rj +
      deriv (fun x ↦ spVertexTriangleArea ri rj x rh) rk +
      deriv (fun x ↦ spVertexTriangleArea ri rj rk x) rh -
      deriv (fun x ↦ spVertexTriangleArea x rj rk rh) ri := by
  rw [(hasDerivAt_spVertexTriangleArea_second hi hj hk hh).deriv,
    (hasDerivAt_spVertexTriangleArea_third_offDiag hi hj hk hh).deriv,
    (hasDerivAt_spVertexTriangleArea_fourth_offDiag hi hj hk hh).deriv,
    (hasDerivAt_spVertexTriangleArea_first hi hj hk hh).deriv, ← spAreaPartialOffDiag_def]
  exact spAreaPartialOffDiag_sum_sub_diag_pos hi hj hk hh

private lemma fderiv_apply_single_fin4 {F : (Fin 4 → ℝ) → ℝ} {r : Fin 4 → ℝ}
    (hFD : HasFDerivAt F (fderiv ℝ F r) r) (a : Fin 4) {d : ℝ}
    (hd : HasDerivAt (fun t ↦ F (Function.update r a t)) d (r a)) :
    fderiv ℝ F r (Pi.single a 1) = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ Function.update r a t) (Pi.single a 1) (r a) := by
    rw [hasDerivAt_pi]; intro b; by_cases hba : b = a
    · subst hba; simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (r b)
    · simpa only [Function.update_of_ne hba, Pi.single_eq_of_ne hba] using
        hasDerivAt_const (r a) (r b)
  have hFD' : HasFDerivAt F (fderiv ℝ F r) (Function.update r a (r a)) := by
    rwa [Function.update_eq_self]
  exact (hFD'.comp_hasDerivAt (r a) hline).unique hd

private lemma hasFDerivAt_spVertexTriangleArea_fin4 {r : Fin 4 → ℝ} (hr : ∀ a, 0 < r a) :
    HasFDerivAt (fun z : Fin 4 → ℝ ↦ spVertexTriangleArea (z 0) (z 1) (z 2) (z 3))
      (spAreaPartialDiag (r 0) (r 1) (r 2) (r 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        spAreaPartialOffDiag (r 0) (r 1) (r 2) (r 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1 +
        spAreaPartialOffDiag (r 0) (r 2) (r 1) (r 3) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2 +
        spAreaPartialOffDiag (r 0) (r 3) (r 1) (r 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3) r := by
  let F : (Fin 4 → ℝ) → ℝ := fun z ↦ spVertexTriangleArea (z 0) (z 1) (z 2) (z 3)
  have hc (a : Fin 4) : ContDiffAt ℝ 1 (fun z : Fin 4 → ℝ ↦ z a) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).contDiff.contDiffAt
  have hFD : HasFDerivAt F (fderiv ℝ F r) r :=
    ((contDiffAt_spVertexTriangleArea_comp (hc 0) (hc 1) (hc 2) (hc 3)
      (hr 0) (hr 1) (hr 2) (hr 3)).differentiableAt one_ne_zero).hasFDerivAt
  have h0 := fderiv_apply_single_fin4 hFD 0 (by
    simpa [F] using hasDerivAt_spVertexTriangleArea_first (hr 0) (hr 1) (hr 2) (hr 3))
  have h1 := fderiv_apply_single_fin4 hFD 1 (by
    simpa [F, ← spAreaPartialOffDiag_def] using
      hasDerivAt_spVertexTriangleArea_second (hr 0) (hr 1) (hr 2) (hr 3))
  have h2 := fderiv_apply_single_fin4 hFD 2 (by
    simpa [F] using hasDerivAt_spVertexTriangleArea_third_offDiag (hr 0) (hr 1) (hr 2) (hr 3))
  have h3 := fderiv_apply_single_fin4 hFD 3 (by
    simpa [F] using hasDerivAt_spVertexTriangleArea_fourth_offDiag (hr 0) (hr 1) (hr 2) (hr 3))
  refine hFD.congr_fderiv ?_
  ext v
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
      v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by ext b; fin_cases b <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, h0, h1, h2, h3, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
  ring

/-- **Compositional Fréchet derivative of `spVertexTriangleArea`** along four positive
Fréchet-differentiable maps `f₁, f₂, f₃, f₄ : E → ℝ`. -/
theorem hasFDerivAt_spVertexTriangleArea_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {f₁' f₂' f₃' f₄' : E →L[ℝ] ℝ} {x : E}
    (hf₁ : HasFDerivAt f₁ f₁' x) (hf₂ : HasFDerivAt f₂ f₂' x)
    (hf₃ : HasFDerivAt f₃ f₃' x) (hf₄ : HasFDerivAt f₄ f₄' x)
    (h₁ : 0 < f₁ x) (h₂ : 0 < f₂ x) (h₃ : 0 < f₃ x) (h₄ : 0 < f₄ x) :
    HasFDerivAt (fun z ↦ spVertexTriangleArea (f₁ z) (f₂ z) (f₃ z) (f₄ z))
      (spAreaPartialDiag (f₁ x) (f₂ x) (f₃ x) (f₄ x) • f₁' +
        spAreaPartialOffDiag (f₁ x) (f₂ x) (f₃ x) (f₄ x) • f₂' +
        spAreaPartialOffDiag (f₁ x) (f₃ x) (f₂ x) (f₄ x) • f₃' +
        spAreaPartialOffDiag (f₁ x) (f₄ x) (f₂ x) (f₃ x) • f₄') x := by
  let Φ : E → Fin 4 → ℝ := fun z a ↦
    match a with | 0 => f₁ z | 1 => f₂ z | 2 => f₃ z | 3 => f₄ z
  let Φ' : E →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun a ↦
    match a with | 0 => f₁' | 1 => f₂' | 2 => f₃' | 3 => f₄'
  have hΦ_pos : ∀ a : Fin 4, 0 < Φ x a := fun a ↦ by fin_cases a <;> assumption
  have hΦ_fd : HasFDerivAt Φ Φ' x := hasFDerivAt_pi.mpr fun a ↦ by fin_cases a <;> assumption
  refine ((hasFDerivAt_spVertexTriangleArea_fin4 hΦ_pos).comp x hΦ_fd).congr_fderiv ?_
  ext v
  simp only [Φ, Φ', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]

/-- Fréchet derivative of `(r : V → ℝ) ↦ spVertexTriangleArea (r i) (r j) (r k) (r h)` expressed
via `coordLinearForm` on a finite vertex set `V`. -/
theorem hasFDerivAt_spVertexTriangleArea_coordLinearForm {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → ℝ} {i j k h : V} (hi : 0 < r i) (hj : 0 < r j) (hk : 0 < r k) (hh : 0 < r h) :
    HasFDerivAt (fun z : V → ℝ ↦ spVertexTriangleArea (z i) (z j) (z k) (z h))
      (coordLinearForm
        (Pi.single i (spAreaPartialDiag (r i) (r j) (r k) (r h)) +
          Pi.single j (spAreaPartialOffDiag (r i) (r j) (r k) (r h)) +
          Pi.single k (spAreaPartialOffDiag (r i) (r k) (r j) (r h)) +
          Pi.single h (spAreaPartialOffDiag (r i) (r h) (r j) (r k)))) r := by
  refine (hasFDerivAt_spVertexTriangleArea_comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) k).hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) h).hasFDerivAt
    hi hj hk hh).congr_fderiv ?_
  ext v
  simp only [coordLinearForm_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The 4-vertex area map `r ↦ (Area(△_0), Area(△_1), Area(△_2), Area(△_3))` of a single
generalized sphere-packing tetrahedron on `Fin 4 → ℝ`. -/
noncomputable def spVertexTriangleAreaVec (r : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => spVertexTriangleArea (r 0) (r 1) (r 2) (r 3)
  | 1 => spVertexTriangleArea (r 1) (r 0) (r 2) (r 3)
  | 2 => spVertexTriangleArea (r 2) (r 0) (r 1) (r 3)
  | 3 => spVertexTriangleArea (r 3) (r 0) (r 1) (r 2)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.spVertexTriangleAreaVec`. -/
lemma spVertexTriangleAreaVec_def (r : Fin 4 → ℝ) (a : Fin 4) :
    spVertexTriangleAreaVec r a =
      match a with
      | 0 => spVertexTriangleArea (r 0) (r 1) (r 2) (r 3)
      | 1 => spVertexTriangleArea (r 1) (r 0) (r 2) (r 3)
      | 2 => spVertexTriangleArea (r 2) (r 0) (r 1) (r 3)
      | 3 => spVertexTriangleArea (r 3) (r 0) (r 1) (r 2) := rfl

/-- Zeroth coordinate of `spVertexTriangleAreaVec`. -/
@[simp, grind =]
theorem spVertexTriangleAreaVec_zero (r : Fin 4 → ℝ) :
    spVertexTriangleAreaVec r 0 = spVertexTriangleArea (r 0) (r 1) (r 2) (r 3) := rfl

/-- First coordinate of `spVertexTriangleAreaVec`. -/
@[simp, grind =]
theorem spVertexTriangleAreaVec_one (r : Fin 4 → ℝ) :
    spVertexTriangleAreaVec r 1 = spVertexTriangleArea (r 1) (r 0) (r 2) (r 3) := rfl

/-- Second coordinate of `spVertexTriangleAreaVec`. -/
@[simp, grind =]
theorem spVertexTriangleAreaVec_two (r : Fin 4 → ℝ) :
    spVertexTriangleAreaVec r 2 = spVertexTriangleArea (r 2) (r 0) (r 1) (r 3) := rfl

/-- Third coordinate of `spVertexTriangleAreaVec`. -/
@[simp, grind =]
theorem spVertexTriangleAreaVec_three (r : Fin 4 → ℝ) :
    spVertexTriangleAreaVec r 3 = spVertexTriangleArea (r 3) (r 0) (r 1) (r 2) := rfl

/-- `C^∞` smoothness of `spVertexTriangleAreaVec` on `tetraAdmissibleSpace`. -/
theorem contDiffOn_spVertexTriangleAreaVec :
    ContDiffOn ℝ (⊤ : ℕ∞) spVertexTriangleAreaVec tetraAdmissibleSpace := by
  rw [tetraAdmissibleSpace_eq_posOrthant, contDiffOn_pi]
  intro a r hr
  have hc (b : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z b) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) b).contDiff.contDiffAt
  fin_cases a <;>
    exact (contDiffAt_spVertexTriangleArea_comp (hc _) (hc _) (hc _) (hc _)
      (hr _) (hr _) (hr _) (hr _)).contDiffWithinAt

/-- The `4 × 4` single-tetrahedron vertex-triangle area Jacobian matrix `Λ_σ(r)` on `Fin 4`. -/
noncomputable def tetraAreaJacobian (r : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => spAreaPartialDiag (r 0) (r 1) (r 2) (r 3)
    | 0, 1 => spAreaPartialOffDiag (r 0) (r 1) (r 2) (r 3)
    | 0, 2 => spAreaPartialOffDiag (r 0) (r 2) (r 1) (r 3)
    | 0, 3 => spAreaPartialOffDiag (r 0) (r 3) (r 1) (r 2)
    | 1, 0 => spAreaPartialOffDiag (r 1) (r 0) (r 2) (r 3)
    | 1, 1 => spAreaPartialDiag (r 1) (r 0) (r 2) (r 3)
    | 1, 2 => spAreaPartialOffDiag (r 1) (r 2) (r 0) (r 3)
    | 1, 3 => spAreaPartialOffDiag (r 1) (r 3) (r 0) (r 2)
    | 2, 0 => spAreaPartialOffDiag (r 2) (r 0) (r 1) (r 3)
    | 2, 1 => spAreaPartialOffDiag (r 2) (r 1) (r 0) (r 3)
    | 2, 2 => spAreaPartialDiag (r 2) (r 0) (r 1) (r 3)
    | 2, 3 => spAreaPartialOffDiag (r 2) (r 3) (r 0) (r 1)
    | 3, 0 => spAreaPartialOffDiag (r 3) (r 0) (r 1) (r 2)
    | 3, 1 => spAreaPartialOffDiag (r 3) (r 1) (r 0) (r 2)
    | 3, 2 => spAreaPartialOffDiag (r 3) (r 2) (r 0) (r 1)
    | 3, 3 => spAreaPartialDiag (r 3) (r 0) (r 1) (r 2)

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetraAreaJacobian`. -/
lemma tetraAreaJacobian_def (r : Fin 4 → ℝ) (a b : Fin 4) :
    tetraAreaJacobian r a b =
      match a, b with
      | 0, 0 => spAreaPartialDiag (r 0) (r 1) (r 2) (r 3)
      | 0, 1 => spAreaPartialOffDiag (r 0) (r 1) (r 2) (r 3)
      | 0, 2 => spAreaPartialOffDiag (r 0) (r 2) (r 1) (r 3)
      | 0, 3 => spAreaPartialOffDiag (r 0) (r 3) (r 1) (r 2)
      | 1, 0 => spAreaPartialOffDiag (r 1) (r 0) (r 2) (r 3)
      | 1, 1 => spAreaPartialDiag (r 1) (r 0) (r 2) (r 3)
      | 1, 2 => spAreaPartialOffDiag (r 1) (r 2) (r 0) (r 3)
      | 1, 3 => spAreaPartialOffDiag (r 1) (r 3) (r 0) (r 2)
      | 2, 0 => spAreaPartialOffDiag (r 2) (r 0) (r 1) (r 3)
      | 2, 1 => spAreaPartialOffDiag (r 2) (r 1) (r 0) (r 3)
      | 2, 2 => spAreaPartialDiag (r 2) (r 0) (r 1) (r 3)
      | 2, 3 => spAreaPartialOffDiag (r 2) (r 3) (r 0) (r 1)
      | 3, 0 => spAreaPartialOffDiag (r 3) (r 0) (r 1) (r 2)
      | 3, 1 => spAreaPartialOffDiag (r 3) (r 1) (r 0) (r 2)
      | 3, 2 => spAreaPartialOffDiag (r 3) (r 2) (r 0) (r 1)
      | 3, 3 => spAreaPartialDiag (r 3) (r 0) (r 1) (r 2) := rfl

/-- **Fréchet derivative of `spVertexTriangleAreaVec`** on `tetraAdmissibleSpace`: the Jacobian of
`spVertexTriangleAreaVec` at `r ∈ tetraAdmissibleSpace` is `tetraAreaJacobian r`. -/
theorem hasFDerivAt_spVertexTriangleAreaVec {r : Fin 4 → ℝ} (hr : r ∈ tetraAdmissibleSpace) :
    HasFDerivAt spVertexTriangleAreaVec
      (tetraAreaJacobian r).mulVecLin.toContinuousLinearMap r := by
  have hpos : ∀ a : Fin 4, 0 < r a := hr.1
  have hp (b : Fin 4) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) b).hasFDerivAt (x := r)
  refine hasFDerivAt_pi'' fun a ↦ ?_
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  rcases ha with rfl | rfl | rfl | rfl
  · refine (hasFDerivAt_spVertexTriangleArea_comp (hp 0) (hp 1) (hp 2) (hp 3)
      (hpos 0) (hpos 1) (hpos 2) (hpos 3)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, tetraAreaJacobian_def]
  · refine (hasFDerivAt_spVertexTriangleArea_comp (hp 1) (hp 0) (hp 2) (hp 3)
      (hpos 1) (hpos 0) (hpos 2) (hpos 3)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, tetraAreaJacobian_def]; ring
  · refine (hasFDerivAt_spVertexTriangleArea_comp (hp 2) (hp 0) (hp 1) (hp 3)
      (hpos 2) (hpos 0) (hpos 1) (hpos 3)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, tetraAreaJacobian_def]; ring
  · refine (hasFDerivAt_spVertexTriangleArea_comp (hp 3) (hp 0) (hp 1) (hp 2)
      (hpos 3) (hpos 0) (hpos 1) (hpos 2)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, tetraAreaJacobian_def]; ring

/-- **Symmetry of the single-tetrahedron area Jacobian** `tetraAreaJacobian r`. -/
theorem tetraAreaJacobian_isSymm (r : Fin 4 → ℝ) : (tetraAreaJacobian r).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.transpose_apply, tetraAreaJacobian_def] <;>
    exact spAreaPartialOffDiag_comm_front _ _ _ _

/-- **Negative definiteness of the single-tetrahedron area Jacobian**: for every
`r ∈ tetraAdmissibleSpace`, `-tetraAreaJacobian r` is positive definite. -/
theorem neg_tetraAreaJacobian_posDef {r : Fin 4 → ℝ} (hr : r ∈ tetraAdmissibleSpace) :
    (-tetraAreaJacobian r).PosDef := by
  have hpos : ∀ a : Fin 4, 0 < r a := hr.1
  refine neg_posDef_of_isSymm_strictNegDiagDominant (tetraAreaJacobian_isSymm r) ?_ ?_ ?_
  · intro a
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    rcases ha with rfl | rfl | rfl | rfl
    · have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ tetraAreaJacobian r 0 j)
        (Finset.mem_univ 0)
      simp only [Fin.sum_univ_four, tetraAreaJacobian_def] at htot ⊢
      linarith [spAreaPartialOffDiag_sum_sub_diag_pos (hpos 0) (hpos 1) (hpos 2) (hpos 3)]
    · have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ tetraAreaJacobian r 1 j)
        (Finset.mem_univ 1)
      simp only [Fin.sum_univ_four, tetraAreaJacobian_def] at htot ⊢
      linarith [spAreaPartialOffDiag_sum_sub_diag_pos (hpos 1) (hpos 0) (hpos 2) (hpos 3)]
    · have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ tetraAreaJacobian r 2 j)
        (Finset.mem_univ 2)
      simp only [Fin.sum_univ_four, tetraAreaJacobian_def] at htot ⊢
      linarith [spAreaPartialOffDiag_sum_sub_diag_pos (hpos 2) (hpos 0) (hpos 1) (hpos 3)]
    · have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 4 ↦ tetraAreaJacobian r 3 j)
        (Finset.mem_univ 3)
      simp only [Fin.sum_univ_four, tetraAreaJacobian_def] at htot ⊢
      linarith [spAreaPartialOffDiag_sum_sub_diag_pos (hpos 3) (hpos 0) (hpos 1) (hpos 2)]
  · intro a b hab; fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd rfl hab
      | exact (spAreaPartialOffDiag_neg (hpos _) (hpos _) (hpos _) (hpos _)).le
  · intro a; fin_cases a <;> exact spAreaPartialDiag_neg (hpos _) (hpos _) (hpos _) (hpos _)

end AreaJacobian

/-! ### 3. Uniform and Collar Vertex-Triangle Area Lower Bounds -/

section AreaLowerBounds

/-- Sharp uniform lower bound `C₁^sharp(M) = π - 3 arccos((1 + tanh² M) / (1 + 3 tanh² M))` on the
vertex-triangle area for radii in `(0, M]`, attained at `(M, M, M, M)`. -/
noncomputable def areaLowerBoundSharp (M : ℝ) : ℝ :=
  Real.pi - 3 * Real.arccos ((1 + Real.tanh M ^ 2) / (1 + 3 * Real.tanh M ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2309_01205.areaLowerBoundSharp`. -/
lemma areaLowerBoundSharp_def (M : ℝ) :
    areaLowerBoundSharp M =
      Real.pi - 3 * Real.arccos ((1 + Real.tanh M ^ 2) / (1 + 3 * Real.tanh M ^ 2)) := rfl

/-- Collar lower bound `C₂(M, c) = Area(c, M, M, M)` on the vertex-triangle area when `r_i < c` and
`r_j, r_k, r_h ≤ M`. -/
noncomputable def areaLowerBoundCollar (M c : ℝ) : ℝ :=
  Real.pi - 3 * Real.arccos
    (1 / 2 + (1 - Real.tanh c ^ 2) / (2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M)))

/-- Definitional unfolding of `Papers.arxiv_2309_01205.areaLowerBoundCollar`. -/
lemma areaLowerBoundCollar_def (M c : ℝ) :
    areaLowerBoundCollar M c =
      Real.pi - 3 * Real.arccos
        (1 / 2 + (1 - Real.tanh c ^ 2) /
          (2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M))) := rfl

/-- Evaluation of `spVertexTriangleArea` at equal positive radii `(M, M, M, M)` gives
`areaLowerBoundSharp M`. -/
theorem spVertexTriangleArea_const_eq {M : ℝ} (hM : 0 < M) :
    spVertexTriangleArea M M M M = areaLowerBoundSharp M := by
  rw [spVertexTriangleArea_def, spDihedralAngle_eq_arccos_tanh_form hM hM hM hM,
    areaLowerBoundSharp_def]
  have hden_pos : 0 < 3 * Real.tanh M ^ 2 + 1 := by positivity
  rw [show (Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M + 1) *
        (Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M + 1) =
      (3 * Real.tanh M ^ 2 + 1) ^ 2 by ring,
    Real.sqrt_sq hden_pos.le,
    show (2 - Real.tanh M ^ 2 - Real.tanh M ^ 2 + Real.tanh M * Real.tanh M +
        Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M) /
        (2 * (3 * Real.tanh M ^ 2 + 1)) =
      (1 + Real.tanh M ^ 2) / (1 + 3 * Real.tanh M ^ 2) by
      field_simp [hden_pos.ne', show 1 + 3 * Real.tanh M ^ 2 ≠ 0 by positivity]; ring]; ring

/-- Strict positivity of `areaLowerBoundSharp M` for `0 < M`. -/
theorem areaLowerBoundSharp_pos {M : ℝ} (hM : 0 < M) : 0 < areaLowerBoundSharp M := by
  rw [← spVertexTriangleArea_const_eq hM]; exact spVertexTriangleArea_pos hM hM hM hM

/-- Global continuity of `areaLowerBoundSharp` on `ℝ`. -/
theorem continuous_areaLowerBoundSharp : Continuous areaLowerBoundSharp := by
  rw [funext areaLowerBoundSharp_def]
  refine continuous_const.sub (continuous_const.mul (Real.continuous_arccos.comp ?_))
  exact (continuous_const.add (Real.continuous_tanh.pow 2)).div
    (continuous_const.add (continuous_const.mul (Real.continuous_tanh.pow 2))) fun _ ↦ by positivity

/-- Continuity of `areaLowerBoundSharp` on `(0, ∞)`. -/
theorem continuousOn_areaLowerBoundSharp : ContinuousOn areaLowerBoundSharp (Set.Ioi 0) :=
  continuous_areaLowerBoundSharp.continuousOn

/-- Strict decreasingness of `areaLowerBoundSharp` on `(0, ∞)`. -/
theorem strictAntiOn_areaLowerBoundSharp : StrictAntiOn areaLowerBoundSharp (Set.Ioi 0) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  rw [← spVertexTriangleArea_const_eq hM₁, ← spVertexTriangleArea_const_eq hM₂]
  exact (strictAntiOn_spVertexTriangleArea_first hM₂ hM₂ hM₂ hM₁ hM₂ hlt).trans_le
    (spVertexTriangleArea_le_of_le hM₁ hM₁ hM₁ hM₁ le_rfl hlt.le hlt.le hlt.le)

/-- **Sharp uniform lower bound on `spVertexTriangleArea`**: for `ri, rj, rk, rh ∈ (0, M]`,
`areaLowerBoundSharp M ≤ spVertexTriangleArea ri rj rk rh`. -/
theorem spVertexTriangleArea_ge_areaLowerBoundSharp {ri rj rk rh M : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh)
    (hiM : ri ≤ M) (hjM : rj ≤ M) (hkM : rk ≤ M) (hhM : rh ≤ M) :
    areaLowerBoundSharp M ≤ spVertexTriangleArea ri rj rk rh := by
  rw [← spVertexTriangleArea_const_eq (hi.trans_le hiM)]
  exact spVertexTriangleArea_le_of_le hi hj hk hh hiM hjM hkM hhM

/-- Strict sharp lower bound when at least one radius in `(0, M]` is strictly less than `M`. -/
theorem spVertexTriangleArea_gt_areaLowerBoundSharp_of_lt {ri rj rk rh M : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh)
    (hiM : ri ≤ M) (hjM : rj ≤ M) (hkM : rk ≤ M) (hhM : rh ≤ M)
    (hlt : ri < M ∨ rj < M ∨ rk < M ∨ rh < M) :
    areaLowerBoundSharp M < spVertexTriangleArea ri rj rk rh := by
  have hM : 0 < M := hi.trans_le hiM
  rw [← spVertexTriangleArea_const_eq hM]
  rcases hlt with h | h | h | h
  · exact (strictAntiOn_spVertexTriangleArea_first hM hM hM hi hM h).trans_le
      (spVertexTriangleArea_le_of_le hi hj hk hh le_rfl hjM hkM hhM)
  · exact (spVertexTriangleArea_le_of_le hi hM hM hM hiM le_rfl le_rfl le_rfl).trans_lt
      ((strictAntiOn_spVertexTriangleArea_second hi hM hM hj hM h).trans_le
        (spVertexTriangleArea_le_of_le hi hj hk hh le_rfl le_rfl hkM hhM))
  · exact (spVertexTriangleArea_le_of_le hi hj hM hM hiM hjM le_rfl le_rfl).trans_lt
      ((strictAntiOn_spVertexTriangleArea_third hi hj hM hk hM h).trans_le
        (spVertexTriangleArea_le_of_le hi hj hk hh le_rfl le_rfl le_rfl hhM))
  · exact (spVertexTriangleArea_le_of_le hi hj hk hM hiM hjM hkM le_rfl).trans_lt
      (strictAntiOn_spVertexTriangleArea_fourth hi hj hk hh hM h)

/-- **Strict positive lower bound on `spVertexTriangleArea`** for radii in `(0, M]`, witnessed
explicitly by `areaLowerBoundSharp (M + 1)`. -/
theorem spVertexTriangleArea_gt_areaLowerBound {ri rj rk rh M : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh)
    (hiM : ri ≤ M) (hjM : rj ≤ M) (hkM : rk ≤ M) (hhM : rh ≤ M) :
    0 < areaLowerBoundSharp (M + 1) ∧
      areaLowerBoundSharp (M + 1) < spVertexTriangleArea ri rj rk rh := by
  have hM : 0 < M := hi.trans_le hiM
  have hM1 : 0 < M + 1 := by linarith
  exact ⟨areaLowerBoundSharp_pos hM1,
    (strictAntiOn_areaLowerBoundSharp hM hM1 (by linarith)).trans_le
      (spVertexTriangleArea_ge_areaLowerBoundSharp hi hj hk hh hiM hjM hkM hhM)⟩

/-- Uniform existential form of the strict positive lower bound on `spVertexTriangleArea` for any
upper bound `M > 0`. -/
theorem exists_pos_lt_spVertexTriangleArea_of_le {M : ℝ} (hM : 0 < M) :
    ∃ C₁ > 0, ∀ {ri rj rk rh : ℝ}, 0 < ri → 0 < rj → 0 < rk → 0 < rh →
      ri ≤ M → rj ≤ M → rk ≤ M → rh ≤ M → C₁ < spVertexTriangleArea ri rj rk rh :=
  ⟨areaLowerBoundSharp (M + 1), areaLowerBoundSharp_pos (by linarith),
    fun hi hj hk hh hiM hjM hkM hhM ↦
      (spVertexTriangleArea_gt_areaLowerBound hi hj hk hh hiM hjM hkM hhM).2⟩

/-- Evaluation of `spVertexTriangleArea` at `(c, M, M, M)` for `0 < c` and `0 < M` gives
`areaLowerBoundCollar M c`. -/
theorem spVertexTriangleArea_collar_eq {M c : ℝ} (hc : 0 < c) (hM : 0 < M) :
    spVertexTriangleArea c M M M = areaLowerBoundCollar M c := by
  rw [spVertexTriangleArea_def, spDihedralAngle_eq_arccos_tanh_form hc hM hM hM,
    areaLowerBoundCollar_def]
  have hden_pos : 0 < 1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M := by
    nlinarith [Real.tanh_sq_lt_one c, sq_nonneg (Real.tanh M + Real.tanh c)]
  rw [show (Real.tanh c * Real.tanh M + Real.tanh c * Real.tanh M + Real.tanh M * Real.tanh M + 1) *
        (Real.tanh c * Real.tanh M + Real.tanh c * Real.tanh M + Real.tanh M * Real.tanh M + 1) =
      (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M) ^ 2 by ring,
    Real.sqrt_sq hden_pos.le]
  have harg :
      (2 - Real.tanh M ^ 2 - Real.tanh c ^ 2 + Real.tanh c * Real.tanh M +
          Real.tanh c * Real.tanh M + Real.tanh M * Real.tanh M + Real.tanh M * Real.tanh M) /
        (2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M)) =
        1 / 2 + (1 - Real.tanh c ^ 2) /
          (2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M)) := by
    have h2 : 2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M) ≠ 0 :=
      mul_ne_zero two_ne_zero hden_pos.ne'
    rw [div_add_div _ _ two_ne_zero h2, div_eq_div_iff h2 (mul_ne_zero two_ne_zero h2)]; ring
  rw [harg]; ring

/-- Strict positivity of `areaLowerBoundCollar M c` for `0 < c` and `0 < M`. -/
theorem areaLowerBoundCollar_pos {M c : ℝ} (hc : 0 < c) (hM : 0 < M) :
    0 < areaLowerBoundCollar M c := by
  rw [← spVertexTriangleArea_collar_eq hc hM]; exact spVertexTriangleArea_pos hc hM hM hM

/-- Continuity of `M ↦ areaLowerBoundCollar M c` on `ℝ` for every `c : ℝ`. -/
theorem continuous_areaLowerBoundCollar (c : ℝ) :
    Continuous (fun M ↦ areaLowerBoundCollar M c) := by
  rw [funext fun M ↦ areaLowerBoundCollar_def M c]
  refine continuous_const.sub (continuous_const.mul (Real.continuous_arccos.comp ?_))
  refine continuous_const.add (continuous_const.div ?_ fun M ↦ ?_)
  · exact continuous_const.mul ((continuous_const.add (Real.continuous_tanh.pow 2)).add
      (continuous_const.mul Real.continuous_tanh))
  · exact (show 0 < 2 * (1 + Real.tanh M ^ 2 + 2 * Real.tanh c * Real.tanh M) by
      nlinarith [Real.tanh_sq_lt_one c, sq_nonneg (Real.tanh M + Real.tanh c)]).ne'

/-- Continuity of `M ↦ areaLowerBoundCollar M c` on `(0, ∞)` for every `c : ℝ`. -/
theorem continuousOn_areaLowerBoundCollar (c : ℝ) :
    ContinuousOn (fun M ↦ areaLowerBoundCollar M c) (Set.Ioi 0) :=
  (continuous_areaLowerBoundCollar c).continuousOn

/-- **Strict gap `C₁^sharp(M) < C₂(M, c)`** whenever `0 < c < M`. -/
theorem areaLowerBoundSharp_lt_areaLowerBoundCollar {M c : ℝ} (hc : 0 < c) (hcM : c < M) :
    areaLowerBoundSharp M < areaLowerBoundCollar M c := by
  have hM : 0 < M := hc.trans hcM
  rw [← spVertexTriangleArea_const_eq hM, ← spVertexTriangleArea_collar_eq hc hM]
  exact strictAntiOn_spVertexTriangleArea_first hM hM hM hc hM hcM

/-- **Collar lower bound on `spVertexTriangleArea`**: if `0 < ri < c` and `0 < rj, rk, rh ≤ M`,
then `areaLowerBoundCollar M c < spVertexTriangleArea ri rj rk rh`. -/
theorem spVertexTriangleArea_gt_areaLowerBoundCollar {ri rj rk rh M c : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh)
    (hic : ri < c) (hjM : rj ≤ M) (hkM : rk ≤ M) (hhM : rh ≤ M) :
    areaLowerBoundCollar M c < spVertexTriangleArea ri rj rk rh := by
  have hc : 0 < c := hi.trans hic
  have hM : 0 < M := hj.trans_le hjM
  rw [← spVertexTriangleArea_collar_eq hc hM]
  exact (spVertexTriangleArea_le_of_le hc hj hk hh le_rfl hjM hkM hhM).trans_lt
    (strictAntiOn_spVertexTriangleArea_first hj hk hh hi hc hic)

/-- **Combined strict uniform and collar lower bounds on `spVertexTriangleArea`**: for any upper
bound `M > 0`, there exists `C₁ > 0` strictly below `spVertexTriangleArea ri rj rk rh` on `(0, M]⁴`
such that for every `c ∈ Set.Ioo 0 M` there exists `C₂ > 0` with `C₁ < C₂` strictly below
`spVertexTriangleArea ri rj rk rh` whenever `ri ∈ (0, c)` and `rj, rk, rh ∈ (0, M]`. -/
theorem exists_pos_lt_spVertexTriangleArea_and_collar {M : ℝ} (hM : 0 < M) :
    ∃ C₁ > 0,
      (∀ {ri rj rk rh : ℝ}, 0 < ri → 0 < rj → 0 < rk → 0 < rh →
        ri ≤ M → rj ≤ M → rk ≤ M → rh ≤ M → C₁ < spVertexTriangleArea ri rj rk rh) ∧
      ∀ {c : ℝ}, c ∈ Set.Ioo 0 M →
        ∃ C₂ > 0, C₁ < C₂ ∧
          ∀ {ri rj rk rh : ℝ}, 0 < ri → 0 < rj → 0 < rk → 0 < rh →
            ri < c → rj ≤ M → rk ≤ M → rh ≤ M → C₂ < spVertexTriangleArea ri rj rk rh := by
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨areaLowerBoundSharp (M + 1), areaLowerBoundSharp_pos hM1,
    fun hi hj hk hh hiM hjM hkM hhM ↦
      (spVertexTriangleArea_gt_areaLowerBound hi hj hk hh hiM hjM hkM hhM).2, ?_⟩
  rintro c ⟨hc, hcM⟩
  exact ⟨areaLowerBoundCollar M c, areaLowerBoundCollar_pos hc hM,
    (strictAntiOn_areaLowerBoundSharp hM hM1 (by linarith)).trans
      (areaLowerBoundSharp_lt_areaLowerBoundCollar hc hcM),
    fun hi hj hk hh hic hjM hkM hhM ↦
      spVertexTriangleArea_gt_areaLowerBoundCollar hi hj hk hh hic hjM hkM hhM⟩

end AreaLowerBounds

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Active witness: at unit radii `r = (1, 1, 1, 1)` on `Fin 4`, `r ∈ tetraAdmissibleSpace` and
`-tetraAreaJacobian r` is symmetric and positive definite. -/
theorem neg_tetraAreaJacobian_const_one_posDef :
    (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ tetraAdmissibleSpace ∧
      (tetraAreaJacobian (fun _ : Fin 4 ↦ (1 : ℝ))).IsSymm ∧
      (-tetraAreaJacobian (fun _ : Fin 4 ↦ (1 : ℝ))).PosDef := by
  have hmem : (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ tetraAdmissibleSpace := by
    rw [tetraAdmissibleSpace_eq_posOrthant]; exact fun _ ↦ one_pos
  exact ⟨hmem, tetraAreaJacobian_isSymm _, neg_tetraAreaJacobian_posDef hmem⟩

/-- Active witness for the collar area hierarchy at `M = 2`, `c = 1`, and `(1/2, 2, 2, 2)`:
`0 < areaLowerBoundSharp 2 < areaLowerBoundCollar 2 1 < spVertexTriangleArea (1 / 2) 2 2 2`. -/
theorem collar_area_bounds_witness :
    0 < areaLowerBoundSharp 2 ∧
      areaLowerBoundSharp 2 < areaLowerBoundCollar 2 1 ∧
      areaLowerBoundCollar 2 1 < spVertexTriangleArea (1 / 2) 2 2 2 :=
  ⟨areaLowerBoundSharp_pos zero_lt_two,
    areaLowerBoundSharp_lt_areaLowerBoundCollar one_pos one_lt_two,
    spVertexTriangleArea_gt_areaLowerBoundCollar (by norm_num) zero_lt_two zero_lt_two zero_lt_two
      (by norm_num) le_rfl le_rfl le_rfl⟩

end Witnesses

end Papers.arxiv_2309_01205
