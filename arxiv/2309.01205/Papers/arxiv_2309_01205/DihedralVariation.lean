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

public import Papers.arxiv_2309_01205.HyperidealTetrahedron

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dihedral-Angle Trigonometry, Smoothness, and First Variations for Sphere Packings

This module formalizes the trigonometric identities, `C^∞` regularity on the positive orthant, and
first-order partial derivatives of sphere-packing dihedral angles from Section 3 (together with the
pure-`tanh` cosine rewrite from Section 5) of Xu Xu and Chao Zheng, *Rigidity and deformation of
generalized sphere packings on 3-dimensional manifolds with boundary*
(`tangential_sphere_packing.tex`).

## Main declarations

- `Papers.arxiv_2309_01205.cos_spDihedralAngle`,
  `Papers.arxiv_2309_01205.cos_spDihedralAngle_tanh_form`,
  `Papers.arxiv_2309_01205.spDihedralAngle_eq_arccos_tanh_form`,
  `Papers.arxiv_2309_01205.tetraQ3`, `Papers.arxiv_2309_01205.tetraQ3_def`,
  `Papers.arxiv_2309_01205.tetraQ3_eq`, `Papers.arxiv_2309_01205.tetraQ3_pos`,
  `Papers.arxiv_2309_01205.sin_spDihedralAngle_eq_sqrt_tetraQ3`,
  `Papers.arxiv_2309_01205.sin_spDihedralAngle`: cosine, pure-`tanh`, `arccos`, and sine formulas
  for sphere-packing dihedral angles.
- `Papers.arxiv_2309_01205.contDiffAt_spDihedralAngle_comp`,
  `Papers.arxiv_2309_01205.contDiffOn_spDihedralAngle`,
  `Papers.arxiv_2309_01205.contDiffAt_spVertexTriangleArea_comp`,
  `Papers.arxiv_2309_01205.contDiffOn_spVertexTriangleArea`: `C^∞` smoothness on the positive
  orthant and compositional `ContDiffAt` rules for dihedral angles and vertex-triangle areas.
- `Papers.arxiv_2309_01205.hasDerivAt_spDihedralAngle_third`,
  `Papers.arxiv_2309_01205.hasDerivAt_spDihedralAngle_fourth`,
  `Papers.arxiv_2309_01205.polyH`, `Papers.arxiv_2309_01205.polyH_def`,
  `Papers.arxiv_2309_01205.polyH_comm_34`, `Papers.arxiv_2309_01205.polyH_pos`,
  `Papers.arxiv_2309_01205.hasDerivAt_spDihedralAngle_first`,
  `Papers.arxiv_2309_01205.hasDerivAt_spDihedralAngle_second`,
  `Papers.arxiv_2309_01205.deriv_spDihedralAngle_first_pos`,
  `Papers.arxiv_2309_01205.deriv_spDihedralAngle_second_pos`,
  `Papers.arxiv_2309_01205.deriv_spDihedralAngle_first_eq_second`: closed-form partial derivatives
  of `spDihedralAngle` with respect to opposite and incident radii, positivity of `polyH` on
  `(0, 1)⁴`, strict positivity of incident-radius derivatives, and incident-edge symmetry.
- `Papers.arxiv_2309_01205.spDihedralAngle_deriv_witness`: concrete non-vacuity witness at radii
  `(1, 2, 3, 4)`.

## Source correspondence

Read against `tangential_sphere_packing.tex`:
- `\label{Eq: cos beta_ij}`: `cos_spDihedralAngle`.
- `\label{Eq: F17}`: `cos_spDihedralAngle_tanh_form`, `spDihedralAngle_eq_arccos_tanh_form`.
- `\label{Eq: F13}`: `tetraQ3`, `tetraQ3_def`, `sin_spDihedralAngle_eq_sqrt_tetraQ3`.
- `\label{Eq: sin beta ij}`: `tetraQ3_eq`, `tetraQ3_pos`, `sin_spDihedralAngle`.
- `\label{Eq: variation 1}`: `hasDerivAt_spDihedralAngle_third`,
  `hasDerivAt_spDihedralAngle_fourth`.
- `\label{Eq: H j}`: `polyH`, `polyH_def`, `polyH_comm_34`.
- `\label{Eq: variation 2}`: `hasDerivAt_spDihedralAngle_first`,
  `hasDerivAt_spDihedralAngle_second`.
- `\label{Rmk: 1}`: `polyH_pos`, `deriv_spDihedralAngle_first_pos`,
  `deriv_spDihedralAngle_second_pos`, `deriv_spDihedralAngle_first_eq_second`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_01205

/-! ### 1. Cosine, Sine, and `arccos` Formulas for Sphere-Packing Dihedral Angles -/

section TrigFormulas

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa only [Real.tanh_zero] using Real.tanh_strictMono hx

private lemma tanh_mem_Ioo_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x ∈ Set.Ioo 0 1 :=
  ⟨tanh_pos_of_pos hx, Real.tanh_lt_one x⟩

private lemma cosh_sq_mul_one_sub_tanh_sq (x : ℝ) :
    Real.cosh x ^ 2 * (1 - Real.tanh x ^ 2) = 1 := by
  rw [Real.one_sub_tanh_sq]
  exact mul_one_div_cancel (pow_ne_zero 2 (Real.cosh_pos x).ne')

private lemma cosh_add_eq_mul_tanh (a b : ℝ) :
    Real.cosh (a + b) = Real.cosh a * Real.cosh b * (1 + Real.tanh a * Real.tanh b) := by
  rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne']

private lemma sinh_add_eq_mul_tanh (a b : ℝ) :
    Real.sinh (a + b) = Real.cosh a * Real.cosh b * (Real.tanh a + Real.tanh b) := by
  rw [Real.sinh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne']

private lemma cosh_add_three_eq_mul_tanh (ri rj rk : ℝ) :
    Real.cosh (ri + rj + rk) =
      Real.cosh ri * Real.cosh rj * Real.cosh rk *
        (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
          Real.tanh rj * Real.tanh rk + 1) := by
  rw [Real.cosh_add, Real.cosh_add, Real.sinh_add,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne']
  ring

private lemma cosh_poly_spherePacking (ri rj rk : ℝ) :
    2 * Real.cosh (ri + rj) * Real.cosh (ri + rk) * Real.cosh (rj + rk) +
        Real.cosh (ri + rj) ^ 2 + Real.cosh (ri + rk) ^ 2 + Real.cosh (rj + rk) ^ 2 - 1 =
      4 * Real.cosh (ri + rj + rk) * Real.cosh ri * Real.cosh rj * Real.cosh rk := by
  simp only [Real.cosh_eq, Real.exp_add, Real.exp_neg]
  field_simp
  ring

private lemma cosh_add_mul_insert (a b k h : ℝ) :
    Real.cosh (a + k) * Real.cosh (a + h) =
      Real.cosh a ^ 2 * Real.cosh b ^ 2 * Real.cosh k * Real.cosh h *
        ((1 + Real.tanh a * Real.tanh k) * (1 + Real.tanh a * Real.tanh h) *
          (1 - Real.tanh b ^ 2)) := by
  rw [cosh_add_eq_mul_tanh a k, cosh_add_eq_mul_tanh a h]
  linear_combination
    Real.cosh a ^ 2 * Real.cosh k * Real.cosh h *
      (1 + Real.tanh a * Real.tanh k) * (1 + Real.tanh a * Real.tanh h) *
      (cosh_sq_mul_one_sub_tanh_sq b).symm

private lemma cos_num_spherePacking (ri rj rk rh : ℝ) :
    Real.cosh (ri + rk) * Real.cosh (ri + rh) + Real.cosh (rj + rk) * Real.cosh (rj + rh) +
        Real.cosh (ri + rj) * Real.cosh (ri + rk) * Real.cosh (rj + rh) +
        Real.cosh (ri + rj) * Real.cosh (ri + rh) * Real.cosh (rj + rk) -
        Real.sinh (ri + rj) ^ 2 * Real.cosh (rk + rh) =
      Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh *
        (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
          (Real.tanh rk - Real.tanh rh) ^ 2) := by
  rw [cosh_add_mul_insert ri rj rk rh, cosh_add_mul_insert rj ri rk rh,
    cosh_add_eq_mul_tanh ri rj, cosh_add_eq_mul_tanh ri rk, cosh_add_eq_mul_tanh ri rh,
    cosh_add_eq_mul_tanh rj rk, cosh_add_eq_mul_tanh rj rh, cosh_add_eq_mul_tanh rk rh,
    sinh_add_eq_mul_tanh ri rj, tetraQ2_def]
  ring

/-- **Cosine formula for sphere-packing dihedral angles**: for positive radii `ri, rj, rk, rh`,
expresses `Real.cos (spDihedralAngle ri rj rk rh)` in terms of `cosh`, `tanh`, and `tetraQ2`. -/
theorem cos_spDihedralAngle {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    Real.cos (spDihedralAngle ri rj rk rh) =
      Real.cosh ri * Real.cosh rj * Real.sqrt (Real.cosh rk * Real.cosh rh) /
        (4 * Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) *
        (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
          (Real.tanh rk - Real.tanh rh) ^ 2) := by
  rw [spDihedralAngle_def, cos_dihedralAngle (add_pos hi hj) (add_pos hi hk) (add_pos hi hh)
    (tetraQ1_spherePacking_pos hi hj hk hh), cos_num_spherePacking,
    cosh_poly_spherePacking ri rj rk, cosh_poly_spherePacking ri rj rh]
  have hci := Real.cosh_pos ri; have hcj := Real.cosh_pos rj
  have hck := Real.cosh_pos rk; have hch := Real.cosh_pos rh
  have hcijk := Real.cosh_pos (ri + rj + rk); have hcijh := Real.cosh_pos (ri + rj + rh)
  have hden_prod :
      Real.sqrt (4 * Real.cosh (ri + rj + rk) * Real.cosh ri * Real.cosh rj * Real.cosh rk) *
          Real.sqrt (4 * Real.cosh (ri + rj + rh) * Real.cosh ri * Real.cosh rj * Real.cosh rh) =
        4 * Real.cosh ri * Real.cosh rj * Real.sqrt (Real.cosh rk * Real.cosh rh) *
          Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh)) := by
    rw [← Real.sqrt_mul (by positivity), show
      4 * Real.cosh (ri + rj + rk) * Real.cosh ri * Real.cosh rj * Real.cosh rk *
          (4 * Real.cosh (ri + rj + rh) * Real.cosh ri * Real.cosh rj * Real.cosh rh) =
        (4 * Real.cosh ri * Real.cosh rj) ^ 2 *
          ((Real.cosh rk * Real.cosh rh) *
            (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
    ring
  rw [hden_prod]
  have hsq_kh : Real.cosh rk * Real.cosh rh = Real.sqrt (Real.cosh rk * Real.cosh rh) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hskh_ne : Real.sqrt (Real.cosh rk * Real.cosh rh) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsijk_ne : Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  generalize Real.sqrt (Real.cosh rk * Real.cosh rh) = S at hsq_kh hskh_ne ⊢
  generalize Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh)) = T at hsijk_ne ⊢
  field_simp [hci.ne', hcj.ne', hskh_ne, hsijk_ne]
  linear_combination (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
    (Real.tanh rk - Real.tanh rh) ^ 2) * hsq_kh

/-- **Pure-`tanh` cosine formula for sphere-packing dihedral angles**: for positive radii
`ri, rj, rk, rh`, expresses `Real.cos (spDihedralAngle ri rj rk rh)` as an algebraic function of
`tanh ri, tanh rj, tanh rk, tanh rh`. -/
theorem cos_spDihedralAngle_tanh_form {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    Real.cos (spDihedralAngle ri rj rk rh) =
      (2 - Real.tanh rj ^ 2 - Real.tanh ri ^ 2 + Real.tanh ri * Real.tanh rk +
        Real.tanh ri * Real.tanh rh + Real.tanh rj * Real.tanh rk +
        Real.tanh rj * Real.tanh rh) /
        (2 * Real.sqrt ((Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
            Real.tanh rj * Real.tanh rk + 1) *
          (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
            Real.tanh rj * Real.tanh rh + 1))) := by
  rw [cos_spDihedralAngle hi hj hk hh, cosh_add_three_eq_mul_tanh ri rj rk,
    cosh_add_three_eq_mul_tanh ri rj rh]
  have hci := Real.cosh_pos ri; have hcj := Real.cosh_pos rj
  have hck := Real.cosh_pos rk; have hch := Real.cosh_pos rh
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have htk := tanh_pos_of_pos hk; have hth := tanh_pos_of_pos hh
  let L1 := Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
    Real.tanh rj * Real.tanh rk + 1
  let L2 := Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
    Real.tanh rj * Real.tanh rh + 1
  have hL1 : 0 < L1 := by positivity
  have hL2 : 0 < L2 := by positivity
  have hsqrt_den :
      Real.sqrt (Real.cosh ri * Real.cosh rj * Real.cosh rk * L1 *
          (Real.cosh ri * Real.cosh rj * Real.cosh rh * L2)) =
        Real.cosh ri * Real.cosh rj * Real.sqrt (Real.cosh rk * Real.cosh rh) *
          Real.sqrt (L1 * L2) := by
    rw [show Real.cosh ri * Real.cosh rj * Real.cosh rk * L1 *
          (Real.cosh ri * Real.cosh rj * Real.cosh rh * L2) =
        (Real.cosh ri * Real.cosh rj) ^ 2 * ((Real.cosh rk * Real.cosh rh) * (L1 * L2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have hskh : Real.sqrt (Real.cosh rk * Real.cosh rh) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsL : Real.sqrt (L1 * L2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [L1, L2] at hsqrt_den hsL
  rw [hsqrt_den, tetraQ2_def]
  generalize Real.sqrt ((Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
      Real.tanh rj * Real.tanh rk + 1) *
    (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
      Real.tanh rj * Real.tanh rh + 1)) = SL at hsL ⊢
  field_simp [hci.ne', hcj.ne', hskh, hsL]
  ring

/-- **`arccos` formula for sphere-packing dihedral angles**: on the positive orthant
`0 < ri, rj, rk, rh`, `spDihedralAngle ri rj rk rh` equals `Real.arccos` of its `tanh`-rational
cosine expression. -/
theorem spDihedralAngle_eq_arccos_tanh_form {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    spDihedralAngle ri rj rk rh =
      Real.arccos ((2 - Real.tanh rj ^ 2 - Real.tanh ri ^ 2 + Real.tanh ri * Real.tanh rk +
        Real.tanh ri * Real.tanh rh + Real.tanh rj * Real.tanh rk +
        Real.tanh rj * Real.tanh rh) /
        (2 * Real.sqrt ((Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
            Real.tanh rj * Real.tanh rk + 1) *
          (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
            Real.tanh rj * Real.tanh rh + 1)))) := by
  have hmem := spDihedralAngle_mem_Ioo hi hj hk hh
  rw [← cos_spDihedralAngle_tanh_form hi hj hk hh, Real.arccos_cos hmem.1.le hmem.2.le]

/-- Auxiliary sphere-packing sine discriminant `Q₃(ri, rj, rk, rh)`. -/
noncomputable def tetraQ3 (ri rj rk rh : ℝ) : ℝ :=
  16 * Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh) -
    Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh *
      (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
        (Real.tanh rk - Real.tanh rh) ^ 2) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2309_01205.tetraQ3`. -/
lemma tetraQ3_def (ri rj rk rh : ℝ) :
    tetraQ3 ri rj rk rh =
      16 * Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh) -
        Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh *
          (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
            (Real.tanh rk - Real.tanh rh) ^ 2) ^ 2 :=
  rfl

/-- Factorization `Q₃ = 4 (tanh ri + tanh rj)² cosh² ri cosh² rj cosh rk cosh rh · Q₂` for
arbitrary real arguments `ri, rj, rk, rh`. -/
theorem tetraQ3_eq (ri rj rk rh : ℝ) :
    tetraQ3 ri rj rk rh =
      4 * (Real.tanh ri + Real.tanh rj) ^ 2 *
        Real.cosh ri ^ 2 * Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh *
        tetraQ2 ri rj rk rh := by
  rw [tetraQ3_def, cosh_add_three_eq_mul_tanh ri rj rk, cosh_add_three_eq_mul_tanh ri rj rh,
    tetraQ2_def]
  ring

/-- Strict positivity of `tetraQ3` on the positive orthant `0 < ri, rj, rk, rh`. -/
theorem tetraQ3_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < tetraQ3 ri rj rk rh := by
  rw [tetraQ3_eq]
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have hci := Real.cosh_pos ri; have hcj := Real.cosh_pos rj
  have hck := Real.cosh_pos rk; have hch := Real.cosh_pos rh
  have hq2 := tetraQ2_pos hi hj hk hh
  positivity

/-- Intermediate sine formula for `spDihedralAngle` in terms of `tetraQ3` for positive radii
`ri, rj, rk, rh`. -/
theorem sin_spDihedralAngle_eq_sqrt_tetraQ3 {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    Real.sin (spDihedralAngle ri rj rk rh) =
      Real.sqrt (tetraQ3 ri rj rk rh) /
        (4 * Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) := by
  have hmem := spDihedralAngle_mem_Ioo hi hj hk hh
  have hsin_pos : 0 < Real.sin (spDihedralAngle ri rj rk rh) :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
  have hckh_pos := mul_pos (Real.cosh_pos rk) (Real.cosh_pos rh)
  have hcijk_pos := mul_pos (Real.cosh_pos (ri + rj + rk)) (Real.cosh_pos (ri + rj + rh))
  rw [show Real.sin (spDihedralAngle ri rj rk rh) =
    Real.sqrt (1 - Real.cos (spDihedralAngle ri rj rk rh) ^ 2) by
      rw [← Real.sin_sq, Real.sqrt_sq hsin_pos.le],
    cos_spDihedralAngle hi hj hk hh]
  have hdiff :
      1 - (Real.cosh ri * Real.cosh rj * Real.sqrt (Real.cosh rk * Real.cosh rh) /
            (4 * Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) *
            (tetraQ2 ri rj rk rh - (Real.tanh ri + Real.tanh rj) ^ 2 +
              (Real.tanh rk - Real.tanh rh) ^ 2)) ^ 2 =
        tetraQ3 ri rj rk rh /
          (4 * Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) ^ 2 := by
    rw [tetraQ3_def]
    field_simp [(Real.sqrt_pos.mpr hcijk_pos).ne']
    rw [Real.sq_sqrt hckh_pos.le, Real.sq_sqrt hcijk_pos.le]
    ring
  rw [hdiff, Real.sqrt_div (tetraQ3_pos hi hj hk hh).le, Real.sqrt_sq (by positivity)]

/-- **Sine formula for sphere-packing dihedral angles**: for positive radii `ri, rj, rk, rh`,
expresses `Real.sin (spDihedralAngle ri rj rk rh)` in factored form via `tetraQ2`. -/
theorem sin_spDihedralAngle {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    Real.sin (spDihedralAngle ri rj rk rh) =
      (Real.tanh ri + Real.tanh rj) * Real.cosh ri * Real.cosh rj *
        Real.sqrt (Real.cosh rk * Real.cosh rh) * Real.sqrt (tetraQ2 ri rj rk rh) /
        (2 * Real.sqrt (Real.cosh (ri + rj + rk) * Real.cosh (ri + rj + rh))) := by
  rw [sin_spDihedralAngle_eq_sqrt_tetraQ3 hi hj hk hh, tetraQ3_eq]
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have hci := Real.cosh_pos ri; have hcj := Real.cosh_pos rj
  have hck := Real.cosh_pos rk; have hch := Real.cosh_pos rh
  have hq2 := tetraQ2_pos hi hj hk hh
  rw [show 4 * (Real.tanh ri + Real.tanh rj) ^ 2 * Real.cosh ri ^ 2 * Real.cosh rj ^ 2 *
        Real.cosh rk * Real.cosh rh * tetraQ2 ri rj rk rh =
      (2 * (Real.tanh ri + Real.tanh rj) * Real.cosh ri * Real.cosh rj) ^ 2 *
        ((Real.cosh rk * Real.cosh rh) * tetraQ2 ri rj rk rh) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))).ne']
  ring

end TrigFormulas

/-! ### 2. Smoothness (`C^∞`) on the Positive Orthant -/

section Smoothness

private noncomputable def spCosTanhVec (r : Fin 4 → ℝ) : ℝ :=
  (2 - Real.tanh (r 1) ^ 2 - Real.tanh (r 0) ^ 2 +
    Real.tanh (r 0) * Real.tanh (r 2) + Real.tanh (r 0) * Real.tanh (r 3) +
    Real.tanh (r 1) * Real.tanh (r 2) + Real.tanh (r 1) * Real.tanh (r 3)) /
    (2 * Real.sqrt
      ((Real.tanh (r 0) * Real.tanh (r 1) + Real.tanh (r 0) * Real.tanh (r 2) +
          Real.tanh (r 1) * Real.tanh (r 2) + 1) *
        (Real.tanh (r 0) * Real.tanh (r 1) + Real.tanh (r 0) * Real.tanh (r 3) +
          Real.tanh (r 1) * Real.tanh (r 3) + 1)))

private lemma contDiffAt_spDihedralAngle_fin4 {r : Fin 4 → ℝ} (hr : ∀ a, 0 < r a)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : Fin 4 → ℝ ↦ spDihedralAngle (z 0) (z 1) (z 2) (z 3)) r := by
  have ht (a : Fin 4) : ContDiffAt ℝ n (fun z : Fin 4 → ℝ ↦ Real.tanh (z a)) r :=
    Real.contDiff_tanh.contDiffAt.comp r
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).contDiff.contDiffAt
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2; have ht3 := ht 3
  have hp0 := tanh_pos_of_pos (hr 0); have hp1 := tanh_pos_of_pos (hr 1)
  have hp2 := tanh_pos_of_pos (hr 2); have hp3 := tanh_pos_of_pos (hr 3)
  have hnum := ((((((contDiffAt_const (c := (2 : ℝ))).sub (ht1.pow 2)).sub (ht0.pow 2)).add
    (ht0.mul ht2)).add (ht0.mul ht3)).add (ht1.mul ht2)).add (ht1.mul ht3)
  have hL1 := (((ht0.mul ht1).add (ht0.mul ht2)).add (ht1.mul ht2)).add
    (contDiffAt_const (c := (1 : ℝ)))
  have hL2 := (((ht0.mul ht1).add (ht0.mul ht3)).add (ht1.mul ht3)).add
    (contDiffAt_const (c := (1 : ℝ)))
  have hprod_pos :
      0 < (Real.tanh (r 0) * Real.tanh (r 1) + Real.tanh (r 0) * Real.tanh (r 2) +
            Real.tanh (r 1) * Real.tanh (r 2) + 1) *
          (Real.tanh (r 0) * Real.tanh (r 1) + Real.tanh (r 0) * Real.tanh (r 3) +
            Real.tanh (r 1) * Real.tanh (r 3) + 1) := by positivity
  have hcos_cd : ContDiffAt ℝ n spCosTanhVec r :=
    hnum.div ((contDiffAt_const (c := (2 : ℝ))).mul ((hL1.mul hL2).sqrt hprod_pos.ne'))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hprod_pos).ne')
  have hmem := spDihedralAngle_mem_Ioo (hr 0) (hr 1) (hr 2) (hr 3)
  have hsq_lt : spCosTanhVec r ^ 2 < 1 := by
    rw [show spCosTanhVec r = Real.cos (spDihedralAngle (r 0) (r 1) (r 2) (r 3)) from
      (cos_spDihedralAngle_tanh_form (hr 0) (hr 1) (hr 2) (hr 3)).symm]
    nlinarith [Real.sin_sq_add_cos_sq (spDihedralAngle (r 0) (r 1) (r 2) (r 3)),
      sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)]
  have hbnd : -1 < spCosTanhVec r ∧ spCosTanhVec r < 1 := ⟨by nlinarith, by nlinarith⟩
  have hopen : IsOpen {z : Fin 4 → ℝ | ∀ a, 0 < z a} :=
    tetraAdmissibleSpace_eq_posOrthant ▸ isOpen_tetraAdmissibleSpace
  refine ((Real.contDiffAt_arccos hbnd.1.ne' hbnd.2.ne).comp r hcos_cd).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hr] with z hz
  exact spDihedralAngle_eq_arccos_tanh_form (hz 0) (hz 1) (hz 2) (hz 3)

/-- Compositional `C^n` smoothness of `spDihedralAngle` along four `C^n` real-valued maps taking
strictly positive values at `x`. -/
theorem contDiffAt_spDihedralAngle_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf₁ : ContDiffAt ℝ n f₁ x) (hf₂ : ContDiffAt ℝ n f₂ x)
    (hf₃ : ContDiffAt ℝ n f₃ x) (hf₄ : ContDiffAt ℝ n f₄ x)
    (h₁ : 0 < f₁ x) (h₂ : 0 < f₂ x) (h₃ : 0 < f₃ x) (h₄ : 0 < f₄ x) :
    ContDiffAt ℝ n (fun z ↦ spDihedralAngle (f₁ z) (f₂ z) (f₃ z) (f₄ z)) x := by
  let Φ : E → Fin 4 → ℝ := fun z a ↦
    match a with | 0 => f₁ z | 1 => f₂ z | 2 => f₃ z | 3 => f₄ z
  have hΦ_pos : ∀ a : Fin 4, 0 < Φ x a := fun a ↦ by fin_cases a <;> assumption
  have hΦ_cd : ContDiffAt ℝ n Φ x := contDiffAt_pi.mpr fun a ↦ by fin_cases a <;> assumption
  exact (contDiffAt_spDihedralAngle_fin4 hΦ_pos).comp x hΦ_cd

/-- **`C^∞` smoothness of `spDihedralAngle` on the positive orthant**
`{r : Fin 4 → ℝ | ∀ a, 0 < r a}`. -/
theorem contDiffOn_spDihedralAngle :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun r : Fin 4 → ℝ ↦ spDihedralAngle (r 0) (r 1) (r 2) (r 3))
      {r | ∀ a, 0 < r a} :=
  fun _ hr ↦ (contDiffAt_spDihedralAngle_fin4 hr).contDiffWithinAt

/-- Compositional `C^n` smoothness of `spVertexTriangleArea` along four `C^n` real-valued maps
taking strictly positive values at `x`. -/
theorem contDiffAt_spVertexTriangleArea_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf₁ : ContDiffAt ℝ n f₁ x) (hf₂ : ContDiffAt ℝ n f₂ x)
    (hf₃ : ContDiffAt ℝ n f₃ x) (hf₄ : ContDiffAt ℝ n f₄ x)
    (h₁ : 0 < f₁ x) (h₂ : 0 < f₂ x) (h₃ : 0 < f₃ x) (h₄ : 0 < f₄ x) :
    ContDiffAt ℝ n (fun z ↦ spVertexTriangleArea (f₁ z) (f₂ z) (f₃ z) (f₄ z)) x := by
  rw [funext fun z ↦ spVertexTriangleArea_def (f₁ z) (f₂ z) (f₃ z) (f₄ z)]
  exact (contDiffAt_const (c := Real.pi)).sub
    (((contDiffAt_spDihedralAngle_comp hf₁ hf₂ hf₃ hf₄ h₁ h₂ h₃ h₄).add
      (contDiffAt_spDihedralAngle_comp hf₁ hf₃ hf₂ hf₄ h₁ h₃ h₂ h₄)).add
      (contDiffAt_spDihedralAngle_comp hf₁ hf₄ hf₂ hf₃ h₁ h₄ h₂ h₃))

/-- **`C^∞` smoothness of `spVertexTriangleArea` on the positive orthant**
`{r : Fin 4 → ℝ | ∀ a, 0 < r a}`. -/
theorem contDiffOn_spVertexTriangleArea :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun r : Fin 4 → ℝ ↦ spVertexTriangleArea (r 0) (r 1) (r 2) (r 3))
      {r | ∀ a, 0 < r a} := by
  intro r hr
  have hc (a : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℝ ↦ z a) r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) a).contDiff.contDiffAt
  exact (contDiffAt_spVertexTriangleArea_comp (hc 0) (hc 1) (hc 2) (hc 3)
    (hr 0) (hr 1) (hr 2) (hr 3)).contDiffWithinAt

end Smoothness

/-! ### 3. Partial Derivatives of Dihedral Angles and Positivity -/

section PartialDerivatives

private lemma hasDerivAt_arccos_div_two_sqrt {N D : ℝ → ℝ} {N' D' t₀ : ℝ}
    (hN : HasDerivAt N N' t₀) (hD : HasDerivAt D D' t₀)
    (hD_pos : 0 < D t₀) (hdisc : 0 < 4 * D t₀ - N t₀ ^ 2) :
    HasDerivAt (fun t ↦ Real.arccos (N t / (2 * Real.sqrt (D t))))
      (-(2 * D t₀ * N' - N t₀ * D') / (2 * D t₀ * Real.sqrt (4 * D t₀ - N t₀ ^ 2))) t₀ := by
  have hsD_pos : 0 < Real.sqrt (D t₀) := Real.sqrt_pos.mpr hD_pos
  have hden_deriv : HasDerivAt (fun t ↦ 2 * Real.sqrt (D t)) (D' / Real.sqrt (D t₀)) t₀ :=
    ((hD.sqrt hD_pos.ne').const_mul 2).congr_deriv (by field_simp [hsD_pos.ne'])
  have hquot : HasDerivAt (fun t ↦ N t / (2 * Real.sqrt (D t)))
      ((2 * D t₀ * N' - N t₀ * D') / (4 * D t₀ * Real.sqrt (D t₀))) t₀ := by
    refine (hN.div hden_deriv (mul_pos zero_lt_two hsD_pos).ne').congr_deriv ?_
    field_simp [hsD_pos.ne', hD_pos.ne']
    rw [Real.sq_sqrt hD_pos.le]; ring
  have h1_sub : 1 - (N t₀ / (2 * Real.sqrt (D t₀))) ^ 2 =
      (4 * D t₀ - N t₀ ^ 2) / (2 * Real.sqrt (D t₀)) ^ 2 := by
    field_simp [hsD_pos.ne']; rw [Real.sq_sqrt hD_pos.le]; ring
  have hsq_lt : (N t₀ / (2 * Real.sqrt (D t₀))) ^ 2 < 1 := by
    linarith [show 0 < 1 - (N t₀ / (2 * Real.sqrt (D t₀))) ^ 2 from
      h1_sub ▸ div_pos hdisc (sq_pos_of_pos (mul_pos zero_lt_two hsD_pos))]
  have hbnd : -1 < N t₀ / (2 * Real.sqrt (D t₀)) ∧ N t₀ / (2 * Real.sqrt (D t₀)) < 1 :=
    ⟨by nlinarith, by nlinarith⟩
  refine ((Real.hasDerivAt_arccos hbnd.1.ne' hbnd.2.ne).comp t₀ hquot).congr_deriv ?_
  rw [h1_sub, Real.sqrt_div hdisc.le, Real.sqrt_sq (mul_pos zero_lt_two hsD_pos).le]
  field_simp [hsD_pos.ne', hD_pos.ne', (Real.sqrt_pos.mpr hdisc).ne']
  ring

private lemma four_mul_L1_L2_sub_N_sq (ri rj rk rh : ℝ) :
    4 * ((Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rk +
          Real.tanh rj * Real.tanh rk + 1) *
        (Real.tanh ri * Real.tanh rj + Real.tanh ri * Real.tanh rh +
          Real.tanh rj * Real.tanh rh + 1)) -
      (2 - Real.tanh rj ^ 2 - Real.tanh ri ^ 2 + Real.tanh ri * Real.tanh rk +
        Real.tanh ri * Real.tanh rh + Real.tanh rj * Real.tanh rk +
        Real.tanh rj * Real.tanh rh) ^ 2 =
      (Real.tanh ri + Real.tanh rj) ^ 2 * tetraQ2 ri rj rk rh := by
  rw [tetraQ2_def]; ring

/-- **Partial derivative of `spDihedralAngle` with respect to the third radius `rk`** for positive
radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spDihedralAngle_third {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spDihedralAngle ri rj x rh)
      (-(Real.cosh ri * Real.cosh rj) /
        (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) * Real.cosh rk) *
        (Real.tanh ri + Real.tanh rj) *
        (Real.tanh ri + Real.tanh rj + Real.tanh rk - Real.tanh rh)) rk := by
  let ti := Real.tanh ri; let tj := Real.tanh rj
  let tk := Real.tanh rk; let th := Real.tanh rh
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have htk := tanh_pos_of_pos hk; have hth := tanh_pos_of_pos hh
  have hq2 := tetraQ2_pos hi hj hk hh
  let L2 := ti * tj + ti * th + tj * th + 1
  let N : ℝ → ℝ := fun t ↦ 2 - tj ^ 2 - ti ^ 2 + ti * t + ti * th + tj * t + tj * th
  let D : ℝ → ℝ := fun t ↦ (ti * tj + ti * t + tj * t + 1) * L2
  have hN : HasDerivAt N (ti + tj) tk := by
    have hid := hasDerivAt_id' tk
    exact (((((hasDerivAt_const tk (2 - tj ^ 2 - ti ^ 2)).add (hid.const_mul ti)).add_const
      (ti * th)).add (hid.const_mul tj)).add_const (tj * th)).congr_deriv (by ring)
  have hD : HasDerivAt D ((ti + tj) * L2) tk := by
    have hid := hasDerivAt_id' tk
    exact ((((hasDerivAt_const tk (ti * tj)).add (hid.const_mul ti)).add
      (hid.const_mul tj)).add_const 1 |>.mul_const L2).congr_deriv (by ring)
  have hL1_pos : 0 < ti * tj + ti * tk + tj * tk + 1 := by positivity
  have hL2_pos : 0 < L2 := by positivity
  have hdisc_eq : 4 * D tk - N tk ^ 2 = (ti + tj) ^ 2 * tetraQ2 ri rj rk rh :=
    four_mul_L1_L2_sub_N_sq ri rj rk rh
  have hdisc_pos : 0 < 4 * D tk - N tk ^ 2 := by rw [hdisc_eq]; positivity
  have hcomp := (hasDerivAt_arccos_div_two_sqrt hN hD (mul_pos hL1_pos hL2_pos) hdisc_pos).comp
    rk (Real.hasDerivAt_tanh rk)
  have hev : (fun x ↦ Real.arccos (N (Real.tanh x) / (2 * Real.sqrt (D (Real.tanh x))))) =ᶠ[𝓝 rk]
      fun x ↦ spDihedralAngle ri rj x rh := by
    filter_upwards [Ioi_mem_nhds hk] with x hx
    exact (spDihedralAngle_eq_arccos_tanh_form hi hj hx hh).symm
  refine (hev.hasDerivAt_iff.mp hcomp).congr_deriv ?_
  rw [show Real.sqrt (4 * D tk - N tk ^ 2) = (ti + tj) * Real.sqrt (tetraQ2 ri rj rk rh) by
      rw [hdisc_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
    show 2 * D tk * (ti + tj) - N tk * ((ti + tj) * L2) =
      L2 * (ti + tj) ^ 2 * (ti + tj + tk - th) by dsimp only [D, N, L2]; ring,
    cosh_add_three_eq_mul_tanh ri rj rk]
  dsimp only [D, L2, ti, tj, tk, th] at hL1_pos hL2_pos ⊢
  field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne',
    (Real.sqrt_pos.mpr hq2).ne', (add_pos hti htj).ne', hL1_pos.ne', hL2_pos.ne']

/-- **Partial derivative of `spDihedralAngle` with respect to the fourth radius `rh`** for positive
radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spDihedralAngle_fourth {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spDihedralAngle ri rj rk x)
      (-(Real.cosh ri * Real.cosh rj) /
        (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rh) * Real.cosh rh) *
        (Real.tanh ri + Real.tanh rj) *
        (Real.tanh ri + Real.tanh rj + Real.tanh rh - Real.tanh rk)) rh := by
  rw [funext fun x ↦ spDihedralAngle_comm_back ri rj rk x, tetraQ2_comm_34 ri rj rk rh]
  exact hasDerivAt_spDihedralAngle_third hi hj hh hk

/-- The 23-term auxiliary polynomial `H_j(ti, tj, tk, th)` governing the incident-radius partial
derivative `∂β_{ij,kh}/∂r_i`. -/
def polyH (ti tj tk th : ℝ) : ℝ :=
  2 * ti ^ 2 * tj ^ 2 + tj ^ 2 * tk ^ 2 + tj ^ 2 * th ^ 2 +
    2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th + 2 * ti ^ 2 * tk * th +
    ti * tj ^ 2 * tk + ti * tj ^ 2 * th + 4 * ti * tj * tk * th -
    2 * ti * tj ^ 3 - tj ^ 3 * tk - tj ^ 3 * th -
    2 * tj ^ 2 - tk ^ 2 - th ^ 2 +
    6 * ti * tj + 3 * ti * tk + 3 * ti * th + 3 * tj * tk + 3 * tj * th + 2 * tk * th + 4

/-- Definitional unfolding of `Papers.arxiv_2309_01205.polyH`. -/
lemma polyH_def (ti tj tk th : ℝ) :
    polyH ti tj tk th =
      2 * ti ^ 2 * tj ^ 2 + tj ^ 2 * tk ^ 2 + tj ^ 2 * th ^ 2 +
        2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th + 2 * ti ^ 2 * tk * th +
        ti * tj ^ 2 * tk + ti * tj ^ 2 * th + 4 * ti * tj * tk * th -
        2 * ti * tj ^ 3 - tj ^ 3 * tk - tj ^ 3 * th -
        2 * tj ^ 2 - tk ^ 2 - th ^ 2 +
        6 * ti * tj + 3 * ti * tk + 3 * ti * th + 3 * tj * tk + 3 * tj * th + 2 * tk * th + 4 :=
  rfl

/-- Symmetry of `polyH` in its last two arguments `tk` and `th`. -/
theorem polyH_comm_34 (ti tj tk th : ℝ) : polyH ti tj tk th = polyH ti tj th tk := by
  rw [polyH_def, polyH_def]; ring

/-- **Partial derivative of `spDihedralAngle` with respect to the first incident radius `ri`** for
positive radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spDihedralAngle_first {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spDihedralAngle x rj rk rh)
      (Real.cosh rj ^ 2 * Real.cosh rk * Real.cosh rh /
        (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
          Real.cosh (ri + rj + rh)) *
        polyH (Real.tanh ri) (Real.tanh rj) (Real.tanh rk) (Real.tanh rh)) ri := by
  let ti := Real.tanh ri; let tj := Real.tanh rj
  let tk := Real.tanh rk; let th := Real.tanh rh
  have hti := tanh_pos_of_pos hi; have htj := tanh_pos_of_pos hj
  have htk := tanh_pos_of_pos hk; have hth := tanh_pos_of_pos hh
  have hq2 := tetraQ2_pos hi hj hk hh
  let N : ℝ → ℝ := fun t ↦ 2 - tj ^ 2 - t ^ 2 + t * tk + t * th + tj * tk + tj * th
  let A1 : ℝ → ℝ := fun t ↦ t * tj + t * tk + tj * tk + 1
  let A2 : ℝ → ℝ := fun t ↦ t * tj + t * th + tj * th + 1
  let D : ℝ → ℝ := fun t ↦ A1 t * A2 t
  have hid := hasDerivAt_id' ti
  have hN : HasDerivAt N (-2 * ti + tk + th) ti :=
    ((((((hasDerivAt_const ti (2 - tj ^ 2)).sub (hid.pow 2)).add (hid.mul_const tk)).add
      (hid.mul_const th)).add_const (tj * tk)).add_const (tj * th)).congr_deriv (by ring)
  have hA1 : HasDerivAt A1 (tj + tk) ti :=
    ((((hid.mul_const tj).add (hid.mul_const tk)).add_const (tj * tk)).add_const 1).congr_deriv
      (by ring)
  have hA2 : HasDerivAt A2 (tj + th) ti :=
    ((((hid.mul_const tj).add (hid.mul_const th)).add_const (tj * th)).add_const 1).congr_deriv
      (by ring)
  have hA1_pos : 0 < A1 ti := by dsimp only [A1]; positivity
  have hA2_pos : 0 < A2 ti := by dsimp only [A2]; positivity
  have hdisc_eq : 4 * D ti - N ti ^ 2 = (ti + tj) ^ 2 * tetraQ2 ri rj rk rh :=
    four_mul_L1_L2_sub_N_sq ri rj rk rh
  have hdisc_pos : 0 < 4 * D ti - N ti ^ 2 := by rw [hdisc_eq]; positivity
  have hD : HasDerivAt D ((tj + tk) * A2 ti + A1 ti * (tj + th)) ti := hA1.mul hA2
  have hcomp := (hasDerivAt_arccos_div_two_sqrt hN hD (mul_pos hA1_pos hA2_pos)
    hdisc_pos).comp ri (Real.hasDerivAt_tanh ri)
  have hev : (fun x ↦ Real.arccos (N (Real.tanh x) / (2 * Real.sqrt (D (Real.tanh x))))) =ᶠ[𝓝 ri]
      fun x ↦ spDihedralAngle x rj rk rh := by
    filter_upwards [Ioi_mem_nhds hi] with x hx
    exact (spDihedralAngle_eq_arccos_tanh_form hx hj hk hh).symm
  refine (hev.hasDerivAt_iff.mp hcomp).congr_deriv ?_
  rw [show Real.sqrt (4 * D ti - N ti ^ 2) = (ti + tj) * Real.sqrt (tetraQ2 ri rj rk rh) by
      rw [hdisc_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
    show 2 * D ti * (-2 * ti + tk + th) - N ti * ((tj + tk) * A2 ti + A1 ti * (tj + th)) =
      -(ti + tj) * polyH ti tj tk th by dsimp only [D, A1, A2, N]; rw [polyH_def]; ring,
    cosh_add_three_eq_mul_tanh ri rj rk, cosh_add_three_eq_mul_tanh ri rj rh]
  dsimp only [D, A1, A2, ti, tj, tk, th] at hA1_pos hA2_pos ⊢
  field_simp [(Real.cosh_pos ri).ne', (Real.cosh_pos rj).ne', (Real.cosh_pos rk).ne',
    (Real.cosh_pos rh).ne', (Real.sqrt_pos.mpr hq2).ne', (add_pos hti htj).ne',
    hA1_pos.ne', hA2_pos.ne']

/-- **Partial derivative of `spDihedralAngle` with respect to the second incident radius `rj`** for
positive radii `ri, rj, rk, rh`. -/
theorem hasDerivAt_spDihedralAngle_second {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    HasDerivAt (fun x ↦ spDihedralAngle ri x rk rh)
      (Real.cosh ri ^ 2 * Real.cosh rk * Real.cosh rh /
        (2 * Real.sqrt (tetraQ2 ri rj rk rh) * Real.cosh (ri + rj + rk) *
          Real.cosh (ri + rj + rh)) *
        polyH (Real.tanh rj) (Real.tanh ri) (Real.tanh rk) (Real.tanh rh)) rj := by
  have hev : (fun x ↦ spDihedralAngle x ri rk rh) =ᶠ[𝓝 rj]
      fun x ↦ spDihedralAngle ri x rk rh := by
    filter_upwards [Ioi_mem_nhds hj] with x hx
    exact spDihedralAngle_comm_front hx hi hk hh
  refine (hev.hasDerivAt_iff.mp (hasDerivAt_spDihedralAngle_first hj hi hk hh)).congr_deriv ?_
  rw [tetraQ2_comm_12 rj ri rk rh, add_comm rj ri]

/-- Strict positivity of `polyH` on `(0, 1)⁴`. -/
theorem polyH_pos {ti tj tk th : ℝ}
    (hti : ti ∈ Set.Ioo 0 1) (htj : tj ∈ Set.Ioo 0 1)
    (htk : tk ∈ Set.Ioo 0 1) (hth : th ∈ Set.Ioo 0 1) :
    0 < polyH ti tj tk th := by
  have hti0 := hti.1; have htj0 := htj.1; have htj1 := htj.2
  have htk0 := htk.1; have htk1 := htk.2; have hth0 := hth.1; have hth1 := hth.2
  have htj2 : tj ^ 2 < 1 := by nlinarith
  have htk2 : tk ^ 2 < 1 := by nlinarith
  have hth2 : th ^ 2 < 1 := by nlinarith
  rw [show polyH ti tj tk th =
      (4 - 2 * tj ^ 2 - tk ^ 2 - th ^ 2) +
        2 * ti * tj * (3 - tj ^ 2) + tj * tk * (3 - tj ^ 2) + tj * th * (3 - tj ^ 2) +
        (2 * ti ^ 2 * tj ^ 2 + tj ^ 2 * tk ^ 2 + tj ^ 2 * th ^ 2 +
          2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th + 2 * ti ^ 2 * tk * th +
          ti * tj ^ 2 * tk + ti * tj ^ 2 * th + 4 * ti * tj * tk * th +
          3 * ti * tk + 3 * ti * th + 2 * tk * th) by rw [polyH_def]; ring]
  have h3 : 0 < 3 - tj ^ 2 := by linarith
  have hrest : 0 < 2 * ti ^ 2 * tj ^ 2 + tj ^ 2 * tk ^ 2 + tj ^ 2 * th ^ 2 +
      2 * ti ^ 2 * tj * tk + 2 * ti ^ 2 * tj * th + 2 * ti ^ 2 * tk * th +
      ti * tj ^ 2 * tk + ti * tj ^ 2 * th + 4 * ti * tj * tk * th +
      3 * ti * tk + 3 * ti * th + 2 * tk * th := by positivity
  linarith [show 0 < 2 * ti * tj * (3 - tj ^ 2) by positivity,
    show 0 < tj * tk * (3 - tj ^ 2) by positivity,
    show 0 < tj * th * (3 - tj ^ 2) by positivity]

/-- Strict positivity of `∂β_{ij,kh}/∂r_i` for positive radii `ri, rj, rk, rh`. -/
theorem deriv_spDihedralAngle_first_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < deriv (fun x ↦ spDihedralAngle x rj rk rh) ri := by
  rw [(hasDerivAt_spDihedralAngle_first hi hj hk hh).deriv]
  have hH := polyH_pos (tanh_mem_Ioo_of_pos hi) (tanh_mem_Ioo_of_pos hj)
    (tanh_mem_Ioo_of_pos hk) (tanh_mem_Ioo_of_pos hh)
  have := Real.cosh_pos rj; have := Real.cosh_pos rk; have := Real.cosh_pos rh
  have := Real.cosh_pos (ri + rj + rk); have := Real.cosh_pos (ri + rj + rh)
  have := tetraQ2_pos hi hj hk hh
  positivity

/-- Strict positivity of `∂β_{ij,kh}/∂r_j` for positive radii `ri, rj, rk, rh`. -/
theorem deriv_spDihedralAngle_second_pos {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    0 < deriv (fun x ↦ spDihedralAngle ri x rk rh) rj := by
  rw [(hasDerivAt_spDihedralAngle_second hi hj hk hh).deriv]
  have hH := polyH_pos (tanh_mem_Ioo_of_pos hj) (tanh_mem_Ioo_of_pos hi)
    (tanh_mem_Ioo_of_pos hk) (tanh_mem_Ioo_of_pos hh)
  have := Real.cosh_pos ri; have := Real.cosh_pos rk; have := Real.cosh_pos rh
  have := Real.cosh_pos (ri + rj + rk); have := Real.cosh_pos (ri + rj + rh)
  have := tetraQ2_pos hi hj hk hh
  positivity

/-- Incident-edge symmetry `∂β_{ij,kh}/∂r_i = ∂β_{ji,kh}/∂r_i` for positive radii
`ri, rj, rk, rh`. -/
theorem deriv_spDihedralAngle_first_eq_second {ri rj rk rh : ℝ}
    (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) (hh : 0 < rh) :
    deriv (fun x ↦ spDihedralAngle x rj rk rh) ri =
      deriv (fun x ↦ spDihedralAngle rj x rk rh) ri := by
  rw [(hasDerivAt_spDihedralAngle_first hi hj hk hh).deriv,
    (hasDerivAt_spDihedralAngle_second hj hi hk hh).deriv,
    tetraQ2_comm_12 ri rj rk rh, add_comm rj ri]

end PartialDerivatives

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Active witness at radii `(1, 2, 3, 4)`: both incident-radius partial derivatives of
`spDihedralAngle` and `Real.sin (spDihedralAngle 1 2 3 4)` are strictly positive. -/
theorem spDihedralAngle_deriv_witness :
    0 < deriv (fun x ↦ spDihedralAngle x 2 3 4) 1 ∧
      0 < deriv (fun x ↦ spDihedralAngle 1 x 3 4) 2 ∧
      0 < Real.sin (spDihedralAngle 1 2 3 4) := by
  have hmem := spDihedralAngle_mem_Ioo (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 4)
  exact ⟨deriv_spDihedralAngle_first_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    deriv_spDihedralAngle_second_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2⟩

end Witnesses

end Papers.arxiv_2309_01205
