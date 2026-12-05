/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Uniform 1D `P₁` Hat Basis, Interior Derivatives, and Nodal Evaluation

This module formalizes the uniform 1D `P₁` nodal hat basis, piecewise-constant interior
derivatives, and `P₁` finite element evaluation and nodal interpolation identities on `[0, L]` with
`N ≥ 1` elements, reusing `Real.uniformMeshStep`, `Real.uniformMeshNode`, and `Real.hatBasisFun`
from `PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert`.

## Main declarations

* Mesh specialization & hat derivatives: `uniformMeshStep_zero_left`, `uniformMeshNode_zero_left`,
  `hatBasisFun_eq_left`, `hatBasisFun_eq_left_div`, `hatBasisFun_eq_right`,
  `hatBasisFun_eq_right_div`, `hatBasisFun_eq_zero_of_not_mem_Icc`,
  `hatBasisFun_zero_eq_zero_of_step_le`, `hatBasisFun_eq_on_cell`, `hatDeriv`, `hatDeriv_def`,
  `hatDeriv_eq_left`, `hatDeriv_eq_right`, `hatDeriv_eq_zero`, `hatDeriv_eq_on_cell`,
  `hasDerivAt_hatBasisFun_of_mem_Ioo`, `hatDeriv_eq_deriv_hatBasisFun_of_mem_Ioo`.
* 1D `P₁` trial/test spaces & nodal interpolation: `p1Eval`, `p1Eval_def`, `p1Deriv`,
  `p1Deriv_def`, `p1Eval_add`, `p1Eval_sub`, `p1Eval_smul`, `p1Eval_zero`, `p1Eval_star`,
  `p1Deriv_add`, `p1Deriv_sub`, `p1Deriv_smul`, `p1Deriv_zero`, `p1Deriv_star`,
  `continuous_p1Eval`, `p1Eval_node`, `p1Eval_zero_node`, `p1Eval_end_node`,
  `p1Eval_eq_on_cell`, `p1Deriv_eq_on_cell`, `hasDerivAt_p1Eval_of_mem_Ioo`,
  `p1Deriv_eq_deriv_p1Eval_of_mem_Ioo`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 2.3 & Appendix A):
  * : `hatBasisFun_eq_left`, `hatBasisFun_eq_right`,
    `hatBasisFun_eq_zero_of_not_mem_Icc`, `hatDeriv`, `hatDeriv_eq_deriv_hatBasisFun_of_mem_Ioo`.
  * , : `p1Eval`, `p1Deriv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2305_12038

/-! ### Uniform 1D Mesh, Hat Shape Functions, and Interior Derivatives -/

section MeshAndHatBasis

/-- Specialization of `Real.uniformMeshStep` to the domain `[0, L]`: `h = L / N`. -/
@[simp, grind =]
theorem uniformMeshStep_zero_left (L : ℝ) (N : ℕ) :
    Real.uniformMeshStep 0 L N = L / N := by
  rw [Real.uniformMeshStep_def, sub_zero]

/-- Specialization of `Real.uniformMeshNode` to the domain `[0, L]`: `x_A = A * (L / N)`. -/
theorem uniformMeshNode_zero_left (L : ℝ) (N A : ℕ) :
    Real.uniformMeshNode 0 L N A = (A : ℝ) * (L / N) := by
  rw [Real.uniformMeshNode_def, uniformMeshStep_zero_left, zero_add]

/-- On the left slope `[x_{A - 1}, x_A]` (`1 ≤ A`), the hat basis function
`Real.hatBasisFun 0 L N A` matches `(x - x_{A - 1}) / (x_A - x_{A - 1})`. -/
theorem hatBasisFun_eq_left {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {A : ℕ} (hA : 1 ≤ A)
    {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N (A - 1)) (Real.uniformMeshNode 0 L N A)) :
    Real.hatBasisFun 0 L N A x =
      (x - Real.uniformMeshNode 0 L N (A - 1)) /
        (Real.uniformMeshNode 0 L N A - Real.uniformMeshNode 0 L N (A - 1)) := by
  have hh : 0 < Real.uniformMeshStep 0 L N := Real.uniformMeshStep_pos hL hN
  have hdiff : Real.uniformMeshNode 0 L N A - Real.uniformMeshNode 0 L N (A - 1) =
      Real.uniformMeshStep 0 L N := Real.uniformMeshNode_sub_pred 0 L N hA
  rw [Real.hatBasisFun_def, hdiff, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  have hval : 1 - (Real.uniformMeshNode 0 L N A - x) / Real.uniformMeshStep 0 L N =
      (x - Real.uniformMeshNode 0 L N (A - 1)) / Real.uniformMeshStep 0 L N := by
    rw [eq_div_iff hh.ne']
    linarith [div_mul_cancel₀ (Real.uniformMeshNode 0 L N A - x) hh.ne']
  rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh.le)]

/-- On `[x_{A - 1}, x_A]` (`1 ≤ A`), `Real.hatBasisFun 0 L N A x = (x - x_{A - 1}) / (L / N)`. -/
theorem hatBasisFun_eq_left_div {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {A : ℕ} (hA : 1 ≤ A)
    {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N (A - 1)) (Real.uniformMeshNode 0 L N A)) :
    Real.hatBasisFun 0 L N A x = (x - Real.uniformMeshNode 0 L N (A - 1)) / (L / N) := by
  rw [hatBasisFun_eq_left hL hN hA hx, Real.uniformMeshNode_sub_pred 0 L N hA,
    uniformMeshStep_zero_left]

/-- On the right slope `[x_A, x_{A + 1}]`, the hat basis function `Real.hatBasisFun 0 L N A`
matches `(x_{A + 1} - x) / (x_{A + 1} - x_A)`. -/
theorem hatBasisFun_eq_right {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N A) (Real.uniformMeshNode 0 L N (A + 1))) :
    Real.hatBasisFun 0 L N A x =
      (Real.uniformMeshNode 0 L N (A + 1) - x) /
        (Real.uniformMeshNode 0 L N (A + 1) - Real.uniformMeshNode 0 L N A) := by
  have hh : 0 < Real.uniformMeshStep 0 L N := Real.uniformMeshStep_pos hL hN
  have hdiff : Real.uniformMeshNode 0 L N (A + 1) - Real.uniformMeshNode 0 L N A =
      Real.uniformMeshStep 0 L N := Real.uniformMeshNode_succ_sub 0 L N A
  rw [Real.hatBasisFun_def, hdiff, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hval : 1 - (x - Real.uniformMeshNode 0 L N A) / Real.uniformMeshStep 0 L N =
      (Real.uniformMeshNode 0 L N (A + 1) - x) / Real.uniformMeshStep 0 L N := by
    rw [eq_div_iff hh.ne']
    linarith [div_mul_cancel₀ (x - Real.uniformMeshNode 0 L N A) hh.ne']
  rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh.le)]

/-- On `[x_A, x_{A + 1}]`, `Real.hatBasisFun 0 L N A x = (x_{A + 1} - x) / (L / N)`. -/
theorem hatBasisFun_eq_right_div {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N A) (Real.uniformMeshNode 0 L N (A + 1))) :
    Real.hatBasisFun 0 L N A x = (Real.uniformMeshNode 0 L N (A + 1) - x) / (L / N) := by
  rw [hatBasisFun_eq_right hL hN A hx, Real.uniformMeshNode_succ_sub 0 L N A,
    uniformMeshStep_zero_left]

/-- For `1 ≤ A`, `Real.hatBasisFun 0 L N A x` vanishes outside `[x_{A - 1}, x_{A + 1}]`. -/
theorem hatBasisFun_eq_zero_of_not_mem_Icc {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A : ℕ} (hA : 1 ≤ A) {x : ℝ}
    (hx : x ∉ Icc (Real.uniformMeshNode 0 L N (A - 1)) (Real.uniformMeshNode 0 L N (A + 1))) :
    Real.hatBasisFun 0 L N A x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx_lt | hx_gt
  · exact Real.hatBasisFun_eq_zero_of_le_pred hL hN hA hx_lt.le
  · exact Real.hatBasisFun_eq_zero_of_succ_le hL hN A hx_gt.le

/-- For `A = 0`, `Real.hatBasisFun 0 L N 0 x` vanishes for `x ≥ x_1`. -/
theorem hatBasisFun_zero_eq_zero_of_step_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : Real.uniformMeshNode 0 L N 1 ≤ x) :
    Real.hatBasisFun 0 L N 0 x = 0 :=
  Real.hatBasisFun_eq_zero_of_succ_le hL hN 0 hx

/-- Cell-wise evaluation formula for `Real.hatBasisFun 0 L N A` on `[x_k, x_{k + 1}]`. -/
theorem hatBasisFun_eq_on_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    Real.hatBasisFun 0 L N A x =
      if A = k + 1 then (x - Real.uniformMeshNode 0 L N k) / (L / N)
      else if A = k then (Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N)
      else 0 := by
  rcases eq_or_ne A (k + 1) with h1 | h1
  · rw [ite_eq_left h1, h1]
    have h := hatBasisFun_eq_left_div hL hN (by omega : 1 ≤ k + 1) hx
    simpa only [Nat.add_sub_cancel] using h
  · rw [ite_eq_right h1]
    rcases eq_or_ne A k with h2 | h2
    · rw [ite_eq_left h2, h2]
      exact hatBasisFun_eq_right_div hL hN k hx
    · rw [ite_eq_right h2]
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact Real.hatBasisFun_eq_zero_of_succ_le hL hN A
          ((Real.uniformMeshNode_mono hL.le N (by omega)).trans hx.1)
      · exact Real.hatBasisFun_eq_zero_of_le_pred hL hN (by omega)
          (hx.2.trans (Real.uniformMeshNode_mono hL.le N (by omega)))

/-- Piecewise constant interior derivative of the `A`-th hat shape function on `[0, L]`:
`1 / h` on `(x_{A - 1}, x_A)` (when `1 ≤ A`), `-(1 / h)` on `(x_A, x_{A + 1})`, and `0`
elsewhere. -/
def hatDeriv (L : ℝ) (N A : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧ x < Real.uniformMeshNode 0 L N A then
    1 / Real.uniformMeshStep 0 L N
  else if Real.uniformMeshNode 0 L N A < x ∧ x < Real.uniformMeshNode 0 L N (A + 1) then
    -(1 / Real.uniformMeshStep 0 L N)
  else 0

/-- Definitional unfolding of `hatDeriv`. -/
theorem hatDeriv_def (L : ℝ) (N A : ℕ) (x : ℝ) :
    hatDeriv L N A x =
      if 1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧ x < Real.uniformMeshNode 0 L N A then
        1 / Real.uniformMeshStep 0 L N
      else if Real.uniformMeshNode 0 L N A < x ∧ x < Real.uniformMeshNode 0 L N (A + 1) then
        -(1 / Real.uniformMeshStep 0 L N)
      else 0 := rfl

/-- On `(x_{A - 1}, x_A)` (`1 ≤ A`), `hatDeriv L N A x = 1 / (L / N)`. -/
theorem hatDeriv_eq_left {L : ℝ} {N A : ℕ} (hA : 1 ≤ A) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N (A - 1)) (Real.uniformMeshNode 0 L N A)) :
    hatDeriv L N A x = 1 / (L / N) := by
  rw [hatDeriv_def, ite_eq_left ⟨hA, hx.1, hx.2⟩, uniformMeshStep_zero_left]

/-- On `(x_A, x_{A + 1})`, `hatDeriv L N A x = -(1 / (L / N))`. -/
theorem hatDeriv_eq_right {L : ℝ} {N A : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N A) (Real.uniformMeshNode 0 L N (A + 1))) :
    hatDeriv L N A x = -(1 / (L / N)) := by
  have hnot : ¬ (1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧
      x < Real.uniformMeshNode 0 L N A) := fun h ↦ absurd hx.1 (not_lt.mpr h.2.2.le)
  rw [hatDeriv_def, ite_eq_right hnot, ite_eq_left ⟨hx.1, hx.2⟩, uniformMeshStep_zero_left]

/-- Outside `(x_{A - 1}, x_A)` (for `1 ≤ A`) and `(x_A, x_{A + 1})`, `hatDeriv L N A x = 0`. -/
theorem hatDeriv_eq_zero {L : ℝ} {N A : ℕ} {x : ℝ}
    (h1 : ¬ (1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧ x < Real.uniformMeshNode 0 L N A))
    (h2 : x ∉ Ioo (Real.uniformMeshNode 0 L N A) (Real.uniformMeshNode 0 L N (A + 1))) :
    hatDeriv L N A x = 0 := by
  have h2' : ¬ (Real.uniformMeshNode 0 L N A < x ∧ x < Real.uniformMeshNode 0 L N (A + 1)) := h2
  rw [hatDeriv_def, ite_eq_right h1, ite_eq_right h2']

/-- Cell-wise constant formula for `hatDeriv L N A` on the open element `(x_k, x_{k + 1})`. -/
theorem hatDeriv_eq_on_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (A k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    hatDeriv L N A x =
      if A = k + 1 then 1 / (L / N)
      else if A = k then -(1 / (L / N))
      else 0 := by
  rcases eq_or_ne A (k + 1) with h1 | h1
  · rw [ite_eq_left h1, h1]
    exact hatDeriv_eq_left (by omega) hx
  · rw [ite_eq_right h1]
    rcases eq_or_ne A k with h2 | h2
    · rw [ite_eq_left h2, h2]
      exact hatDeriv_eq_right hx
    · rw [ite_eq_right h2]
      refine hatDeriv_eq_zero ?_ ?_
      · rintro ⟨hA, hx1, hx2⟩
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have hle := Real.uniformMeshNode_mono hL.le N hlt.le
          linarith [hx.1]
        · have hle : Real.uniformMeshNode 0 L N (k + 1) ≤ Real.uniformMeshNode 0 L N (A - 1) :=
            Real.uniformMeshNode_mono hL.le N (by omega)
          linarith [hx.2]
      · rintro ⟨hx1, hx2⟩
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have hle : Real.uniformMeshNode 0 L N (A + 1) ≤ Real.uniformMeshNode 0 L N k :=
            Real.uniformMeshNode_mono hL.le N (by omega)
          linarith [hx.1]
        · have hle : Real.uniformMeshNode 0 L N (k + 1) ≤ Real.uniformMeshNode 0 L N A :=
            Real.uniformMeshNode_mono hL.le N (by omega)
          linarith [hx.2]

/-- On every open cell `(x_k, x_{k + 1})`, `Real.hatBasisFun 0 L N A` is differentiable with
derivative `hatDeriv L N A x`. -/
theorem hasDerivAt_hatBasisFun_of_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    HasDerivAt (Real.hatBasisFun 0 L N A) (hatDeriv L N A x) x := by
  rw [hatDeriv_eq_on_cell hL A k hx]
  have hmem := Ioo_mem_nhds hx.1 hx.2
  split_ifs with h1 h2
  · have heq : Real.hatBasisFun 0 L N A =ᶠ[nhds x]
        fun t ↦ (t - Real.uniformMeshNode 0 L N k) / (L / N) := by
      filter_upwards [hmem] with t ht
      rw [hatBasisFun_eq_on_cell hL hN A k ⟨ht.1.le, ht.2.le⟩, ite_eq_left h1]
    simpa using (((hasDerivAt_id x).sub_const _).div_const (L / N)).congr_of_eventuallyEq heq
  · have heq : Real.hatBasisFun 0 L N A =ᶠ[nhds x]
        fun t ↦ (Real.uniformMeshNode 0 L N (k + 1) - t) / (L / N) := by
      filter_upwards [hmem] with t ht
      rw [hatBasisFun_eq_on_cell hL hN A k ⟨ht.1.le, ht.2.le⟩, ite_eq_right h1, ite_eq_left h2]
    have hd : HasDerivAt (fun t ↦ (Real.uniformMeshNode 0 L N (k + 1) - t) / (L / N))
        (-(1 / (L / N))) x := by
      simpa [neg_div] using
        (((hasDerivAt_id x).const_sub (Real.uniformMeshNode 0 L N (k + 1))).div_const (L / N))
    exact hd.congr_of_eventuallyEq heq
  · have heq : Real.hatBasisFun 0 L N A =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with t ht
      rw [hatBasisFun_eq_on_cell hL hN A k ⟨ht.1.le, ht.2.le⟩, ite_eq_right h1, ite_eq_right h2]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

/-- On every open cell `(x_k, x_{k + 1})`, `hatDeriv L N A x` equals
`deriv (Real.hatBasisFun 0 L N A) x`. -/
theorem hatDeriv_eq_deriv_hatBasisFun_of_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    hatDeriv L N A x = deriv (Real.hatBasisFun 0 L N A) x :=
  (hasDerivAt_hatBasisFun_of_mem_Ioo hL hN A k hx).deriv.symm

end MeshAndHatBasis

/-! ### 1D `P₁` Finite Element Functions and Derivatives -/

section P1Space

/-- Complex-valued 1D piecewise-linear (`P₁`) finite element function associated with nodal values
`U : Fin (N + 1) → ℂ` on `[0, L]` (Eq. `A2`). -/
def p1Eval (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ B : Fin (N + 1), U B * (Real.hatBasisFun 0 L N B.1 x : ℂ)

/-- Definitional unfolding of `p1Eval`. -/
theorem p1Eval_def (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Eval L N U x = ∑ B : Fin (N + 1), U B * (Real.hatBasisFun 0 L N B.1 x : ℂ) := rfl

/-- Piecewise-constant interior spatial derivative of `p1Eval L N U` on `[0, L]`. -/
def p1Deriv (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ)

/-- Definitional unfolding of `p1Deriv`. -/
theorem p1Deriv_def (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Deriv L N U x = ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ) := rfl

/-- Additivity of `p1Eval` in the nodal vector `U`. -/
@[simp, grind =]
theorem p1Eval_add (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Eval L N (U + V) x = p1Eval L N U x + p1Eval L N V x := by
  simp [p1Eval_def, add_mul, Finset.sum_add_distrib]

/-- Subtraction of `p1Eval` in the nodal vector `U`. -/
@[simp, grind =]
theorem p1Eval_sub (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Eval L N (U - V) x = p1Eval L N U x - p1Eval L N V x := by
  simp [p1Eval_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `p1Eval`. -/
@[simp, grind =]
theorem p1Eval_smul (L : ℝ) (N : ℕ) (c : ℂ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Eval L N (c • U) x = c * p1Eval L N U x := by
  simp [p1Eval_def, mul_assoc, Finset.mul_sum]

/-- Zero nodal vector evaluates to `0` under `p1Eval`. -/
@[simp, grind =]
theorem p1Eval_zero (L : ℝ) (N : ℕ) (x : ℝ) : p1Eval L N 0 x = 0 := by
  simp [p1Eval_def]

/-- Complex conjugation commutes with `p1Eval`. -/
@[simp, grind =]
theorem p1Eval_star (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Eval L N (star U) x = star (p1Eval L N U x) := by
  simp [p1Eval_def]

/-- Additivity of `p1Deriv` in the nodal vector `U`. -/
@[simp, grind =]
theorem p1Deriv_add (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Deriv L N (U + V) x = p1Deriv L N U x + p1Deriv L N V x := by
  simp [p1Deriv_def, add_mul, Finset.sum_add_distrib]

/-- Subtraction of `p1Deriv` in the nodal vector `U`. -/
@[simp, grind =]
theorem p1Deriv_sub (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Deriv L N (U - V) x = p1Deriv L N U x - p1Deriv L N V x := by
  simp [p1Deriv_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `p1Deriv`. -/
@[simp, grind =]
theorem p1Deriv_smul (L : ℝ) (N : ℕ) (c : ℂ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Deriv L N (c • U) x = c * p1Deriv L N U x := by
  simp [p1Deriv_def, mul_assoc, Finset.mul_sum]

/-- Zero nodal vector evaluates to `0` under `p1Deriv`. -/
@[simp, grind =]
theorem p1Deriv_zero (L : ℝ) (N : ℕ) (x : ℝ) : p1Deriv L N 0 x = 0 := by
  simp [p1Deriv_def]

/-- Complex conjugation commutes with `p1Deriv`. -/
@[simp, grind =]
theorem p1Deriv_star (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    p1Deriv L N (star U) x = star (p1Deriv L N U x) := by
  simp [p1Deriv_def]

/-- Continuity of `p1Eval L N U` on `ℝ`. -/
theorem continuous_p1Eval (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) :
    Continuous (p1Eval L N U) := by
  rw [show p1Eval L N U = fun x ↦ ∑ B : Fin (N + 1), U B * (Real.hatBasisFun 0 L N B.1 x : ℂ)
    from rfl]
  have hterm : ∀ B : Fin (N + 1),
      Continuous (fun x ↦ U B * (Real.hatBasisFun 0 L N B.1 x : ℂ)) :=
    fun B ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_hatBasisFun 0 L N B.1))
  fun_prop

/-- Nodal interpolation identity: `p1Eval L N U x_A = U A` for every node `A : Fin (N + 1)`. -/
@[simp, grind =]
theorem p1Eval_node {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ)
    (A : Fin (N + 1)) :
    p1Eval L N U (Real.uniformMeshNode 0 L N A.1) = U A := by
  rw [p1Eval_def, Finset.sum_eq_single A]
  · rw [Real.hatBasisFun_node_self, Complex.ofReal_one, mul_one]
  · intro B _ hBA
    rw [Real.hatBasisFun_node_of_ne hL hN (fun h ↦ hBA (Fin.ext h)), Complex.ofReal_zero, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ A) hnot

/-- Left boundary evaluation `p1Eval L N U 0 = U 0`. -/
@[simp, grind =]
theorem p1Eval_zero_node {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) :
    p1Eval L N U 0 = U 0 := by
  have h := p1Eval_node hL hN U 0
  rwa [Fin.val_zero, Real.uniformMeshNode_zero] at h

/-- Right boundary evaluation `p1Eval L N U L = U (Fin.last N)`. -/
@[simp, grind =]
theorem p1Eval_end_node {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) :
    p1Eval L N U L = U (Fin.last N) := by
  have h := p1Eval_node hL hN U (Fin.last N)
  rwa [Fin.val_last, Real.uniformMeshNode_self 0 L (by omega)] at h

private lemma sum_univ_cell_pair {N k : ℕ} (hk : k < N) (f : Fin (N + 1) → ℂ)
    (hrest : ∀ B : Fin (N + 1), B.1 ≠ k → B.1 ≠ k + 1 → f B = 0) :
    ∑ B : Fin (N + 1), f B = f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩ := by
  let i0 : Fin (N + 1) := ⟨k, by omega⟩
  let i1 : Fin (N + 1) := ⟨k + 1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
  have h0 : ∑ B ∈ (Finset.univ.erase i0).erase i1, f B = 0 := by
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hB
    exact hrest B (fun h ↦ hB.2.1 (Fin.ext h)) (fun h ↦ hB.1 (Fin.ext h))
  rw [h0, add_zero]

/-- Cell-wise evaluation of `p1Eval L N U` on `[x_k, x_{k + 1}]` for `k < N`. -/
theorem p1Eval_eq_on_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ)
    {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Icc (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    p1Eval L N U x =
      U ⟨k, by omega⟩ * (((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N) : ℝ) : ℂ) +
        U ⟨k + 1, by omega⟩ * (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) := by
  rw [p1Eval_def, sum_univ_cell_pair hk _ fun B hb0 hb1 ↦ by
    rw [hatBasisFun_eq_on_cell hL hN B.1 k hx, ite_eq_right hb1, ite_eq_right hb0,
      Complex.ofReal_zero, mul_zero]]
  rw [hatBasisFun_eq_on_cell hL hN k k hx, ite_eq_right (by omega : k ≠ k + 1), ite_eq_left rfl,
    hatBasisFun_eq_on_cell hL hN (k + 1) k hx, ite_eq_left rfl]

/-- Cell-wise constant value of `p1Deriv L N U` on the open element `(x_k, x_{k + 1})` (`k < N`). -/
theorem p1Deriv_eq_on_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (_hN : 1 ≤ N) (U : Fin (N + 1) → ℂ)
    {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    p1Deriv L N U x = (U ⟨k + 1, by omega⟩ - U ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ) := by
  rw [p1Deriv_def, sum_univ_cell_pair hk _ fun B hb0 hb1 ↦ by
    rw [hatDeriv_eq_on_cell hL B.1 k hx, ite_eq_right hb1, ite_eq_right hb0,
      Complex.ofReal_zero, mul_zero]]
  rw [hatDeriv_eq_on_cell hL k k hx, ite_eq_right (by omega : k ≠ k + 1), ite_eq_left rfl,
    hatDeriv_eq_on_cell hL (k + 1) k hx, ite_eq_left rfl]
  push_cast
  ring

/-- On every open cell `(x_k, x_{k + 1})`, `p1Eval L N U` is differentiable with derivative
`p1Deriv L N U x`. -/
theorem hasDerivAt_p1Eval_of_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    HasDerivAt (p1Eval L N U) (p1Deriv L N U x) x := by
  rw [show p1Eval L N U = fun t ↦ ∑ B : Fin (N + 1), U B * (Real.hatBasisFun 0 L N B.1 t : ℂ)
    from rfl, p1Deriv_def]
  exact HasDerivAt.fun_sum fun B _ ↦
    (hasDerivAt_hatBasisFun_of_mem_Ioo hL hN B.1 k hx).ofReal_comp.const_mul (U B)

/-- On every open cell `(x_k, x_{k + 1})`, `p1Deriv L N U x = deriv (p1Eval L N U) x`. -/
theorem p1Deriv_eq_deriv_p1Eval_of_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    p1Deriv L N U x = deriv (p1Eval L N U) x :=
  (hasDerivAt_p1Eval_of_mem_Ioo hL hN U k hx).deriv.symm

end P1Space

end Papers.arxiv_2305_12038

end
