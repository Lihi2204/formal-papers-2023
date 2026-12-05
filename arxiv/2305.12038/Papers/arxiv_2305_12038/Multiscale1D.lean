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

public import Papers.arxiv_2305_12038.Stabilized1DTimescales

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Variational Multiscale (VMS) and Galerkin/Least-Squares (GLS) Methods

Formalization of Sections 2.6 and 2.7 (`arXiv:2305.12038v1`) on `[0, L]` (`L > 0`, `N ≥ 1` uniform
`P₁` elements): 1D Variational Multiscale (VMS) and Galerkin/Least-Squares (GLS) weak forms, exact
algebraic equivalence for real parameters and `P₁` elements, Hermitian GLS penalty positivity, and
unconditional unsteady existence and uniqueness.

## Main declarations

* 1D VMS & GLS weak forms and well-posedness: `vmsUnresolvedScale`, `vmsUnresolvedScale_def`,
  `vmsTotalScale`, `vmsTotalScale_def`, `vmsWeakForm1D`, `vmsWeakForm1D_def`,
  `vmsWeakForm1D_eq_supgWeakForm1D_sub`, `vmsWeakForm1D_eq_galerkinWeakForm1D`, `res1DAdjoint`,
  `res1DAdjoint_def`, `res1DAdjoint_eq_star_res1DLin_star`, `res1DAdjoint_star_eq_star_res1DLin`,
  `glsWeakForm1D`, `glsWeakForm1D_def`, `glsWeakForm1D_eq_vmsWeakForm1D`,
  `glsPenalty_star_self_eq`, `re_glsPenalty_star_self_nonneg`, `re_glsPenalty_star_self_pos`,
  `re_glsWeakForm1D_star_self`, `glsWeakForm1D_unique`, `vmsWeakForm1D_unique`,
  `vmsWeakForm1D_existsUnique`, `glsWeakForm1D_existsUnique`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`): Sections 2.6 and 2.7
  (–, ).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1D VMS and GLS Weak Forms, Exact Equivalence, and Unconditional Well-Posedness -/

section VMSAndGLS1D

/-- Unresolved fine-scale model `φ' = -τ r(φ^h)` on `P₁` element interiors (Eq. `phip`). -/
def vmsUnresolvedScale (a ω τ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  -τ * res1DLin a ω L N U x

/-- Definitional unfolding of `vmsUnresolvedScale`. -/
theorem vmsUnresolvedScale_def (a ω τ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    vmsUnresolvedScale a ω τ L N U x = -τ * res1DLin a ω L N U x := rfl

/-- Multiscale decomposition `φ = φ^h + φ'` (Eq. `phi-vms`). -/
def vmsTotalScale (a ω τ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  p1Eval L N U x + vmsUnresolvedScale a ω τ L N U x

/-- Definitional unfolding of `vmsTotalScale`. -/
theorem vmsTotalScale_def (a ω τ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    vmsTotalScale a ω τ L N U x = p1Eval L N U x + vmsUnresolvedScale a ω τ L N U x := rfl

/-- 1D Variational Multiscale (VMS) weak form (Eq. `1D-vms`): SUPG minus `∑_e (i ω τ w^h,
r(φ^h))_{Ω_e}`. -/
def vmsWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x) -
    (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x)

/-- Definitional unfolding of `vmsWeakForm1D`. -/
theorem vmsWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    vmsWeakForm1D a ω κ τ L N w U = galerkinWeakForm1D a ω κ L N w U +
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x) -
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x) := rfl

/-- Relation between `vmsWeakForm1D` and `supgWeakForm1D` (Eq. `1D-vms`). -/
theorem vmsWeakForm1D_eq_supgWeakForm1D_sub (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    vmsWeakForm1D a ω κ τ L N w U = supgWeakForm1D a ω κ τ L N w U -
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x) := by
  rw [vmsWeakForm1D_def, supgWeakForm1D_def]

/-- For boundary-vanishing `w`, `vmsWeakForm1D` reduces to `galerkinWeakForm1D` with
`ã = (1 - 2 i ω τ) a`, `ω̃ = (1 - i ω τ) ω`, and `κ̃ = κ + τ a²`. -/
theorem vmsWeakForm1D_eq_galerkinWeakForm1D (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0)
    (U : Fin (N + 1) → ℂ) :
    vmsWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D ((1 - 2 * Complex.I * ω * τ) * a) ((1 - Complex.I * ω * τ) * ω) (κ +
        τ * a ^ 2) L N w U := by
  have hi_vms : ∀ k < N, IntervalIntegrable
      (fun x ↦ (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun _ hk ↦ by
    simpa [res1DLin_def] using intervalIntegrable_p1_bilin_cell (Complex.I * ω * τ) 0 (Complex.I *
      ω) a hL hN w U hk
  have hc1 : IntervalIntegrable (fun x ↦ p1Eval L N w x * p1Eval L N U x) volume 0 L :=
    intervalIntegrable_uniformMesh_of_cells hN fun k _ ↦
      ((continuous_p1Eval L N w).mul (continuous_p1Eval L N U)).intervalIntegrable
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))
  have hc2 : IntervalIntegrable (fun x ↦ p1Eval L N w x * p1Deriv L N U x) volume 0 L :=
    intervalIntegrable_uniformMesh_of_cells hN fun _ hk ↦ by
      simpa using intervalIntegrable_p1_bilin_cell 1 0 0 1 hL hN w U hk
  have hvms_term : -∑ k ∈ Finset.range N,
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x =
      inner1D L (p1Eval L N w) (fun x ↦ (ω ^ 2 * τ) * p1Eval L N U x) +
        inner1D L (p1Eval L N w) (fun x ↦ (-Complex.I * ω * τ * a) * p1Deriv L N U x) := by
    have hpt : (fun x ↦ (Complex.I * ω * τ * p1Eval L N w x) * res1DLin a ω L N U x) =
        fun x ↦ (Complex.I * ω * τ * (Complex.I * ω)) * (p1Eval L N w x * p1Eval L N U x) +
          (Complex.I * ω * τ * a) * (p1Eval L N w x * p1Deriv L N U x) := by
      ext x; rw [res1DLin_def]; ring
    rw [← sum_intervalIntegral_uniformMesh_cells hN hi_vms, hpt,
      intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      inner1D_const_mul_right, inner1D_const_mul_right, inner1D_def, inner1D_def]
    have hI : -(Complex.I * ω * τ * (Complex.I * ω)) = ω ^ 2 * τ := by
      calc -(Complex.I * ω * τ * (Complex.I * ω)) = -(Complex.I ^ 2 * ω ^ 2 * τ) := by ring
      _ = ω ^ 2 * τ := by rw [Complex.I_sq]; ring
    linear_combination (∫ x in (0 : ℝ)..L, p1Eval L N w x * p1Eval L N U x) * hI
  have hm_int : ∀ c : ℂ, IntervalIntegrable (fun x ↦
    p1Eval L N w x * (c * p1Eval L N U x)) volume 0 L :=
    fun c ↦ by rw [show (fun x ↦ p1Eval L N w x * (c * p1Eval L N U x)) =
      fun x ↦ c * (p1Eval L N w x * p1Eval L N U x) by ext x; ring]; exact hc1.const_mul _
  have hmass : inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ω * p1Eval L N U x) +
      inner1D L (p1Eval L N w) (fun x ↦ (ω ^ 2 * τ) * p1Eval L N U x) =
      inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ((1 -
        Complex.I * ω * τ) * ω) * p1Eval L N U x) := by
    rw [inner1D_def, inner1D_def, inner1D_def,
      ← intervalIntegral.integral_add (hm_int _) (hm_int _)]
    congr 1; ext x;
      linear_combination -(p1Eval L N w x * p1Eval L N U x * ω ^ 2 * τ) * Complex.I_sq.symm
  have ⟨hconv, _⟩ := add_inner1D_conv_and_diff (a -
    Complex.I * ω * τ * a) (-Complex.I * ω * τ * a) κ (τ * a ^ 2) hL hN w U
  rw [vmsWeakForm1D_eq_supgWeakForm1D_sub,
    supgWeakForm1D_eq_galerkinWeakForm1D a ω κ τ hL hN hw0 hwN U,
    sub_eq_add_neg, hvms_term, galerkinWeakForm1D_def, galerkinWeakForm1D_def,
    show (1 - 2 * Complex.I * ω * τ) * a = (a - Complex.I * ω * τ * a) +
      (-Complex.I * ω * τ * a) by ring]
  linear_combination hmass + hconv

/-- Adjoint residual operator `r^*(w^h) = -i ω* w^h + a* w^h_{,x}` on test functions (Eq.
`lsq-base`). -/
def res1DAdjoint (a ω : ℂ) (L : ℝ) (N : ℕ) (w : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * star ω * p1Eval L N w x + star a * p1Deriv L N w x

/-- Definitional unfolding of `res1DAdjoint`. -/
theorem res1DAdjoint_def (a ω : ℂ) (L : ℝ) (N : ℕ) (w : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DAdjoint a ω L N w x = -Complex.I * star ω * p1Eval L N w x +
      star a * p1Deriv L N w x := rfl

/-- Adjoint identity `res1DAdjoint a ω L N w x = star (res1DLin a ω L N (star w) x)`. -/
theorem res1DAdjoint_eq_star_res1DLin_star (a ω : ℂ) (L : ℝ) (N : ℕ) (w : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DAdjoint a ω L N w x = star (res1DLin a ω L N (star w) x) := by
  rw [res1DAdjoint_def, res1DLin_def, p1Eval_star, p1Deriv_star]; simp

/-- Specializing to `w = star U` recovers `star (res1DLin a ω L N U x)`. -/
@[simp]
theorem res1DAdjoint_star_eq_star_res1DLin (a ω : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DAdjoint a ω L N (star U) x = star (res1DLin a ω L N U x) := by
  rw [res1DAdjoint_eq_star_res1DLin_star, star_star]

/-- 1D Galerkin/Least-Squares (GLS) weak form (Eq. `lsq-base`): baseline Galerkin plus `∑_e
(r^*(w^h), τ r(φ^h))_{Ω_e}`. -/
def glsWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      res1DAdjoint a ω L N w x * (τ * res1DLin a ω L N U x))

/-- Definitional unfolding of `glsWeakForm1D`. -/
theorem glsWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    glsWeakForm1D a ω κ τ L N w U = galerkinWeakForm1D a ω κ L N w U +
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        res1DAdjoint a ω L N w x * (τ * res1DLin a ω L N U x)) := rfl

/-- Exact algebraic equivalence between GLS and VMS for linear (`P₁`) elements and real `a ω τ : ℝ`.
-/
theorem glsWeakForm1D_eq_vmsWeakForm1D (a ω τ : ℝ) (κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N + 1) → ℂ) :
    glsWeakForm1D (a : ℂ) (ω : ℂ) κ (τ : ℂ) L N w U =
      vmsWeakForm1D (a : ℂ) (ω : ℂ) κ (τ : ℂ) L N w U := by
  rw [glsWeakForm1D_def, vmsWeakForm1D_def, add_sub_assoc]; congr 1; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hi1 : IntervalIntegrable (fun x ↦
    ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) * res1DLin (a : ℂ) (ω : ℂ) L N U x)
      volume (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
    simpa [res1DLin_def] using intervalIntegrable_p1_bilin_cell 0 ((τ : ℂ) * (a : ℂ)) (Complex.I *
      (ω : ℂ)) (a : ℂ) hL hN w U hkN
  have hi2 : IntervalIntegrable (fun x ↦
    (Complex.I * (ω : ℂ) * (τ : ℂ) * p1Eval L N w x) * res1DLin (a : ℂ) (ω : ℂ) L N U x)
      volume (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
    simpa [res1DLin_def] using intervalIntegrable_p1_bilin_cell (Complex.I * (ω : ℂ) * (τ : ℂ)) 0
      (Complex.I * (ω : ℂ)) (a : ℂ) hL hN w U hkN
  rw [← intervalIntegral.integral_sub hi1 hi2]
  congr 1; ext x; rw [res1DAdjoint_def]; simp only [Complex.star_def, Complex.conj_ofReal]; ring

private lemma intervalIntegrable_glsPenalty_star_self_cell (a ω : ℂ) (τ : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) :
    IntervalIntegrable (fun x ↦ res1DAdjoint a ω L N (star U) x * ((τ : ℂ) * res1DLin a ω L N U x))
      volume (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
  let r₀ : ℝ → ℂ := fun x ↦ Complex.I * ω * p1Eval L N U x +
    a * ((U ⟨k + 1, by omega⟩ - U ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ))
  exact intervalIntegrable_of_continuous_on_cell hL k (g := fun x ↦ star (r₀ x) * ((τ : ℂ) * r₀ x))
    ((Complex.continuous_conj.comp ((continuous_const.mul (continuous_p1Eval L N U)).add
      continuous_const)).mul
      (continuous_const.mul ((continuous_const.mul (continuous_p1Eval L N U)).add
        continuous_const)))
    fun _ hx ↦ by rw [res1DAdjoint_star_eq_star_res1DLin, res1DLin_def,
      p1Deriv_eq_on_cell hL hN U hk hx]

/-- Hermitian GLS penalty identity on `[0, L]`: `(r^*(U^*), τ r(U)) = τ ∑_e ∫ ‖r(U)‖²`. -/
theorem glsPenalty_star_self_eq (a ω : ℂ) (τ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) :
    inner1D L (res1DAdjoint a ω L N (star U)) (fun x ↦ (τ : ℂ) * res1DLin a ω L N U x) =
      ∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          res1DAdjoint a ω L N (star U) x * ((τ : ℂ) * res1DLin a ω L N U x) ∧
    (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          res1DAdjoint a ω L N (star U) x * ((τ : ℂ) * res1DLin a ω L N U x)) =
      ((τ * ∑ k ∈ Finset.range N,
        ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            ‖res1DLin a ω L N U x‖ ^ 2 : ℝ) : ℂ) := by
  have hi : ∀ k < N, IntervalIntegrable
      (fun x ↦ res1DAdjoint a ω L N (star U) x * ((τ : ℂ) * res1DLin a ω L N U x)) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) :=
    fun _ hk ↦ intervalIntegrable_glsPenalty_star_self_cell a ω τ hL hN U hk
  refine ⟨by rw [inner1D_def, sum_intervalIntegral_uniformMesh_cells hN hi], ?_⟩
  push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfun : (fun x ↦ res1DAdjoint a ω L N (star U) x * ((τ : ℂ) * res1DLin a ω L N U x)) =
      fun x ↦ (τ : ℂ) * ((‖res1DLin a ω L N U x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; rw [res1DAdjoint_star_eq_star_res1DLin]
    have hsq : star (res1DLin a ω L N U x) * res1DLin a ω L N U x =
      ((‖res1DLin a ω L N U x‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']; norm_cast
    linear_combination (τ : ℂ) * hsq
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

/-- Nonnegativity of `(r^*(U^*), τ r(U))` when `0 ≤ τ`, `0 < L`, `1 ≤ N` (imaginary part vanishes).
-/
theorem re_glsPenalty_star_self_nonneg (a ω : ℂ) {τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) :
    0 ≤ (inner1D L (res1DAdjoint a ω L N (star U)) (fun x ↦ (τ : ℂ) * res1DLin a ω L N U x)).re ∧
      (inner1D L (res1DAdjoint a ω L N (star U)) (fun x ↦ (τ : ℂ) * res1DLin a ω L N U x)).im =
        0 := by
  obtain ⟨h1, h2⟩ := glsPenalty_star_self_eq a ω τ hL hN U
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg hτ (Finset.sum_nonneg fun k _ ↦ intervalIntegral.integral_nonneg
    (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)) fun _ _ ↦ sq_nonneg _), rfl⟩

/-- Strict positivity of `(r^*(U^*), τ r(U))` when `0 < τ`, `a ≠ 0 ∨ ω ≠ 0`, `U 0 = 0`, and `U ≠ 0`.
-/
theorem re_glsPenalty_star_self_pos {a ω : ℂ} (haω : a ≠ 0 ∨ ω ≠ 0) {τ L : ℝ} (hτ : 0 < τ)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {U : Fin (N + 1) → ℂ} (hU0 : U 0 = 0) (hUne : U ≠ 0) :
    0 < (inner1D L (res1DAdjoint a ω L N (star U)) (fun x ↦
      (τ : ℂ) * res1DLin a ω L N U x)).re := by
  obtain ⟨h1, h2⟩ := glsPenalty_star_self_eq a ω τ hL hN U; rw [h1, h2, Complex.ofReal_re]
  refine mul_pos hτ ?_
  have hex : ∃ k : ℕ, ∃ hk : k < N, U ⟨k, by omega⟩ = 0 ∧ U ⟨k + 1, by omega⟩ ≠ 0 := by
    by_contra! hnone
    have hall : ∀ m : ℕ, ∀ hm : m < N + 1, U ⟨m, hm⟩ = 0 := fun m ↦ by
      induction m with
      | zero => intro _; exact hU0
      | succ k ih => intro hk; exact hnone k (by omega) (ih (by omega))
    exact hUne (funext fun i ↦ hall i.1 i.isLt)
  obtain ⟨k, hkN, hk0, hk1⟩ := hex
  have hle := Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  let g : ℝ → ℝ := fun x ↦ ‖U ⟨k + 1, by omega⟩ * (Complex.I * ω *
    (((x - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) + a / ((L / N : ℝ) : ℂ))‖ ^ 2
  have hcongr : ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      ‖res1DLin a ω L N U x‖ ^ 2 =
        ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1), g x := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_; dsimp only [g]
    rw [res1DLin_def, p1Eval_eq_on_cell hL hN U hkN ⟨hx.1.le, hx.2.le⟩,
      p1Deriv_eq_on_cell hL hN U hkN hx,
      hk0, zero_mul, zero_add, sub_zero]; congr 1; congr 1; ring
  have hdiff : Real.uniformMeshNode 0 L N (k + 1) - Real.uniformMeshNode 0 L N k = L / N := by
    rw [Real.uniformMeshNode_succ_sub 0 L N k, uniformMeshStep_zero_left]
  have hlt : Real.uniformMeshNode 0 L N k < Real.uniformMeshNode 0 L N (k + 1) := by linarith
  have hpos_pt : ∃ x₀ ∈ Icc (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)),
      0 < g x₀ := by
    let x₁ := Real.uniformMeshNode 0 L N k + (1 / 2 : ℝ) * (L / N)
    let x₂ := Real.uniformMeshNode 0 L N k + (1 / 3 : ℝ) * (L / N)
    by_cases hg1 : g x₁ = 0
    · refine ⟨x₂, ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩, ?_⟩
      have hz1 : Complex.I * ω * (((x₁ - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) +
          a / ((L / N : ℝ) : ℂ) = 0 :=
        ((sq_eq_zero_iff.mp hg1) |> norm_eq_zero.mp |> mul_eq_zero.mp).resolve_left hk1
      have hz2 : Complex.I * ω * (((x₂ - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) +
          a / ((L / N : ℝ) : ℂ) ≠ 0 := fun hz ↦ by
        have hdiff12 : Complex.I * ω * (((x₁ - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) -
            Complex.I * ω * (((x₂ - Real.uniformMeshNode 0 L N k) / (L / N) : ℝ) : ℂ) = 0 := by
          linear_combination hz1 - hz
        have hr : (x₁ - Real.uniformMeshNode 0 L N k) / (L / N) -
            (x₂ - Real.uniformMeshNode 0 L N k) / (L / N) = 1 / 6 := by
          dsimp [x₁, x₂]; field_simp [hh.ne']; ring
        rw [← mul_sub, ← Complex.ofReal_sub, hr] at hdiff12
        have hω0 : ω = 0 := (mul_eq_zero.mp (by linear_combination hdiff12 :
          (Complex.I * ((1 / 6 : ℝ) : ℂ)) * ω =
            0)).resolve_left (mul_ne_zero Complex.I_ne_zero (by norm_num))
        rw [hω0, mul_zero, zero_mul, zero_add, div_eq_zero_iff] at hz1
        exact haω.elim (fun h ↦ h (hz1.resolve_right (by exact_mod_cast hh.ne'))) (fun h ↦ h hω0)
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero hk1 hz2))
    · exact ⟨x₁, ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg1)⟩
  have hcell_pos : 0 < ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      ‖res1DLin a ω L N U x‖ ^ 2 := by
    rw [hcongr]
    exact intervalIntegral.integral_pos hlt (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ sq_nonneg _) hpos_pt
  exact lt_of_lt_of_le hcell_pos (Finset.single_le_sum
    (f := fun j ↦ ∫ x in Real.uniformMeshNode 0 L N j..Real.uniformMeshNode 0 L N (j + 1),
      ‖res1DLin a ω L N U x‖ ^ 2)
    (fun j _ ↦
      intervalIntegral.integral_nonneg (Real.uniformMeshNode_mono hL.le N (Nat.le_succ j)) fun _ _ ↦
      sq_nonneg _)
    (Finset.mem_range.mpr hkN))

/-- Real-part energy identity for real-parameter 1D GLS (and VMS) weak form tested with `star e`. -/
theorem re_glsWeakForm1D_star_self (a ω κ τ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (N + 1) → ℂ) :
    (glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N (star e) e).re =
      (a / 2) * (‖e (Fin.last N)‖ ^ 2 - ‖e 0‖ ^ 2) +
        κ * ∑ k : Fin N, ‖e k.succ - e k.castSucc‖ ^ 2 / (L / N) +
        τ * ∑ k ∈ Finset.range N,
          ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            ‖res1DLin (a : ℂ) (ω : ℂ) L N e x‖ ^ 2 := by
  have hgal := re_galerkinWeakForm1D_star_self a ω κ hL hN e
  rw [show (fun i ↦ star (e i)) = star e from rfl] at hgal
  rw [glsWeakForm1D_def, Complex.add_re, hgal,
    (glsPenalty_star_self_eq (a : ℂ) (ω : ℂ) τ hL hN e).2, Complex.ofReal_re]

/-- Unconditional uniqueness of the 1D GLS weak form solution for real `a, ω`, `κ > 0`, `τ ≥ 0`. -/
theorem glsWeakForm1D_unique (a ω : ℝ) {κ τ L : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {U₁ U₂ : Fin (N + 1) → ℂ} (h0 : U₁ 0 = U₂ 0) (hN_end : U₁ (Fin.last N) =
      U₂ (Fin.last N))
    (h1 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₁ = 0)
    (h2 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₂ = 0) : U₁ = U₂ := by
  let e : Fin (N + 1) → ℂ := U₁ - U₂; have he0 : e 0 = 0 := sub_eq_zero.mpr h0
  have heN : e (Fin.last N) = 0 := sub_eq_zero.mpr hN_end; let w : Fin (N + 1) → ℂ := star e
  have hw0 : w 0 = 0 := by simp [w, he0]
  have hwN : w (Fin.last N) = 0 := by simp [w, heN]
  have hdiff : glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w e = 0 := by
    have hsub := congrArg₂ (· - ·) (h1 w hw0 hwN) (h2 w hw0 hwN); rw [sub_self] at hsub
    have hlin : glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₁ -
        glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₂ =
        glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w e := by
      rw [glsWeakForm1D_eq_vmsWeakForm1D a ω τ (κ : ℂ) hL hN w U₁,
        glsWeakForm1D_eq_vmsWeakForm1D a ω τ (κ : ℂ) hL hN w U₂,
        glsWeakForm1D_eq_vmsWeakForm1D a ω τ (κ : ℂ) hL hN w e,
          vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN U₁,
        vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN U₂,
          vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN e,
        galerkinWeakForm1D_eq_sum _ _ _ hL hN w U₁, galerkinWeakForm1D_eq_sum _ _ _ hL hN w U₂,
        galerkinWeakForm1D_eq_sum _ _ _ hL hN w e, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun B _ ↦ by simp [e, mul_sub]
    rwa [hlin] at hsub
  have hre := congrArg Complex.re hdiff
  rw [re_glsWeakForm1D_star_self a ω κ τ hL hN e, he0, heN, norm_zero, sub_self, mul_zero,
    zero_add, Complex.zero_re] at hre
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  have hpen_nonneg : 0 ≤ τ * ∑ k ∈ Finset.range N,
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      ‖res1DLin (a : ℂ) (ω : ℂ) L N e x‖ ^ 2 := mul_nonneg hτ (Finset.sum_nonneg fun k _ ↦
    intervalIntegral.integral_nonneg (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)) fun _ _ ↦
      sq_nonneg _)
  have hstiff_nonneg : 0 ≤ κ * ∑ k : Fin N, ‖e k.succ - e k.castSucc‖ ^ 2 / (L / N) :=
    mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) hh.le)
  have hstiff0 : ∑ k : Fin N, ‖e k.succ - e k.castSucc‖ ^ 2 / (L / N) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hκ.ne'
  have hstep : ∀ k (hk : k < N), e ⟨k + 1, by omega⟩ = e ⟨k, by omega⟩ := fun k hk ↦ by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      div_nonneg (sq_nonneg _) hh.le)).mp hstiff0 ⟨k, hk⟩ (Finset.mem_univ _)
    change ‖e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩‖ ^ 2 / (L / N) = 0 at hz
    rwa [div_eq_zero_iff, or_iff_left hh.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz
  have he_all : ∀ k, ∀ hk : k < N + 1, e ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k with | zero => intro _; exact he0 | succ k ih => intro hk; rw [hstep k (by omega),
      ih (by omega)]
  exact funext fun i ↦ sub_eq_zero.mp (he_all i.1 i.isLt)

/-- Unconditional uniqueness of the 1D VMS weak form solution for real `a, ω`, `κ > 0`, `τ ≥ 0`. -/
theorem vmsWeakForm1D_unique (a ω : ℝ) {κ τ L : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {U₁ U₂ : Fin (N + 1) → ℂ} (h0 : U₁ 0 = U₂ 0) (hN_end : U₁ (Fin.last N) =
      U₂ (Fin.last N))
    (h1 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) =
      0 → vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₁ = 0)
    (h2 : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) =
      0 → vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₂ = 0) : U₁ = U₂ :=
  glsWeakForm1D_unique a ω hκ hτ hL hN h0 hN_end
    (fun w hw0 hwN ↦ by rw [glsWeakForm1D_eq_vmsWeakForm1D a ω τ _ hL hN w U₁]; exact h1 w hw0 hwN)
    (fun w hw0 hwN ↦ by rw [glsWeakForm1D_eq_vmsWeakForm1D a ω τ _ hL hN w U₂]; exact h2 w hw0 hwN)

private lemma galerkinWeakForm1D_bilinear (a ω κ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    (∀ w₁ w₂ U : Fin (N + 1) → ℂ, galerkinWeakForm1D a ω κ L N (w₁ + w₂) U =
        galerkinWeakForm1D a ω κ L N w₁ U + galerkinWeakForm1D a ω κ L N w₂ U) ∧
    (∀ (c : ℂ) (w U : Fin (N + 1) → ℂ), galerkinWeakForm1D a ω κ L N (c • w) U =
      c * galerkinWeakForm1D a ω κ L N w U) ∧
    (∀ w U₁ U₂ : Fin (N + 1) → ℂ, galerkinWeakForm1D a ω κ L N w (U₁ + U₂) =
        galerkinWeakForm1D a ω κ L N w U₁ + galerkinWeakForm1D a ω κ L N w U₂) ∧
    (∀ (c : ℂ) (w U : Fin (N + 1) → ℂ), galerkinWeakForm1D a ω κ L N w (c • U) =
      c * galerkinWeakForm1D a ω κ L N w U) := by
  refine ⟨fun w₁ w₂ U ↦ ?_, fun c w U ↦ ?_, fun w U₁ U₂ ↦ ?_, fun c w U ↦ ?_⟩
  · simp only [galerkinWeakForm1D_eq_sum a ω κ hL hN, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · simp only [galerkinWeakForm1D_eq_sum a ω κ hL hN, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]
  · simp only [galerkinWeakForm1D_eq_sum a ω κ hL hN, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [galerkinWeakForm1D_eq_sum a ω κ hL hN, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by ring

private def interiorLift (N : ℕ) : (Fin (N - 1) → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun u i := if h : 1 ≤ i.1 ∧ i.1 < N then u ⟨i.1 - 1, by omega⟩ else 0
  map_add' u v := by ext i; dsimp; split_ifs <;> simp
  map_smul' c u := by ext i; dsimp; split_ifs <;> simp

/-- Unconditional existence and uniqueness of the 1D VMS weak form solution for real `a, ω`, `κ >
0`, `τ ≥ 0`. -/
theorem vmsWeakForm1D_existsUnique (a ω : ℝ) {κ τ L : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    ∃! U : Fin (N + 1) → ℂ, U 0 = 0 ∧ U (Fin.last N) = 1 ∧
      ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U = 0 := by
  let a' : ℂ := (1 - 2 * Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ)
  let ω' : ℂ := (1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (ω : ℂ); let κ' : ℂ := (κ : ℂ) +
    (τ : ℂ) * (a : ℂ) ^ 2
  obtain ⟨hadd_l, hsmul_l, hadd_r, hsmul_r⟩ := galerkinWeakForm1D_bilinear a' ω' κ' hL hN
  have hlift_0 : ∀ u, interiorLift N u 0 = 0 := fun u ↦ by simp [interiorLift]
  have hlift_N : ∀ u, interiorLift N u (Fin.last N) = 0 := fun u ↦ by simp [interiorLift]
  have hlift_eq : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      w = interiorLift N (fun j ↦ w ⟨j.1 + 1, by omega⟩) := fun w hw0 hwN ↦ by
    ext i; dsimp [interiorLift]; split_ifs with hi
    · congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hi0 : i.1 = 0
      · rw [show i = 0 from Fin.ext hi0, hw0]
      · rw [show i = Fin.last N from Fin.ext (by dsimp; omega), hwN]
  have hlift_sum : ∀ u : Fin (N - 1) → ℂ, interiorLift N u = ∑ j : Fin (N - 1),
      u j • interiorLift N (Pi.single j 1) := fun u ↦ by
    simp_rw [← map_smul (interiorLift N), ← map_sum (interiorLift N)]
    congr 1; ext k; simp [Finset.sum_apply, Pi.single_apply]
  let bc : Fin (N + 1) → ℂ := Pi.single (Fin.last N) 1
  have hbc0 : bc 0 = 0 := by
    have hne : (0 : Fin (N + 1)) ≠ Fin.last N := Fin.ne_of_lt (Fin.lt_def.mpr (by simp; omega))
    simp [bc, hne]
  have hbcN : bc (Fin.last N) = 1 := by simp [bc]
  let T : (Fin (N - 1) → ℂ) →ₗ[ℂ] (Fin (N - 1) → ℂ) :=
    { toFun := fun u j ↦
      galerkinWeakForm1D a' ω' κ' L N (interiorLift N (Pi.single j 1)) (interiorLift N u)
      map_add' := fun u v ↦ by ext j; simp [map_add, hadd_r]
      map_smul' := fun c u ↦ by ext j; simp [map_smul, hsmul_r] }
  have hsum_kill : ∀ U : Fin (N + 1) → ℂ,
      (∀ j : Fin (N - 1), galerkinWeakForm1D a' ω' κ' L N (interiorLift N (Pi.single j 1)) U = 0) →
      ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 → galerkinWeakForm1D a' ω' κ' L N w U =
        0 :=
    fun U hU w hw0 hwN ↦ by
      rw [hlift_eq w hw0 hwN, hlift_sum]
      induction Finset.univ (α := Fin (N - 1)) using Finset.induction_on with
      | empty => simp [galerkinWeakForm1D_eq_sum _ _ _ hL hN]
      | insert j s hj ih => rw [Finset.sum_insert hj, hadd_l, hsmul_l, hU j, mul_zero, zero_add, ih]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hweak : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w (interiorLift N u) = 0 :=
          fun w hw0 hwN ↦ by
      rw [vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN]
      exact hsum_kill (interiorLift N u) (fun j ↦ congrFun hu j) w hw0 hwN
    have hzero := vmsWeakForm1D_unique a ω hκ hτ hL hN (hlift_0 u) (hlift_N u) hweak
      (U₂ := 0) (fun w _ _ ↦ by simp [vmsWeakForm1D_def, galerkinWeakForm1D_def, inner1D_def])
    ext j; simpa [interiorLift, show 1 ≤ j.1 + 1 ∧ j.1 +
      1 < N by omega] using congrFun hzero ⟨j.1 + 1, by omega⟩
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hT_inj)
    (fun j ↦ -galerkinWeakForm1D a' ω' κ' L N (interiorLift N (Pi.single j 1)) bc)
  let U₀ : Fin (N + 1) → ℂ := interiorLift N u + bc
  have hU0 : U₀ 0 = 0 := by simp [U₀, hlift_0 u, hbc0]
  have hUN : U₀ (Fin.last N) = 1 := by simp [U₀, hlift_N u, hbcN]
  have hU_sol : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U₀ = 0 := fun w hw0 hwN ↦ by
    rw [vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN]; refine hsum_kill U₀ (fun j ↦
      ?_) w hw0 hwN
    dsimp [U₀]; rw [hadd_r, show galerkinWeakForm1D a' ω' κ' L N (interiorLift N (Pi.single j 1))
      (interiorLift N u) = T u j from rfl, hu]; simp
  refine ⟨U₀, ⟨hU0, hUN, hU_sol⟩, fun U ⟨h0, hN_end, hsol⟩ ↦ ?_⟩
  exact vmsWeakForm1D_unique a ω hκ hτ hL hN (h0.trans hU0.symm) (hN_end.trans hUN.symm) hsol hU_sol

/-- Unconditional existence and uniqueness of the 1D GLS weak form solution for real `a, ω`, `κ >
0`, `τ ≥ 0`. -/
theorem glsWeakForm1D_existsUnique (a ω : ℝ) {κ τ L : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) :
    ∃! U : Fin (N + 1) → ℂ, U 0 = 0 ∧ U (Fin.last N) = 1 ∧
      ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U = 0 := by
  obtain ⟨U₀, ⟨h0, hN_end, hsol⟩, huniq⟩ := vmsWeakForm1D_existsUnique a ω hκ hτ hL hN
  refine ⟨U₀, ⟨h0, hN_end, fun w hw0 hwN ↦ ?_⟩, fun U ⟨hU0, hUN, hUsol⟩ ↦ ?_⟩
  · rw [glsWeakForm1D_eq_vmsWeakForm1D a ω τ _ hL hN w U₀]; exact hsol w hw0 hwN
  · exact huniq U ⟨hU0, hUN, fun w hw0 hwN ↦
    by rw [← glsWeakForm1D_eq_vmsWeakForm1D a ω τ _ hL hN w U]; exact hUsol w hw0 hwN⟩

end VMSAndGLS1D

end Papers.arxiv_2305_12038

end
