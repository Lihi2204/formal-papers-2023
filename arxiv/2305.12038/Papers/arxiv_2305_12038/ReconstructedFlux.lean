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

public import Papers.arxiv_2305_12038.ReconstructedFluxMass
public import Papers.arxiv_2305_12038.ReconstructedFluxForms
public import Papers.arxiv_2305_12038.OneDimExact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2305_12038.Galerkin1DStability

/-!
# Reconstructed Diffusive Flux Stabilization: Remarks 1 and 3

Formalization of Remarks 1 and 3 from Appendix B (, "Reconstruction of the
diffusive flux") of Esmaily and Jia (`arXiv:2305.12038v1`), building on
`Papers.arxiv_2305_12038.ReconstructedFluxMass` and
`Papers.arxiv_2305_12038.ReconstructedFluxForms`:

1. Remark 3: trial-only RD-GLS agrees identically with RD-VMS, whereas full RD-GLS differs by
   `- (τ κ ψ^h_{w,x}, r_{RD}(φ^h))`, retains Hermitian coercivity for `w = star e`, and is
   strictly distinct from RD-VMS on an explicit `N = 2` witness;
2. Remark 1: steady non-exactness of RD-SUPG on the exact solution at `N = 3`, contrasted with
   exact cancellation of the reconstructed diffusive term on the two-element mesh `N = 2`.

## Main declarations

* `rdGLSTrialOnlyWeakForm1D_eq_rdVMSWeakForm1D`, `rdGLSWeakForm1D_sub_rdVMSWeakForm1D`,
  `re_rdGLSWeakForm1D_star_self_nonneg`, `rdGLSWeakForm1D_ne_rdVMSWeakForm1D_witness`.
* `rdSUPGWeakForm1D_exactSol1D_ne_zero`, `rdSUPGWeakForm1D_two_elem_exactSol1D_eq_zero`.

## Source correspondence

`main.tex` (Appendix B ):
Remarks 1 and 3 (lines 1187 and 1189).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2305_12038

private lemma sum_univ_eq_pair {N : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Fin (N + 1)) (hne : i ≠ j) (f : Fin (N + 1) → M)
    (h0 : ∀ k : Fin (N + 1), k ≠ i → k ≠ j → f k = 0) :
    ∑ k : Fin (N + 1), f k = f i + f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk; exact h0 k hk.2.1 hk.1
  rw [hrest, add_zero]

/-! ### Remarks 3 and 1: RD-GLS vs RD-VMS and Steady Non-Exactness of RD-SUPG -/

section Remarks

/-- For real parameters `a ω κ τ : ℝ`, omitting the weight-space reconstructed second derivative
reduces `rdGLSTrialOnlyWeakForm1D` identically to `rdVMSWeakForm1D`. -/
theorem rdGLSTrialOnlyWeakForm1D_eq_rdVMSWeakForm1D (a ω κ τ : ℝ) (L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) :
    rdGLSTrialOnlyWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U =
      rdVMSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U := by
  rw [rdGLSTrialOnlyWeakForm1D_def, rdVMSWeakForm1D_def, rdSUPGWeakForm1D_def,
    inner1D_def, inner1D_def, inner1D_def]
  have hsplit :
      (fun x ↦ (τ : ℂ) * (star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
          star (a : ℂ) * p1Deriv L N w x) * rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x) =
      fun x ↦ ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) *
          rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x -
        (Complex.I * (ω : ℂ) * (τ : ℂ) * p1Eval L N w x) *
          rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x := by ext x; simp; ring
  have h1 : IntervalIntegrable (fun x ↦ ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) *
        rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x) volume 0 L := by
    convert intervalIntegrable_lin_mul_rd (L := L) 0 ((τ : ℂ) * (a : ℂ)) 0
      (a : ℂ) (ω : ℂ) (κ : ℂ) w w U 0 L using 1; ext x; ring
  have h2 : IntervalIntegrable (fun x ↦ (Complex.I * (ω : ℂ) * (τ : ℂ) * p1Eval L N w x) *
        rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x) volume 0 L := by
    convert intervalIntegrable_lin_mul_rd (L := L) (Complex.I * (ω : ℂ) * (τ : ℂ)) 0 0
      (a : ℂ) (ω : ℂ) (κ : ℂ) w w U 0 L using 1; ext x; ring
  rw [hsplit, intervalIntegral.integral_sub h1 h2]; ring

/-- For real parameters `a ω κ τ : ℝ`, full `rdGLSWeakForm1D` differs from `rdVMSWeakForm1D` by
`- (τ κ ψ^h_{w,x}, r_{RD}(φ^h))`. -/
theorem rdGLSWeakForm1D_sub_rdVMSWeakForm1D (a ω κ τ : ℝ) (L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) :
    rdGLSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U -
        rdVMSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N w U =
      -inner1D L (fun x ↦ (τ : ℂ) * (κ : ℂ) * reconstructedSecondDeriv L N w x)
        (rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U) := by
  rw [← rdGLSTrialOnlyWeakForm1D_eq_rdVMSWeakForm1D a ω κ τ L N w U,
    rdGLSWeakForm1D_def, rdGLSTrialOnlyWeakForm1D_def, inner1D_def, inner1D_def, inner1D_def]
  have hsplit :
      (fun x ↦ (τ : ℂ) * (star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
          star (a : ℂ) * p1Deriv L N w x - star (κ : ℂ) * reconstructedSecondDeriv L N w x) *
        rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x) =
      fun x ↦ (τ : ℂ) * (star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
            star (a : ℂ) * p1Deriv L N w x) * rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x -
        ((τ : ℂ) * (κ : ℂ) * reconstructedSecondDeriv L N w x) *
          rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x := by ext x; simp; ring
  have h1 : IntervalIntegrable (fun x ↦ (τ : ℂ) * (star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
        star (a : ℂ) * p1Deriv L N w x) * rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x)
        volume 0 L := by
    convert intervalIntegrable_lin_mul_rd (L := L) ((τ : ℂ) * star (Complex.I * (ω : ℂ)))
      ((τ : ℂ) * star (a : ℂ)) 0 (a : ℂ) (ω : ℂ) (κ : ℂ) w w U 0 L using 1; ext x; ring
  have h2 : IntervalIntegrable (fun x ↦ ((τ : ℂ) * (κ : ℂ) * reconstructedSecondDeriv L N w x) *
        rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U x) volume 0 L := by
    convert intervalIntegrable_lin_mul_rd (L := L) 0 0 ((τ : ℂ) * (κ : ℂ))
      (a : ℂ) (ω : ℂ) (κ : ℂ) w (reconstructedGradNodes L N w) U 0 L using 1
    ext x; rw [reconstructedSecondDeriv_def]; ring
  rw [hsplit, intervalIntegral.integral_sub h1 h2]; ring

/-- Nonnegativity of the real part of the Hermitian RD-GLS quadratic form for `w = star e` when
`0 < L`, `1 ≤ N`, `0 ≤ κ`, `0 ≤ τ`, and `e 0 = 0, e (Fin.last N) = 0`. -/
theorem re_rdGLSWeakForm1D_star_self_nonneg (a ω : ℝ) {κ τ L : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {e : Fin (N + 1) → ℂ}
    (he0 : e 0 = 0) (heN : e (Fin.last N) = 0) :
    0 ≤ (rdGLSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) L N
      (fun i ↦ star (e i)) e).re := by
  let w : Fin (N + 1) → ℂ := fun i ↦ star (e i)
  have hgal : 0 ≤ (galerkinWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N w e).re := by
    rw [re_galerkinWeakForm1D_star_self a ω κ hL hN e, he0, heN, norm_zero, sub_self, mul_zero,
      zero_add]
    exact mul_nonneg hκ (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _)
      (div_pos hL (Nat.cast_pos.mpr (by omega))).le)
  have hgls_fun :
      (fun x ↦ ((τ : ℂ) * (star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
          star (a : ℂ) * p1Deriv L N w x - star (κ : ℂ) * reconstructedSecondDeriv L N w x)) *
        rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N e x) =
      fun x ↦ ((τ * ‖rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N e x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    have hconj : star (Complex.I * (ω : ℂ)) * p1Eval L N w x +
        star (a : ℂ) * p1Deriv L N w x - star (κ : ℂ) * reconstructedSecondDeriv L N w x =
        star (rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N e x) := by
      have hw1 : p1Eval L N w x = star (p1Eval L N e x) := by simp [w, p1Eval_def]
      have hw2 : p1Deriv L N w x = star (p1Deriv L N e x) := by simp [w, p1Deriv_def]
      have hw3 : reconstructedSecondDeriv L N w x = star (reconstructedSecondDeriv L N e x) :=
        reconstructedSecondDeriv_star L N e x
      rw [hw1, hw2, hw3, rdResidual1D_def]; simp [star_mul, mul_comm]
    rw [hconj, mul_assoc, mul_comm (star _)]
    simp only [Complex.star_def, Complex.mul_conj, Complex.norm_def,
      Real.sq_sqrt (Complex.normSq_nonneg _)]; push_cast; ring
  rw [rdGLSWeakForm1D_def, Complex.add_re, inner1D_def, hgls_fun, intervalIntegral.integral_ofReal,
    Complex.ofReal_re]
  have hpen : 0 ≤ ∫ x in (0 : ℝ)..L, τ * ‖rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N e x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun x _ ↦ mul_nonneg hτ (sq_nonneg _)
  linarith

private lemma integral_01_linear_C : ∫ x in (0 : ℝ)..1, (x : ℂ) = (1 / 2 : ℂ) := by
  rw [intervalIntegral.integral_ofReal, integral_id]; norm_num

private lemma integral_12_two_sub_C : ∫ x in (1 : ℝ)..2, ((2 - x : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hsub : ∫ x in (1 : ℝ)..2, ((2 : ℝ) - x) =
      (∫ _ in (1 : ℝ)..2, (2 : ℝ)) - ∫ x in (1 : ℝ)..2, x :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 1 2)
  rw [intervalIntegral.integral_ofReal, hsub, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Concrete `N = 2` witness: for the interior hat test function `w = Pi.single 1 1` on `L = 2`,
`N = 2`, `reconstructedSecondDeriv 2 2 w = -3 / 2 ≠ 0` on `(0, 1)` and `(1, 2)`, and
`rdGLSWeakForm1D` differs from `rdVMSWeakForm1D` for every real `a ω` and nonzero `κ τ`. -/
theorem rdGLSWeakForm1D_ne_rdVMSWeakForm1D_witness :
    let w : Fin 3 → ℂ := Pi.single ⟨1, by omega⟩ 1
    reconstructedGradNodes 2 2 w = ![3 / 2, 0, -3 / 2] ∧
      reconstructedSecondDeriv 2 2 w (1 / 2) = -3 / 2 ∧
      reconstructedSecondDeriv 2 2 w (1 / 2) ≠ 0 ∧
      (∀ (a ω κ τ : ℝ), κ ≠ 0 → τ ≠ 0 →
        rdGLSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) 2 2 w w ≠
          rdVMSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) 2 2 w w) ∧
      rdGLSWeakForm1D (2 : ℂ) 1 1 1 2 2 w w ≠
        rdVMSWeakForm1D (2 : ℂ) 1 1 1 2 2 w w := by
  intro w
  have hgrad : reconstructedGradNodes 2 2 w = ![3 / 2, 0, -3 / 2] := by
    rw [reconstructedGradNodes_two_two]; ext i; fin_cases i <;> simp [w] <;> norm_num
  have hs_cell : ∀ k : ℕ, k < 2 → ∀ x ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      reconstructedSecondDeriv 2 2 w x = -3 / 2 := fun k hk x hx ↦ by
    have hx' : x ∈ Ioo (Real.uniformMeshNode 0 2 2 k) (Real.uniformMeshNode 0 2 2 (k + 1)) := by
      simpa [uniformMeshNode_zero_left] using hx
    rw [reconstructedSecondDeriv_def, p1Deriv_eq_on_cell (L := 2) (by norm_num) (N := 2) (by omega)
      _ hk hx', hgrad]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> norm_num
  have hhalf : reconstructedSecondDeriv 2 2 w (1 / 2) = -3 / 2 :=
    hs_cell 0 (by omega) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hhalf_ne : reconstructedSecondDeriv 2 2 w (1 / 2) ≠ 0 := by rw [hhalf]; norm_num
  have hne : ∀ (a ω κ τ : ℝ), κ ≠ 0 → τ ≠ 0 →
      rdGLSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) 2 2 w w ≠
        rdVMSWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ : ℂ) 2 2 w w := by
    intro a ω κ τ hκ hτ heq
    have hdiff := rdGLSWeakForm1D_sub_rdVMSWeakForm1D a ω κ τ 2 2 w w
    rw [heq, sub_self, eq_comm, neg_eq_zero, inner1D_def] at hdiff
    have hint : IntervalIntegrable (fun x ↦ ((τ : ℂ) * (κ : ℂ) *
        reconstructedSecondDeriv 2 2 w x) * rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x)
        volume 0 2 := by
      convert intervalIntegrable_lin_mul_rd (L := 2) 0 0 ((τ : ℂ) * (κ : ℂ))
        (a : ℂ) (ω : ℂ) (κ : ℂ) w (reconstructedGradNodes 2 2 w) w 0 2 using 1
      ext x; rw [reconstructedSecondDeriv_def]; ring
    have hsplit : (∫ x in (0 : ℝ)..2, ((τ : ℂ) * (κ : ℂ) * reconstructedSecondDeriv 2 2 w x) *
          rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x) =
        ((τ : ℂ) * (κ : ℂ) * (-3 / 2 : ℂ)) *
          ((∫ x in (0 : ℝ)..1, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x) +
            ∫ x in (1 : ℝ)..2, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x) := by
      have hsub1 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 2 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_right (by norm_num)
      have hsub2 : Set.uIcc (1 : ℝ) 2 ⊆ Set.uIcc 0 2 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_left (by norm_num)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set hsub1) (hint.mono_set hsub2)]
      have hc : ∀ (x₀ x₁ : ℝ) (k : ℕ), k < 2 → x₀ = k → x₁ = (k + 1 : ℕ) →
          ∫ x in x₀..x₁, ((τ : ℂ) * (κ : ℂ) * reconstructedSecondDeriv 2 2 w x) *
            rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x =
          ((τ : ℂ) * (κ : ℂ) * (-3 / 2 : ℂ)) *
            ∫ x in x₀..x₁, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x := by
        intro x₀ x₁ k hk hx₀ hx₁; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
        have hle : x₀ ≤ x₁ := by rw [hx₀, hx₁]; exact_mod_cast Nat.le_succ k
        rw [uIoo_of_le hle, hx₀, hx₁] at hx; rw [hs_cell k hk x hx]
      rw [hc 0 1 0 (by omega) (by norm_num) (by norm_num),
        hc 1 2 1 (by omega) (by norm_num) (by norm_num), mul_add]
    have hi0 : ∫ x in (0 : ℝ)..1, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x =
        Complex.I * (ω : ℂ) * (1 / 2 : ℂ) + (a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ) := by
      have hc : ∫ x in (0 : ℝ)..1, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x =
          ∫ x in (0 : ℝ)..1, Complex.I * (ω : ℂ) * (x : ℂ) + ((a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ)) :=
        intervalIntegral.integral_congr_uIoo fun x hx ↦ by
          rw [uIoo_of_le zero_le_one] at hx
          have hx' : x ∈ Ioo (Real.uniformMeshNode 0 2 2 0) (Real.uniformMeshNode 0 2 2 1) := by
            simpa [uniformMeshNode_zero_left] using hx
          rw [rdResidual1D_def, hs_cell 0 (by omega) x (by simpa using hx),
            p1Deriv_eq_on_cell (L := 2) (by norm_num) (N := 2) (by omega) w (k := 0) (by omega) hx',
            p1Eval_eq_on_cell (L := 2) (by norm_num) (N := 2) (by omega) w (k := 0) (by omega)
              (Ioo_subset_Icc_self hx')]
          simp [w, uniformMeshNode_zero_left]; ring
      rw [hc, intervalIntegral.integral_add
          ((Complex.continuous_ofReal.intervalIntegrable 0 1).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_01_linear_C, intervalIntegral.integral_const]
      norm_num; ring
    have hi1 : ∫ x in (1 : ℝ)..2, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x =
        Complex.I * (ω : ℂ) * (1 / 2 : ℂ) - (a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ) := by
      have hc : ∫ x in (1 : ℝ)..2, rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) 2 2 w x =
          ∫ x in (1 : ℝ)..2,
            Complex.I * (ω : ℂ) * ((2 - x : ℝ) : ℂ) + (-(a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ)) :=
        intervalIntegral.integral_congr_uIoo fun x hx ↦ by
          rw [uIoo_of_le (by norm_num)] at hx
          have hx' : x ∈ Ioo (Real.uniformMeshNode 0 2 2 1) (Real.uniformMeshNode 0 2 2 2) := by
            simpa [uniformMeshNode_zero_left] using hx
          rw [rdResidual1D_def, hs_cell 1 (by omega) x (by simpa using hx),
            p1Deriv_eq_on_cell (L := 2) (by norm_num) (N := 2) (by omega) w (k := 1) (by omega) hx',
            p1Eval_eq_on_cell (L := 2) (by norm_num) (N := 2) (by omega) w (k := 1) (by omega)
              (Ioo_subset_Icc_self hx')]
          simp [w, uniformMeshNode_zero_left]; ring
      have hadd : ∫ x in (1 : ℝ)..2,
            (Complex.I * (ω : ℂ) * ((2 - x : ℝ) : ℂ) + (-(a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ))) =
          (∫ x in (1 : ℝ)..2, Complex.I * (ω : ℂ) * ((2 - x : ℝ) : ℂ)) +
            ∫ x in (1 : ℝ)..2, (-(a : ℂ) + (3 / 2 : ℂ) * (κ : ℂ)) :=
        intervalIntegral.integral_add
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.sub continuous_id))).intervalIntegrable 1 2)
          intervalIntegrable_const
      rw [hc, hadd, intervalIntegral.integral_const_mul, integral_12_two_sub_C,
        intervalIntegral.integral_const]
      norm_num; ring
    rw [hsplit, hi0, hi1] at hdiff
    have hfac : ((τ : ℂ) * (κ : ℂ) * (-3 / 2 : ℂ)) * (3 * (κ : ℂ) + Complex.I * (ω : ℂ)) = 0 := by
      linear_combination hdiff
    rcases mul_eq_zero.mp hfac with htk | hrem
    · rcases mul_eq_zero.mp htk with ht | h3
      · rcases mul_eq_zero.mp ht with hτ0 | hκ0
        · exact hτ (Complex.ofReal_eq_zero.mp hτ0)
        · exact hκ (Complex.ofReal_eq_zero.mp hκ0)
      · norm_num at h3
    · exact hκ (by simpa using congrArg Complex.re hrem)
  exact ⟨hgrad, hhalf, hhalf_ne, hne, hne 2 1 1 1 one_ne_zero one_ne_zero⟩

private lemma reconstructedGradNodes_three_three {U : Fin 4 → ℂ} (hU0 : U 0 = 0) (hU3 : U 3 = 1) :
    reconstructedGradNodes 3 3 U =
      ![(24 * U 1 - 6 * U 2 + 1) / 15, (12 * U 2 - 3 * U 1 - 2) / 15,
        (7 - 12 * U 1 + 3 * U 2) / 15, (19 + 6 * U 1 - 24 * U 2) / 15] := by
  refine (reconstructedGradNodes_unique (L := 3) (by norm_num) (N := 3) (by omega) ?_).symm
  rw [isReconstructedGrad1D_iff_mulVec (L := 3) (by norm_num) (N := 3) (by omega)]
  ext A; rw [p1GradProjRHS_eq_ite (L := 3) (by norm_num) (N := 3) (by omega) U A]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  have hM : ∀ i j : Fin 4,
      p1MassMatrix 3 3 i j =
        if i = j then if i.1 = 0 ∨ i.1 = 3 then 1 / 3 else 2 / 3
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 6 else 0 := fun i j ↦ by
    simpa [show (3 : ℝ) / (3 : ℕ) = 1 by norm_num] using
      p1MassMatrix_eq_ite (L := 3) (by norm_num) (N := 3) (by omega) i j
  fin_cases A <;> simp [hM, hU0, hU3] <;> ring

private lemma exactSol1D_steady_two_one_nat {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    exactSol1D 2 0 (N : ℝ) 1 (Real.uniformMeshNode 0 (N : ℝ) N k) =
      (Complex.exp 2 ^ k - 1) / (Complex.exp 2 ^ N - 1) := by
  have hL : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exactSol1D_def, charRootPlus_def, charRootMinus_def, pecletNumber_def, womersleySq_def]
  have hP : (((2 : ℝ) * (N : ℝ) / (2 * 1) : ℝ) : ℂ) = (N : ℂ) := by push_cast; ring
  have hW : (((0 : ℝ) * (N : ℝ) ^ 2 / 1 : ℝ) : ℂ) = 0 := by norm_num
  have hsq : Complex.sqrt ((N : ℂ) ^ 2 + Complex.I * 0) = (N : ℂ) := by
    rw [mul_zero, add_zero, show (N : ℂ) ^ 2 = (((N : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_eq_real_add_ite, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      show ((N : ℝ) ^ 2 + (N : ℝ) ^ 2) / 2 = (N : ℝ) ^ 2 by ring,
      show ((N : ℝ) ^ 2 - (N : ℝ) ^ 2) / 2 = 0 by ring, Real.sqrt_sq hL.le, Real.sqrt_zero]; simp
  have hx : Real.uniformMeshNode 0 (N : ℝ) N k = (k : ℝ) := by
    simp [uniformMeshNode_zero_left]; field_simp [hL.ne']
  rw [hP, hW, hsq, hx, sub_self, zero_mul, Complex.exp_zero]
  have h1 : ((N : ℂ) + (N : ℂ)) * (((k / (N : ℝ) : ℝ) : ℂ)) = (k : ℕ) * (2 : ℂ) := by
    push_cast; field_simp [hLc]; ring
  have h2 : ((N : ℂ) + (N : ℂ)) = (N : ℕ) * (2 : ℂ) := by ring
  rw [h1, h2, Complex.exp_nat_mul, Complex.exp_nat_mul]

private lemma tau_e_steady_alpha_one_C :
    (((1 / 4 : ℝ) * (Real.cosh 1 / Real.sinh 1 - 1) : ℝ) : ℂ) = 1 / (2 * (Complex.exp 2 - 1)) := by
  have hreal : (1 / 4 : ℝ) * (Real.cosh 1 / Real.sinh 1 - 1) = 1 / (2 * (Real.exp 2 - 1)) := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    have hs_ne : Real.exp 1 - (Real.exp 1)⁻¹ ≠ 0 := by
      linarith [inv_lt_one_of_one_lt₀ he1]
    have hcs : Real.cosh 1 / Real.sinh 1 = (Real.exp 2 + 1) / (Real.exp 2 - 1) := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, hexp2]; field_simp [hs_ne, Real.exp_ne_zero 1]
    have hne : Real.exp 2 - 1 ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hcs]; field_simp [hne]; ring
  rw [hreal]; push_cast; rfl

private lemma exp2_ne_helpers :
    Complex.exp 2 - 1 ≠ 0 ∧ Complex.exp 2 + 1 ≠ 0 ∧ 1 + Complex.exp 2 + Complex.exp 2 ^ 2 ≠ 0 := by
  have hr_eq : Complex.exp 2 = ((Real.exp 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
  have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hr_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · rw [hr_eq, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · rw [hr_eq, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma rdSUPGWeakForm1D_steady_split {L : ℝ} {N : ℕ} (τ_e : ℝ) (w U : Fin (N + 1) → ℂ) :
    rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) L N w U =
      (galerkinWeakForm1D (2 : ℂ) 0 (1 : ℂ) L N w U +
        (4 * (τ_e : ℂ)) * inner1D L (p1Deriv L N w) (p1Deriv L N U)) -
      (2 * (τ_e : ℂ)) *
        inner1D L (p1Deriv L N w) (p1Deriv L N (reconstructedGradNodes L N U)) := by
  rw [rdSUPGWeakForm1D_def, inner1D_def, inner1D_def, inner1D_def]
  have hres_eq : (fun x ↦ ((τ_e : ℂ) * 2 * p1Deriv L N w x) *
        rdResidual1D (2 : ℂ) 0 (1 : ℂ) L N U x) =
      fun x ↦ (4 * (τ_e : ℂ)) * (p1Deriv L N w x * p1Deriv L N U x) -
        (2 * (τ_e : ℂ)) * (p1Deriv L N w x * reconstructedSecondDeriv L N U x) := by
    ext x; rw [rdResidual1D_def]; ring
  have hint1 : IntervalIntegrable
      (fun x ↦ (4 * (τ_e : ℂ)) * (p1Deriv L N w x * p1Deriv L N U x)) volume 0 L := by
    convert intervalIntegrable_p1_comb_mul_comb (L := L) 0 (4 * (τ_e : ℂ)) 0 0 1 0 w w w U U U 0 L
      using 1; ext x; ring
  have hint2 : IntervalIntegrable
      (fun x ↦ (2 * (τ_e : ℂ)) * (p1Deriv L N w x * reconstructedSecondDeriv L N U x))
      volume 0 L := by
    convert intervalIntegrable_p1_comb_mul_comb (L := L) 0 (2 * (τ_e : ℂ)) 0 0 1 0
      w w w U (reconstructedGradNodes L N U) U 0 L using 1
    ext x; rw [reconstructedSecondDeriv_def]; ring
  rw [hres_eq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [reconstructedSecondDeriv_def]; ring

private lemma galerkinWeakForm1D_steady_node_three {v U : Fin 4 → ℂ} (hv0 : v 0 = 0) (hv3 : v 3 = 0)
    (hU0 : U 0 = 0) (hU3 : U 3 = 1) :
    galerkinWeakForm1D (2 : ℂ) 0 (1 : ℂ) 3 3 v U = v 1 * (2 * U 1) + v 2 * (2 * (U 2 - U 1)) := by
  rw [galerkinWeakForm1D_eq_sum (2 : ℂ) 0 (1 : ℂ) (L := 3) (by norm_num) (N := 3) (by omega) v U,
    sum_univ_eq_pair ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) _ fun A hA1 hA2 ↦ by
      fin_cases A <;> simp_all]
  have hS1 : (∑ B : Fin 4, (Complex.I * 0 * ((∫ x in (0 : ℝ)..3,
      Real.hatBasisFun 0 3 3 1 x * Real.hatBasisFun 0 3 3 B.1 x : ℝ) : ℂ) +
      2 * ((∫ x in (0 : ℝ)..3, Real.hatBasisFun 0 3 3 1 x * hatDeriv 3 3 B.1 x : ℝ) : ℂ) +
      1 * ((∫ x in (0 : ℝ)..3, hatDeriv 3 3 1 x * hatDeriv 3 3 B.1 x : ℝ) : ℂ)) * U B) =
      2 * U 1 := by
    simp_rw [integral_hatBasisFun_mul_hatDeriv (L := 3) (by norm_num) (N := 3) (by omega)
      (A := 1) le_rfl (by omega),
      integral_hatDeriv_mul (L := 3) (by norm_num) (N := 3) (by omega) (A := 1) le_rfl (by omega)]
    simp [Fin.sum_univ_four, hU0]
  have hS2 : (∑ B : Fin 4, (Complex.I * 0 * ((∫ x in (0 : ℝ)..3,
      Real.hatBasisFun 0 3 3 2 x * Real.hatBasisFun 0 3 3 B.1 x : ℝ) : ℂ) +
      2 * ((∫ x in (0 : ℝ)..3, Real.hatBasisFun 0 3 3 2 x * hatDeriv 3 3 B.1 x : ℝ) : ℂ) +
      1 * ((∫ x in (0 : ℝ)..3, hatDeriv 3 3 2 x * hatDeriv 3 3 B.1 x : ℝ) : ℂ)) * U B) =
      2 * (U 2 - U 1) := by
    simp_rw [integral_hatBasisFun_mul_hatDeriv (L := 3) (by norm_num) (N := 3) (by omega)
      (A := 2) (by omega) (by omega),
      integral_hatDeriv_mul (L := 3) (by norm_num) (N := 3) (by omega) (A := 2) (by omega)
        (by omega)]
    simp [Fin.sum_univ_four, hU3]; ring
  exact congrArg₂ (· + ·) (congrArg (v 1 * ·) hS1) (congrArg (v 2 * ·) hS2)

/-- At steady state (`ω = 0`) on `L = 3, N = 3, a = 2, κ = 1` with exact steady SUPG parameter
`τ_e = (1 / 4) * (Real.cosh 1 / Real.sinh 1 - 1)`, the exact nodal trace `U_exact` satisfies the
baseline steady SUPG weak form for all boundary-vanishing test functions, yet
`rdSUPGWeakForm1D 2 0 1 τ_e 3 3 w U_exact ≠ 0` at `w = Pi.single 1 1`. -/
theorem rdSUPGWeakForm1D_exactSol1D_ne_zero :
    let τ_e : ℝ := (1 / 4) * (Real.cosh 1 / Real.sinh 1 - 1)
    let U_exact : Fin 4 → ℂ := fun i ↦ exactSol1D 2 0 3 1 (Real.uniformMeshNode 0 3 3 i.1)
    let w : Fin 4 → ℂ := Pi.single ⟨1, by omega⟩ 1
    (∀ v : Fin 4 → ℂ, v 0 = 0 → v (Fin.last 3) = 0 →
      galerkinWeakForm1D (2 : ℂ) 0 (1 : ℂ) 3 3 v U_exact +
        inner1D 3 (fun x ↦ (τ_e : ℂ) * 2 * p1Deriv 3 3 v x)
          (fun x ↦ (2 : ℂ) * p1Deriv 3 3 U_exact x) = 0) ∧
      rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) 3 3 w U_exact =
        (((4 * Real.exp 2 - 1) / (5 * (Real.exp 4 + Real.exp 2 + 1)) : ℝ) : ℂ) ∧
      rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) 3 3 w U_exact ≠ 0 := by
  intro τ_e U_exact w
  let r : ℂ := Complex.exp 2
  have hr1 : r - 1 ≠ 0 := exp2_ne_helpers.1
  have hr12 : 1 + r + r ^ 2 ≠ 0 := exp2_ne_helpers.2.2
  have hr21 : r ^ 2 + r + 1 ≠ 0 := by rwa [show r ^ 2 + r + 1 = 1 + r + r ^ 2 by ring]
  have hτ : (τ_e : ℂ) = 1 / (2 * (r - 1)) := tau_e_steady_alpha_one_C
  have hU0 : U_exact 0 = 0 := by simp [U_exact, exactSol1D_zero]
  have hU3 : U_exact 3 = 1 := by
    have hx3 : Real.uniformMeshNode 0 3 3 3 = 3 := by simp
    change exactSol1D 2 0 3 1 (Real.uniformMeshNode 0 3 3 3) = 1; rw [hx3]
    exact exactSol1D_L (a := 2) (ω := 0) (L := 3) (κ := 1) (by norm_num) one_pos
      (Or.inl two_ne_zero)
  have hU1 : U_exact 1 = 1 / (r ^ 2 + r + 1) := by
    change exactSol1D 2 0 (3 : ℕ) 1 (Real.uniformMeshNode 0 (3 : ℕ) 3 1) = _
    rw [exactSol1D_steady_two_one_nat (N := 3) (by omega) 1,
      show r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) by ring, pow_one,
      div_mul_cancel_left₀ hr1, one_div]
  have hU2 : U_exact 2 = (r + 1) / (r ^ 2 + r + 1) := by
    change exactSol1D 2 0 (3 : ℕ) 1 (Real.uniformMeshNode 0 (3 : ℕ) 3 2) = _
    rw [exactSol1D_steady_two_one_nat (N := 3) (by omega) 2,
      show r ^ 2 - 1 = (r - 1) * (r + 1) by ring,
      show r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) by ring, mul_div_mul_left _ _ hr1]
  have hsupg_eq : ∀ v : Fin 4 → ℂ, v 0 = 0 → v (Fin.last 3) = 0 →
      galerkinWeakForm1D (2 : ℂ) 0 (1 : ℂ) 3 3 v U_exact +
        inner1D 3 (fun x ↦ (τ_e : ℂ) * 2 * p1Deriv 3 3 v x)
          (fun x ↦ (2 : ℂ) * p1Deriv 3 3 U_exact x) = 0 := by
    intro v hv0 hv3
    have hv3' : v 3 = 0 := by simpa [Fin.last] using hv3
    rw [galerkinWeakForm1D_steady_node_three hv0 hv3' hU0 hU3]
    have hmul : inner1D 3 (fun x ↦ (τ_e : ℂ) * 2 * p1Deriv 3 3 v x)
          (fun x ↦ (2 : ℂ) * p1Deriv 3 3 U_exact x) =
        (4 * (τ_e : ℂ)) * inner1D 3 (p1Deriv 3 3 v) (p1Deriv 3 3 U_exact) := by
      rw [inner1D_def, inner1D_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_uIoo fun x _ ↦ by ring
    rw [hmul, inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells (L := 3) (by norm_num) (N := 3) (by omega),
      Fin.sum_univ_three]
    change v 1 * (2 * U_exact 1) + v 2 * (2 * (U_exact 2 - U_exact 1)) +
      (4 * (τ_e : ℂ)) * ((v 1 - v 0) * (U_exact 1 - U_exact 0) / ((3 / (3 : ℕ) : ℝ) : ℂ) +
        (v 2 - v 1) * (U_exact 2 - U_exact 1) / ((3 / (3 : ℕ) : ℝ) : ℂ) +
        (v 3 - v 2) * (U_exact 3 - U_exact 2) / ((3 / (3 : ℕ) : ℝ) : ℂ)) = 0
    rw [hv0, hv3', hU0, hU3, show (3 / (3 : ℕ) : ℝ) = 1 by norm_num, Complex.ofReal_one,
      div_one, div_one, div_one, hτ, hU1, hU2]
    field_simp [hr1, hr21, hr12]
    linear_combination 4 * v 2 * mul_inv_cancel₀ hr12
  have hbase_w := hsupg_eq w (Pi.single_eq_of_ne (by decide) 1) (Pi.single_eq_of_ne (by decide) 1)
  have hmul_w : inner1D 3 (fun x ↦ (τ_e : ℂ) * 2 * p1Deriv 3 3 w x)
        (fun x ↦ (2 : ℂ) * p1Deriv 3 3 U_exact x) =
      (4 * (τ_e : ℂ)) * inner1D 3 (p1Deriv 3 3 w) (p1Deriv 3 3 U_exact) := by
    rw [inner1D_def, inner1D_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo fun x _ ↦ by ring
  have hrd_val : rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) 3 3 w U_exact =
      (((4 * Real.exp 2 - 1) / (5 * (Real.exp 4 + Real.exp 2 + 1)) : ℝ) : ℂ) := by
    rw [rdSUPGWeakForm1D_steady_split, ← hmul_w, hbase_w, zero_sub,
      inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells (L := 3) (by norm_num) (N := 3) (by omega),
      reconstructedGradNodes_three_three hU0 hU3, Fin.sum_univ_three]
    have hw0 : w 0 = 0 := Pi.single_eq_of_ne (by decide) 1
    have hw1 : w 1 = 1 := Pi.single_eq_same _ 1
    have hw2 : w 2 = 0 := Pi.single_eq_of_ne (by decide) 1
    have hw3 : w 3 = 0 := Pi.single_eq_of_ne (by decide) 1
    change -(2 * (τ_e : ℂ) * ((w 1 - w 0) * (_ - _) / ((3 / (3 : ℕ) : ℝ) : ℂ) +
      (w 2 - w 1) * (_ - _) / ((3 / (3 : ℕ) : ℝ) : ℂ) +
      (w 3 - w 2) * (_ - _) / ((3 / (3 : ℕ) : ℝ) : ℂ))) = _
    rw [hw0, hw1, hw2, hw3, show (3 / (3 : ℕ) : ℝ) = 1 by norm_num, Complex.ofReal_one,
      div_one, div_one, div_one, hτ, hU1, hU2]
    push_cast
    have hexp4 : Complex.exp 4 = r ^ 2 := by
      rw [show (4 : ℂ) = (2 : ℕ) * 2 by norm_num, Complex.exp_nat_mul]
    rw [show Complex.exp 2 = r from rfl, hexp4]
    field_simp [hr1, hr21, hr12]
    linear_combination -60 * mul_inv_cancel₀ hr12
  have hrd_ne : rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) 3 3 w U_exact ≠ 0 := by
    have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [hrd_val, ne_eq, Complex.ofReal_eq_zero, div_eq_zero_iff]
    rintro (hnum | hden) <;> linarith [Real.exp_pos 4, he2]
  exact ⟨hsupg_eq, hrd_val, hrd_ne⟩

/-- On the two-element mesh `N = 2` (`L = 2`), `reconstructedSecondDeriv 2 2 U` is globally
constant on `(0, 1) ∪ (1, 2)` for every `U : Fin 3 → ℂ`, so the single interior hat test function
annihilates the reconstructed diffusive term and `rdSUPGWeakForm1D` agrees with baseline SUPG. -/
theorem rdSUPGWeakForm1D_two_elem_exactSol1D_eq_zero :
    let τ_e : ℝ := (1 / 4) * (Real.cosh 1 / Real.sinh 1 - 1)
    let U_exact : Fin 3 → ℂ := fun i ↦ exactSol1D 2 0 2 1 (Real.uniformMeshNode 0 2 2 i.1)
    let w : Fin 3 → ℂ := Pi.single ⟨1, by omega⟩ 1
    (∀ U : Fin 3 → ℂ,
      inner1D 2 (p1Deriv 2 2 w) (p1Deriv 2 2 (reconstructedGradNodes 2 2 U)) = 0) ∧
      rdSUPGWeakForm1D (2 : ℂ) 0 (1 : ℂ) (τ_e : ℂ) 2 2 w U_exact = 0 := by
  intro τ_e U_exact w
  have hw0 : w 0 = 0 := Pi.single_eq_of_ne (by decide) 1
  have hw1 : w 1 = 1 := Pi.single_eq_same _ 1
  have hw2 : w 2 = 0 := Pi.single_eq_of_ne (by decide) 1
  have hzero : ∀ U : Fin 3 → ℂ,
      inner1D 2 (p1Deriv 2 2 w) (p1Deriv 2 2 (reconstructedGradNodes 2 2 U)) = 0 := fun U ↦ by
    rw [inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells (L := 2) (by norm_num) (N := 2) (by omega),
      reconstructedGradNodes_two_two, Fin.sum_univ_two]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]
    change (w 1 - w 0) * (_ - _) / ((2 / (2 : ℕ) : ℝ) : ℂ) +
      (w 2 - w 1) * (_ - _) / ((2 / (2 : ℕ) : ℝ) : ℂ) = 0
    rw [hw0, hw1, hw2]; simp; ring
  let r : ℂ := Complex.exp 2
  have hr1 : r - 1 ≠ 0 := exp2_ne_helpers.1
  have hrp : r + 1 ≠ 0 := exp2_ne_helpers.2.1
  have hτ : (τ_e : ℂ) = 1 / (2 * (r - 1)) := tau_e_steady_alpha_one_C
  have hU0 : U_exact 0 = 0 := by simp [U_exact, exactSol1D_zero]
  have hU2 : U_exact 2 = 1 := by
    have hx2 : Real.uniformMeshNode 0 2 2 2 = 2 := by simp
    change exactSol1D 2 0 2 1 (Real.uniformMeshNode 0 2 2 2) = 1; rw [hx2]
    exact exactSol1D_L (a := 2) (ω := 0) (L := 2) (κ := 1) (by norm_num) one_pos
      (Or.inl two_ne_zero)
  have hU1 : U_exact 1 = 1 / (r + 1) := by
    change exactSol1D 2 0 (2 : ℕ) 1 (Real.uniformMeshNode 0 (2 : ℕ) 2 1) = _
    rw [exactSol1D_steady_two_one_nat (N := 2) (by omega) 1,
      show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, pow_one, div_mul_cancel_left₀ hr1, one_div]
  refine ⟨hzero, ?_⟩
  rw [rdSUPGWeakForm1D_steady_split, hzero U_exact, mul_zero, sub_zero,
    galerkinWeakForm1D_eq_sum (2 : ℂ) 0 (1 : ℂ) (L := 2) (by norm_num) (N := 2) (by omega) w
      U_exact,
    Finset.sum_eq_single ⟨1, by omega⟩ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp_rw [integral_hatBasisFun_mul_hatDeriv (L := 2) (by norm_num) (N := 2) (by omega)
        (A := 1) le_rfl (by omega),
      integral_hatDeriv_mul (L := 2) (by norm_num) (N := 2) (by omega) (A := 1) le_rfl (by omega)]
    rw [inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells (L := 2) (by norm_num) (N := 2) (by omega),
      Fin.sum_univ_two]
    change w 1 * (∑ B : Fin 3, (Complex.I * 0 * ((∫ x in (0 : ℝ)..2,
        Real.hatBasisFun 0 2 2 1 x * Real.hatBasisFun 0 2 2 B.1 x : ℝ) : ℂ) +
        2 * ((if B.1 = 1 + 1 then (1 : ℝ) / 2
          else if B.1 + 1 = 1 then -((1 : ℝ) / 2) else 0 : ℝ) : ℂ) +
        1 * ((if B.1 = 1 then 2 / (2 / (2 : ℕ))
          else if B.1 + 1 = 1 ∨ 1 + 1 = B.1 then -(1 / (2 / (2 : ℕ))) else 0 : ℝ) : ℂ)) *
        U_exact B) +
      (4 * (τ_e : ℂ)) * ((w 1 - w 0) * (U_exact 1 - U_exact 0) / ((2 / (2 : ℕ) : ℝ) : ℂ) +
       (w 2 - w 1) * (U_exact 2 - U_exact 1) / ((2 / (2 : ℕ) : ℝ) : ℂ)) = 0
    rw [Fin.sum_univ_three]; simp [hw0, hw1, hw2, hU0, hU2, hτ, hU1]
    field_simp [hr1, hrp]; ring
  · intro A _ hA; have : w A = 0 := Pi.single_eq_of_ne hA _; simp [this]

end Remarks

end Papers.arxiv_2305_12038

end
