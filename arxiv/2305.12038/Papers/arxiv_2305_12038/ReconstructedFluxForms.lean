/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.ReconstructedFluxMass
public import Papers.arxiv_2305_12038.MultiDim

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lumped-Mass Reconstruction, RD-SUPG/VMS/GLS Weak Forms, and 1D–MD Residual Bridge

Formalization of mass-lumping comparisons (Remark 2), the reconstructed second derivative,
reconstructed residual, RD-SUPG/VMS/GLS weak forms, and the 1D–multidimensional residual
bridge from Appendix B of Esmaily and Jia (`arXiv:2305.12038v4`), building
on `Papers.arxiv_2305_12038.ReconstructedFluxMass`.

## Main declarations

* `p1LumpedMassDiag`, `p1LumpedMassDiag_def`, `p1LumpedMassDiag_pos`,
  `sum_p1MassMatrix_eq_p1LumpedMassDiag`, `reconstructedGradLumped`,
  `reconstructedGradLumped_def`, `reconstructedGrad_eq_const_of_affine`,
  `reconstructedGradNodes_two_two`, `reconstructedGradNodes_ne_reconstructedGradLumped_quadratic`.
* `reconstructedSecondDeriv`, `reconstructedSecondDeriv_def`, `reconstructedSecondDeriv_zero`,
  `reconstructedSecondDeriv_add`, `reconstructedSecondDeriv_smul`, `reconstructedSecondDeriv_star`.
* `rdResidual1D`, `rdResidual1D_def`, `rdResidual1D_zero`, `rdResidual1D_add`,
  `rdResidual1D_smul`, `rdSUPGWeakForm1D`, `rdSUPGWeakForm1D_def`, `rdVMSWeakForm1D`,
  `rdVMSWeakForm1D_def`, `rdGLSWeakForm1D`, `rdGLSWeakForm1D_def`, `rdGLSTrialOnlyWeakForm1D`,
  `rdGLSTrialOnlyWeakForm1D_def`.
* `intervalIntegrable_p1_comb_mul_comb`, `intervalIntegrable_lin_mul_rd`,
  `inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells`, `rdSUPGWeakForm1D_eq_sum_cells`,
  `rdVMSWeakForm1D_eq_sum_cells`, `rdResidual1D_eq_resRealGen_add_I_mul_resImagGen`.

## Source correspondence

`main.tex` (Section 2.5 & Appendix B ):
lines 1178–1179 and Remark 2 (line 1188).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix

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

private lemma sum_univ_eq_triple {N : ℕ} {M : Type*} [AddCommMonoid M]
    (i j l : Fin (N + 1)) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (f : Fin (N + 1) → M) (h0 : ∀ k : Fin (N + 1), k ≠ i → k ≠ j → k ≠ l → f k = 0) :
    ∑ k : Fin (N + 1), f k = f i + f j + f l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjl.symm,
      Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩⟩)]
  have hrest : ∑ k ∈ ((Finset.univ.erase i).erase j).erase l, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hk
      exact h0 k hk.2.2.1 hk.2.1 hk.1
  rw [hrest, add_zero, add_assoc]

/-! ### 1. Lumped Mass Comparison (Remark 2) -/

section LumpedMass

/-- Row-sum lumped mass diagonal entries `d_A = ∑_B M_{AB}`: `h / 2` at boundary nodes
`A = 0, N` and `h` at interior nodes `1 ≤ A < N`. -/
def p1LumpedMassDiag (L : ℝ) (N : ℕ) (A : Fin (N + 1)) : ℝ :=
  if A.1 = 0 ∨ A.1 = N then (L / N) / 2 else L / N

/-- Definitional unfolding of `p1LumpedMassDiag`. -/
theorem p1LumpedMassDiag_def (L : ℝ) (N : ℕ) (A : Fin (N + 1)) :
    p1LumpedMassDiag L N A = if A.1 = 0 ∨ A.1 = N then (L / N) / 2 else L / N := by rfl

/-- Positivity of `p1LumpedMassDiag L N A` for `0 < L` and `1 ≤ N`. -/
theorem p1LumpedMassDiag_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A : Fin (N + 1)) :
    0 < p1LumpedMassDiag L N A := by
  have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  rw [p1LumpedMassDiag_def]; split_ifs <;> linarith

/-- Row-sum identity: `∑ B, p1MassMatrix L N A B = p1LumpedMassDiag L N A` for all
`A : Fin (N + 1)` when `0 < L` and `1 ≤ N`. -/
theorem sum_p1MassMatrix_eq_p1LumpedMassDiag {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A : Fin (N + 1)) :
    ∑ B : Fin (N + 1), p1MassMatrix L N A B = p1LumpedMassDiag L N A := by
  rw [p1LumpedMassDiag_def]
  by_cases h0 : A.1 = 0
  · rw [ite_eq_left (Or.inl h0)]
    let i1 : Fin (N + 1) := ⟨1, by omega⟩
    rw [sum_univ_eq_pair 0 i1 (by simp [i1, Fin.ext_iff]) _ fun B hB0 hB1 ↦ by
      have hb0 : A ≠ B := fun h ↦ hB0 (by rw [← h]; exact Fin.ext h0)
      have hb1 : B.1 ≠ 1 := fun h ↦ hB1 (Fin.ext h)
      exact p1MassMatrix_eq_zero_of_ne hL hN hb0 (by omega)]
    rw [show A = 0 from Fin.ext h0, p1MassMatrix_zero_zero hL hN,
      p1MassMatrix_adj hL hN (Or.inl (by simp [i1]))]; ring
  · by_cases hEnd : A.1 = N
    · rw [ite_eq_left (Or.inr hEnd)]
      let im : Fin (N + 1) := ⟨N - 1, by omega⟩
      rw [sum_univ_eq_pair im (Fin.last N) (by simp [im, Fin.ext_iff]; omega) _ fun B hBm hBN ↦ by
        have hbm : B.1 ≠ N - 1 := fun h ↦ hBm (Fin.ext h)
        have hbN : A ≠ B := fun h ↦ hBN (by rw [← h]; exact Fin.ext hEnd)
        exact p1MassMatrix_eq_zero_of_ne hL hN hbN (by omega)]
      rw [show A = Fin.last N from Fin.ext hEnd, p1MassMatrix_last_last hL hN,
        p1MassMatrix_adj hL hN (Or.inr (by simp [im]; omega))]; ring
    · have hA1 : 1 ≤ A.1 := Nat.pos_of_ne_zero h0
      have hAN : A.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp A.isLt) hEnd
      rw [ite_eq_right (by tauto)]
      let im : Fin (N + 1) := ⟨A.1 - 1, by omega⟩; let ip : Fin (N + 1) := ⟨A.1 + 1, by omega⟩
      rw [sum_univ_eq_triple im A ip (by simp [im, Fin.ext_iff]; omega)
        (by simp [im, ip, Fin.ext_iff]) (by simp [ip, Fin.ext_iff]) _
        fun B hBm hBA hBp ↦ by
          have hbm : B.1 ≠ A.1 - 1 := fun h ↦ hBm (Fin.ext h)
          have hbp : B.1 ≠ A.1 + 1 := fun h ↦ hBp (Fin.ext h)
          exact p1MassMatrix_eq_zero_of_ne hL hN hBA.symm (by omega)]
      rw [p1MassMatrix_diag_interior hL hN hA1 hAN,
        p1MassMatrix_adj hL hN (Or.inr (by simp [im]; omega)),
        p1MassMatrix_adj hL hN (Or.inl (by simp [ip]))]; ring

/-- Lumped-mass nodal gradient reconstruction `Ψ^L_A = b_A(U) / d_A`. -/
def reconstructedGradLumped (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (A : Fin (N + 1)) : ℂ :=
  (∑ B : Fin (N + 1),
      ((∫ x in (0 : ℝ)..L,
        Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B) /
    ((p1LumpedMassDiag L N A : ℝ) : ℂ)

/-- Definitional unfolding of `reconstructedGradLumped`. -/
theorem reconstructedGradLumped_def (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (A : Fin (N + 1)) :
    reconstructedGradLumped L N U A =
      (∑ B : Fin (N + 1),
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B) /
        ((p1LumpedMassDiag L N A : ℝ) : ℂ) := by rfl

/-- On affine nodal data `U_A = c₀ + c₁ x_A`, both consistent and lumped mass gradient
reconstructions recover the constant slope `c₁` at every node. -/
theorem reconstructedGrad_eq_const_of_affine {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (c₀ c₁ : ℂ) :
    let U : Fin (N + 1) → ℂ := fun A ↦ c₀ + c₁ * (Real.uniformMeshNode 0 L N A.1 : ℂ)
    reconstructedGradNodes L N U = (fun _ ↦ c₁) ∧
      reconstructedGradLumped L N U = (fun _ ↦ c₁) := by
  intro U
  have hRHS : ∀ A : Fin (N + 1),
      (∑ B : Fin (N + 1),
        ((∫ x in (0 : ℝ)..L,
          Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) * U B) =
        c₁ * ((p1LumpedMassDiag L N A : ℝ) : ℂ) := by
    intro A; rw [p1GradProjRHS_eq_ite hL hN U A, p1LumpedMassDiag_def]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_ne : N ≠ 0 := by omega
    by_cases h0 : A.1 = 0
    · simp only [h0, true_or, ↓reduceIte, Fin.val_zero, U, uniformMeshNode_zero_left]
      push_cast; ring
    · by_cases hEnd : A.1 = N
      · have hNm : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
        simp only [hEnd, hN_ne, or_true, ↓reduceIte, U, uniformMeshNode_zero_left]
        push_cast; rw [hNm]; field_simp [hN0]; ring
      · have hA1 : 1 ≤ A.1 := Nat.pos_of_ne_zero h0
        have hAm : ((A.1 - 1 : ℕ) : ℂ) = (A.1 : ℂ) - 1 := by rw [Nat.cast_sub hA1, Nat.cast_one]
        simp only [h0, hEnd, or_self, ↓reduceIte, U, uniformMeshNode_zero_left]
        push_cast; rw [hAm]; field_simp [hN0]; ring
  have hcons : reconstructedGradNodes L N U = (fun _ ↦ c₁) := by
    refine (reconstructedGradNodes_unique hL hN ?_).symm
    rw [isReconstructedGrad1D_iff_mulVec hL hN]
    ext A; rw [hRHS A]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_p1MassMatrix_eq_p1LumpedMassDiag hL hN A,
      mul_comm]
  have hlump : reconstructedGradLumped L N U = (fun _ ↦ c₁) := by
    ext A; rw [reconstructedGradLumped_def, hRHS A]
    exact mul_div_cancel_right₀ c₁ (Complex.ofReal_ne_zero.mpr (p1LumpedMassDiag_pos hL hN A).ne')
  exact ⟨hcons, hlump⟩

/-- Closed-form nodal reconstructed gradient on the two-element unit-step mesh (`L = 2`,
`N = 2`). -/
theorem reconstructedGradNodes_two_two (U : Fin 3 → ℂ) :
    reconstructedGradNodes 2 2 U =
      ![(-5 * U 0 + 6 * U 1 - U 2) / 4, (U 2 - U 0) / 2, (U 0 - 6 * U 1 + 5 * U 2) / 4] := by
  refine (reconstructedGradNodes_unique (L := 2) (by norm_num) (N := 2) (by omega) ?_).symm
  rw [isReconstructedGrad1D_iff_mulVec (L := 2) (by norm_num) (N := 2) (by omega)]
  ext A; rw [p1GradProjRHS_eq_ite (L := 2) (by norm_num) (N := 2) (by omega) U A]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  have hM : ∀ i j : Fin 3,
      p1MassMatrix 2 2 i j =
        if i = j then if i.1 = 0 ∨ i.1 = 2 then 1 / 3 else 2 / 3
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 6 else 0 := fun i j ↦ by
    simpa [show (2 : ℝ) / (2 : ℕ) = 1 by norm_num] using
      p1MassMatrix_eq_ite (L := 2) (by norm_num) (N := 2) (by omega) i j
  fin_cases A <;> simp [hM] <;> ring

/-- Non-equality witness for mass lumping: on quadratic nodal data `U_A = x_A^2` for `L = 2, N = 2`,
the consistent `L²` projection differs from the row-sum lumped mass reconstruction. -/
theorem reconstructedGradNodes_ne_reconstructedGradLumped_quadratic :
    let U : Fin 3 → ℂ := fun A ↦ ((Real.uniformMeshNode 0 2 2 A.1 : ℝ) : ℂ) ^ 2
    reconstructedGradNodes 2 2 U 0 = 1 / 2 ∧
      reconstructedGradLumped 2 2 U 0 = 1 ∧
      reconstructedGradNodes 2 2 U ≠ reconstructedGradLumped 2 2 U := by
  intro U
  have hU0 : U 0 = 0 := by simp [U, uniformMeshNode_zero_left]
  have hU1 : U 1 = 1 := by simp [U, uniformMeshNode_zero_left]
  have hU2 : U 2 = 4 := by simp [U, uniformMeshNode_zero_left]; norm_num
  have hc0 : reconstructedGradNodes 2 2 U 0 = 1 / 2 := by
    rw [reconstructedGradNodes_two_two]; simp [hU0, hU1, hU2]; norm_num
  have hl0 : reconstructedGradLumped 2 2 U 0 = 1 := by
    rw [reconstructedGradLumped_def,
      p1GradProjRHS_eq_ite (L := 2) (by norm_num) (N := 2) (by omega) U 0, p1LumpedMassDiag_def]
    simp [hU0, hU1]
  have hne : reconstructedGradNodes 2 2 U ≠ reconstructedGradLumped 2 2 U := fun h ↦ by
    have h0 := congrFun h 0; rw [hc0, hl0] at h0; norm_num at h0
  exact ⟨hc0, hl0, hne⟩

end LumpedMass

/-! ### 2. Reconstructed Second Derivative, RD-SUPG/VMS/GLS Weak Forms, and 1D–MD Bridge -/

section WeakFormsAndBridge

/-- Reconstructed second derivative `ψ^h_{,x} = (reconstructedGradNodes L N U)'` evaluated inside
elements. -/
def reconstructedSecondDeriv (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  p1Deriv L N (reconstructedGradNodes L N U) x

/-- Definitional unfolding of `reconstructedSecondDeriv`. -/
theorem reconstructedSecondDeriv_def (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    reconstructedSecondDeriv L N U x = p1Deriv L N (reconstructedGradNodes L N U) x := by rfl

/-- Reconstructed second derivative of the zero nodal vector vanishes. -/
@[simp, grind =] theorem reconstructedSecondDeriv_zero (L : ℝ) (N : ℕ) (x : ℝ) :
    reconstructedSecondDeriv L N 0 x = 0 := by simp [reconstructedSecondDeriv_def]

/-- Additivity of `reconstructedSecondDeriv` in `U`. -/
@[simp, grind =] theorem reconstructedSecondDeriv_add (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ)
    (x : ℝ) :
    reconstructedSecondDeriv L N (U + V) x =
      reconstructedSecondDeriv L N U x + reconstructedSecondDeriv L N V x := by
  simp [reconstructedSecondDeriv_def]

/-- Scalar homogeneity of `reconstructedSecondDeriv` in `U`. -/
@[simp, grind =] theorem reconstructedSecondDeriv_smul (L : ℝ) (N : ℕ) (c : ℂ)
    (U : Fin (N + 1) → ℂ) (x : ℝ) :
    reconstructedSecondDeriv L N (c • U) x = c * reconstructedSecondDeriv L N U x := by
  simp [reconstructedSecondDeriv_def]

/-- Complex conjugation commutes with `reconstructedSecondDeriv`. -/
@[simp, grind =] theorem reconstructedSecondDeriv_star (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ)
    (x : ℝ) :
    reconstructedSecondDeriv L N (star U) x = star (reconstructedSecondDeriv L N U x) := by
  simp [reconstructedSecondDeriv_def]

/-- Element-interior 1D residual with reconstructed diffusive flux:
`r_{RD}(φ^h) = i ω φ^h + a φ^h_{,x} - κ ψ^h_{,x}`. -/
def rdResidual1D (a ω κ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x - κ * reconstructedSecondDeriv L N U x

/-- Definitional unfolding of `rdResidual1D`. -/
theorem rdResidual1D_def (a ω κ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    rdResidual1D a ω κ L N U x =
      Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x -
        κ * reconstructedSecondDeriv L N U x := by rfl

/-- Reconstructed residual of the zero nodal vector vanishes. -/
@[simp, grind =] theorem rdResidual1D_zero (a ω κ : ℂ) (L : ℝ) (N : ℕ) (x : ℝ) :
    rdResidual1D a ω κ L N 0 x = 0 := by simp [rdResidual1D_def]

/-- Additivity of `rdResidual1D` in `U`. -/
@[simp, grind =] theorem rdResidual1D_add (a ω κ : ℂ) (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ)
    (x : ℝ) :
    rdResidual1D a ω κ L N (U + V) x =
      rdResidual1D a ω κ L N U x + rdResidual1D a ω κ L N V x := by
  simp only [rdResidual1D_def, p1Eval_add, p1Deriv_add, reconstructedSecondDeriv_add]; ring

/-- Scalar homogeneity of `rdResidual1D` in `U`. -/
@[simp, grind =] theorem rdResidual1D_smul (a ω κ c : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ)
    (x : ℝ) :
    rdResidual1D a ω κ L N (c • U) x = c * rdResidual1D a ω κ L N U x := by
  simp only [rdResidual1D_def, p1Eval_smul, p1Deriv_smul, reconstructedSecondDeriv_smul]; ring

/-- RD-SUPG weak form: baseline Galerkin plus `(τ a w^h_{,x}, r_{RD}(φ^h))` on `[0, L]`. -/
def rdSUPGWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    inner1D L (fun x ↦ τ * a * p1Deriv L N w x) (rdResidual1D a ω κ L N U)

/-- Definitional unfolding of `rdSUPGWeakForm1D`. -/
theorem rdSUPGWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    rdSUPGWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D a ω κ L N w U +
        inner1D L (fun x ↦ τ * a * p1Deriv L N w x) (rdResidual1D a ω κ L N U) := by rfl

/-- RD-VMS weak form: RD-SUPG minus `(i ω τ w^h, r_{RD}(φ^h))` on `[0, L]`. -/
def rdVMSWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  rdSUPGWeakForm1D a ω κ τ L N w U -
    inner1D L (fun x ↦ Complex.I * ω * τ * p1Eval L N w x) (rdResidual1D a ω κ L N U)

/-- Definitional unfolding of `rdVMSWeakForm1D`. -/
theorem rdVMSWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    rdVMSWeakForm1D a ω κ τ L N w U =
      rdSUPGWeakForm1D a ω κ τ L N w U -
        inner1D L (fun x ↦ Complex.I * ω * τ * p1Eval L N w x) (rdResidual1D a ω κ L N U) := by rfl

/-- Full RD-GLS weak form with reconstructed second derivative in both weight and solution
spaces. -/
def rdGLSWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    inner1D L (fun x ↦ τ * (star (Complex.I * ω) * p1Eval L N w x +
      star a * p1Deriv L N w x - star κ * reconstructedSecondDeriv L N w x))
      (rdResidual1D a ω κ L N U)

/-- Definitional unfolding of `rdGLSWeakForm1D`. -/
theorem rdGLSWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    rdGLSWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D a ω κ L N w U +
        inner1D L (fun x ↦ τ * (star (Complex.I * ω) * p1Eval L N w x +
          star a * p1Deriv L N w x - star κ * reconstructedSecondDeriv L N w x))
          (rdResidual1D a ω κ L N U) := by rfl

/-- Trial-only RD-GLS weak form omitting reconstructed diffusion in the weight space. -/
def rdGLSTrialOnlyWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    inner1D L (fun x ↦ τ * (star (Complex.I * ω) * p1Eval L N w x +
      star a * p1Deriv L N w x))
      (rdResidual1D a ω κ L N U)

/-- Definitional unfolding of `rdGLSTrialOnlyWeakForm1D`. -/
theorem rdGLSTrialOnlyWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    rdGLSTrialOnlyWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D a ω κ L N w U +
        inner1D L (fun x ↦ τ * (star (Complex.I * ω) * p1Eval L N w x +
          star a * p1Deriv L N w x))
          (rdResidual1D a ω κ L N U) := by rfl

private lemma measurable_hatDeriv (L : ℝ) (N A : ℕ) : Measurable (hatDeriv L N A) := by
  have h : hatDeriv L N A = fun x ↦
      if 1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧
          x < Real.uniformMeshNode 0 L N A then 1 / Real.uniformMeshStep 0 L N
      else if Real.uniformMeshNode 0 L N A < x ∧
          x < Real.uniformMeshNode 0 L N (A + 1) then -(1 / Real.uniformMeshStep 0 L N)
      else 0 := funext fun x ↦ hatDeriv_def L N A x
  rw [h]
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · by_cases hA : 1 ≤ A
    · have hset : {x : ℝ | 1 ≤ A ∧ Real.uniformMeshNode 0 L N (A - 1) < x ∧
          x < Real.uniformMeshNode 0 L N A} =
          Ioo (Real.uniformMeshNode 0 L N (A - 1)) (Real.uniformMeshNode 0 L N A) := by
        ext x; simp [hA]
      rw [hset]; exact measurableSet_Ioo
    · simp [hA]
  · exact measurableSet_Ioo

private lemma measurable_p1Deriv (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) :
    Measurable (p1Deriv L N U) := by
  rw [show p1Deriv L N U = fun x ↦ ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ) from
    funext (p1Deriv_def L N U)]
  exact Finset.measurable_sum Finset.univ fun B _ ↦
    measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_hatDeriv L N B.1))

private lemma exists_bound_p1Deriv (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖p1Deriv L N U x‖ ≤ C := by
  refine ⟨∑ B : Fin (N + 1), ‖U B‖ * |1 / Real.uniformMeshStep 0 L N|, fun x ↦ ?_⟩
  rw [p1Deriv_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hatDeriv_def]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _); split_ifs <;> simp [abs_nonneg]

/-- Interval integrability on any `[a, b]` of products of linear combinations of `p1Eval` and
`p1Deriv` functions. -/
theorem intervalIntegrable_p1_comb_mul_comb {L : ℝ} (c₁ c₂ c₃ d₁ d₂ d₃ : ℂ) {N : ℕ}
    (W₁ W₂ W₃ V₁ V₂ V₃ : Fin (N + 1) → ℂ) (a b : ℝ) :
    IntervalIntegrable
      (fun x ↦ (c₁ * p1Eval L N W₁ x + c₂ * p1Deriv L N W₂ x + c₃ * p1Deriv L N W₃ x) *
        (d₁ * p1Eval L N V₁ x + d₂ * p1Deriv L N V₂ x + d₃ * p1Deriv L N V₃ x))
      volume a b := by
  have hcomb : ∀ (k₁ k₂ k₃ : ℂ) (U₁ U₂ U₃ : Fin (N + 1) → ℂ),
      Measurable (fun x ↦ k₁ * p1Eval L N U₁ x + k₂ * p1Deriv L N U₂ x + k₃ * p1Deriv L N U₃ x) ∧
        ∃ C : ℝ, ∀ x ∈ Set.uIcc a b,
          ‖k₁ * p1Eval L N U₁ x + k₂ * p1Deriv L N U₂ x + k₃ * p1Deriv L N U₃ x‖ ≤ C := by
    intro k₁ k₂ k₃ U₁ U₂ U₃
    have hm : Measurable (fun x ↦ k₁ * p1Eval L N U₁ x + k₂ * p1Deriv L N U₂ x +
        k₃ * p1Deriv L N U₃ x) :=
      ((measurable_const.mul (continuous_p1Eval L N U₁).measurable).add
        (measurable_const.mul (measurable_p1Deriv L N U₂))).add
        (measurable_const.mul (measurable_p1Deriv L N U₃))
    obtain ⟨C1, hC1⟩ := isCompact_uIcc.bddAbove_image
      ((continuous_norm.comp (continuous_p1Eval L N U₁)).continuousOn)
    obtain ⟨C2, hC2⟩ := exists_bound_p1Deriv L N U₂
    obtain ⟨C3, hC3⟩ := exists_bound_p1Deriv L N U₃
    refine ⟨hm, ‖k₁‖ * max 0 C1 + ‖k₂‖ * max 0 C2 + ‖k₃‖ * max 0 C3, fun x hx ↦ ?_⟩
    have h1 := norm_add_le (k₁ * p1Eval L N U₁ x + k₂ * p1Deriv L N U₂ x)
      (k₃ * p1Deriv L N U₃ x)
    have h2 := norm_add_le (k₁ * p1Eval L N U₁ x) (k₂ * p1Deriv L N U₂ x)
    rw [norm_mul] at h1; rw [norm_mul, norm_mul] at h2
    have hb1 : ‖p1Eval L N U₁ x‖ ≤ max 0 C1 := (hC1 ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    have hb2 : ‖p1Deriv L N U₂ x‖ ≤ max 0 C2 := (hC2 x).trans (le_max_right _ _)
    have hb3 : ‖p1Deriv L N U₃ x‖ ≤ max 0 C3 := (hC3 x).trans (le_max_right _ _)
    nlinarith [norm_nonneg k₁, norm_nonneg k₂, norm_nonneg k₃]
  obtain ⟨hmL, CL, hCL⟩ := hcomb c₁ c₂ c₃ W₁ W₂ W₃
  obtain ⟨hmR, CR, hCR⟩ := hcomb d₁ d₂ d₃ V₁ V₂ V₃
  refine (intervalIntegrable_const (c := max 0 CL * max 0 CR)).mono_fun'
    (hmL.mul hmR).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_
  dsimp only; rw [norm_mul]
  exact mul_le_mul ((hCL x (uIoc_subset_uIcc hx)).trans (le_max_right _ _))
    ((hCR x (uIoc_subset_uIcc hx)).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

/-- Interval integrability on any `[x₀, x₁]` of a linear combination of `p1Eval` and `p1Deriv`
multiplied by `rdResidual1D`. -/
theorem intervalIntegrable_lin_mul_rd {L : ℝ} (c₁ c₂ c₃ : ℂ) (a ω κ : ℂ) {N : ℕ}
    (w s U : Fin (N + 1) → ℂ) (x₀ x₁ : ℝ) :
    IntervalIntegrable
      (fun x ↦ (c₁ * p1Eval L N w x + c₂ * p1Deriv L N w x + c₃ * p1Deriv L N s x) *
        rdResidual1D a ω κ L N U x) volume x₀ x₁ := by
  convert intervalIntegrable_p1_comb_mul_comb (L := L) c₁ c₂ c₃ (Complex.I * ω) a (-κ)
    w w s U U (reconstructedGradNodes L N U) x₀ x₁ using 1
  ext x; rw [rdResidual1D_def, reconstructedSecondDeriv_def]; ring

/-- Element-by-element sum formula for the `L²` pairing `(p1Deriv L N W, p1Deriv L N V)` when
`0 < L` and `1 ≤ N`. -/
theorem inner1D_p1Deriv_mul_p1Deriv_eq_sum_cells {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (W V : Fin (N + 1) → ℂ) :
    inner1D L (p1Deriv L N W) (p1Deriv L N V) =
      ∑ k : Fin N,
        (W k.succ - W k.castSucc) * (V k.succ - V k.castSucc) / ((L / N : ℝ) : ℂ) := by
  rw [inner1D_def, sum_intervalIntegral_uniformMesh_cells
    (f := fun x ↦ p1Deriv L N W x * p1Deriv L N V x) hN fun k _ ↦ by
      convert intervalIntegrable_p1_comb_mul_comb (L := L) 0 1 0 0 1 0 W W W V V V
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) using 1
      ext x; ring]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let cW : ℂ := (W k.succ - W k.castSucc) / ((L / N : ℝ) : ℂ)
  let cV : ℂ := (V k.succ - V k.castSucc) / ((L / N : ℝ) : ℂ)
  rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ cW * cV) fun x hx ↦ ?_]
  · simp only [intervalIntegral.integral_const, uniformMeshNode_zero_left]
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) * (L / N) - (k.1 : ℝ) * (L / N) = L / N := by push_cast; ring
    have hh_c : ((L / N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hL (Nat.cast_pos.mpr (by omega))).ne'
    rw [hdiff, Complex.real_smul]; dsimp [cW, cV]; field_simp [hh_c]
  · rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k.1))] at hx
    rw [p1Deriv_eq_on_cell hL hN W k.isLt hx, p1Deriv_eq_on_cell hL hN V k.isLt hx]; rfl

/-- Element-by-element summation form of `rdSUPGWeakForm1D` when `1 ≤ N`. -/
theorem rdSUPGWeakForm1D_eq_sum_cells (a ω κ τ : ℂ) (L : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w U : Fin (N + 1) → ℂ) :
    rdSUPGWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D a ω κ L N w U +
        ∑ k ∈ Finset.range N,
          ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            (τ * a * p1Deriv L N w x) * rdResidual1D a ω κ L N U x := by
  rw [rdSUPGWeakForm1D_def, inner1D_def]; congr 1
  refine sum_intervalIntegral_uniformMesh_cells hN fun k _ ↦ ?_
  convert intervalIntegrable_lin_mul_rd (L := L) 0 (τ * a) 0 a ω κ w w U
    (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) using 1
  ext x; ring

/-- Element-by-element summation form of `rdVMSWeakForm1D` when `1 ≤ N`. -/
theorem rdVMSWeakForm1D_eq_sum_cells (a ω κ τ : ℂ) (L : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w U : Fin (N + 1) → ℂ) :
    rdVMSWeakForm1D a ω κ τ L N w U =
      rdSUPGWeakForm1D a ω κ τ L N w U -
        ∑ k ∈ Finset.range N,
          ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            (Complex.I * ω * τ * p1Eval L N w x) * rdResidual1D a ω κ L N U x := by
  rw [rdVMSWeakForm1D_def, inner1D_def]; congr 1
  refine sum_intervalIntegral_uniformMesh_cells hN fun k _ ↦ ?_
  convert intervalIntegrable_lin_mul_rd (L := L) (Complex.I * ω * τ) 0 0 a ω κ w w U
    (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) using 1
  ext x; ring

private lemma euclidGrad_oneD_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g g' (x.ofLp 0)) :
    euclidGrad (fun y ↦ g (y.ofLp 0)) x = EuclideanSpace.single 0 g' := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y.ofLp 0)) (g' • L) x :=
    hg.comp_hasFDerivAt x L.hasFDerivAt
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_euclidGrad_left, hfd.fderiv]; simp [L, PiLp.inner_apply, mul_comm]

/-- Pointwise 1D-to-multidimensional residual correspondence on every open element `(x_k, x_{k+1})`:
`rdResidual1D` splits into `resRealGen + i * resImagGen` with reconstructed diffusive flux
divergence `κ * ψ^h_{,x}`. -/
theorem rdResidual1D_eq_resRealGen_add_I_mul_resImagGen (a ω κ : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x.ofLp 0 ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    let aVec : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 a
    let φ_r : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (p1Eval L N U (y.ofLp 0)).re
    let φ_i : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (p1Eval L N U (y.ofLp 0)).im
    let diff_r : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y ↦ κ * (reconstructedSecondDeriv L N U (y.ofLp 0)).re
    let diff_i : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y ↦ κ * (reconstructedSecondDeriv L N U (y.ofLp 0)).im
    rdResidual1D (a : ℂ) (ω : ℂ) (κ : ℂ) L N U (x.ofLp 0) =
      (resRealGen aVec ω diff_r 0 φ_r φ_i x : ℂ) +
        Complex.I * (resImagGen aVec ω diff_i 0 φ_r φ_i x : ℂ) := by
  intro aVec φ_r φ_i diff_r diff_i
  have hderiv := hasDerivAt_p1Eval_of_mem_Ioo hL hN U k hx
  have hgr : euclidGrad φ_r x = EuclideanSpace.single 0 (p1Deriv L N U (x.ofLp 0)).re :=
    euclidGrad_oneD_of_hasDerivAt (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 0) hderiv)
  have hgi : euclidGrad φ_i x = EuclideanSpace.single 0 (p1Deriv L N U (x.ofLp 0)).im :=
    euclidGrad_oneD_of_hasDerivAt (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x.ofLp 0) hderiv)
  rw [rdResidual1D_def, resRealGen_def, resImagGen_def, hgr, hgi]
  apply Complex.ext <;> simp [aVec, φ_r, φ_i, diff_r, diff_i, PiLp.inner_apply] <;> ring

end WeakFormsAndBridge

end Papers.arxiv_2305_12038

end
