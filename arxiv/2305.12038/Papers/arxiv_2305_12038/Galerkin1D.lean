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

public import Papers.arxiv_2305_12038.Galerkin1DIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# One-Dimensional Baseline Galerkin Weak Form, Stencil, and Closed-Form Nodal Solution

This module formalizes the 1D baseline Galerkin finite element weak form, tridiagonal nodal
stencil equations, characteristic quadratic, characteristic roots, and closed-form nodal solution
on `[0, L]` with `N ≥ 1` elements (`L > 0`), building on
`Papers.arxiv_2305_12038.Galerkin1DIntegrals`.

## Main declarations

* Galerkin weak form & discrete stencil: `galerkinWeakForm1D`, `galerkinWeakForm1D_def`,
  `galerkinWeakForm1D_eq_sum`, `galerkinWeakForm1D_eq_zero_iff_interior_sum`,
  `galerkinWeakForm1D_eq_zero_iff_stencil`, `elemPeclet`, `elemPeclet_def`, `elemWomersley`,
  `elemWomersley_def`, `discreteStencil`, `discreteStencil_def`,
  `stencil_eq_zero_iff_discreteStencil`, `galerkinWeakForm1D_eq_zero_iff_discreteStencil`.
* Characteristic quadratic & closed-form solution: `discreteCharPoly`, `discreteCharPoly_def`,
  `galerkinDisc`, `galerkinDisc_def`, `galerkinRootPlus`, `galerkinRootPlus_def`,
  `galerkinRootMinus`, `galerkinRootMinus_def`, `discreteCharPoly_galerkinRootPlus`,
  `discreteCharPoly_galerkinRootMinus`, `galerkinRootPlus_add_galerkinRootMinus`,
  `galerkinRootPlus_mul_galerkinRootMinus`, `discreteStencil_const_mul_pow`,
  `discreteStencil_linear_comb`, `galerkinNodalSol`, `galerkinNodalSol_def`,
  `galerkinNodalSol_zero`, `galerkinNodalSol_self`, `discreteStencil_galerkinNodalSol`,
  `galerkinWeakForm1D_galerkinNodalSol`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 2.3 & Appendix A):
  * : `galerkinWeakForm1D`, `galerkinWeakForm1D_galerkinNodalSol`.
  * , : `elemPeclet`, `elemWomersley`.
  * : `galerkinDisc`, `galerkinRootPlus`, `galerkinRootMinus`.
  * : `galerkinNodalSol`.
  * , : `galerkinWeakForm1D_eq_sum`,
    `galerkinWeakForm1D_eq_zero_iff_interior_sum`.
  * , : `galerkinWeakForm1D_eq_zero_iff_stencil`, `discreteStencil`,
    `stencil_eq_zero_iff_discreteStencil`, `galerkinWeakForm1D_eq_zero_iff_discreteStencil`.
  * –: `discreteCharPoly`, `discreteCharPoly_galerkinRootPlus`,
    `discreteCharPoly_galerkinRootMinus`, `discreteStencil_const_mul_pow`,
    `discreteStencil_linear_comb`, `galerkinNodalSol_zero`, `galerkinNodalSol_self`,
    `discreteStencil_galerkinNodalSol`.

## Formalization Notes

* Equation `A9` (`main.tex` line 1121) prints `-k / h` in place of
  `-κ / h` in the off-diagonal diffusion coefficients (whereas the central coefficient prints
  `2 κ / h` and Eq. `A10` divides by `κ / h`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2305_12038

/-! ### Galerkin Weak Form, Nodal Equations, and Dimensionless Stencil -/

section WeakFormAndStencil

/-- Baseline 1D Galerkin weak form (Eq. `1D-weak`) with complex coefficients `a ω κ : ℂ`:
`(w^h, i ω φ^h) + (w^h, a φ^h_{,x}) + (w^h_{,x}, κ φ^h_{,x})`. -/
def galerkinWeakForm1D (a ω κ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ω * p1Eval L N U x) +
    inner1D L (p1Eval L N w) (fun x ↦ a * p1Deriv L N U x) +
    inner1D L (p1Deriv L N w) (fun x ↦ κ * p1Deriv L N U x)

/-- Definitional unfolding of `galerkinWeakForm1D`. -/
theorem galerkinWeakForm1D_def (a ω κ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    galerkinWeakForm1D a ω κ L N w U =
      inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ω * p1Eval L N U x) +
        inner1D L (p1Eval L N w) (fun x ↦ a * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ κ * p1Deriv L N U x) := rfl

private lemma inner1D_p1_sum {L : ℝ} {N : ℕ} (c : ℂ) (f g : ℕ → ℝ → ℝ)
    (hfg : ∀ A B : ℕ, IntervalIntegrable (fun x ↦ f A x * g B x) volume 0 L)
    (w U : Fin (N + 1) → ℂ) :
    inner1D L (fun x ↦ ∑ A : Fin (N + 1), w A * (f A.1 x : ℂ))
      (fun x ↦ c * ∑ B : Fin (N + 1), U B * (g B.1 x : ℂ)) =
      ∑ A : Fin (N + 1), w A * ∑ B : Fin (N + 1),
        (c * ((∫ x in (0 : ℝ)..L, f A.1 x * g B.1 x : ℝ) : ℂ)) * U B := by
  have hint : ∀ A B : Fin (N + 1), IntervalIntegrable
      (fun x ↦ w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) volume 0 L := fun A B ↦ by
    have hmul : (fun x ↦ w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) =
        fun x ↦ (w A * (c * U B)) * ((f A.1 x * g B.1 x : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [hmul]
    have hc : IntervalIntegrable (fun x ↦ ((f A.1 x * g B.1 x : ℝ) : ℂ)) volume 0 L :=
      ⟨Complex.ofRealCLM.integrable_comp (hfg A.1 B.1).1,
       Complex.ofRealCLM.integrable_comp (hfg A.1 B.1).2⟩
    exact hc.const_mul _
  rw [inner1D_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun A x ↦
      ∑ B : Fin (N + 1), w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) fun A _ ↦ by
    have hfun : (fun x ↦ ∑ B : Fin (N + 1), w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) =
        ∑ B : Fin (N + 1), fun x ↦ w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ))) := by
      ext x; simp
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun B _ ↦ hint A B]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum
      (f := fun B x ↦ w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) fun B _ ↦ hint A B]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hmul : (fun x ↦ w A * (f A.1 x : ℂ) * (c * (U B * (g B.1 x : ℂ)))) =
      fun x ↦ (w A * (c * U B)) * ((f A.1 x * g B.1 x : ℝ) : ℂ) := by
    ext x; push_cast; ring
  rw [hmul, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  ring

/-- Bilinear nodal expansion of `galerkinWeakForm1D` (Eq. `A4`). -/
theorem galerkinWeakForm1D_eq_sum (a ω κ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (w U : Fin (N + 1) → ℂ) :
    galerkinWeakForm1D a ω κ L N w U =
      ∑ A : Fin (N + 1), w A * ∑ B : Fin (N + 1),
        (Complex.I * ω *
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A.1 x * Real.hatBasisFun 0 L N B.1 x : ℝ) : ℂ) +
          a * ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ) +
          κ * ((∫ x in (0 : ℝ)..L,
            hatDeriv L N A.1 x * hatDeriv L N B.1 x : ℝ) : ℂ)) * U B := by
  have h1 := inner1D_p1_sum (L := L) (N := N) (Complex.I * ω) (Real.hatBasisFun 0 L N)
    (Real.hatBasisFun 0 L N) (fun A B ↦ ((Real.continuous_hatBasisFun 0 L N A).mul
      (Real.continuous_hatBasisFun 0 L N B)).intervalIntegrable 0 L) w U
  have h2 := inner1D_p1_sum (L := L) (N := N) a (Real.hatBasisFun 0 L N) (hatDeriv L N)
    (fun A B ↦ intervalIntegrable_hatBasisFun_mul_hatDeriv hL hN A B) w U
  have h3 := inner1D_p1_sum (L := L) (N := N) κ (hatDeriv L N) (hatDeriv L N)
    (fun A B ↦ intervalIntegrable_hatDeriv_mul hL hN A B) w U
  rw [galerkinWeakForm1D_def]
  simp_rw [p1Eval_def, p1Deriv_def]
  change inner1D L (fun x ↦ ∑ A : Fin (N + 1), w A * (Real.hatBasisFun 0 L N A.1 x : ℂ))
      (fun x ↦ (Complex.I * ω) * ∑ B : Fin (N + 1), U B * (Real.hatBasisFun 0 L N B.1 x : ℂ)) +
    inner1D L (fun x ↦ ∑ A : Fin (N + 1), w A * (Real.hatBasisFun 0 L N A.1 x : ℂ))
      (fun x ↦ a * ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ)) +
    inner1D L (fun x ↦ ∑ A : Fin (N + 1), w A * (hatDeriv L N A.1 x : ℂ))
      (fun x ↦ κ * ∑ B : Fin (N + 1), U B * (hatDeriv L N B.1 x : ℂ)) = _
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun B _ ↦ by ring

/-- Interior nodal-equation characterization of the Galerkin weak form (Eq. `A5`). -/
theorem galerkinWeakForm1D_eq_zero_iff_interior_sum (a ω κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) :
    (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D a ω κ L N w U = 0) ↔
    ∀ (A : ℕ), 1 ≤ A → A < N →
      ∑ B : Fin (N + 1),
        (Complex.I * ω *
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B.1 x : ℝ) : ℂ) +
          a * ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A x * hatDeriv L N B.1 x : ℝ) : ℂ) +
          κ * ((∫ x in (0 : ℝ)..L,
            hatDeriv L N A x * hatDeriv L N B.1 x : ℝ) : ℂ)) * U B = 0 := by
  constructor
  · intro hw A hA1 hAN
    let iA : Fin (N + 1) := ⟨A, by omega⟩
    let w : Fin (N + 1) → ℂ := Pi.single iA 1
    have hw0 : w 0 = 0 := Pi.single_eq_of_ne (by simp [iA, Fin.ext_iff]; omega) 1
    have hwN : w (Fin.last N) = 0 :=
      Pi.single_eq_of_ne (by simp [iA, Fin.ext_iff]; omega) 1
    have hval := hw w hw0 hwN
    rw [galerkinWeakForm1D_eq_sum a ω κ hL hN w U, Finset.sum_eq_single iA] at hval
    · simpa [w, iA] using hval
    · intro C _ hCA
      simp [w, Pi.single_eq_of_ne hCA]
    · exact fun hnot ↦ absurd (Finset.mem_univ iA) hnot
  · intro hsum w hw0 hwN
    rw [galerkinWeakForm1D_eq_sum a ω κ hL hN w U]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    by_cases hA0 : A = 0
    · simp [hA0, hw0]
    · by_cases hAN : A = Fin.last N
      · simp [hAN, hwN]
      · have hA1 : 1 ≤ A.1 := Nat.pos_of_ne_zero fun h ↦ hA0 (Fin.ext h)
        have hAlt : A.1 < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp A.isLt) fun h ↦ hAN (Fin.ext h)
        rw [hsum A.1 hA1 hAlt, mul_zero]

private lemma interior_node_sum_eq_stencil (a ω κ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) {A : ℕ} (hA1 : 1 ≤ A) (hAN : A < N) :
    ∑ B : Fin (N + 1),
        (Complex.I * ω *
          ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B.1 x : ℝ) : ℂ) +
          a * ((∫ x in (0 : ℝ)..L,
            Real.hatBasisFun 0 L N A x * hatDeriv L N B.1 x : ℝ) : ℂ) +
          κ * ((∫ x in (0 : ℝ)..L,
            hatDeriv L N A x * hatDeriv L N B.1 x : ℝ) : ℂ)) * U B =
      (Complex.I * ω * ((L / N : ℝ) : ℂ) / 6 + a / 2 - κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A + 1, by omega⟩ +
        (2 * Complex.I * ω * ((L / N : ℝ) : ℂ) / 3 + 2 * κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A, by omega⟩ +
        (Complex.I * ω * ((L / N : ℝ) : ℂ) / 6 - a / 2 - κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A - 1, by omega⟩ := by
  let im1 : Fin (N + 1) := ⟨A - 1, by omega⟩
  let i0 : Fin (N + 1) := ⟨A, by omega⟩
  let ip1 : Fin (N + 1) := ⟨A + 1, by omega⟩
  have hm_ne_0 : im1 ≠ i0 := by simp [im1, i0, Fin.ext_iff]; omega
  have hp_ne_0 : ip1 ≠ i0 := by simp [ip1, i0, Fin.ext_iff]
  have hp_ne_m : ip1 ≠ im1 := by simp [ip1, im1, Fin.ext_iff]; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne_0.symm, Finset.mem_univ i0⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne_0,
      Finset.mem_erase.mpr ⟨hp_ne_m, Finset.mem_univ ip1⟩⟩)]
  have hrest : ∑ B ∈ ((Finset.univ.erase im1).erase i0).erase ip1,
      (Complex.I * ω *
        ((∫ x in (0 : ℝ)..L,
          Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B.1 x : ℝ) : ℂ) +
        a * ((∫ x in (0 : ℝ)..L,
          Real.hatBasisFun 0 L N A x * hatDeriv L N B.1 x : ℝ) : ℂ) +
        κ * ((∫ x in (0 : ℝ)..L,
          hatDeriv L N A x * hatDeriv L N B.1 x : ℝ) : ℂ)) * U B = 0 := by
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hB
    have hb1 : B.1 ≠ A + 1 := fun h ↦ hB.1 (Fin.ext h)
    have hb0 : B.1 ≠ A := fun h ↦ hB.2.1 (Fin.ext h)
    have hbm : B.1 ≠ A - 1 := fun h ↦ hB.2.2.1 (Fin.ext h)
    rw [integral_hatBasisFun_mul hL hN hA1 hAN B,
      integral_hatBasisFun_mul_hatDeriv hL hN hA1 hAN B,
      integral_hatDeriv_mul hL hN hA1 hAN B]
    simp [hb0, hb1, show ¬ (B.1 + 1 = A) by omega, show ¬ (A + 1 = B.1) by omega]
  rw [hrest, add_zero,
    integral_hatBasisFun_mul hL hN hA1 hAN im1, integral_hatBasisFun_mul_hatDeriv hL hN hA1 hAN im1,
    integral_hatDeriv_mul hL hN hA1 hAN im1,
    integral_hatBasisFun_mul hL hN hA1 hAN i0, integral_hatBasisFun_mul_hatDeriv hL hN hA1 hAN i0,
    integral_hatDeriv_mul hL hN hA1 hAN i0,
    integral_hatBasisFun_mul hL hN hA1 hAN ip1, integral_hatBasisFun_mul_hatDeriv hL hN hA1 hAN ip1,
    integral_hatDeriv_mul hL hN hA1 hAN ip1]
  have h1 : im1.1 = A - 1 := rfl
  have h2 : i0.1 = A := rfl
  have h3 : ip1.1 = A + 1 := rfl
  have hm_ne_A : A - 1 ≠ A := by omega
  have hm_ne_Ap1 : A - 1 ≠ A + 1 := by omega
  have hAm1_add : A - 1 + 1 = A := Nat.sub_add_cancel hA1
  have hA_ne_Ap1 : A ≠ A + 1 := by omega
  have hAp1_ne_A : A + 1 ≠ A := by omega
  have hAp2_ne_A : A + 1 + 1 ≠ A := by omega
  simp only [h1, h2, h3, hm_ne_A, hm_ne_Ap1, hAm1_add, hA_ne_Ap1, hAp1_ne_A, hAp2_ne_A,
    true_or, or_true, ite_true, ite_false]
  dsimp only [im1, i0, ip1]
  push_cast
  ring

/-- Explicit tridiagonal nodal stencil equivalence (Eq. `A9`): the Galerkin weak form vanishes for
all boundary-vanishing test functions iff every interior node `1 ≤ A < N` satisfies Eq. `A9`. -/
theorem galerkinWeakForm1D_eq_zero_iff_stencil (a ω κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) :
    (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D a ω κ L N w U = 0) ↔
    ∀ (A : ℕ) (hA1 : 1 ≤ A) (hAN : A < N),
      (Complex.I * ω * ((L / N : ℝ) : ℂ) / 6 + a / 2 - κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A + 1, by omega⟩ +
        (2 * Complex.I * ω * ((L / N : ℝ) : ℂ) / 3 + 2 * κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A, by omega⟩ +
        (Complex.I * ω * ((L / N : ℝ) : ℂ) / 6 - a / 2 - κ / ((L / N : ℝ) : ℂ)) *
          U ⟨A - 1, by omega⟩ = 0 := by
  rw [galerkinWeakForm1D_eq_zero_iff_interior_sum a ω κ hL hN U]
  refine ⟨fun h A hA1 hAN ↦ ?_, fun h A hA1 hAN ↦ ?_⟩
  · rw [← interior_node_sum_eq_stencil a ω κ hL hN U hA1 hAN]
    exact h A hA1 hAN
  · rw [interior_node_sum_eq_stencil a ω κ hL hN U hA1 hAN]
    exact h A hA1 hAN

/-- Element Peclet number `α = a h / (2 κ)` (Eq. `alpha`). -/
def elemPeclet (a h κ : ℂ) : ℂ := a * h / (2 * κ)

/-- Definitional unfolding of `elemPeclet`. -/
theorem elemPeclet_def (a h κ : ℂ) : elemPeclet a h κ = a * h / (2 * κ) := rfl

/-- Element Womersley parameter `β = ω h^2 / (6 κ)` (Eq. `beta`). -/
def elemWomersley (ω h κ : ℂ) : ℂ := ω * h ^ 2 / (6 * κ)

/-- Definitional unfolding of `elemWomersley`. -/
theorem elemWomersley_def (ω h κ : ℂ) : elemWomersley ω h κ = ω * h ^ 2 / (6 * κ) := rfl

/-- Nondimensional discrete Galerkin stencil at node `A` (Eq. `A10`):
`(i β + α - 1) U_{A + 1} + (4 i β + 2) U_A + (i β - α - 1) U_{A - 1} = 0`. -/
def discreteStencil (α β : ℂ) (U : ℕ → ℂ) (A : ℕ) : Prop :=
  (Complex.I * β + α - 1) * U (A + 1) + (4 * Complex.I * β + 2) * U A +
    (Complex.I * β - α - 1) * U (A - 1) = 0

/-- Definitional unfolding of `discreteStencil`. -/
theorem discreteStencil_def (α β : ℂ) (U : ℕ → ℂ) (A : ℕ) :
    discreteStencil α β U A ↔
      (Complex.I * β + α - 1) * U (A + 1) + (4 * Complex.I * β + 2) * U A +
        (Complex.I * β - α - 1) * U (A - 1) = 0 := Iff.rfl

/-- Equivalence between Eq. `A9` and the nondimensional stencil Eq. `A10` when `h ≠ 0` and
`κ ≠ 0`. -/
theorem stencil_eq_zero_iff_discreteStencil {a ω κ h : ℂ} (hh : h ≠ 0) (hκ : κ ≠ 0)
    (U : ℕ → ℂ) (A : ℕ) :
    ((Complex.I * ω * h / 6 + a / 2 - κ / h) * U (A + 1) +
      (2 * Complex.I * ω * h / 3 + 2 * κ / h) * U A +
      (Complex.I * ω * h / 6 - a / 2 - κ / h) * U (A - 1) = 0) ↔
    discreteStencil (elemPeclet a h κ) (elemWomersley ω h κ) U A := by
  have hfac : h / κ ≠ 0 := div_ne_zero hh hκ
  have hmul : (h / κ) *
      ((Complex.I * ω * h / 6 + a / 2 - κ / h) * U (A + 1) +
        (2 * Complex.I * ω * h / 3 + 2 * κ / h) * U A +
        (Complex.I * ω * h / 6 - a / 2 - κ / h) * U (A - 1)) =
      (Complex.I * elemWomersley ω h κ + elemPeclet a h κ - 1) * U (A + 1) +
        (4 * Complex.I * elemWomersley ω h κ + 2) * U A +
        (Complex.I * elemWomersley ω h κ - elemPeclet a h κ - 1) * U (A - 1) := by
    rw [elemPeclet_def, elemWomersley_def]
    field_simp [hh, hκ]
    ring
  rw [discreteStencil_def, ← hmul, mul_eq_zero, or_iff_right hfac]

/-- Full equivalence between the Galerkin weak form (Eq. `1D-weak`) and the nondimensional
stencil (Eq. `A10`) at all interior nodes `1 ≤ A < N`. -/
theorem galerkinWeakForm1D_eq_zero_iff_discreteStencil {a ω κ : ℂ} (hκ : κ ≠ 0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (U : ℕ → ℂ) :
    (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      galerkinWeakForm1D a ω κ L N w (fun i ↦ U i.1) = 0) ↔
    ∀ (A : ℕ), 1 ≤ A → A < N →
      discreteStencil (elemPeclet a ((L / N : ℝ) : ℂ) κ)
        (elemWomersley ω ((L / N : ℝ) : ℂ) κ) U A := by
  have hh : ((L / N : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hL (Nat.cast_pos.mpr (by omega))).ne'
  rw [galerkinWeakForm1D_eq_zero_iff_stencil a ω κ hL hN]
  refine ⟨fun h A hA1 hAN ↦ ?_, fun h A hA1 hAN ↦ ?_⟩
  · exact (stencil_eq_zero_iff_discreteStencil hh hκ U A).mp (h A hA1 hAN)
  · exact (stencil_eq_zero_iff_discreteStencil hh hκ U A).mpr (h A hA1 hAN)

end WeakFormAndStencil

/-! ### Characteristic Quadratic and Closed-Form Solution -/

section CharacteristicAndSolution

/-- Characteristic quadratic polynomial of the discrete Galerkin stencil (Eq. `A12`). -/
def discreteCharPoly (α β ρ : ℂ) : ℂ :=
  (Complex.I * β + α - 1) * ρ ^ 2 + (4 * Complex.I * β + 2) * ρ +
    (Complex.I * β - α - 1)

/-- Definitional unfolding of `discreteCharPoly`. -/
theorem discreteCharPoly_def (α β ρ : ℂ) :
    discreteCharPoly α β ρ =
      (Complex.I * β + α - 1) * ρ ^ 2 + (4 * Complex.I * β + 2) * ρ +
        (Complex.I * β - α - 1) := rfl

/-- Reduced discriminant `Δ = α^2 - 3 β^2 + 6 i β` appearing in Eq. `rho12`. -/
def galerkinDisc (α β : ℂ) : ℂ := α ^ 2 - 3 * β ^ 2 + 6 * Complex.I * β

/-- Definitional unfolding of `galerkinDisc`. -/
theorem galerkinDisc_def (α β : ℂ) :
    galerkinDisc α β = α ^ 2 - 3 * β ^ 2 + 6 * Complex.I * β := rfl

/-- Plus-branch characteristic root `ρ₁` (Eq. `rho12`). -/
def galerkinRootPlus (α β : ℂ) : ℂ :=
  (1 + 2 * Complex.I * β + (galerkinDisc α β) ^ ((1 / 2 : ℂ))) / (1 - α - Complex.I * β)

/-- Definitional unfolding of `galerkinRootPlus`. -/
theorem galerkinRootPlus_def (α β : ℂ) :
    galerkinRootPlus α β =
      (1 + 2 * Complex.I * β + (galerkinDisc α β) ^ ((1 / 2 : ℂ))) / (1 - α - Complex.I * β) := rfl

/-- Minus-branch characteristic root `ρ₂` (Eq. `rho12`). -/
def galerkinRootMinus (α β : ℂ) : ℂ :=
  (1 + 2 * Complex.I * β - (galerkinDisc α β) ^ ((1 / 2 : ℂ))) / (1 - α - Complex.I * β)

/-- Definitional unfolding of `galerkinRootMinus`. -/
theorem galerkinRootMinus_def (α β : ℂ) :
    galerkinRootMinus α β =
      (1 + 2 * Complex.I * β - (galerkinDisc α β) ^ ((1 / 2 : ℂ))) / (1 - α - Complex.I * β) := rfl

private lemma galerkinDisc_sqrt_sq (α β : ℂ) :
    ((galerkinDisc α β) ^ ((1 / 2 : ℂ))) ^ 2 = α ^ 2 - 3 * β ^ 2 + 6 * Complex.I * β := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    Complex.cpow_nat_inv_pow (galerkinDisc α β) two_ne_zero, galerkinDisc_def]

/-- The plus-branch `galerkinRootPlus α β` is a root of `discreteCharPoly α β` whenever
`1 - α - i β ≠ 0`. -/
theorem discreteCharPoly_galerkinRootPlus {α β : ℂ} (hden : 1 - α - Complex.I * β ≠ 0) :
    discreteCharPoly α β (galerkinRootPlus α β) = 0 := by
  rw [discreteCharPoly_def, galerkinRootPlus_def]
  have hsq := galerkinDisc_sqrt_sq α β
  field_simp [hden]
  linear_combination (-(1 - α - Complex.I * β)) * hsq +
    (3 * β ^ 2 * (1 - α - Complex.I * β)) * Complex.I_sq

/-- The minus-branch `galerkinRootMinus α β` is a root of `discreteCharPoly α β` whenever
`1 - α - i β ≠ 0`. -/
theorem discreteCharPoly_galerkinRootMinus {α β : ℂ} (hden : 1 - α - Complex.I * β ≠ 0) :
    discreteCharPoly α β (galerkinRootMinus α β) = 0 := by
  rw [discreteCharPoly_def, galerkinRootMinus_def]
  have hsq := galerkinDisc_sqrt_sq α β
  field_simp [hden]
  linear_combination (-(1 - α - Complex.I * β)) * hsq +
    (3 * β ^ 2 * (1 - α - Complex.I * β)) * Complex.I_sq

/-- Vieta sum identity for the characteristic roots:
`ρ₁ + ρ₂ = (2 + 4 i β) / (1 - α - i β)`. -/
theorem galerkinRootPlus_add_galerkinRootMinus (α β : ℂ) :
    galerkinRootPlus α β + galerkinRootMinus α β =
      (2 + 4 * Complex.I * β) / (1 - α - Complex.I * β) := by
  rw [galerkinRootPlus_def, galerkinRootMinus_def, ← add_div]
  congr 1
  ring

/-- Vieta product identity for the characteristic roots:
`ρ₁ * ρ₂ = (1 + α - i β) / (1 - α - i β)` whenever `1 - α - i β ≠ 0`. -/
theorem galerkinRootPlus_mul_galerkinRootMinus {α β : ℂ} (hden : 1 - α - Complex.I * β ≠ 0) :
    galerkinRootPlus α β * galerkinRootMinus α β =
      (1 + α - Complex.I * β) / (1 - α - Complex.I * β) := by
  rw [galerkinRootPlus_def, galerkinRootMinus_def]
  have hsq := galerkinDisc_sqrt_sq α β
  field_simp [hden]
  linear_combination -hsq + 3 * β ^ 2 * Complex.I_sq

/-- Exponential ansatz (Eq. `A11`): if `ρ` is a root of `discreteCharPoly α β`, then
`U_A = c * ρ^A` satisfies `discreteStencil α β U A` for every `A ≥ 1`. -/
theorem discreteStencil_const_mul_pow {α β ρ : ℂ} (hroot : discreteCharPoly α β ρ = 0)
    (c : ℂ) {A : ℕ} (hA : 1 ≤ A) :
    discreteStencil α β (fun k ↦ c * ρ ^ k) A := by
  rw [discreteStencil_def]
  have hAeq : A = (A - 1) + 1 := (Nat.sub_add_cancel hA).symm
  have hA1 : A + 1 = (A - 1) + 2 := by omega
  rw [hA1]
  nth_rw 2 [hAeq]
  calc
    (Complex.I * β + α - 1) * (c * ρ ^ ((A - 1) + 2)) +
        (4 * Complex.I * β + 2) * (c * ρ ^ ((A - 1) + 1)) +
        (Complex.I * β - α - 1) * (c * ρ ^ (A - 1))
      = c * ρ ^ (A - 1) * discreteCharPoly α β ρ := by
        rw [discreteCharPoly_def, pow_add, pow_add, pow_one]
        ring
    _ = 0 := by rw [hroot, mul_zero]

/-- Superposition principle (Eq. `A13`): linear combinations of stencil solutions satisfy
`discreteStencil α β`. -/
theorem discreteStencil_linear_comb {α β : ℂ} {U₁ U₂ : ℕ → ℂ} {A : ℕ}
    (h1 : discreteStencil α β U₁ A) (h2 : discreteStencil α β U₂ A) (c₁ c₂ : ℂ) :
    discreteStencil α β (fun k ↦ c₁ * U₁ k + c₂ * U₂ k) A := by
  rw [discreteStencil_def] at h1 h2 ⊢
  linear_combination c₁ * h1 + c₂ * h2

/-- Closed-form Galerkin nodal solution `(ρ₁^A - ρ₂^A) / (ρ₁^N - ρ₂^N)` (Eq. `1d-gal`). -/
def galerkinNodalSol (α β : ℂ) (N A : ℕ) : ℂ :=
  (galerkinRootPlus α β ^ A - galerkinRootMinus α β ^ A) /
    (galerkinRootPlus α β ^ N - galerkinRootMinus α β ^ N)

/-- Definitional unfolding of `galerkinNodalSol`. -/
theorem galerkinNodalSol_def (α β : ℂ) (N A : ℕ) :
    galerkinNodalSol α β N A =
      (galerkinRootPlus α β ^ A - galerkinRootMinus α β ^ A) /
        (galerkinRootPlus α β ^ N - galerkinRootMinus α β ^ N) := rfl

/-- Left Dirichlet boundary value `galerkinNodalSol α β N 0 = 0`. -/
@[simp, grind =]
theorem galerkinNodalSol_zero (α β : ℂ) (N : ℕ) :
    galerkinNodalSol α β N 0 = 0 := by
  simp [galerkinNodalSol_def]

/-- Right Dirichlet boundary value `galerkinNodalSol α β N N = 1` when `ρ₁^N ≠ ρ₂^N`. -/
@[simp, grind =]
theorem galerkinNodalSol_self {α β : ℂ} {N : ℕ}
    (hρ : galerkinRootPlus α β ^ N ≠ galerkinRootMinus α β ^ N) :
    galerkinNodalSol α β N N = 1 := by
  rw [galerkinNodalSol_def, div_self (sub_ne_zero.mpr hρ)]

/-- `galerkinNodalSol α β N` satisfies Eq. `A10` at every `1 ≤ A` when `1 - α - i β ≠ 0`. -/
theorem discreteStencil_galerkinNodalSol {α β : ℂ} (hden : 1 - α - Complex.I * β ≠ 0)
    (N : ℕ) {A : ℕ} (hA : 1 ≤ A) :
    discreteStencil α β (galerkinNodalSol α β N) A := by
  let D := galerkinRootPlus α β ^ N - galerkinRootMinus α β ^ N
  have h1 := discreteStencil_const_mul_pow (discreteCharPoly_galerkinRootPlus hden) (1 / D) hA
  have h2 := discreteStencil_const_mul_pow (discreteCharPoly_galerkinRootMinus hden) (-(1 / D)) hA
  have hcomb := discreteStencil_linear_comb h1 h2 1 1
  have heq : (fun k ↦ 1 * (1 / D * galerkinRootPlus α β ^ k) +
      1 * (-(1 / D) * galerkinRootMinus α β ^ k)) = galerkinNodalSol α β N := by
    ext k
    rw [galerkinNodalSol_def]
    ring
  rwa [heq] at hcomb

/-- The closed-form nodal solution `galerkinNodalSol` satisfies the full 1D Galerkin weak form
(Eq. `1D-weak`) for every test vector vanishing at the endpoints. -/
theorem galerkinWeakForm1D_galerkinNodalSol {a ω κ : ℂ} (hκ : κ ≠ 0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hden : 1 - elemPeclet a ((L / N : ℝ) : ℂ) κ -
      Complex.I * elemWomersley ω ((L / N : ℝ) : ℂ) κ ≠ 0)
    (w : Fin (N + 1) → ℂ) (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) :
    galerkinWeakForm1D a ω κ L N w (fun i ↦
      galerkinNodalSol (elemPeclet a ((L / N : ℝ) : ℂ) κ)
        (elemWomersley ω ((L / N : ℝ) : ℂ) κ) N i.1) = 0 := by
  refine (galerkinWeakForm1D_eq_zero_iff_discreteStencil hκ hL hN _).mpr
    (fun A hA1 _ ↦ discreteStencil_galerkinNodalSol hden N hA1) w hw0 hwN

end CharacteristicAndSolution

end Papers.arxiv_2305_12038

end
