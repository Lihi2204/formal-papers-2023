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

public import Papers.arxiv_2305_12038.AugmentedSUPG1DDerivation
public import Papers.arxiv_2305_12038.AugmentedSUPG1DParams

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Augmented SUPG (ASU) Method in 1D: Nodal Exactness, Uniqueness, and Witness

This module formalizes nodal exactness, uniqueness, and a concrete unsteady non-vacuity witness
for the one-dimensional augmented SUPG (ASU) method from Section 2.8 of
Esmaily and Jia (`arXiv:2305.12038v4`), building on
`Papers.arxiv_2305_12038.AugmentedSUPG1DParams` and
`Papers.arxiv_2305_12038.AugmentedSUPG1DDerivation`.

## Main declarations

* Nodal exactness and uniqueness: `exactSol1D_eq_ratio_cexp_step`,
  `discreteStencil_asu_exactSol1D`, `discreteStencil_asu_unique`,
  `asu_nodal_exact_stencil_of_ne_zero`, `asu_nodal_exact_stencil`, `asu1DWeakForm_exactSol1D`,
  `asu1DWeakForm_unique_eq_exactSol1D`.
* Concrete non-vacuity witness: `asu_witness_unsteady`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`):
  * Section 2.8, –:
    `exactSol1D_eq_ratio_cexp_step`, `discreteStencil_asu_exactSol1D`,
    `discreteStencil_asu_unique`, `asu_nodal_exact_stencil_of_ne_zero`, `asu_nodal_exact_stencil`,
    `asu1DWeakForm_exactSol1D`, `asu1DWeakForm_unique_eq_exactSol1D`, `asu_witness_unsteady`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_12038

/-! ### 1. Nodal Exactness and Uniqueness of the 1D ASU Method -/

section NodalExactness

/-- Exact 1D solution evaluated at node `x_A = A (L / N)` equals the discrete exponential ratio
$(\exp(\alpha + \gamma)^A - \exp(\alpha - \gamma)^A) /
(\exp(\alpha + \gamma)^N - \exp(\alpha - \gamma)^N)$. -/
theorem exactSol1D_eq_ratio_cexp_step (a ω κ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A : ℕ) :
    exactSol1D a ω L κ (Real.uniformMeshNode 0 L N A) =
      (Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) +
          asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
            (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ A -
        Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) -
          asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
            (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ A) /
      (Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) +
          asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
            (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ N -
        Complex.exp (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) -
          asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
            (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) ^ N) := by
  have hA := asu_cexp_charRootPlus_node a ω κ hL hN A
  have hAm := asu_cexp_charRootMinus_node a ω κ hL hN A
  have hN1 := asu_cexp_charRootPlus_node a ω κ hL hN N
  have hN2 := asu_cexp_charRootMinus_node a ω κ hL hN N
  have hself : Real.uniformMeshNode 0 L N N / L = 1 := by
    rw [Real.uniformMeshNode_self 0 L (by omega), div_self hL.ne']
  rw [hself, Complex.ofReal_one, mul_one] at hN1 hN2
  rw [exactSol1D_def, hA, hAm, hN1, hN2]

/-- The exact 1D solution `exactSol1D a ω L κ` evaluated at mesh nodes satisfies the nondimensional
ASU stencil at every node `A ≥ 1` whenever `cosh γ + 2 cosh α ≠ 0`. -/
theorem discreteStencil_asu_exactSol1D (a ω κ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0)
    {A : ℕ} (hA : 1 ≤ A) :
    discreteStencil
      (asuAlphaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
        (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
      (asuBetaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
        (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
      (fun k ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k)) A := by
  set α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  set β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  set ρ₁ := Complex.exp (α + asuGamma α β)
  set ρ₂ := Complex.exp (α - asuGamma α β)
  set D := ρ₁ ^ N - ρ₂ ^ N
  have h1 := discreteStencil_const_mul_pow (discreteCharPoly_asu_exp_plus hden) (1 / D) hA
  have h2 := discreteStencil_const_mul_pow (discreteCharPoly_asu_exp_minus hden) (-(1 / D)) hA
  have hcomb := discreteStencil_linear_comb h1 h2 1 1
  have heq :
      (fun k ↦ 1 * (1 / D * ρ₁ ^ k) + 1 * (-(1 / D) * ρ₂ ^ k)) =
        fun k ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k) := by
    ext k
    rw [exactSol1D_eq_ratio_cexp_step a ω κ hL hN k]
    dsimp [D, ρ₁, ρ₂]
    ring
  rwa [heq] at hcomb

/-- Uniqueness for the nondimensional ASU stencil: if `U : ℕ → ℂ` satisfies the homogeneous
Dirichlet conditions `U 0 = 0` and `U N = 1` and the ASU stencil on `1 ≤ A < N`, then
`U A = exactSol1D a ω L κ (Real.uniformMeshNode 0 L N A)` for all `A ≤ N`. -/
theorem discreteStencil_asu_unique {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0)
    {U : ℕ → ℂ} (hU0 : U 0 = 0) (hUN : U N = 1)
    (hsten : ∀ A : ℕ, 1 ≤ A → A < N →
      discreteStencil
        (asuAlphaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
        (asuBetaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) U A) :
    ∀ A : ℕ, A ≤ N → U A = exactSol1D a ω L κ (Real.uniformMeshNode 0 L N A) := by
  set α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  set β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
  set ρ₁ := Complex.exp (α + asuGamma α β)
  set ρ₂ := Complex.exp (α - asuGamma α β)
  set e : ℕ → ℂ := fun k ↦ U k - exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k)
  have hpow_ne : ρ₁ ^ N - ρ₂ ^ N ≠ 0 := by
    have hN1 := asu_cexp_charRootPlus_node a ω κ hL hN N
    have hN2 := asu_cexp_charRootMinus_node a ω κ hL hN N
    have hself : Real.uniformMeshNode 0 L N N / L = 1 := by
      rw [Real.uniformMeshNode_self 0 L (by omega), div_self hL.ne']
    rw [hself, Complex.ofReal_one, mul_one] at hN1 hN2
    rw [← hN1, ← hN2]
    exact cexp_charRootPlus_sub_cexp_charRootMinus_ne_zero hL hκ h
  have hρ_ne : ρ₂ - ρ₁ ≠ 0 := by
    intro h0
    have heq : ρ₁ = ρ₂ := sub_eq_zero.mp h0 |>.symm
    apply hpow_ne
    rw [heq, sub_self]
  have he0 : e 0 = 0 := by
    dsimp [e]
    rw [hU0, Real.uniformMeshNode_zero, exactSol1D_zero, sub_self]
  have heN : e N = 0 := by
    dsimp [e]
    rw [hUN, Real.uniformMeshNode_self 0 L (by omega), exactSol1D_L hL hκ h, sub_self]
  have he_sten : ∀ A : ℕ, 1 ≤ A → A < N →
      discreteStencil (asuAlphaHat α β) (asuBetaHat α β) e A := by
    intro A hA1 hAN
    have h1 := hsten A hA1 hAN
    have h2 := discreteStencil_asu_exactSol1D a ω κ hL hN hden hA1
    have hcomb := discreteStencil_linear_comb h1 h2 1 (-1)
    have hfun : (fun k ↦ 1 * U k + (-1) * exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k)) =
        e := by
      ext k; dsimp [e]; ring
    rwa [hfun] at hcomb
  let c : ℂ := e 1 / (ρ₂ - ρ₁)
  let f : ℕ → ℂ := fun k ↦ c * (ρ₂ ^ k - ρ₁ ^ k)
  have hf0 : f 0 = e 0 := by
    dsimp [f]; rw [pow_zero, pow_zero, sub_self, mul_zero, he0]
  have hf1 : f 1 = e 1 := by
    dsimp [f, c]; rw [pow_one, pow_one, div_mul_cancel₀ _ hρ_ne]
  have hf_sten : ∀ A : ℕ, 1 ≤ A →
      discreteStencil (asuAlphaHat α β) (asuBetaHat α β) f A := by
    intro A hA
    have h1 := discreteStencil_const_mul_pow (discreteCharPoly_asu_exp_minus hden) c hA
    have h2 := discreteStencil_const_mul_pow (discreteCharPoly_asu_exp_plus hden) (-c) hA
    have hcomb := discreteStencil_linear_comb h1 h2 1 1
    have hfun : (fun k ↦ 1 * (c * ρ₂ ^ k) + 1 * (-c * ρ₁ ^ k)) = f := by
      ext k; dsimp [f]; ring
    rwa [hfun] at hcomb
  have hc2_ne : Complex.I * asuBetaHat α β + asuAlphaHat α β - 1 ≠ 0 := by
    have hden' : 1 - asuAlphaHat α β - Complex.I * asuBetaHat α β ≠ 0 := by
      rw [asu_stencil_den_eq hden]
      exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hden
    intro h0
    apply hden'
    linear_combination -h0
  have he_eq_f : ∀ k : ℕ, k ≤ N → e k = f k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkN
      rcases lt_trichotomy k 1 with hk0 | rfl | hk1
      · have hk_zero : k = 0 := by omega
        rw [hk_zero, hf0]
      · exact hf1.symm
      · have hA1 : 1 ≤ k - 1 := by omega
        have hAN : k - 1 < N := by omega
        have hrec_e := he_sten (k - 1) hA1 hAN
        have hrec_f := hf_sten (k - 1) hA1
        rw [discreteStencil_def, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hrec_e hrec_f
        have hih1 : e (k - 1) = f (k - 1) := ih (k - 1) (by omega) (by omega)
        have hih2 : e (k - 1 - 1) = f (k - 1 - 1) := ih (k - 1 - 1) (by omega) (by omega)
        have hdiff : (Complex.I * asuBetaHat α β + asuAlphaHat α β - 1) * (e k - f k) = 0 := by
          linear_combination hrec_e - hrec_f -
            (4 * Complex.I * asuBetaHat α β + 2) * (hih1) -
            (Complex.I * asuBetaHat α β - asuAlphaHat α β - 1) * (hih2)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc2_ne)
  have hfN : f N = 0 := by rw [← he_eq_f N le_rfl, heN]
  have hc0 : c = 0 := by
    dsimp [f] at hfN
    have hneg : ρ₂ ^ N - ρ₁ ^ N ≠ 0 := by
      intro h0; apply hpow_ne; linear_combination -h0
    exact (mul_eq_zero.mp hfN).resolve_right hneg
  intro A hAN
  have heA : e A = 0 := by
    rw [he_eq_f A hAN]
    dsimp [f]
    rw [hc0, zero_mul]
  exact sub_eq_zero.mp heA

private lemma fin_ext_of_nat_unique {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0)
    {U : Fin (N + 1) → ℂ} (hU0 : U 0 = 0) (hUN : U (Fin.last N) = 1)
    (hsten : ∀ A : ℕ, 1 ≤ A → A < N →
      discreteStencil
        (asuAlphaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
        (asuBetaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
        (fun k ↦ if hk : k < N + 1 then U ⟨k, hk⟩ else 0) A) :
    U = fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1) := by
  let U_nat : ℕ → ℂ := fun k ↦ if hk : k < N + 1 then U ⟨k, hk⟩ else 0
  have hU_nat_0 : U_nat 0 = 0 := by simp only [U_nat, Nat.zero_lt_succ, dite_true]; exact hU0
  have hU_nat_N : U_nat N = 1 := by simp only [U_nat, Nat.lt_succ_self, dite_true]; exact hUN
  have huniq := discreteStencil_asu_unique hL hκ h hN hden hU_nat_0 hU_nat_N hsten
  ext i
  simpa only [U_nat, i.isLt, dite_true] using huniq i.1 (Nat.lt_succ_iff.mp i.isLt)

/-- General nondimensional 1D ASU nodal exactness and uniqueness under explicit non-singularity
`cosh (asuGamma α β) + 2 cosh α ≠ 0`. -/
theorem asu_nodal_exact_stencil_of_ne_zero {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0) :
    let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let U_exact : Fin (N + 1) → ℂ := fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)
    U_exact 0 = 0 ∧ U_exact (Fin.last N) = 1 ∧
      (∀ A : ℕ, 1 ≤ A → A < N →
        discreteStencil (asuAlphaHat α β) (asuBetaHat α β)
          (fun k ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k)) A) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ A : ℕ, 1 ≤ A → A < N →
          discreteStencil (asuAlphaHat α β) (asuBetaHat α β)
            (fun k ↦ if hk : k < N + 1 then U ⟨k, hk⟩ else 0) A) →
        U = U_exact) := by
  dsimp only
  refine ⟨by simp [Real.uniformMeshNode_zero], ?_,
    fun A hA1 _ ↦ discreteStencil_asu_exactSol1D a ω κ hL hN hden hA1,
    fun U hU0 hUN hsten ↦ fin_ext_of_nat_unique hL hκ h hN hden hU0 hUN hsten⟩
  rw [Fin.val_last, Real.uniformMeshNode_self 0 L (by omega), exactSol1D_L hL hκ h]

/-- Unconditional nondimensional 1D ASU nodal exactness and uniqueness for all parameters with
$| \beta | < \pi^2 / 3$ where $\beta = \omega (L / N)^2 / (6 \kappa)$. -/
theorem asu_nodal_exact_stencil {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : a ≠ 0 ∨ ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hβ : |ω * (L / N) ^ 2 / (6 * κ)| < Real.pi ^ 2 / 3) :
    let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let U_exact : Fin (N + 1) → ℂ := fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)
    U_exact 0 = 0 ∧ U_exact (Fin.last N) = 1 ∧
      (∀ A : ℕ, 1 ≤ A → A < N →
        discreteStencil (asuAlphaHat α β) (asuBetaHat α β)
          (fun k ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N k)) A) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ A : ℕ, 1 ≤ A → A < N →
          discreteStencil (asuAlphaHat α β) (asuBetaHat α β)
            (fun k ↦ if hk : k < N + 1 then U ⟨k, hk⟩ else 0) A) →
        U = U_exact) := by
  have hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0 := by
    rw [show elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) =
        ((a * (L / N) / (2 * κ) : ℝ) : ℂ) by rw [elemPeclet_def]; push_cast; rfl,
      show elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) =
        ((ω * (L / N) ^ 2 / (6 * κ) : ℝ) : ℂ) by rw [elemWomersley_def]; push_cast; rfl]
    exact cosh_asuGamma_add_two_cosh_ne_zero _ hβ
  exact asu_nodal_exact_stencil_of_ne_zero hL hκ h hN hden

private lemma asu_weakForm_iff_stencil_aux {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (ha : a ≠ 0) (hω : ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0)
    (U : ℕ → ℂ) :
    (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      asu1DWeakForm a
        (asuOmegaExact (ω : ℂ) (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
        (asuKappaTerm (asuOmegaExact (ω : ℂ) (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) (κ : ℂ)
          (asuTauDiff (κ : ℂ) ((L / N : ℝ) : ℂ)))
        κ (asuTauExactReal a (L / N) κ) L N w (fun i ↦ U i.1) = 0) ↔
    (∀ A : ℕ, 1 ≤ A → A < N →
      discreteStencil
        (asuAlphaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)))
        (asuBetaHat (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
          (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) U A) := by
  set h := L / N
  set α := elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ)
  set β := elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ)
  set ωHat := asuOmegaExact (ω : ℂ) α β
  set κASU := asuKappaTerm ωHat (κ : ℂ) (asuTauDiff (κ : ℂ) (h : ℂ))
  set τExact := asuTauExactReal a h κ
  have hh_pos : 0 < h := div_pos hL (Nat.cast_pos.mpr (by omega))
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
  have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hαr : a * h / (2 * κ) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha hh_pos.ne') (mul_ne_zero two_ne_zero hκ.ne')
  have hα_eq : α = ((a * h / (2 * κ) : ℝ) : ℂ) := by
    dsimp [α]; rw [elemPeclet_def]; push_cast; rfl
  have hsinh : Complex.sinh α ≠ 0 := by
    rw [hα_eq, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hαr)
  have hαHat_ne : asuAlphaHat α β ≠ 0 := by
    rw [hα_eq] at hden ⊢; exact asuAlphaHat_ofReal_ne_zero hαr β hden
  have hκHat_eq :
      (κ : ℂ) + ((τExact * a ^ 2 : ℝ) : ℂ) + κASU = asuKappaExact (κ : ℂ) α β := by
    rw [asuKappaExact_eq_add_tauExact_add_kappaTerm ha_c hω_c hh_c hκ_c hsinh hden]
    dsimp [τExact, ωHat, κASU, α, β]; push_cast; rw [ofReal_asuTauExactReal]; ring
  have hκHat_ne : asuKappaExact (κ : ℂ) α β ≠ 0 := by
    rw [asuKappaExact_def]
    exact div_ne_zero (mul_ne_zero hκ_c (by rw [hα_eq]; exact Complex.ofReal_ne_zero.mpr hαr))
      hαHat_ne
  have hweak : ∀ w, asu1DWeakForm a ωHat κASU κ τExact L N w (fun i ↦ U i.1) =
      galerkinWeakForm1D (a : ℂ) ωHat (asuKappaExact (κ : ℂ) α β) L N w
        (fun i ↦ U i.1) := fun w ↦ by
    rw [asu1DWeakForm_eq_galerkinWeakForm1D, hκHat_eq]
  simp_rw [hweak]
  rw [galerkinWeakForm1D_eq_zero_iff_discreteStencil hκHat_ne hL hN U,
    elemPeclet_asuKappaExact ha_c hh_c hκ_c hαHat_ne,
    elemWomersley_asuOmegaExact_asuKappaExact ha_c hω_c hh_c hκ_c hsinh hden]

/-- Exact nodal satisfaction of the 1D ASU weak form by `exactSol1D` when `a ≠ 0`, `ω ≠ 0`,
and `cosh γ + 2 cosh α ≠ 0`. -/
theorem asu1DWeakForm_exactSol1D {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) (ha : a ≠ 0)
    (hω : ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0)
    (w : Fin (N + 1) → ℂ) (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) :
    let α := elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)
    let ωHat := asuOmegaExact (ω : ℂ) α β
    asu1DWeakForm a ωHat (asuKappaTerm ωHat (κ : ℂ) (asuTauDiff (κ : ℂ) ((L / N : ℝ) : ℂ)))
      κ (asuTauExactReal a (L / N) κ) L N w
      (fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)) = 0 :=
  (asu_weakForm_iff_stencil_aux hL hκ ha hω hN hden _).mpr
    (fun _ hA1 _ ↦ discreteStencil_asu_exactSol1D a ω κ hL hN hden hA1) w hw0 hwN

/-- Existence, uniqueness, and exact nodal agreement of the 1D ASU weak-form solution under
`0 < L`, `0 < κ`, `a ≠ 0`, `ω ≠ 0`, `N ≥ 1`, and $| \beta | < \pi^2 / 3$. -/
theorem asu1DWeakForm_unique_eq_exactSol1D {a ω L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (ha : a ≠ 0) (hω : ω ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hβ : |ω * (L / N) ^ 2 / (6 * κ)| < Real.pi ^ 2 / 3) :
    let h := L / N
    let α := elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ)
    let ωHat := asuOmegaExact (ω : ℂ) α β
    let κASU := asuKappaTerm ωHat (κ : ℂ) (asuTauDiff (κ : ℂ) (h : ℂ))
    let τExact := asuTauExactReal a h κ
    let U_exact : Fin (N + 1) → ℂ := fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)
    U_exact 0 = 0 ∧ U_exact (Fin.last N) = 1 ∧
      (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        asu1DWeakForm a ωHat κASU κ τExact L N w U_exact = 0) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          asu1DWeakForm a ωHat κASU κ τExact L N w U = 0) →
        U = U_exact) := by
  dsimp only
  have hden : Complex.cosh (asuGamma (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))
      (elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ))) +
      2 * Complex.cosh (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ)) ≠ 0 := by
    rw [show elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) =
        ((a * (L / N) / (2 * κ) : ℝ) : ℂ) by rw [elemPeclet_def]; push_cast; rfl,
      show elemWomersley (ω : ℂ) ((L / N : ℝ) : ℂ) (κ : ℂ) =
        ((ω * (L / N) ^ 2 / (6 * κ) : ℝ) : ℂ) by rw [elemWomersley_def]; push_cast; rfl]
    exact cosh_asuGamma_add_two_cosh_ne_zero _ hβ
  refine ⟨by simp [Real.uniformMeshNode_zero], ?_,
    asu1DWeakForm_exactSol1D hL hκ ha hω hN hden, ?_⟩
  · rw [Fin.val_last, Real.uniformMeshNode_self 0 L (by omega), exactSol1D_L hL hκ (Or.inl ha)]
  · intro U hU0 hUN hUweak
    refine fin_ext_of_nat_unique hL hκ (Or.inl ha) hN hden hU0 hUN ?_
    refine (asu_weakForm_iff_stencil_aux hL hκ ha hω hN hden _).mp fun w hw0 hwN ↦ ?_
    have heq : (fun i : Fin (N + 1) ↦ if hk : i.1 < N + 1 then U ⟨i.1, hk⟩ else 0) = U := by
      ext i
      split_ifs with hlt
      · rfl
      · exact absurd i.isLt hlt
    rw [heq]
    exact hUweak w hw0 hwN

end NodalExactness

/-! ### 2. Concrete Unsteady Non-Vacuity Witness -/

section Witness

/-- Concrete unsteady non-vacuity witness for 1D ASU at `a = 2, ω = 1, κ = 1, L = 2, N = 2`
(`h = 1, α = 1, β = 1 / 6`): verifies $| \beta | < \pi^2 / 3$, denominator non-singularity,
unique solvability of the 1D ASU weak form, and exact nodal agreement at $x_1 = 1$. -/
theorem asu_witness_unsteady :
    let a : ℝ := 2
    let ω : ℝ := 1
    let κ : ℝ := 1
    let L : ℝ := 2
    let N : ℕ := 2
    let h := L / N
    let α := elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ)
    let β := elemWomersley (ω : ℂ) (h : ℂ) (κ : ℂ)
    let ωHat := asuOmegaExact (ω : ℂ) α β
    let κASU := asuKappaTerm ωHat (κ : ℂ) (asuTauDiff (κ : ℂ) (h : ℂ))
    let τExact := asuTauExactReal a h κ
    let U_exact : Fin (N + 1) → ℂ := fun i ↦ exactSol1D a ω L κ (Real.uniformMeshNode 0 L N i.1)
    α = 1 ∧ β = (1 / 6 : ℂ) ∧ |(1 / 6 : ℝ)| < Real.pi ^ 2 / 3 ∧
      Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0 ∧
      asuKappaExact (κ : ℂ) α β ≠ 0 ∧
      U_exact 0 = 0 ∧ U_exact (Fin.last N) = 1 ∧
      Real.uniformMeshNode 0 L N 1 = 1 ∧
      U_exact ⟨1, by omega⟩ = exactSol1D a ω L κ 1 ∧
      exactSol1D a ω L κ 1 ≠ 0 ∧
      (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        asu1DWeakForm a ωHat κASU κ τExact L N w U_exact = 0) ∧
      (∀ U : Fin (N + 1) → ℂ, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          asu1DWeakForm a ωHat κASU κ τExact L N w U = 0) →
        U = U_exact) := by
  dsimp only
  have hα : elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) = 1 := by
    rw [elemPeclet_def]; norm_num
  have hβ : elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ) =
      (1 / 6 : ℂ) := by
    rw [elemWomersley_def]; norm_num
  have hβ_lt : |(1 / 6 : ℝ)| < Real.pi ^ 2 / 3 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    rw [abs_of_pos (by norm_num)]; linarith
  have hβ_bound : |(1 : ℝ) * (2 / (2 : ℕ)) ^ 2 / (6 * 1)| < Real.pi ^ 2 / 3 := by
    simpa [show (1 : ℝ) * (2 / ((2 : ℕ) : ℝ)) ^ 2 / (6 * 1) = 1 / 6 by norm_num] using hβ_lt
  have hden :
      Complex.cosh (asuGamma
          (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
          (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))) +
        2 * Complex.cosh
          (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ)) ≠ 0 := by
    rw [hα, hβ]; simpa using cosh_asuGamma_add_two_cosh_ne_zero 1 hβ_lt
  have hκ_ne :
      asuKappaExact ((1 : ℝ) : ℂ)
          (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
          (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ)) ≠ 0 := by
    have hden' : Complex.cosh (asuGamma (1 : ℂ) (1 / 6 : ℂ)) + 2 * Complex.cosh (1 : ℂ) ≠ 0 := by
      have hp := hden; rw [hα, hβ] at hp; exact hp
    rw [asuKappaExact_def, hα, hβ]
    exact div_ne_zero (by norm_num) (by
      simpa using asuAlphaHat_ofReal_ne_zero one_ne_zero (1 / 6 : ℂ) (by simpa using hden'))
  obtain ⟨hU0, hUN, hU_weak, hU_uniq⟩ :=
    asu1DWeakForm_unique_eq_exactSol1D (a := 2) (ω := 1) (L := 2) (κ := 1) (N := 2)
      (by norm_num) zero_lt_one (by norm_num) one_ne_zero (by omega) hβ_bound
  have hx1 : Real.uniformMeshNode 0 2 2 1 = 1 := by rw [uniformMeshNode_zero_left]; norm_num
  have hU1_ne : exactSol1D 2 1 2 1 1 ≠ 0 := by
    have hsten := discreteStencil_asu_exactSol1D 2 1 1 (L := 2) (N := 2) (by norm_num) (by omega)
      hden (A := 1) le_rfl
    rw [discreteStencil_def, Real.uniformMeshNode_zero, exactSol1D_zero, hx1,
      show (1 + 1 : ℕ) = 2 by rfl, Real.uniformMeshNode_self 0 2 (by omega),
      exactSol1D_L (by norm_num) zero_lt_one (Or.inl (by norm_num))] at hsten
    have hne : 1 - asuAlphaHat
        (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
        (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ)) -
      Complex.I * asuBetaHat
        (elemPeclet ((2 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ))
        (elemWomersley ((1 : ℝ) : ℂ) (((2 : ℝ) / (2 : ℕ) : ℝ) : ℂ) ((1 : ℝ) : ℂ)) ≠ 0 := by
      rw [asu_stencil_den_eq hden]
      exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hden
    intro h0
    rw [h0, mul_zero, mul_zero, add_zero, add_zero, mul_one] at hsten
    exact hne (by linear_combination -hsten)
  exact ⟨hα, hβ, hβ_lt, hden, hκ_ne, hU0, hUN, hx1, by simp [hx1], hU1_ne, hU_weak, hU_uniq⟩

end Witness

end Papers.arxiv_2305_12038

end
