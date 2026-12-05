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

public import Papers.arxiv_2305_12038.Multiscale1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Table 1 Method Comparison, Observation 3 Asymptotics, Erratum, and Witness

Formalization of Section 2.9 (`arXiv:2305.12038v1`,  and Table 1
) on `[0, L]` (`L > 0`, `N ≥ 1` uniform `P₁` elements): Table 1
effective-parameter reductions for SUPG, VMS/GLS, and ASU, Observation 3 small-`ωτ` asymptotics,
Table 1 `κ̂` discrepancy counterexamples, and concrete non-vacuity witness.

## Main declarations

* Table 1 comparison, Observation 3 asymptotics, erratum & witness: `table1KappaASU`,
  `table1KappaASU_eq_kappaASUMD_oneD`, `table1PrintedASUKappa`, `table1ASUWeakForm1D`,
  `table1_supg_reduction`, `table1_vms_gls_reduction`, `table1_asu_reduction`,
  `table1_asu_kappa_printed_discrepancy`, `table1_asu_weakForm_printed_discrepancy`,
  `supgWeakForm1D_div_one_sub`, `vmsWeakForm1D_div_one_sub_two`, `supg_freq_ratio_isBigO`,
  `vms_gls_freq_ratio_isBigO`, `asu_freq_ratio_isBigO`, `omegaHat_div_omega_isBigO`,
  `vms_gls_diffusivity_matches_asu_isBigO`, `supg_diffusivity_firstOrder_isBigO`,
  `supg_diffusivity_not_matches_asu_isBigO`, `stabilized1D_witness`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`): Section 2.9
  (, Table 1 ).

## Formalization Notes

* Table 1 (`main.tex` line 435) prints the ASU effective diffusivity
  as $\kappa + 2i\hat{\omega}\tau_{\mathrm{diff}} + a^2\tau$, omitting the factor $\kappa$ on
  $2i\hat{\omega}\tau_{\mathrm{diff}}$ present in Eqs. `kappah`, `kasu`, and `1D-ASU`; disproved at
  $\kappa = 2, a = 0, \omega = 1, h = 1$ in `table1_asu_kappa_printed_discrepancy` and
  `table1_asu_weakForm_printed_discrepancy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### Table 1 Effective Parameters, Observation 3 Asymptotics, Erratum, and Witness -/

section Table1AndAsymptotics

/-- 1D ASU diffusivity augmentation `κ_ASU = 2 i ω̂ τ_diff κ` (Eqs. `kappah`, `kasu`). -/
def table1KappaASU (ω κ τ h : ℝ) : ℂ :=
  2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ h : ℝ) : ℂ) * (κ : ℂ)

/-- Definitional unfolding of `table1KappaASU`. -/
theorem table1KappaASU_def (ω κ τ h : ℝ) :
    table1KappaASU ω κ τ h =
      2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ h : ℝ) : ℂ) * (κ : ℂ) := rfl

/-- Exact 1D agreement between `table1KappaASU` and `kappaASUMD` from `MultiDim` when `0 < κ` and `0
< h`. -/
theorem table1KappaASU_eq_kappaASUMD_oneD (ω : ℝ) {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h) (τ : ℝ) :
    table1KappaASU ω κ τ h = kappaASUMD (metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦
      2 / h))) (omegaHat ω τ) := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := metricTensor (Matrix.of (fun (_ _ : Fin 1) ↦ 2 / h))
  have hGG : 0 < frobeniusInner G G := by
    dsimp [G]; rw [metricTensor_oneD, frobeniusInner_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply];
      positivity
  rw [kappaASUMD_eq_of_tauDiffInvSqMD hκ hGG, show tauDiffInvSqMD κ G = (12 * κ / h ^ 2) ^ 2 from
    tauDiffInvSqMD_oneD κ h, Real.sqrt_sq (by positivity), table1KappaASU_def, tauDiffInv1D_def,
      one_div, Complex.ofReal_inv]

/-- Printed Table 1 ASU diffusivity `κ + 2 i ω̂ τ_diff + a² τ` (line 435), omitting the factor `κ`.
-/
def table1PrintedASUKappa (a ω κ τ h : ℝ) : ℂ :=
  (κ : ℂ) + 2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ h : ℝ) : ℂ) + (a : ℂ) ^ 2 * (τ : ℂ)

/-- Definitional unfolding of `table1PrintedASUKappa`. -/
theorem table1PrintedASUKappa_def (a ω κ τ h : ℝ) :
    table1PrintedASUKappa a ω κ τ h =
      (κ : ℂ) + 2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ h : ℝ) : ℂ) +
        (a : ℂ) ^ 2 * (τ : ℂ) := rfl

/-- 1D ASU weak form directly matching Eq. `1D-ASU` (line 395). -/
def table1ASUWeakForm1D (a ω κ τ : ℝ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D (a : ℂ) (omegaHat ω τ) (κ : ℂ) L N w U +
    (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) * ((a : ℂ) * p1Deriv L N U x)) +
    inner1D L (p1Deriv L N w) (fun x ↦ table1KappaASU ω κ τ (L / N) * p1Deriv L N U x)

/-- Definitional unfolding of `table1ASUWeakForm1D`. -/
theorem table1ASUWeakForm1D_def (a ω κ τ : ℝ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    table1ASUWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D (a : ℂ) (omegaHat ω τ) (κ : ℂ) L N w U +
        (∑ k ∈ Finset.range N,
          ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) * ((a : ℂ) * p1Deriv L N U x)) +
        inner1D L (p1Deriv L N w) (fun x ↦ table1KappaASU ω κ τ (L / N) * p1Deriv L N U x) := rfl

/-- Table 1 SUPG parameter reduction: `ω̂ = ω`, `â = (1 - i ω τ) a`, `κ̂ = κ + a² τ`. -/
theorem table1_supg_reduction (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) (U : Fin (N + 1) → ℂ) :
    supgWeakForm1D a ω κ τ L N w U = galerkinWeakForm1D ((1 - Complex.I * ω * τ) * a) ω (κ +
      a ^ 2 * τ) L N w U := by
  rw [supgWeakForm1D_eq_galerkinWeakForm1D a ω κ τ hL hN hw0 hwN U]; congr 1 <;> ring

/-- Table 1 VMS/GLS parameter reduction: `ω̂ = (1 - i ω τ) ω`, `â = (1 - 2 i ω τ) a`, `κ̂ = κ + a²
τ`. -/
theorem table1_vms_gls_reduction (a ω τ : ℝ) (κ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) (U : Fin (N + 1) → ℂ) :
    vmsWeakForm1D (a : ℂ) (ω : ℂ) κ (τ : ℂ) L N w U =
        galerkinWeakForm1D ((1 - 2 * Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ))
          ((1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (ω : ℂ)) (κ + (a : ℂ) ^ 2 * (τ : ℂ)) L N w U ∧
      glsWeakForm1D (a : ℂ) (ω : ℂ) κ (τ : ℂ) L N w U =
        galerkinWeakForm1D ((1 - 2 * Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ))
          ((1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (ω : ℂ)) (κ + (a : ℂ) ^ 2 * (τ : ℂ)) L N w U := by
  have hv : vmsWeakForm1D (a : ℂ) (ω : ℂ) κ (τ : ℂ) L N w U =
      galerkinWeakForm1D ((1 - 2 * Complex.I * (ω : ℂ) * (τ : ℂ)) * (a : ℂ))
        ((1 - Complex.I * (ω : ℂ) * (τ : ℂ)) * (ω : ℂ)) (κ + (a : ℂ) ^ 2 * (τ : ℂ)) L N w U := by
    rw [vmsWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN U]; congr 1; ring
  exact ⟨hv, by rw [glsWeakForm1D_eq_vmsWeakForm1D a ω τ κ hL hN w U]; exact hv⟩

/-- Table 1 1D ASU parameter reduction (Eqs. `1D-ASU`, `kappah`, `kasu`). -/
theorem table1_asu_reduction (a ω κ τ : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (w U : Fin (N + 1) → ℂ) :
    table1ASUWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D (a : ℂ) (omegaHat ω τ)
        ((κ : ℂ) + 2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ (L / N) : ℝ) : ℂ) * (κ : ℂ) +
          (a : ℂ) ^ 2 * (τ : ℂ)) L N w U := by
  have hi : ∀ k < N, IntervalIntegrable
      (fun x ↦ ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) * ((a : ℂ) * p1Deriv L N U x)) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun _ hk ↦ by
    simpa using intervalIntegrable_p1_bilin_cell 0 ((τ : ℂ) * (a : ℂ)) 0 (a : ℂ) hL hN w U hk
  have hsupg_eq : ∑ k ∈ Finset.range N,
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        ((τ : ℂ) * (a : ℂ) * p1Deriv L N w x) * ((a : ℂ) * p1Deriv L N U x) =
      inner1D L (p1Deriv L N w) (fun x ↦ ((a : ℂ) ^ 2 * (τ : ℂ)) * p1Deriv L N U x) := by
    rw [← sum_intervalIntegral_uniformMesh_cells hN hi, inner1D_def]; congr 1; ext x; ring
  have ⟨_, hdiff1⟩ :=
    add_inner1D_conv_and_diff (a : ℂ) 0 (κ : ℂ) (table1KappaASU ω κ τ (L / N)) hL hN w U
  have ⟨_, hdiff2⟩ := add_inner1D_conv_and_diff (a : ℂ) 0
    ((κ : ℂ) + table1KappaASU ω κ τ (L / N)) ((a : ℂ) ^ 2 * (τ : ℂ)) hL hN w U
  rw [table1ASUWeakForm1D_def, hsupg_eq, galerkinWeakForm1D_def, galerkinWeakForm1D_def,
    show (κ : ℂ) + 2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ (L / N) : ℝ) : ℂ) * (κ : ℂ) +
      (a : ℂ) ^ 2 * (τ : ℂ) = (κ : ℂ) + table1KappaASU ω κ τ (L / N) + (a : ℂ) ^ 2 * (τ : ℂ) by
      rw [table1KappaASU_def], ← hdiff2, ← hdiff1]; ring

/-- Table 1 ASU diffusivity discrepancy (Erratum 1, line 435) at `κ = 2`, `a = 0`, `ω = 1`, `h = 1`.
-/
theorem table1_asu_kappa_printed_discrepancy :
    let a : ℝ := 0; let ω : ℝ := 1; let κ : ℝ := 2; let h : ℝ := 1; let τ : ℝ := tauApprox1D a κ h
    (κ : ℂ) + 2 * Complex.I * omegaHat ω τ * ((1 / tauDiffInv1D κ h : ℝ) : ℂ) * (κ : ℂ) +
        (a : ℂ) ^ 2 * (τ : ℂ) ≠ table1PrintedASUKappa a ω κ τ h := by
  dsimp only; rw [table1PrintedASUKappa_def, tauDiffInv1D_def, omegaHat_def]; intro heq
  rw [show ((1 / (12 * 2 / 1 ^ 2 : ℝ) : ℝ) : ℂ) = (1 / 24 : ℂ) by norm_num, one_mul] at heq;
    push_cast at heq
  have hprod : ((1 / 12 : ℂ) * Complex.I) * Complex.exp (Complex.I * (tauApprox1D 0 2 1 : ℂ)) =
    0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hprod with h0 | hexp0
  · have him := congrArg Complex.im h0; norm_num at him
  · exact Complex.exp_ne_zero _ hexp0

/-- Weak-form manifestation of the Table 1 ASU diffusivity discrepancy on `[0, 2]` with `N = 2`. -/
theorem table1_asu_weakForm_printed_discrepancy :
    let a : ℝ := 0; let ω : ℝ := 1; let κ : ℝ := 2; let L : ℝ := 2; let N : ℕ := 2
    let τ : ℝ := tauApprox1D a κ (L / N); let w : Fin (N + 1) → ℂ := Pi.single ⟨1, by omega⟩ 1
    w 0 = 0 ∧ w (Fin.last N) = 0 ∧ table1ASUWeakForm1D a ω κ τ L N w w ≠
      galerkinWeakForm1D (a : ℂ) (omegaHat ω τ) (table1PrintedASUKappa a ω κ τ (L / N)) L N w w :=
        by
  dsimp only; let w₁ : Fin 3 → ℂ := Pi.single (1 : Fin 3) (1 : ℂ)
  refine ⟨by simp, by simp, ?_⟩
  have hL : (0 : ℝ) < 2 := by norm_num
  have hN : 1 ≤ 2 := by omega
  change table1ASUWeakForm1D 0 1 2 (tauApprox1D 0 2 (2 / (2 : ℕ))) 2 2 w₁ w₁ ≠
    galerkinWeakForm1D ((0 : ℝ) : ℂ) (omegaHat 1 (tauApprox1D 0 2 (2 / (2 : ℕ))))
      (table1PrintedASUKappa 0 1 2 (tauApprox1D 0 2 (2 / (2 : ℕ))) (2 / (2 : ℕ))) 2 2 w₁ w₁
  rw [table1_asu_reduction 0 1 2 (tauApprox1D 0 2 (2 / (2 : ℕ))) hL hN]
  set τ : ℝ := tauApprox1D 0 2 (2 / (2 : ℕ))
  set κ₁ : ℂ := ((2 : ℝ) : ℂ) + 2 * Complex.I * omegaHat 1 τ *
      ((1 / tauDiffInv1D 2 (2 / (2 : ℕ)) : ℝ) : ℂ) * ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) ^ 2 * (τ : ℂ)
  set κ₂ : ℂ := table1PrintedASUKappa 0 1 2 τ (2 / (2 : ℕ))
  have hκ_ne : κ₁ ≠ κ₂ := by
    simpa [κ₁, κ₂, τ, show (2 : ℝ) / (2 : ℕ) =
      1 by norm_num] using table1_asu_kappa_printed_discrepancy
  intro heq
  have hsub : galerkinWeakForm1D ((0 : ℝ) : ℂ) (omegaHat 1 τ) κ₁ 2 2 w₁ w₁ -
      galerkinWeakForm1D ((0 : ℝ) : ℂ) (omegaHat 1 τ) κ₂ 2 2 w₁ w₁ = 0 := sub_eq_zero.mpr heq
  rw [galerkinWeakForm1D_eq_sum _ _ _ hL hN, galerkinWeakForm1D_eq_sum _ _ _ hL hN] at hsub
  have hs : ∀ κ : ℂ, ∑ A : Fin 3, w₁ A * ∑ B : Fin 3, (Complex.I * omegaHat 1 τ *
      ((∫ x in (0 : ℝ)..2, Real.hatBasisFun 0 2 2 A.1 x * Real.hatBasisFun 0 2 2 B.1 x : ℝ) : ℂ) +
      ((0 : ℝ) : ℂ) * ((∫ x in (0 : ℝ)..2,
        Real.hatBasisFun 0 2 2 A.1 x * hatDeriv 2 2 B.1 x : ℝ) : ℂ) +
      κ * ((∫ x in (0 : ℝ)..2, hatDeriv 2 2 A.1 x * hatDeriv 2 2 B.1 x : ℝ) : ℂ)) * w₁ B =
      Complex.I * omegaHat 1 τ * ((∫ x in (0 : ℝ)..2,
        Real.hatBasisFun 0 2 2 1 x * Real.hatBasisFun 0 2 2 1 x : ℝ) : ℂ) +
      κ * ((∫ x in (0 : ℝ)..2, hatDeriv 2 2 1 x * hatDeriv 2 2 1 x : ℝ) : ℂ) := fun κ ↦ by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp only [w₁, Pi.single_eq_same, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · simp
      · intro B _ hB; simp [Pi.single_eq_of_ne hB]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro A _ hA; simp [w₁, Pi.single_eq_of_ne hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs κ₁, hs κ₂] at hsub
  have hint : ((∫ x in (0 : ℝ)..2, hatDeriv 2 2 1 x * hatDeriv 2 2 1 x : ℝ) : ℂ) = 2 := by
    rw [integral_hatDeriv_mul hL hN (A := 1) (by omega) (by omega) ⟨1, by omega⟩]; norm_num
  rw [hint] at hsub
  have hdiff : (κ₁ - κ₂) * 2 = 0 := by linear_combination hsub
  exact hκ_ne (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by norm_num)))

/-- Dividing `supgWeakForm1D` by `1 - i ω τ` normalizes the convective velocity to `a`. -/
theorem supgWeakForm1D_div_one_sub (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) (U : Fin (N + 1) → ℂ)
    (hden : 1 - Complex.I * ω * τ ≠ 0) :
    supgWeakForm1D a ω κ τ L N w U / (1 - Complex.I * ω * τ) =
      galerkinWeakForm1D a (ω / (1 - Complex.I * ω * τ)) ((κ + τ * a ^ 2) / (1 -
        Complex.I * ω * τ)) L N w U := by
  rw [supgWeakForm1D_eq_galerkinWeakForm1D a ω κ τ hL hN hw0 hwN U,
    galerkinWeakForm1D_eq_sum _ _ _ hL hN, galerkinWeakForm1D_eq_sum _ _ _ hL hN, div_eq_inv_mul,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [mul_left_comm, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun B _ ↦ by field_simp [hden]

/-- Dividing `vmsWeakForm1D` by `1 - 2 i ω τ` normalizes the convective velocity to `a`. -/
theorem vmsWeakForm1D_div_one_sub_two (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) (U : Fin (N + 1) → ℂ)
    (hden : 1 - 2 * Complex.I * ω * τ ≠ 0) :
    vmsWeakForm1D a ω κ τ L N w U / (1 - 2 * Complex.I * ω * τ) =
      galerkinWeakForm1D a (((1 - Complex.I * ω * τ) / (1 - 2 * Complex.I * ω * τ)) * ω)
        ((κ + τ * a ^ 2) / (1 - 2 * Complex.I * ω * τ)) L N w U := by
  rw [vmsWeakForm1D_eq_galerkinWeakForm1D a ω κ τ hL hN hw0 hwN U,
    galerkinWeakForm1D_eq_sum _ _ _ hL hN, galerkinWeakForm1D_eq_sum _ _ _ hL hN, div_eq_inv_mul,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_; rw [mul_left_comm, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun B _ ↦ by field_simp [hden]

private lemma one_le_norm_one_sub_mul_I (c : ℝ) : 1 ≤ ‖(1 : ℂ) - (c : ℂ) * Complex.I‖ :=
  calc (1 : ℝ) = ((1 : ℂ) - (c : ℂ) * Complex.I).re := by simp
  _ ≤ |((1 : ℂ) - (c : ℂ) * Complex.I).re| := le_abs_self _
  _ ≤ ‖(1 : ℂ) - (c : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _

/-- Observation 3 (SUPG frequency ratio): `1 / (1 - i ε) - (1 + i ε) = O(ε²)` as `ε → 0`. -/
theorem supg_freq_ratio_isBigO :
    (fun ε : ℝ ↦ (1 : ℂ) / (1 - Complex.I * (ε : ℂ)) - (1 +
      Complex.I * (ε : ℂ))) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun ε ↦ ?_⟩
  have h1 : 1 ≤ ‖(1 : ℂ) - Complex.I * (ε : ℂ)‖ :=
    by simpa [mul_comm] using one_le_norm_one_sub_mul_I ε
  have hne : (1 : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
  have hmul : (1 - Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ)) = 1 + (ε : ℂ) ^ 2 := by
    calc (1 - Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ)) = 1 -
      Complex.I ^ 2 * (ε : ℂ) ^ 2 := by ring
    _ = 1 + (ε : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [div_sub' hne, hmul, show 1 - (1 + (ε : ℂ) ^ 2) = -(ε : ℂ) ^ 2 by ring, norm_div, norm_neg,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, abs_sq, one_mul]
  exact div_le_self (sq_nonneg ε) h1

/-- Observation 3 (VMS/GLS frequency ratio): `(1 - i ε) / (1 - 2 i ε) - (1 + i ε) = O(ε²)` as `ε →
0`. -/
theorem vms_gls_freq_ratio_isBigO :
    (fun ε : ℝ ↦ (1 - Complex.I * (ε : ℂ)) / (1 - 2 * Complex.I * (ε : ℂ)) - (1 +
      Complex.I * (ε : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, Eventually.of_forall fun ε ↦ ?_⟩
  have h1 : 1 ≤ ‖(1 : ℂ) - 2 * Complex.I * (ε : ℂ)‖ := by
    have heq : (1 : ℂ) - 2 * Complex.I * (ε : ℂ) = 1 - ((2 * ε : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]; exact one_le_norm_one_sub_mul_I (2 * ε)
  have hne : (1 : ℂ) - 2 * Complex.I * (ε : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
  have hmul : (1 - 2 * Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ)) = 1 -
    Complex.I * (ε : ℂ) + 2 * (ε : ℂ) ^ 2 := by
    calc (1 - 2 * Complex.I * (ε : ℂ)) * (1 + Complex.I * (ε : ℂ))
        = 1 - Complex.I * (ε : ℂ) - 2 * Complex.I ^ 2 * (ε : ℂ) ^ 2 := by ring
      _ = 1 - Complex.I * (ε : ℂ) + 2 * (ε : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [div_sub' hne, hmul, show 1 - Complex.I * (ε : ℂ) - (1 - Complex.I * (ε : ℂ) +
    2 * (ε : ℂ) ^ 2) =
      -2 * (ε : ℂ) ^ 2 by ring, norm_div, neg_mul, norm_neg, norm_mul, Complex.norm_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, abs_sq]
  exact div_le_self (by positivity) h1

/-- Observation 3 (ASU frequency ratio): `exp(i ε) - (1 + i ε) = O(ε²)` as `ε → 0`. -/
theorem asu_freq_ratio_isBigO :
    (fun ε : ℝ ↦ Complex.exp (Complex.I * (ε : ℂ)) - (1 +
      Complex.I * (ε : ℂ))) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun ε ↦ ?_⟩
  have hftc : Complex.exp (Complex.I * (ε : ℂ)) - (1 + Complex.I * (ε : ℂ)) =
      ∫ t in (0 : ℝ)..ε, Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) -
      (1 + Complex.I * (s : ℂ)))
        (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := fun t _ ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
          Complex.I
      convert hs.cexp.sub (hs.const_add 1) using 1; ring
    have hc : Continuous (fun t : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) :=
      by fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable 0 ε)
    rw [hi]; simp
  have hle : ∀ t ∈ uIoc (0 : ℝ) ε, ‖Complex.I * (Complex.exp (Complex.I * (t : ℂ)) -
    1)‖ ≤ |ε| := fun t ht ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    have htabs : |t| ≤ |ε| := by
      have ht' := uIoc_subset_uIcc ht
      rcases le_total 0 ε with h0 | h0
      · rw [uIcc_of_le h0] at ht'; rw [abs_of_nonneg ht'.1, abs_of_nonneg h0]; exact ht'.2
      · rw [uIcc_of_ge h0] at ht'; rw [abs_of_nonpos ht'.2, abs_of_nonpos h0]; linarith [ht'.1]
    have ht_bd : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    exact ht_bd.trans htabs
  rw [hftc, Real.norm_eq_abs, abs_sq, one_mul]
  calc ‖∫ t in (0 : ℝ)..ε, Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)‖
      ≤ |ε| * |ε - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
    _ = ε ^ 2 := by rw [sub_zero, ← sq, sq_abs]

/-- For nonzero `ω`, `omegaHat ω τ / ω - (1 + i ω τ) = O((ω τ)²)` as `τ → 0`. -/
theorem omegaHat_div_omega_isBigO {ω : ℝ} (hω : ω ≠ 0) :
    (fun τ : ℝ ↦ omegaHat ω τ / (ω : ℂ) - (1 + Complex.I * ((ω * τ : ℝ) : ℂ))) =O[𝓝 (0 : ℝ)]
      (fun τ ↦ (ω * τ) ^ 2) := by
  have hcongr : (fun τ : ℝ ↦ omegaHat ω τ / (ω : ℂ) - (1 + Complex.I * ((ω * τ : ℝ) : ℂ))) =
      fun τ : ℝ ↦ Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ)) - (1 +
        Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    ext τ; rw [omegaHat_def, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hω)]
  have hc : Continuous (fun τ : ℝ ↦ ω * τ) := by fun_prop
  rw [hcongr]; exact asu_freq_ratio_isBigO.comp_tendsto (by simpa using hc.tendsto 0)

private lemma kappa_exp_sub_one_isBigO (κ : ℝ) :
    (fun ε : ℝ ↦ (κ : ℂ) * (1 + 2 * Complex.I * (ε : ℂ)) -
      ((κ : ℂ) + 2 * Complex.I * Complex.exp (Complex.I * (ε : ℂ)) * (ε : ℂ) * (κ : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2 * |κ|, Eventually.of_forall fun ε ↦ ?_⟩
  rw [show (κ : ℂ) * (1 + 2 * Complex.I * (ε : ℂ)) -
      ((κ : ℂ) + 2 * Complex.I * Complex.exp (Complex.I * (ε : ℂ)) * (ε : ℂ) * (κ : ℂ)) =
      -2 * Complex.I * (κ : ℂ) * (ε : ℂ) * (Complex.exp (Complex.I * (ε : ℂ)) - 1) by ring,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sq]
  have hbound : ‖Complex.exp (Complex.I * (ε : ℂ)) - 1‖ ≤ |ε| := by
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := ε)
  calc 2 * |κ| * |ε| * ‖Complex.exp (Complex.I * (ε : ℂ)) - 1‖
      ≤ 2 * |κ| * |ε| * |ε| := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * |κ| * ε ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Observation 3 (`a = 0`, line 425): `κ / (1 - 2 i ε)` matches ASU's `κ + 2 i exp(i ε) ε κ` up to
`O(ε²)`. -/
theorem vms_gls_diffusivity_matches_asu_isBigO (κ : ℝ) :
    (fun ε : ℝ ↦ (κ : ℂ) / (1 - 2 * Complex.I * (ε : ℂ)) -
        ((κ : ℂ) + 2 * Complex.I * Complex.exp (Complex.I * (ε : ℂ)) * (ε : ℂ) * (κ : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have h1 : (fun ε : ℝ ↦ (κ : ℂ) / (1 - 2 * Complex.I * (ε : ℂ)) -
      (κ : ℂ) * (1 + 2 * Complex.I * (ε : ℂ))) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨4 * |κ|, Eventually.of_forall fun ε ↦ ?_⟩
    have hnorm : 1 ≤ ‖(1 : ℂ) - 2 * Complex.I * (ε : ℂ)‖ := by
      have heq : (1 : ℂ) - 2 * Complex.I * (ε : ℂ) = 1 - ((2 * ε : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact one_le_norm_one_sub_mul_I (2 * ε)
    have hne : (1 : ℂ) - 2 * Complex.I * (ε : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hnorm)
    have hmul : (1 - 2 * Complex.I * (ε : ℂ)) * (1 + 2 * Complex.I * (ε : ℂ)) = 1 +
      4 * (ε : ℂ) ^ 2 := by
      calc (1 - 2 * Complex.I * (ε : ℂ)) * (1 + 2 * Complex.I * (ε : ℂ))
          = 1 - 4 * Complex.I ^ 2 * (ε : ℂ) ^ 2 := by ring
        _ = 1 + 4 * (ε : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hnum : (κ : ℂ) - (1 - 2 * Complex.I * (ε : ℂ)) * ((κ : ℂ) * (1 +
      2 * Complex.I * (ε : ℂ))) =
        -4 * (κ : ℂ) * (ε : ℂ) ^ 2 := by linear_combination -(κ : ℂ) * hmul
    rw [div_sub' hne, hnum, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        Real.norm_eq_abs, abs_sq]
    exact div_le_self (by positivity) hnorm
  simpa [sub_add_sub_cancel] using h1.add (kappa_exp_sub_one_isBigO κ)

/-- Observation 3 (SUPG first-order diffusivity at `a = 0`): `κ / (1 - i ε) = κ (1 + i ε) + O(ε²)`.
-/
theorem supg_diffusivity_firstOrder_isBigO (κ : ℝ) :
    (fun ε : ℝ ↦ (κ : ℂ) / (1 - Complex.I * (ε : ℂ)) - (κ : ℂ) * (1 + Complex.I * (ε : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  (supg_freq_ratio_isBigO.const_mul_left (κ : ℂ)).congr (fun _ ↦ by ring) (fun _ ↦ rfl)

/-- Observation 3 (line 425): when `κ ≠ 0`, SUPG's `κ / (1 - i ε)` does NOT match ASU to `O(ε²)`. -/
theorem supg_diffusivity_not_matches_asu_isBigO {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ ((fun ε : ℝ ↦ (κ : ℂ) / (1 - Complex.I * (ε : ℂ)) -
        ((κ : ℂ) + 2 * Complex.I * Complex.exp (Complex.I * (ε : ℂ)) * (ε : ℂ) * (κ : ℂ)))
      =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro hbig
  have hsub : (fun ε : ℝ ↦ Complex.I * (κ : ℂ) * (ε : ℂ)) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
    ((kappa_exp_sub_one_isBigO κ).add ((supg_diffusivity_firstOrder_isBigO κ).sub hbig)).congr
      (fun _ ↦ by ring) (fun _ ↦ rfl)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hsub
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hC
  have hmem : ∀ {r : ℝ}, 0 < r → r ≤ δ / 2 → r ∈ Metric.ball (0 : ℝ) δ := fun hr hle ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr];
      exact lt_of_le_of_lt hle (half_lt_self hδ_pos)
  have hC_nonneg : 0 ≤ C := by
    let t : ℝ := min (δ / 2) 1; have ht : 0 < t := lt_min (half_pos hδ_pos) zero_lt_one
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hball (hmem ht (min_le_left _ _))))
      (by simpa [Real.norm_eq_abs] using sq_pos_of_pos ht)
  let ε : ℝ := min (δ / 2) (|κ| / (2 * (C + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (div_pos (abs_pos.mpr hκ) (by linarith))
  have hε_le : ‖Complex.I * (κ : ℂ) * (ε : ℂ)‖ ≤ C * ‖ε ^ 2‖ :=
    hball (hmem hε_pos (min_le_left _ _))
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos, abs_sq] at hε_le
  have hκ_le : |κ| ≤ C * ε := by nlinarith [hε_pos]
  have hCε : C * ε < |κ| := by
    have hc : C / (2 * (C + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    calc C * ε ≤ C * (|κ| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nonneg
      _ = (C / (2 * (C + 1))) * |κ| := by ring
      _ < 1 * |κ| := mul_lt_mul_of_pos_right hc (abs_pos.mpr hκ)
      _ = |κ| := one_mul _
  linarith

/-- Concrete non-vacuity witness on `[0, 2]` with `N = 2` (`h = 1`, `a = 2`, `κ = 1`, `ω = 1`). -/
theorem stabilized1D_witness :
    let a : ℝ := 2; let ω : ℝ := 1; let κ : ℝ := 1; let L : ℝ := 2; let N : ℕ := 2
    let h : ℝ := L / N; let τ_exact : ℝ := tauExactSteady a h (a * h / (2 * κ));
      let τ_approx : ℝ := tauApprox1D a κ h
    let e₁ : Fin (N + 1) → ℂ := Pi.single ⟨1, by omega⟩ 1
    2 ≤ N ∧ 0 < L ∧ 0 < κ ∧ a ≠ 0 ∧ 0 < τ_exact ∧ 0 < τ_approx ∧
      (∃! U_s : Fin (N + 1) → ℂ, U_s 0 = 0 ∧ U_s (Fin.last N) = 1 ∧
        (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          supgWeakForm1D (a : ℂ) 0 (κ : ℂ) (τ_exact : ℂ) L N w U_s = 0) ∧
        (∀ A : Fin (N + 1), U_s A = exactSol1D a 0 L κ (Real.uniformMeshNode 0 L N A.1))) ∧
      (e₁ 0 = 0 ∧ e₁ (Fin.last N) = 0 ∧ e₁ ≠ 0 ∧
        0 < (glsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ_approx : ℂ) L N (star e₁) e₁).re ∧
        0 < (vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ_approx : ℂ) L N (star e₁) e₁).re) ∧
      (∃! U_u : Fin (N + 1) → ℂ, U_u 0 = 0 ∧ U_u (Fin.last N) = 1 ∧
        ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
          vmsWeakForm1D (a : ℂ) (ω : ℂ) (κ : ℂ) (τ_approx : ℂ) L N w U_u = 0) := by
  dsimp only
  have ha : (2 : ℝ) ≠ 0 := by norm_num
  have hL : (0 : ℝ) < 2 := by norm_num
  have hκ : (0 : ℝ) < 1 := by norm_num
  have hh : (0 : ℝ) < 2 / (2 : ℕ) := by norm_num
  have hτ_ex := tauExactSteady_pos ha hh hκ; have hτ_ap := tauApprox1D_pos 2 hκ hh
  let e₁ : Fin 3 → ℂ := Pi.single ⟨1, by omega⟩ 1
  have he0 : e₁ 0 = 0 := by simp [e₁]
  have he2 : e₁ (Fin.last 2) = 0 := by simp [e₁]
  have he_ne : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h ⟨1, by omega⟩
  have hgls_pos : 0 < (glsWeakForm1D ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
      (tauApprox1D 2 1 (2 / (2 : ℕ)) : ℂ) 2 2 (star e₁) e₁).re := by
    rw [re_glsWeakForm1D_star_self 2 1 1 (tauApprox1D 2 1 (2 / (2 : ℕ))) hL (by omega) e₁,
      he0, he2, norm_zero, sub_self, mul_zero, zero_add]
    have h0_pos : 0 < ‖e₁ (0 : Fin 2).succ - e₁ (0 : Fin 2).castSucc‖ ^ 2 / (2 / (2 : ℕ)) := by
      rw [show e₁ (0 : Fin 2).succ - e₁ (0 : Fin 2).castSucc = 1 by simp [e₁]]; norm_num
    have hstiff : 0 < 1 * ∑ k : Fin 2, ‖e₁ k.succ - e₁ k.castSucc‖ ^ 2 / (2 / (2 : ℕ)) := by
      simpa using lt_of_lt_of_le h0_pos (Finset.single_le_sum
        (f := fun k : Fin 2 ↦ ‖e₁ k.succ - e₁ k.castSucc‖ ^ 2 / (2 / (2 : ℕ)))
        (fun _ _ ↦ div_nonneg (sq_nonneg _) hh.le) (Finset.mem_univ 0))
    have hpen : 0 ≤ tauApprox1D 2 1 (2 / (2 : ℕ)) * ∑ k ∈ Finset.range 2,
        ∫ x in Real.uniformMeshNode 0 2 2 k..Real.uniformMeshNode 0 2 2 (k + 1),
          ‖res1DLin ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) 2 2 e₁ x‖ ^ 2 :=
      mul_nonneg hτ_ap.le (Finset.sum_nonneg fun k _ ↦ intervalIntegral.integral_nonneg
        (Real.uniformMeshNode_mono hL.le 2 (Nat.le_succ k)) fun _ _ ↦ sq_nonneg _)
    linarith
  have hvms_pos : 0 < (vmsWeakForm1D ((2 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
      (tauApprox1D 2 1 (2 / (2 : ℕ)) : ℂ) 2 2 (star e₁) e₁).re := by
    rw [← glsWeakForm1D_eq_vmsWeakForm1D 2 1 (tauApprox1D 2 1 (2 / (2 : ℕ))) ((1 : ℝ) : ℂ) hL (N :=
      2) (by omega)]; exact hgls_pos
  exact ⟨le_rfl, hL, hκ, ha, hτ_ex, hτ_ap, supg_steady_existsUnique_nodalExact ha hL hκ (by omega),
    ⟨he0, he2, he_ne, hgls_pos, hvms_pos⟩, vmsWeakForm1D_existsUnique 2 1 hκ hτ_ap.le hL (by omega)⟩

end Table1AndAsymptotics

end Papers.arxiv_2305_12038

end
