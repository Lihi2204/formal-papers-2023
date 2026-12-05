module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.NeumannGalerkin

/-!
# Shen--Legendre Homogeneous Neumann Duhamel Representation and TDSR-ETD Scheme

This module formalizes the $M$-orthonormal modal Sylvester decoupling, exact variation-of-constants
Duhamel representation, fully discrete homogeneous Neumann Cahn--Hilliard TDSR-ETD scheme (and its
quartic double-well specialization), unconditional modified energy dissipation, scalar-factor
coercivity, exact discrete mass conservation, Picard decoupling and solvability, and genuinely
nonzero step witnesses from Sections 2.2 and 4.1 of Dianming Hou, Lili Ju, and Zhonghua Qiao
(`arXiv:2310.00824`, `ETD-TDSR.tex`, lines 379--440 and 584--607).

## Main declarations

* **Modal decoupling and Duhamel formula**: `neumannModalToPhys`, `neumannPhysToModal`,
  `neumannPhysToModal_neumannModalToPhys`, `neumannModalToPhys_neumannPhysToModal`,
  `neumannDirichletEnergy_modalToPhys`, `neumannLoadTransform`, `neumannModalForcing`,
  `neumannSylvesterSymbol`, `neumannNonlinearForcing`, `neumannDuhamelModal`,
  `IsNeumannCHModalSemidiscrete`, `isNeumannCHMatrixSemidiscrete_iff_modal`,
  `isNeumannCHWeakSemidiscrete_iff_modal`, `duhamel_of_isNeumannCHModalSemidiscrete`,
  `duhamel_of_isNeumannCHWeakSemidiscrete`.
* **Fully discrete scheme, energy dissipation, and mass conservation**: `neumannDiscreteEnergy`,
  `neumannDiscreteEnergy_doubleWell_nonneg`, `neumannModifiedEnergy`, `neumannChemPotDissipation`,
  `IsNeumannTDSRETDStep`, `IsDoubleWellNeumannTDSRETDStep`, `example41NeumannInit`,
  `neumannDiscreteEnergy_le_of_step_zero`, `neumannModifiedEnergy_le_of_step`,
  `doubleWell_neumannModifiedEnergy_le_of_step`, `neumannModifiedEnergy_antitone_of_steps`,
  `neumann_factor_sq_le_of_steps`, `doubleWell_neumann_factor_sq_le_of_steps`,
  `neumann_zero_mode_eq_of_step`, `neumann_scaled_zero_mode_eq_of_step`,
  `neumann_integral_eq_of_step`, `neumann_integral_eq_initial_of_steps`.
* **Picard solvability and nonzero step witnesses**: `IsNeumannPicardScalarStep`,
  `IsNeumannPicardModeStep`, `IsNeumannPicardStep`, `isNeumannPicardStep_self_iff_step`,
  `exists_nonneg_neumannPicardScalarRoot_of_theta_pos`,
  `exists_nonneg_doubleWell_neumannPicardScalarRoot`,
  `existsUnique_neumannPicardModeStep_of_ne_zero`, `exists_isDoubleWellNeumannTDSRETDStep_and_not`,
  `exists_isNeumannPicardStep_and_not`, `exists_isNeumannCHWeakSemidiscrete_and_not`.

## Source correspondence

* `ETD-TDSR.tex`, Section 2.2 (`\label{case_II}`,
  lines 379--440) and Section 4.1 (`\label{expl1}`, lines 584--607).

## Formalization Notes

* **Erratum 3 (`arXiv:2310.00824`, `ETD-TDSR.tex`, Section 2.2, lines 365 & 374--379)**:
  Replacing $\overline{\Psi} = P^T \widehat{\Psi} P$ at line 379 with the dual $M$-orthonormal map
  $\overline{\Psi} = P^T M \widehat{\Psi} M P$ (`neumannPhysToModal`) paired with
  $\widehat{\Psi} = P \overline{\Psi} P^T$ (`neumannModalToPhys`) yields `\eqref{sem-lp}` $\iff$
  `\eqref{sem-lp1}` $\iff$ `\eqref{eq3-1}` (`isNeumannCHWeakSemidiscrete_iff_modal`) and exact
  modewise Duhamel integration (`duhamel_of_isNeumannCHWeakSemidiscrete`), while $\lambda_0 = 0$
  yields exact discrete mass conservation (`neumann_scaled_zero_mode_eq_of_step`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_00824

open Approximation MeasureTheory NumericalAnalysis Set Topology UnitAddTorus
open scoped Matrix Polynomial

/-! ### 1. Modal Eigenbasis, Repaired 2D Sylvester Decoupling, and Duhamel Formula -/

section ModalDecouplingAndDuhamel

section ModalMaps
variable (L : ℝ) (m : ℕ)
/-- Physical-basis reconstruction $P \overline{\Psi} P^T$ from modal coefficients. -/
def neumannModalToPhys (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  neumannEigenMatrix1D L m * Ψbar * (neumannEigenMatrix1D L m).transpose
theorem neumannModalToPhys_def (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModalToPhys L m Ψbar =
      neumannEigenMatrix1D L m * Ψbar * (neumannEigenMatrix1D L m).transpose := by rfl
@[simp, grind =] theorem neumannModalToPhys_zero : neumannModalToPhys L m 0 = 0 := by
  simp [neumannModalToPhys_def]
@[simp, grind =] theorem neumannModalToPhys_smul (c : ℝ)
    (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModalToPhys L m (c • Ψbar) = c • neumannModalToPhys L m Ψbar := by
  simp [neumannModalToPhys_def]
/-- Dual $M$-orthonormal modal transform $P^T M \Phi M P$ on Shen--Legendre coefficients. -/
def neumannPhysToModal (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (neumannEigenMatrix1D L m).transpose * neumannMass1D L m * Φ *
    neumannMass1D L m * neumannEigenMatrix1D L m
theorem neumannPhysToModal_def (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannPhysToModal L m Φ = (neumannEigenMatrix1D L m).transpose * neumannMass1D L m * Φ *
      neumannMass1D L m * neumannEigenMatrix1D L m := by rfl
@[simp, grind =] theorem neumannPhysToModal_zero : neumannPhysToModal L m 0 = 0 := by
  simp [neumannPhysToModal_def]
@[simp, grind =] theorem neumannPhysToModal_smul (c : ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannPhysToModal L m (c • Φ) = c • neumannPhysToModal L m Φ := by
  simp [neumannPhysToModal_def]
/-- Modal load transformation $H = (M P)^{-1} \widehat{\mathcal{N}} (M P)^{-T}$. -/
def neumannLoadTransform (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (neumannMass1D L m * neumannEigenMatrix1D L m)⁻¹ * Nhat *
    ((neumannMass1D L m * neumannEigenMatrix1D L m).transpose)⁻¹
theorem neumannLoadTransform_def (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannLoadTransform L m Nhat = (neumannMass1D L m * neumannEigenMatrix1D L m)⁻¹ * Nhat *
      ((neumannMass1D L m * neumannEigenMatrix1D L m).transpose)⁻¹ := by rfl
/-- Modal Cahn--Hilliard nonlinear forcing $\mathcal{H}_{k, l} = (\lambda_k + \lambda_l) H_{k, l}$.
-/
def neumannModalForcing (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k l ↦
    (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) * neumannLoadTransform L m Nhat k l
@[simp, grind =] theorem neumannModalForcing_apply (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k l : Fin (m + 1)) : neumannModalForcing L m Nhat k l =
      (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) *
        neumannLoadTransform L m Nhat k l := by rfl
/-- The `(0, 0)` modal forcing entry vanishes identically because $\lambda_0 = 0$. -/
theorem neumannModalForcing_zero_zero
    (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : neumannModalForcing L m Nhat 0 0 = 0 := by simp
end ModalMaps

private lemma eigenMatrix_mul_inverses {L : ℝ} (hL : 0 < L) (m : ℕ) :
    neumannEigenMatrix1D L m * ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m) = 1 ∧
      neumannMass1D L m * neumannEigenMatrix1D L m * (neumannEigenMatrix1D L m).transpose = 1 := by
  have hPM := mul_eq_one_comm.mp (transpose_neumannEigenMatrix1D_mul_mass_mul hL m)
  refine ⟨hPM, ?_⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_neumannMass1D L m).eq,
    Matrix.transpose_one, Matrix.mul_assoc] using congr_arg Matrix.transpose hPM
/-- Left-inverse identity for `neumannPhysToModal` and `neumannModalToPhys` (`0 < L`). -/
theorem neumannPhysToModal_neumannModalToPhys {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannPhysToModal L m (neumannModalToPhys L m Ψbar) = Ψbar := by
  rw [neumannPhysToModal_def, neumannModalToPhys_def, neumannEigenMatrix1D_def, neumannMass1D_def]
  simpa only [Matrix.mul_assoc] using shenNeumann_mass_sandwich_eq hL hL Ψbar
/-- Right-inverse identity `neumannModalToPhys L m (neumannPhysToModal L m Φ) = Φ` (`0 < L`). -/
theorem neumannModalToPhys_neumannPhysToModal {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModalToPhys L m (neumannPhysToModal L m Φ) = Φ := by
  obtain ⟨hPM, hMP⟩ := eigenMatrix_mul_inverses hL m
  rw [show neumannModalToPhys L m (neumannPhysToModal L m Φ) =
      (neumannEigenMatrix1D L m * ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m)) * Φ *
        (neumannMass1D L m * neumannEigenMatrix1D L m * (neumannEigenMatrix1D L m).transpose) by
    rw [neumannModalToPhys_def, neumannPhysToModal_def]; simp only [Matrix.mul_assoc],
    hPM, hMP, Matrix.one_mul, Matrix.mul_one]
/-- Exact `(0, 0)` entry `(P * Ψbar * Pᵀ) 0 0 = Ψbar 0 0 / L` (`0 < L`). -/
theorem neumannModalToPhys_zero_zero {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModalToPhys L m Ψbar 0 0 = Ψbar 0 0 / L := by
  rw [neumannModalToPhys_def, neumannEigenMatrix1D_def, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    shenNeumannEigenMatrix_zero_zero, shenNeumannEigenMatrix_zero_succ, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [show 1 / Real.sqrt L * Ψbar 0 0 * (1 / Real.sqrt L) =
      Ψbar 0 0 / (Real.sqrt L * Real.sqrt L) by ring, Real.mul_self_sqrt hL.le]
/-- Exact `(0, 0)` entry `(Pᵀ * M * Φ * M * P) 0 0 = L * Φ 0 0` (`0 < L`). -/
theorem neumannPhysToModal_zero_zero {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannPhysToModal L m Φ 0 0 = L * Φ 0 0 := by
  have h := congr_fun₂ (neumannModalToPhys_neumannPhysToModal hL m Φ) 0 0
  rw [neumannModalToPhys_zero_zero hL, div_eq_iff hL.ne'] at h; linarith

private lemma modal_sylvester_sandwich {L : ℝ} (hL : 0 < L) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (neumannEigenMatrix1D L m).transpose *
      (neumannStiff1D L m * A * neumannMass1D L m +
        neumannMass1D L m * A * neumannStiff1D L m) * neumannEigenMatrix1D L m =
      Matrix.of fun k l ↦
        (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) *
          neumannPhysToModal L m A k l := by
  conv_lhs =>
    arg 1; arg 2
    rw [show neumannStiff1D L m * A * neumannMass1D L m +
          neumannMass1D L m * A * neumannStiff1D L m =
        neumannStiff1D L m * neumannModalToPhys L m (neumannPhysToModal L m A) *
            neumannMass1D L m +
          neumannMass1D L m * neumannModalToPhys L m (neumannPhysToModal L m A) *
            neumannStiff1D L m by rw [neumannModalToPhys_neumannPhysToModal hL m A]]
  rw [neumannModalToPhys_def, neumannEigenMatrix1D_def, neumannMass1D_def, neumannStiff1D_def,
    neumannEigenvalues1D_def]
  exact shenNeumann_sylvester_sandwich_eq hL hL (neumannPhysToModal L m A)
/-- Diagonal modal Dirichlet energy identity on $[0, L]^2$ (`0 < L`). -/
theorem neumannDirichletEnergy_modalToPhys {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Ψbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannDirichletEnergy L (neumannGalerkinField L (neumannModalToPhys L m Ψbar)) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) * (Ψbar k l) ^ 2 := by
  rw [neumannDirichletEnergy_galerkin]
  have hsylv := modal_sylvester_sandwich hL (neumannModalToPhys L m Ψbar)
  rw [neumannPhysToModal_neumannModalToPhys hL] at hsylv
  have htr_sum (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), X i j * Y i j) = Matrix.trace (X.transpose * Y) := by
    rw [Matrix.trace, Finset.sum_comm]
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have htr_id (P U B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      (∑ k : Fin (m + 1), ∑ l : Fin (m + 1), (P * U * P.transpose) k l * B k l) =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1), U a b * (P.transpose * B * P) a b := by
    rw [htr_sum, htr_sum, show (P * U * P.transpose).transpose * B =
      P * (U.transpose * P.transpose * B) by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  conv_lhs => arg 2; ext k; arg 2; ext l; arg 1; rw [neumannModalToPhys_def]
  rw [htr_id, hsylv]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.of_apply]; ring
/-- Because $(M P)^{-1} = P^T$ for `0 < L`, `neumannLoadTransform L m Nhat = Pᵀ * Nhat * P`. -/
theorem neumannLoadTransform_eq_transpose_mul {L : ℝ} (hL : 0 < L) (m : ℕ)
    (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannLoadTransform L m Nhat =
      (neumannEigenMatrix1D L m).transpose * Nhat * neumannEigenMatrix1D L m := by
  have htr_inv : ((neumannMass1D L m * neumannEigenMatrix1D L m).transpose)⁻¹ =
      neumannEigenMatrix1D L m := Matrix.inv_eq_left_inv (mul_eq_one_comm.mp (by
    rw [Matrix.transpose_mul, (isSymm_neumannMass1D L m).eq]
    exact transpose_neumannEigenMatrix1D_mul_mass_mul hL m))
  rw [neumannLoadTransform_def, htr_inv, neumannMass1D_def, neumannEigenMatrix1D_def,
    inv_shenNeumannMass_mul_eigenMatrix hL m]
/-- Concrete modal nonlinear Cahn--Hilliard forcing matrix via 2D Lagrange interpolation of
`stabilizedBulkTerm s f`. -/
def neumannNonlinearForcing (L s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  neumannModalForcing L m (neumannInterpLoadMatrix L m nodesX nodesY
    (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y)))
@[simp, grind =] theorem neumannNonlinearForcing_apply (L s : ℝ) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (f : ℝ → ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin (m + 1)) :
    neumannNonlinearForcing L s nodesX nodesY f Φ k l =
      neumannModalForcing L m (neumannInterpLoadMatrix L m nodesX nodesY
        (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y))) k l := by rfl
/-- The `(0, 0)` entry of `neumannNonlinearForcing` vanishes identically. -/
theorem neumannNonlinearForcing_zero_zero (L s : ℝ) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (f : ℝ → ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannNonlinearForcing L s nodesX nodesY f Φ 0 0 = 0 := by simp
/-- Stabilized fourth-order Cahn--Hilliard modal Sylvester symbol on $[0, L]^2$. -/
def neumannSylvesterSymbol (L ε s : ℝ) (m : ℕ) (k l : Fin (m + 1)) : ℝ :=
  -(neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) *
    (ε ^ 2 * (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) + s)
theorem neumannSylvesterSymbol_def (L ε s : ℝ) (m : ℕ) (k l : Fin (m + 1)) :
    neumannSylvesterSymbol L ε s m k l =
      -(neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) *
        (ε ^ 2 * (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) + s) := by rfl
@[simp, grind =] theorem neumannSylvesterSymbol_zero_zero (L ε s : ℝ) (m : ℕ) :
    neumannSylvesterSymbol L ε s m 0 0 = 0 := by simp [neumannSylvesterSymbol_def]
/-- Nonpositivity $\mathcal{L}_{k, l} \le 0$ of `neumannSylvesterSymbol` (`0 < L`, `0 ≤ s`). -/
theorem neumannSylvesterSymbol_nonpos {L ε s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (m : ℕ)
    (k l : Fin (m + 1)) : neumannSylvesterSymbol L ε s m k l ≤ 0 := by
  have hsum := add_nonneg (neumannEigenvalues1D_nonneg hL m k) (neumannEigenvalues1D_nonneg hL m l)
  rw [neumannSylvesterSymbol_def, neg_mul, neg_nonpos]; exact mul_nonneg hsum (by positivity)
/-- Strict negativity $\mathcal{L}_{k, l} < 0$ on `(k, l) ≠ (0, 0)` (`0 < L`, `0 ≤ s`, `ε ≠ 0`). -/
theorem neumannSylvesterSymbol_neg_of_ne_zero {L ε s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hε : ε ≠ 0)
    {m : ℕ} {k l : Fin (m + 1)} (hkl : (k, l) ≠ (0, 0)) :
    neumannSylvesterSymbol L ε s m k l < 0 := by
  have hsum_pos : 0 < neumannEigenvalues1D L m k + neumannEigenvalues1D L m l := by
    cases k using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact False.elim (hkl rfl)
      | succ j => linarith [neumannEigenvalues1D_nonneg hL m 0, neumannEigenvalues1D_succ_pos hL j]
    | succ i => linarith [neumannEigenvalues1D_succ_pos hL i, neumannEigenvalues1D_nonneg hL m l]
  have hε_pos := sq_pos_of_ne_zero hε
  rw [neumannSylvesterSymbol_def, neg_mul, neg_lt_zero]; exact mul_pos hsum_pos (by nlinarith)
/-- Exact variation-of-constants Duhamel modal matrix over `[t₀, t₁]`. -/
def neumannDuhamelModal (L ε s t₀ t₁ : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k l ↦
    Real.exp ((t₁ - t₀) * neumannSylvesterSymbol L ε s m k l) *
        (R t₀ * neumannPhysToModal L m (Ψ t₀) k l) -
      ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * neumannSylvesterSymbol L ε s m k l) *
        neumannNonlinearForcing L s nodesX nodesY f (R τ • Ψ τ) k l
@[simp, grind =] theorem neumannDuhamelModal_apply (L ε s t₀ t₁ : ℝ) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (f : ℝ → ℝ)
    (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin (m + 1)) :
    neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ k l =
      Real.exp ((t₁ - t₀) * neumannSylvesterSymbol L ε s m k l) *
          (R t₀ * neumannPhysToModal L m (Ψ t₀) k l) -
        ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * neumannSylvesterSymbol L ε s m k l) *
          neumannNonlinearForcing L s nodesX nodesY f (R τ • Ψ τ) k l := by rfl

section ModalPredicatesAndEquiv
variable (L ε s θ : ℝ) (F f : ℝ → ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
  (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Set ℝ)
/-- Decoupled modal semi-discrete homogeneous Neumann Cahn--Hilliard TDSR ODE system on `I ⊆ ℝ`. -/
def IsNeumannCHModalSemidiscrete : Prop :=
  ∀ t ∈ I,
    (∀ k l : Fin (m + 1), HasDerivAt (fun τ ↦ R τ * neumannPhysToModal L m (Ψ τ) k l)
      (neumannSylvesterSymbol L ε s m k l * (R t * neumannPhysToModal L m (Ψ t) k l) -
        neumannNonlinearForcing L s nodesX nodesY f (R t • Ψ t) k l) t) ∧
    HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R τ • Ψ τ)) +
      θ * (R τ) ^ 2)
      (-neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R t • Ψ t))) t
@[simp, grind =] theorem isNeumannCHModalSemidiscrete_iff :
    IsNeumannCHModalSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      ∀ t ∈ I,
        (∀ k l : Fin (m + 1), HasDerivAt (fun τ ↦ R τ * neumannPhysToModal L m (Ψ τ) k l)
          (neumannSylvesterSymbol L ε s m k l * (R t * neumannPhysToModal L m (Ψ t) k l) -
            neumannNonlinearForcing L s nodesX nodesY f (R t • Ψ t) k l) t) ∧
        HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F
          (neumannGalerkinField L (R τ • Ψ τ)) + θ * (R τ) ^ 2)
          (-neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R t • Ψ t))) t := by
  rfl
end ModalPredicatesAndEquiv

private lemma hasDerivAt_matrix_sandwich {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    {G : ℝ → Matrix (Fin n) (Fin n) ℝ} {DG : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun τ ↦ G τ i j) (DG i j) t) (k l : Fin n) :
    HasDerivAt (fun τ ↦ (B₁ * G τ * B₂) k l) ((B₁ * DG * B₂) k l) t := by
  rw [show (fun τ ↦ (B₁ * G τ * B₂) k l) = fun τ ↦ ∑ j : Fin n, ∑ i : Fin n,
      (B₁ k i * B₂ j l) * G τ i j by
    ext τ; simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
  refine (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
    (hG i j).const_mul (B₁ k i * B₂ j l)).congr_deriv ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
private lemma congruence_eigenMatrix_inj {L : ℝ} (hL : 0 < L) {m : ℕ}
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} :
    A = B ↔ (neumannEigenMatrix1D L m).transpose * A * neumannEigenMatrix1D L m =
      (neumannEigenMatrix1D L m).transpose * B * neumannEigenMatrix1D L m := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨hPM, hMP⟩ := eigenMatrix_mul_inverses hL m
  have hsand (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      neumannMass1D L m * neumannEigenMatrix1D L m *
          ((neumannEigenMatrix1D L m).transpose * X * neumannEigenMatrix1D L m) *
          ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m) = X := by
    rw [show neumannMass1D L m * neumannEigenMatrix1D L m *
          ((neumannEigenMatrix1D L m).transpose * X * neumannEigenMatrix1D L m) *
          ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m) =
        (neumannMass1D L m * neumannEigenMatrix1D L m * (neumannEigenMatrix1D L m).transpose) * X *
          (neumannEigenMatrix1D L m *
            ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m)) by
      simp only [Matrix.mul_assoc], hMP, hPM, Matrix.one_mul, Matrix.mul_one]
  rw [← hsand A, h, hsand B]
/-- Exact equivalence `IsNeumannCHMatrixSemidiscrete ↔ IsNeumannCHModalSemidiscrete` (`0 < L`). -/
theorem isNeumannCHMatrixSemidiscrete_iff_modal {L : ℝ} (hL : 0 < L) (ε s θ : ℝ) (F f : ℝ → ℝ)
    {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Set ℝ) :
    IsNeumannCHMatrixSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      IsNeumannCHModalSemidiscrete L ε s θ F f nodesX nodesY R Ψ I := by
  rw [isNeumannCHMatrixSemidiscrete_iff, isNeumannCHModalSemidiscrete_iff]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ and_congr_left fun _ ↦ ?_
  let U := neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t)
  have hmass_id (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      (neumannEigenMatrix1D L m).transpose * (neumannMass1D L m * A * neumannMass1D L m) *
        neumannEigenMatrix1D L m = neumannPhysToModal L m A := by
    rw [neumannPhysToModal_def]; simp only [Matrix.mul_assoc]
  have hphys_eq (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      (neumannEigenMatrix1D L m).transpose * neumannMass1D L m * A *
        (neumannMass1D L m * neumannEigenMatrix1D L m) = neumannPhysToModal L m A := by
    rw [neumannPhysToModal_def]; simp only [Matrix.mul_assoc]
  have hsmul_sand (c : ℝ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
      (neumannEigenMatrix1D L m).transpose * (c • A) * neumannEigenMatrix1D L m =
        c • ((neumannEigenMatrix1D L m).transpose * A * neumannEigenMatrix1D L m) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hUbar : neumannPhysToModal L m U =
      (ε ^ 2) • (Matrix.of fun k l ↦
        (neumannEigenvalues1D L m k + neumannEigenvalues1D L m l) *
          neumannPhysToModal L m (R t • Ψ t) k l) + s • neumannPhysToModal L m (R t • Ψ t) +
        neumannLoadTransform L m (neumannInterpLoadMatrix L m nodesX nodesY
          (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L (R t • Ψ t) x y))) := by
    rw [← hmass_id U, (neumannChemPot2D_test_mass hL ε s nodesX nodesY f (R t • Ψ t) 0 0).2,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      hsmul_sand (ε ^ 2), hsmul_sand s, modal_sylvester_sandwich hL (R t • Ψ t),
      hmass_id (R t • Ψ t), ← neumannLoadTransform_eq_transpose_mul hL m]
  constructor
  · rintro ⟨DΦ, hderiv, hmat⟩ k l
    have hd := hasDerivAt_matrix_sandwich
      ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m)
      (neumannMass1D L m * neumannEigenMatrix1D L m) (G := fun τ ↦ R τ • Ψ τ) (DG := DΦ)
      (fun i j ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using hderiv i j) k l
    simp_rw [hphys_eq, neumannPhysToModal_smul, Matrix.smul_apply, smul_eq_mul] at hd
    have hcong := (congruence_eigenMatrix_inj hL).mp hmat
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, hmass_id DΦ,
      modal_sylvester_sandwich hL U] at hcong
    have hk := congr_fun₂ hcong k l; have hUk := congr_fun₂ hUbar k l
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, neumannPhysToModal_smul] at hk hUk
    refine hd.congr_deriv ?_
    rw [eq_neg_of_add_eq_zero_left hk, hUk, neumannSylvesterSymbol_def,
      neumannNonlinearForcing_apply, neumannModalForcing_apply]; ring
  · intro hmodal
    let DΦbar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦
      neumannSylvesterSymbol L ε s m k l * (R t * neumannPhysToModal L m (Ψ t) k l) -
        neumannNonlinearForcing L s nodesX nodesY f (R t • Ψ t) k l
    refine ⟨neumannModalToPhys L m DΦbar, fun i j ↦ ?_, (congruence_eigenMatrix_inj hL).mpr ?_⟩
    · have hd := hasDerivAt_matrix_sandwich (neumannEigenMatrix1D L m)
        (neumannEigenMatrix1D L m).transpose
        (G := fun τ ↦ R τ • neumannPhysToModal L m (Ψ τ)) (DG := DΦbar)
        (fun k l ↦ by
          simpa only [Matrix.smul_apply, smul_eq_mul, DΦbar, Matrix.of_apply] using hmodal k l) i j
      rwa [show (fun τ ↦ (neumannEigenMatrix1D L m * (R τ • neumannPhysToModal L m (Ψ τ)) *
          (neumannEigenMatrix1D L m).transpose) i j) = fun τ ↦ R τ * Ψ τ i j by
        ext τ; change neumannModalToPhys L m (R τ • neumannPhysToModal L m (Ψ τ)) i j = _
        rw [neumannModalToPhys_smul, neumannModalToPhys_neumannPhysToModal hL,
          Matrix.smul_apply, smul_eq_mul]] at hd
    · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
        hmass_id (neumannModalToPhys L m DΦbar), neumannPhysToModal_neumannModalToPhys hL,
        modal_sylvester_sandwich hL U]
      ext k l; have hUk := congr_fun₂ hUbar k l
      simp only [DΦbar, Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, neumannPhysToModal_smul] at hUk ⊢
      rw [hUk, neumannSylvesterSymbol_def, neumannNonlinearForcing_apply,
        neumannModalForcing_apply]; ring
/-- Full equivalence `IsNeumannCHWeakSemidiscrete ↔ IsNeumannCHModalSemidiscrete` (`0 < L`). -/
theorem isNeumannCHWeakSemidiscrete_iff_modal {L : ℝ} (hL : 0 < L) (ε s θ : ℝ) (F f : ℝ → ℝ)
    {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Set ℝ) :
    IsNeumannCHWeakSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      IsNeumannCHModalSemidiscrete L ε s θ F f nodesX nodesY R Ψ I :=
  (isNeumannCHWeakSemidiscrete_iff_matrix hL ε s θ F f nodesX nodesY R Ψ I).trans
    (isNeumannCHMatrixSemidiscrete_iff_modal hL ε s θ F f nodesX nodesY R Ψ I)

private lemma continuousOn_matrix_mul {n : ℕ} {t₀ t₁ : ℝ} {A B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContinuousOn (fun τ ↦ A τ i j) (Set.Icc t₀ t₁))
    (hB : ∀ i j, ContinuousOn (fun τ ↦ B τ i j) (Set.Icc t₀ t₁)) (i j : Fin n) :
    ContinuousOn (fun τ ↦ (A τ * B τ) i j) (Set.Icc t₀ t₁) := by
  simp_rw [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun k _ ↦ (hA i k).mul (hB k j)
private lemma continuous_galerkinField_3d (L : ℝ) {m : ℕ}
    {Φext : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΦext : ∀ i j, Continuous fun τ ↦ Φext τ i j) :
    Continuous fun q : (ℝ × ℝ) × ℝ ↦ neumannGalerkinField L (Φext q.1.1) q.1.2 q.2 := by
  simp_rw [neumannGalerkinField_apply, neumannBasisFun1D_def, shenNeumannFun_apply]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (((hΦext i j).comp (continuous_fst.comp continuous_fst)).mul
    ((shenNeumannPoly i.1).continuous.comp
      (((continuous_const.mul (continuous_snd.comp continuous_fst)).div_const L).sub
        continuous_const))).mul ((shenNeumannPoly j.1).continuous.comp
      (((continuous_const.mul continuous_snd).div_const L).sub continuous_const))
private lemma continuous_box_integral (L : ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (hG : Continuous (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) ↦ G p.1 p.2 y)) :
    Continuous fun τ ↦ ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G τ x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG 0 L)
    0 L
private lemma continuousOn_neumannInterpLoadMatrix {L s t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {f : ℝ → ℝ} (hf : Continuous f) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    {Φ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΦ : ∀ i j, ContinuousOn (fun τ ↦ Φ τ i j) (Set.Icc t₀ t₁)) (k l : Fin (m + 1)) :
    ContinuousOn (fun τ ↦ neumannInterpLoadMatrix L m nodesX nodesY
      (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L (Φ τ) x y)) k l)
      (Set.Icc t₀ t₁) := by
  let Φext (τ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Φ (Set.projIcc t₀ t₁ ht τ)
  have hΦext (i j : Fin (m + 1)) : Continuous fun τ ↦ Φext τ i j :=
    (hΦ i j).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (Set.projIcc t₀ t₁ ht τ).2
  have hv_c (i : Fin nX) (j : Fin nY) : Continuous fun τ ↦
      stabilizedBulkTerm s f (neumannGalerkinField L (Φext τ) (nodesX i) (nodesY j)) := by
    have hc := (continuous_galerkinField_3d L hΦext).comp
      ((continuous_id.prodMk (continuous_const (y := nodesX i))).prodMk
        (continuous_const (y := nodesY j)))
    simp_rw [stabilizedBulkTerm_apply]; exact (hf.comp hc).sub (continuous_const.mul hc)
  have hx_c := continuous_box_integral L (fun τ x y ↦ tensorLagrangeInterp2D nodesX nodesY
      (fun ξ η ↦ stabilizedBulkTerm s f (neumannGalerkinField L (Φext τ) ξ η)) x y *
      neumannBasisFun2D L k l x y) (by
    change Continuous fun q : (ℝ × ℝ) × ℝ ↦ _
    simp_rw [tensorLagrangeInterp2D_apply, neumannBasisFun2D_apply, neumannBasisFun1D_def,
      shenNeumannFun_apply]
    refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_).mul ?_
    · exact (((hv_c i j).comp (continuous_fst.comp continuous_fst)).mul
        ((Lagrange.basis Finset.univ nodesX i).continuous.comp
          (continuous_snd.comp continuous_fst))).mul
        ((Lagrange.basis Finset.univ nodesY j).continuous.comp continuous_snd)
    · exact ((shenNeumannPoly k.1).continuous.comp
        (((continuous_const.mul (continuous_snd.comp continuous_fst)).div_const L).sub
          continuous_const)).mul ((shenNeumannPoly l.1).continuous.comp
          (((continuous_const.mul continuous_snd).div_const L).sub continuous_const)))
  exact hx_c.continuousOn.congr fun τ hτ ↦ by
    simp [neumannInterpLoadMatrix_apply, neumannL2Pairing_def, Φext, Set.projIcc_of_mem ht hτ]
private lemma continuousOn_neumannEnergy_and_dissip {L ε s θ t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {F f : ℝ → ℝ} (hF : Continuous F) (hf : Continuous f) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) {R : ℝ → ℝ}
    {Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : ContinuousOn R (Set.Icc t₀ t₁))
    (hΨ : ∀ i j, ContinuousOn (fun τ ↦ Ψ τ i j) (Set.Icc t₀ t₁)) :
    ContinuousOn (fun τ ↦ neumannGinzburgLandauEnergy L ε F
        (neumannGalerkinField L (R τ • Ψ τ)) + θ * (R τ) ^ 2) (Set.Icc t₀ t₁) ∧
      ContinuousOn (fun τ ↦ neumannDirichletEnergy L
        (neumannChemPot2D L ε s nodesX nodesY f (R τ • Ψ τ))) (Set.Icc t₀ t₁) := by
  have hΦ (i j : Fin (m + 1)) : ContinuousOn (fun τ ↦ (R τ • Ψ τ) i j) (Set.Icc t₀ t₁) := by
    simp_rw [Matrix.smul_apply, smul_eq_mul]; exact hR.mul (hΨ i j)
  have hcst (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
      ContinuousOn (fun _ : ℝ ↦ C i j) (Set.Icc t₀ t₁) := continuousOn_const
  let Φext (τ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    R (Set.projIcc t₀ t₁ ht τ) • Ψ (Set.projIcc t₀ t₁ ht τ)
  have hΦext (i j : Fin (m + 1)) : Continuous fun τ ↦ Φext τ i j :=
    (hΦ i j).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (Set.projIcc t₀ t₁ ht τ).2
  have hbulk_c : ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      F (neumannGalerkinField L (R τ • Ψ τ) x y)) (Set.Icc t₀ t₁) :=
    (continuous_box_integral L (fun τ x y ↦ F (neumannGalerkinField L (Φext τ) x y))
      (hF.comp (continuous_galerkinField_3d L hΦext))).continuousOn.congr
      fun τ hτ ↦ by simp [Φext, Set.projIcc_of_mem ht hτ]
  have hdir_c {A : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      (hA : ∀ i j, ContinuousOn (fun τ ↦ A τ i j) (Set.Icc t₀ t₁)) :
      ContinuousOn (fun τ ↦ neumannDirichletEnergy L (neumannGalerkinField L (A τ)))
        (Set.Icc t₀ t₁) := by
    simp_rw [neumannDirichletEnergy_galerkin, Matrix.add_apply]
    exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun l _ ↦
      (hA k l).mul ((continuousOn_matrix_mul (continuousOn_matrix_mul (hcst _) hA) (hcst _) k l).add
        (continuousOn_matrix_mul (continuousOn_matrix_mul (hcst _) hA) (hcst _) k l))
  have hU_c (i j : Fin (m + 1)) : ContinuousOn
      (fun τ ↦ neumannChemPotMatrix L ε s nodesX nodesY f (R τ • Ψ τ) i j) (Set.Icc t₀ t₁) := by
    simp_rw [neumannChemPotMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((continuousOn_const.mul
      ((continuousOn_matrix_mul (hcst _) hΦ i j).add
        (continuousOn_matrix_mul (continuousOn_matrix_mul hΦ (hcst _)) (hcst _) i j))).add
      (continuousOn_const.mul (hΦ i j))).add
      (continuousOn_matrix_mul (continuousOn_matrix_mul (hcst _)
        (continuousOn_neumannInterpLoadMatrix ht hf nodesX nodesY hΦ)) (hcst _) i j)
  refine ⟨?_, by simp_rw [neumannChemPot2D_def]; exact hdir_c hU_c⟩
  simp_rw [neumannGinzburgLandauEnergy_def]
  exact ((continuousOn_const.mul (hdir_c hΦ)).add hbulk_c).add (continuousOn_const.mul (hR.pow 2))

section DuhamelFormulas
variable {L ε s θ t₀ t₁ : ℝ} {F f : ℝ → ℝ} {m nX nY : ℕ} {nodesX : Fin nX → ℝ}
  {nodesY : Fin nY → ℝ} {R : ℝ → ℝ} {Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
/-- Exact variation-of-constants Duhamel representation and integral energy balance for any
trajectory of `IsNeumannCHModalSemidiscrete` (`0 < L`, `t₀ ≤ t₁`). -/
theorem duhamel_of_isNeumannCHModalSemidiscrete (hL : 0 < L) (ht : t₀ ≤ t₁) (hF : Continuous F)
    (hf : Continuous f) (hR : ContinuousOn R (Set.Icc t₀ t₁))
    (hΨ : ∀ i j, ContinuousOn (fun τ ↦ Ψ τ i j) (Set.Icc t₀ t₁))
    (hsol : IsNeumannCHModalSemidiscrete L ε s θ F f nodesX nodesY R Ψ (Set.Ioo t₀ t₁)) :
    (∀ k l : Fin (m + 1), R t₁ * neumannPhysToModal L m (Ψ t₁) k l =
        neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ k l) ∧
    R t₁ • Ψ t₁ = neumannModalToPhys L m (neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ) ∧
    neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R t₁ • Ψ t₁)) + θ * (R t₁) ^ 2 =
      neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R t₀ • Ψ t₀)) + θ * (R t₀) ^ 2 -
        ∫ τ in t₀..t₁,
          neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R τ • Ψ τ)) := by
  rw [isNeumannCHModalSemidiscrete_iff] at hsol
  have hΦ (i j : Fin (m + 1)) : ContinuousOn (fun τ ↦ (R τ • Ψ τ) i j) (Set.Icc t₀ t₁) := by
    simp_rw [Matrix.smul_apply, smul_eq_mul]; exact hR.mul (hΨ i j)
  have hcst (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
      ContinuousOn (fun _ : ℝ ↦ C i j) (Set.Icc t₀ t₁) := continuousOn_const
  have hmodal_c (k l : Fin (m + 1)) :
      ContinuousOn (fun τ ↦ R τ * neumannPhysToModal L m (Ψ τ) k l) (Set.Icc t₀ t₁) := by
    simp_rw [← smul_eq_mul, ← Matrix.smul_apply, ← neumannPhysToModal_smul, neumannPhysToModal_def]
    exact continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_mul
      (continuousOn_matrix_mul (hcst _) (hcst _)) hΦ) (hcst _)) (hcst _) k l
  have hforc_c (k l : Fin (m + 1)) :
      ContinuousOn (fun τ ↦ neumannNonlinearForcing L s nodesX nodesY f (R τ • Ψ τ) k l)
        (Set.Icc t₀ t₁) := by
    simp_rw [neumannNonlinearForcing_apply, neumannModalForcing_apply, neumannLoadTransform_def]
    exact continuousOn_const.mul (continuousOn_matrix_mul (continuousOn_matrix_mul (hcst _)
      (continuousOn_neumannInterpLoadMatrix ht hf nodesX nodesY hΦ)) (hcst _) k l)
  have hduh (k l : Fin (m + 1)) :=
    modewise_duhamel_formula ht (hmodal_c k l) (hforc_c k l) fun τ hτ ↦ (hsol τ hτ).1 k l
  have hphys : R t₁ • Ψ t₁ =
      neumannModalToPhys L m (neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ) := by
    rw [show neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ =
        neumannPhysToModal L m (R t₁ • Ψ t₁) by
      ext k l; rw [neumannDuhamelModal_apply, neumannPhysToModal_smul, Matrix.smul_apply,
        smul_eq_mul, hduh k l], neumannModalToPhys_neumannPhysToModal hL]
  obtain ⟨hE_c, hD_c⟩ := continuousOn_neumannEnergy_and_dissip ht hF hf nodesX nodesY hR hΨ
  have henergy := energy_ode_integral_formula
    (E := fun Φ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L Φ))
    (D := fun Φ ↦ neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f Φ))
    ht hE_c hD_c (fun τ hτ ↦ (hsol τ hτ).2)
  exact ⟨hduh, hphys, by linarith [henergy]⟩
/-- Repaired 2D Sylvester Duhamel formula directly for weak Shen--Legendre Galerkin trajectories
satisfying `IsNeumannCHWeakSemidiscrete` (`0 < L`, `t₀ ≤ t₁`). -/
theorem duhamel_of_isNeumannCHWeakSemidiscrete (hL : 0 < L) (ht : t₀ ≤ t₁) (hF : Continuous F)
    (hf : Continuous f) (hR : ContinuousOn R (Set.Icc t₀ t₁))
    (hΨ : ∀ i j, ContinuousOn (fun τ ↦ Ψ τ i j) (Set.Icc t₀ t₁))
    (hsol : IsNeumannCHWeakSemidiscrete L ε s θ F f nodesX nodesY R Ψ (Set.Ioo t₀ t₁)) :
    (∀ k l : Fin (m + 1), R t₁ * neumannPhysToModal L m (Ψ t₁) k l =
        Real.exp ((t₁ - t₀) * neumannSylvesterSymbol L ε s m k l) *
            (R t₀ * neumannPhysToModal L m (Ψ t₀) k l) -
          ∫ τ in t₀..t₁, Real.exp ((t₁ - τ) * neumannSylvesterSymbol L ε s m k l) *
            neumannNonlinearForcing L s nodesX nodesY f (R τ • Ψ τ) k l) ∧
    R t₁ • Ψ t₁ = neumannModalToPhys L m (neumannDuhamelModal L ε s t₀ t₁ nodesX nodesY f R Ψ) ∧
    neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R t₁ • Ψ t₁)) + θ * (R t₁) ^ 2 =
      neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R t₀ • Ψ t₀)) + θ * (R t₀) ^ 2 -
        ∫ τ in t₀..t₁,
          neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R τ • Ψ τ)) :=
  duhamel_of_isNeumannCHModalSemidiscrete hL ht hF hf hR hΨ
    ((isNeumannCHWeakSemidiscrete_iff_modal hL ε s θ F f nodesX nodesY R Ψ _).mp hsol)
end DuhamelFormulas

end ModalDecouplingAndDuhamel

/-! ### 2. Fully Discrete Neumann Cahn--Hilliard TDSR-ETD Scheme, Energy, and Mass Conservation -/

section FullyDiscreteScheme

/-- Discrete Ginzburg--Landau free energy $E[\phi_N]$ on $[0, L]^2$. -/
def neumannDiscreteEnergy (L ε : ℝ) (F : ℝ → ℝ) {m : ℕ}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L Φ)
theorem neumannDiscreteEnergy_def (L ε : ℝ) (F : ℝ → ℝ) {m : ℕ}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannDiscreteEnergy L ε F Φ =
      neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L Φ) := by rfl
/-- Lower bound `c * L ^ 2 ≤ neumannDiscreteEnergy L ε F Φ` (`0 ≤ L`). -/
theorem neumannDiscreteEnergy_lower_bound {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) {F : ℝ → ℝ}
    (hF_cont : Continuous F) {c : ℝ} (hF : ∀ u, c ≤ F u) {m : ℕ}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : c * L ^ 2 ≤ neumannDiscreteEnergy L ε F Φ := by
  have hcu : Continuous (Function.uncurry fun x y ↦ F (neumannGalerkinField L Φ x y)) :=
    hF_cont.comp (continuous_uncurry_neumannGalerkinField L Φ)
  have hy (x : ℝ) :
      (∫ _ in (0 : ℝ)..L, c) ≤ ∫ y in (0 : ℝ)..L, F (neumannGalerkinField L Φ x y) :=
    intervalIntegral.integral_mono hL intervalIntegrable_const
      ((hcu.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L) fun y ↦ hF _
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hy
  have hContX :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcu 0 L
  have hx : (∫ _ in (0 : ℝ)..L, L * c) ≤
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (neumannGalerkinField L Φ x y) :=
    intervalIntegral.integral_mono hL intervalIntegrable_const (hContX.intervalIntegrable 0 L) hy
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hx
  have hdir := mul_nonneg (by positivity : 0 ≤ ε ^ 2 / 2)
    (neumannDirichletEnergy_nonneg hL (neumannGalerkinField L Φ))
  rw [neumannDiscreteEnergy_def, neumannGinzburgLandauEnergy_def]; nlinarith
/-- Nonnegativity `0 ≤ neumannDiscreteEnergy L ε doubleWellPotential Φ` (`0 ≤ L`). -/
theorem neumannDiscreteEnergy_doubleWell_nonneg {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) {m : ℕ}
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    0 ≤ neumannDiscreteEnergy L ε doubleWellPotential Φ := by
  simpa using neumannDiscreteEnergy_lower_bound hL ε
    (Differentiable.continuous fun u ↦ (doubleWellPotential_hasDerivAt u).differentiableAt)
    doubleWellPotential_nonneg Φ

/-- Modified discrete Ginzburg--Landau energy $\mathcal{E}_\theta(R, \Psi) = E[R \bullet \Psi] +
\theta (R^2 - 1)$ on $[0, L]^2$. -/
def neumannModifiedEnergy (L ε θ : ℝ) (F : ℝ → ℝ) {m : ℕ} (R : ℝ)
    (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  modifiedTDSREnergy (neumannDiscreteEnergy L ε F) θ R (R • Ψ)
theorem neumannModifiedEnergy_def (L ε θ : ℝ) (F : ℝ → ℝ) {m : ℕ} (R : ℝ)
    (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModifiedEnergy L ε θ F R Ψ =
      modifiedTDSREnergy (neumannDiscreteEnergy L ε F) θ R (R • Ψ) := by rfl
theorem neumannModifiedEnergy_eq (L ε θ : ℝ) (F : ℝ → ℝ) {m : ℕ} (R : ℝ)
    (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannModifiedEnergy L ε θ F R Ψ =
      neumannDiscreteEnergy L ε F (R • Ψ) + θ * (R ^ 2 - 1) :=
  modifiedTDSREnergy_def (neumannDiscreteEnergy L ε F) θ R (R • Ψ)
/-- Consistency gap bound between `neumannModifiedEnergy` and `neumannDiscreteEnergy` when
`|R - 1| ≤ C * τ ^ (r + 1)`. -/
theorem abs_neumannModifiedEnergy_sub_le (L ε θ : ℝ) (F : ℝ → ℝ) {m r : ℕ} (R : ℝ)
    (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {C τ : ℝ} (hR : |R - 1| ≤ C * τ ^ (r + 1)) :
    |neumannModifiedEnergy L ε θ F R Ψ - neumannDiscreteEnergy L ε F (R • Ψ)| ≤
      |θ| * (2 + C * τ ^ (r + 1)) * (C * τ ^ (r + 1)) :=
  abs_modifiedTDSREnergy_sub_le (neumannDiscreteEnergy L ε F) θ R (R • Ψ) hR
/-- Squared $L^2([0, L]^2)$ gradient seminorm $\|\nabla \mu_N(\Phi)\|^2$ of `neumannChemPot2D`. -/
def neumannChemPotDissipation (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f Φ)
theorem neumannChemPotDissipation_def (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ)
    (nodesY : Fin nY → ℝ) (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannChemPotDissipation L ε s nodesX nodesY f Φ =
      neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f Φ) := by rfl
/-- Nonnegativity of `neumannChemPotDissipation` for `0 ≤ L`. -/
theorem neumannChemPotDissipation_nonneg {L : ℝ} (hL : 0 ≤ L) (ε s : ℝ) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (f : ℝ → ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    0 ≤ neumannChemPotDissipation L ε s nodesX nodesY f Φ := neumannDirichletEnergy_nonneg hL _
section StepDefinitions
variable (L ε s θ : ℝ) (F f : ℝ → ℝ) {m nX nY r : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
  (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (RPrev RNext : ℝ)
  (ΨPrev ΨNext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (RPast : Fin r → ℝ) (ΨPast : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
/-- Fully discrete $(r + 1)$-st order homogeneous Neumann Cahn--Hilliard TDSR-ETD step relation
coupling the modal ETD Adams--Moulton update with the clamped scalar dissipation balance. -/
def IsNeumannTDSRETDStep : Prop :=
  (∀ k l : Fin (m + 1), RNext * neumannPhysToModal L m ΨNext k l =
      Real.exp (τ₁ * neumannSylvesterSymbol L ε s m k l) *
          (RPrev * neumannPhysToModal L m ΨPrev k l) -
        etdModeQuad tₙ (tₙ + τ₁) (neumannSylvesterSymbol L ε s m k l) nodes (fun j ↦
          neumannNonlinearForcing L s nodesX nodesY f
            (((Fin.cons RNext RPast : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ΨNext ΨPast : Fin (r + 1) → _) j)) k l)) ∧
  neumannDiscreteEnergy L ε F (RNext • ΨNext) -
      neumannDiscreteEnergy L ε F (RPrev • ΨPrev) + θ * (RNext ^ 2 - RPrev ^ 2) =
    -max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦ neumannChemPotDissipation L ε s nodesX nodesY f
        (((Fin.cons RNext RPast : Fin (r + 1) → ℝ) j) •
          ((Fin.cons ΨNext ΨPast : Fin (r + 1) → _) j)))) 0
@[simp, grind =] theorem isNeumannTDSRETDStep_iff :
    IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext RPast ΨPast ↔
      (∀ k l : Fin (m + 1), RNext * neumannPhysToModal L m ΨNext k l =
          Real.exp (τ₁ * neumannSylvesterSymbol L ε s m k l) *
              (RPrev * neumannPhysToModal L m ΨPrev k l) -
            etdModeQuad tₙ (tₙ + τ₁) (neumannSylvesterSymbol L ε s m k l) nodes (fun j ↦
              neumannNonlinearForcing L s nodesX nodesY f
                (((Fin.cons RNext RPast : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ΨNext ΨPast : Fin (r + 1) → _) j)) k l)) ∧
      neumannDiscreteEnergy L ε F (RNext • ΨNext) -
          neumannDiscreteEnergy L ε F (RPrev • ΨPrev) + θ * (RNext ^ 2 - RPrev ^ 2) =
        -max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦
            neumannChemPotDissipation L ε s nodesX nodesY f
              (((Fin.cons RNext RPast : Fin (r + 1) → ℝ) j) •
                ((Fin.cons ΨNext ΨPast : Fin (r + 1) → _) j)))) 0 := by rfl
/-- Concrete quartic double-well specialization of `IsNeumannTDSRETDStep`. -/
def IsDoubleWellNeumannTDSRETDStep : Prop :=
  IsNeumannTDSRETDStep L ε s θ doubleWellPotential doubleWellDeriv nodesX nodesY
    tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext RPast ΨPast
@[simp, grind =] theorem isDoubleWellNeumannTDSRETDStep_iff :
    IsDoubleWellNeumannTDSRETDStep L ε s θ nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast ↔ IsNeumannTDSRETDStep L ε s θ doubleWellPotential doubleWellDeriv nodesX nodesY
      tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext RPast ΨPast := by rfl
end StepDefinitions
/-- Example 4.1 homogeneous Neumann Cahn--Hilliard initial profile (`ETD-TDSR.tex`, line 601)
$\phi_0(x, y) = 0.1(\cos 3x \cos 2y + \cos 5x \cos 5y)$ in centered coordinates on $(-1, 1)^2$. -/
def example41NeumannInit (x y : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (Real.cos (3 * x) * Real.cos (2 * y) + Real.cos (5 * x) * Real.cos (5 * y))
theorem example41NeumannInit_apply (x y : ℝ) :
    example41NeumannInit x y = (1 / 10 : ℝ) *
      (Real.cos (3 * x) * Real.cos (2 * y) + Real.cos (5 * x) * Real.cos (5 * y)) := by rfl
/-- Affine-shifted Example 4.1 Neumann initial profile $(x, y) \mapsto \phi_0(x - 1, y - 1)$ on
Section 2.2's box $(0, L)^2$ at $L = 2$ corresponding to $(-1, 1)^2$. -/
def example41NeumannInitShifted (x y : ℝ) : ℝ := example41NeumannInit (x - 1) (y - 1)
theorem example41NeumannInitShifted_apply (x y : ℝ) :
    example41NeumannInitShifted x y = example41NeumannInit (x - 1) (y - 1) := by rfl
section OneStepProperties
variable {L ε s θ : ℝ} {F f : ℝ → ℝ} {m nX nY r : ℕ} {nodesX : Fin nX → ℝ} {nodesY : Fin nY → ℝ}
  {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ} {RPrev RNext : ℝ}
  {ΨPrev ΨNext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {RPast : Fin r → ℝ} {ΨPast : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
/-- Original discrete energy dissipation at $\theta = 0$ for any step of `IsNeumannTDSRETDStep`. -/
theorem neumannDiscreteEnergy_le_of_step_zero
    (hstep : IsNeumannTDSRETDStep L ε s 0 F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast) :
    neumannDiscreteEnergy L ε F (RNext • ΨNext) ≤ neumannDiscreteEnergy L ε F (RPrev • ΨPrev) := by
  linarith [le_of_eq_of_le hstep.2 (neg_nonpos.mpr (le_max_right _ 0))]
/-- Unconditional modified energy dissipation across every step of `IsNeumannTDSRETDStep`. -/
theorem neumannModifiedEnergy_le_of_step
    (hstep : IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast) :
    neumannModifiedEnergy L ε θ F RNext ΨNext ≤ neumannModifiedEnergy L ε θ F RPrev ΨPrev := by
  rw [neumannModifiedEnergy_eq, neumannModifiedEnergy_eq]
  linarith [le_of_eq_of_le hstep.2 (neg_nonpos.mpr (le_max_right _ 0))]
/-- Unconditional modified energy dissipation for `IsDoubleWellNeumannTDSRETDStep`. -/
theorem doubleWell_neumannModifiedEnergy_le_of_step
    (hstep : IsDoubleWellNeumannTDSRETDStep L ε s θ nodesX nodesY tₙ τ₁ nodes RPrev RNext
      ΨPrev ΨNext RPast ΨPast) :
    neumannModifiedEnergy L ε θ doubleWellPotential RNext ΨNext ≤
      neumannModifiedEnergy L ε θ doubleWellPotential RPrev ΨPrev :=
  neumannModifiedEnergy_le_of_step hstep
/-- Exact physical `(0, 0)` mode conservation `RNext * ΨNext 0 0 = RPrev * ΨPrev 0 0` (`0 < L`). -/
theorem neumann_zero_mode_eq_of_step (hL : 0 < L)
    (hstep : IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast) : RNext * ΨNext 0 0 = RPrev * ΨPrev 0 0 := by
  have h00 := hstep.1 0 0
  simp only [neumannSylvesterSymbol_zero_zero, mul_zero, Real.exp_zero, one_mul,
    neumannNonlinearForcing_zero_zero, etdModeQuad_def, Finset.sum_const_zero, sub_zero,
    neumannPhysToModal_zero_zero hL] at h00
  exact mul_left_cancel₀ hL.ne' (by linarith)
/-- Scaled zero-mode mass identity `L ^ 2 * (RNext * ΨNext 0 0) = L ^ 2 * (RPrev * ΨPrev 0 0)`. -/
theorem neumann_scaled_zero_mode_eq_of_step (hL : 0 < L)
    (hstep : IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast) : L ^ 2 * (RNext * ΨNext 0 0) = L ^ 2 * (RPrev * ΨPrev 0 0) :=
  congr_arg (L ^ 2 * ·) (neumann_zero_mode_eq_of_step hL hstep)
/-- One-step exact 2D box-integral mass conservation over `[0, L]²` (`0 < L`). -/
theorem neumann_integral_eq_of_step (hL : 0 < L)
    (hstep : IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RNext ΨPrev ΨNext
      RPast ΨPast) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (RNext • ΨNext) x y) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (RPrev • ΨPrev) x y := by
  rw [neumannGalerkinField_integral hL, neumannGalerkinField_integral hL]
  simp only [Matrix.smul_apply, smul_eq_mul]; exact neumann_scaled_zero_mode_eq_of_step hL hstep
end OneStepProperties
section MultiStepProperties
variable {L ε s θ : ℝ} {F f : ℝ → ℝ} {m nX nY : ℕ} {nodesX : Fin nX → ℝ} {nodesY : Fin nY → ℝ}
  {rSeq : ℕ → ℕ} {tSeq τSeq : ℕ → ℝ} {nodesSeq : ∀ k, Fin (rSeq k + 1) → ℝ}
  {RPastSeq : ∀ k, Fin (rSeq k) → ℝ}
  {ΨPastSeq : ∀ k, Fin (rSeq k) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {RSeq : ℕ → ℝ} {ΨSeq : ℕ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
/-- Multi-step antitonicity of `neumannModifiedEnergy` along any step trajectory. -/
theorem neumannModifiedEnergy_antitone_of_steps
    (hsteps : ∀ k, IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY (tSeq k) (τSeq k) (nodesSeq k)
      (RSeq k) (RSeq (k + 1)) (ΨSeq k) (ΨSeq (k + 1)) (RPastSeq k) (ΨPastSeq k)) :
    Antitone (fun n ↦ neumannModifiedEnergy L ε θ F (RSeq n) (ΨSeq n)) :=
  modifiedTDSREnergy_antitone_of_step (φ := fun n ↦ RSeq n • ΨSeq n)
    fun k ↦ neumannModifiedEnergy_le_of_step (hsteps k)
/-- Uniform $(R^n)^2$ coercivity bound along any step trajectory (`0 ≤ L`, `0 < θ`). -/
theorem neumann_factor_sq_le_of_steps {c : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ) (hF_cont : Continuous F)
    (hF : ∀ u, c ≤ F u)
    (hsteps : ∀ k, IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY (tSeq k) (τSeq k) (nodesSeq k)
      (RSeq k) (RSeq (k + 1)) (ΨSeq k) (ΨSeq (k + 1)) (RPastSeq k) (ΨPastSeq k)) (n : ℕ) :
    (RSeq n) ^ 2 ≤ 1 + (neumannModifiedEnergy L ε θ F (RSeq 0) (ΨSeq 0) - c * L ^ 2) / θ :=
  factor_sq_le_of_dissipative hθ (neumannDiscreteEnergy_lower_bound hL ε hF_cont hF)
    (φ := fun k ↦ RSeq k • ΨSeq k) (fun k ↦ neumannModifiedEnergy_le_of_step (hsteps k)) n
/-- Unconditional $(R^n)^2$ coercivity bound for `IsDoubleWellNeumannTDSRETDStep` (`0 ≤ L`,
`0 < θ`). -/
theorem doubleWell_neumann_factor_sq_le_of_steps (hL : 0 ≤ L) (hθ : 0 < θ)
    (hsteps : ∀ k, IsDoubleWellNeumannTDSRETDStep L ε s θ nodesX nodesY (tSeq k) (τSeq k)
      (nodesSeq k) (RSeq k) (RSeq (k + 1)) (ΨSeq k) (ΨSeq (k + 1)) (RPastSeq k) (ΨPastSeq k))
    (n : ℕ) :
    (RSeq n) ^ 2 ≤ 1 + neumannModifiedEnergy L ε θ doubleWellPotential (RSeq 0) (ΨSeq 0) / θ := by
  simpa using neumann_factor_sq_le_of_steps hL hθ
    (Differentiable.continuous fun u ↦ (doubleWellPotential_hasDerivAt u).differentiableAt)
    doubleWellPotential_nonneg hsteps n
/-- Multi-step exact 2D box-integral mass conservation across variable steps (`0 < L`). -/
theorem neumann_integral_eq_initial_of_steps (hL : 0 < L)
    (hsteps : ∀ k, IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY (tSeq k) (τSeq k) (nodesSeq k)
      (RSeq k) (RSeq (k + 1)) (ΨSeq k) (ΨSeq (k + 1)) (RPastSeq k) (ΨPastSeq k)) (n : ℕ) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (RSeq n • ΨSeq n) x y) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (RSeq 0 • ΨSeq 0) x y := by
  induction n with
  | zero => rfl
  | succ k ih => exact (neumann_integral_eq_of_step hL (hsteps k)).trans ih
end MultiStepProperties
end FullyDiscreteScheme
/-! ### 3. Picard Iteration Decoupling, Solvability, and Genuinely Nonzero Step Witnesses -/
section PicardAndWitnesses
section PicardDefs
variable (L ε s θ : ℝ) (F f : ℝ → ℝ) {m nX nY r : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
  (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (RPrev : ℝ) (ΨPrev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (RPast : Fin r → ℝ) (ΨPast : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (RIter : ℝ) (ΨIter : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  (RNextIter : ℝ) (ΨNextIter : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
/-- Scalar Picard update step for `RNextIter` freezing `ΨIter` and the dissipation quadrature. -/
def IsNeumannPicardScalarStep : Prop :=
  IsPicardScalarStep (neumannDiscreteEnergy L ε F)
    (neumannChemPotDissipation L ε s nodesX nodesY f) θ tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
    RIter ΨIter RNextIter
@[simp, grind =] theorem isNeumannPicardScalarStep_iff :
    IsNeumannPicardScalarStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      RIter ΨIter RNextIter ↔ IsPicardScalarStep (neumannDiscreteEnergy L ε F)
      (neumannChemPotDissipation L ε s nodesX nodesY f) θ tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      RIter ΨIter RNextIter := by rfl
/-- Decoupled modal linear Picard update step for `ΨNextIter` using updated `RNextIter` paired with
frozen `ΨIter` inside the leading nonlinear forcing quadrature node. -/
def IsNeumannPicardModeStep : Prop :=
  ∀ k l : Fin (m + 1), RNextIter * neumannPhysToModal L m ΨNextIter k l =
    Real.exp (τ₁ * neumannSylvesterSymbol L ε s m k l) *
        (RPrev * neumannPhysToModal L m ΨPrev k l) -
      etdModeQuad tₙ (tₙ + τ₁) (neumannSylvesterSymbol L ε s m k l) nodes (fun j ↦
        neumannNonlinearForcing L s nodesX nodesY f
          (((Fin.cons RNextIter RPast : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ΨIter ΨPast : Fin (r + 1) → _) j)) k l)
@[simp, grind =] theorem isNeumannPicardModeStep_iff :
    IsNeumannPicardModeStep L ε s f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      ΨIter RNextIter ΨNextIter ↔
    ∀ k l : Fin (m + 1), RNextIter * neumannPhysToModal L m ΨNextIter k l =
      Real.exp (τ₁ * neumannSylvesterSymbol L ε s m k l) *
          (RPrev * neumannPhysToModal L m ΨPrev k l) -
        etdModeQuad tₙ (tₙ + τ₁) (neumannSylvesterSymbol L ε s m k l) nodes (fun j ↦
          neumannNonlinearForcing L s nodesX nodesY f
            (((Fin.cons RNextIter RPast : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ΨIter ΨPast : Fin (r + 1) → _) j)) k l) := by rfl
/-- Coupled Picard iteration step combining scalar and modal updates. -/
def IsNeumannPicardStep : Prop :=
  IsNeumannPicardScalarStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      RIter ΨIter RNextIter ∧
    IsNeumannPicardModeStep L ε s f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      ΨIter RNextIter ΨNextIter
@[simp, grind =] theorem isNeumannPicardStep_iff :
    IsNeumannPicardStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
      RIter ΨIter RNextIter ΨNextIter ↔
    IsNeumannPicardScalarStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
        RIter ΨIter RNextIter ∧
      IsNeumannPicardModeStep L ε s f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
        ΨIter RNextIter ΨNextIter := by rfl
/-- Fixed points of `IsNeumannPicardStep` coincide with solutions of `IsNeumannTDSRETDStep`. -/
theorem isNeumannPicardStep_self_iff_step (RStar : ℝ)
    (ΨStar : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    IsNeumannPicardStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
        RStar ΨStar RStar ΨStar ↔
      IsNeumannTDSRETDStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes RPrev RStar ΨPrev ΨStar
        RPast ΨPast := by
  rw [isNeumannPicardStep_iff, isNeumannPicardScalarStep_iff, isPicardScalarStep_iff,
    isNeumannPicardModeStep_iff, isNeumannTDSRETDStep_iff]
  exact ⟨fun ⟨hsc, hmodes⟩ ↦ ⟨hmodes, by linarith⟩, fun ⟨hmodes, hbal⟩ ↦ ⟨by linarith, hmodes⟩⟩
end PicardDefs
section PicardSolvability
variable {L ε s θ tₙ τ₁ : ℝ} {m nX nY r : ℕ} {nodesX : Fin nX → ℝ} {nodesY : Fin nY → ℝ}
  {nodes : Fin (r + 1) → ℝ} {RPrev : ℝ} {ΨPrev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {RPast : Fin r → ℝ} {ΨPast : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {RIter : ℝ} {ΨIter : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
/-- Existence of a nonnegative scalar root `RNextIter ≥ 0` solving `IsNeumannPicardScalarStep` when
`0 ≤ L`, `0 < θ`, `F` is continuous and bounded below by `c`, and `E[0]` does not exceed the
dissipated right-hand side. -/
theorem exists_nonneg_neumannPicardScalarRoot_of_theta_pos {c : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ)
    {F f : ℝ → ℝ} (hF_cont : Continuous F) (hF : ∀ u, c ≤ F u)
    (h0 : neumannDiscreteEnergy L ε F (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ≤
      neumannDiscreteEnergy L ε F (RPrev • ΨPrev) + θ * RPrev ^ 2 -
        max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦ neumannChemPotDissipation L ε s nodesX nodesY
          f (((Fin.cons RIter RPast : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ΨIter ΨPast : Fin (r + 1) → _) j)))) 0) :
    ∃ RNextIter ≥ 0, IsNeumannPicardScalarStep L ε s θ F f nodesX nodesY tₙ τ₁ nodes
      RPrev ΨPrev RPast ΨPast RIter ΨIter RNextIter := by
  have hray_cont : Continuous fun R : ℝ ↦ neumannDiscreteEnergy L ε F (R • ΨIter) := by
    simp_rw [neumannDiscreteEnergy_def, neumannGinzburgLandauEnergy_def,
      neumannDirichletEnergy_galerkin, neumannGalerkinField_smul]
    refine (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
      (continuous_id.mul continuous_const).mul ?_)).add ?_
    · simp_rw [Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      exact (continuous_id.mul continuous_const).add (continuous_id.mul continuous_const)
    · exact continuous_box_integral L (fun R x y ↦ F (R * neumannGalerkinField L ΨIter x y))
        (hF_cont.comp ((continuous_fst.comp continuous_fst).mul
          ((continuous_uncurry_neumannGalerkinField L ΨIter).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  exact exists_nonneg_picardScalarRoot_of_theta_pos hθ hray_cont.continuousOn
    (fun R _ ↦ neumannDiscreteEnergy_lower_bound hL ε hF_cont hF (R • ΨIter)) h0
/-- Existence of a nonnegative scalar Picard root for the quartic double-well potential when
`0 ≤ L`, `0 < θ`, and `L ^ 2 / 4` does not exceed the dissipated right-hand side. -/
theorem exists_nonneg_doubleWell_neumannPicardScalarRoot (hL : 0 ≤ L) (hθ : 0 < θ)
    (h0 : L ^ 2 / 4 ≤
      neumannDiscreteEnergy L ε doubleWellPotential (RPrev • ΨPrev) + θ * RPrev ^ 2 -
        max (etdScalarQuad tₙ (tₙ + τ₁) nodes (fun j ↦ neumannChemPotDissipation L ε s nodesX nodesY
          doubleWellDeriv (((Fin.cons RIter RPast : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ΨIter ΨPast : Fin (r + 1) → _) j)))) 0) :
    ∃ RNextIter ≥ 0, IsNeumannPicardScalarStep L ε s θ doubleWellPotential doubleWellDeriv
      nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast RIter ΨIter RNextIter := by
  have hE0 : neumannDiscreteEnergy L ε doubleWellPotential
      (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = L ^ 2 / 4 := by
    rw [neumannDiscreteEnergy_def, neumannGinzburgLandauEnergy_def,
      funext₂ (neumannGalerkinField_zero L), neumannDirichletEnergy_zero_fun, mul_zero, zero_add]
    simp only [doubleWellPotential_def, zero_pow two_ne_zero, zero_sub, even_two.neg_pow, one_pow,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  exact exists_nonneg_neumannPicardScalarRoot_of_theta_pos hL hθ
    (Differentiable.continuous fun u ↦ (doubleWellPotential_hasDerivAt u).differentiableAt)
    doubleWellPotential_nonneg (hE0.symm ▸ h0)
/-- Unique linear solvability of `IsNeumannPicardModeStep` (`0 < L`, `RNextIter ≠ 0`). -/
theorem existsUnique_neumannPicardModeStep_of_ne_zero (hL : 0 < L) (ε s : ℝ) (f : ℝ → ℝ)
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (RPrev : ℝ) (ΨPrev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (RPast : Fin r → ℝ) (ΨPast : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ΨIter : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {RNextIter : ℝ} (hR : RNextIter ≠ 0) :
    ∃! ΨNextIter : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      IsNeumannPicardModeStep L ε s f nodesX nodesY tₙ τ₁ nodes RPrev ΨPrev RPast ΨPast
        ΨIter RNextIter ΨNextIter := by
  let modalSol : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k l ↦ RNextIter⁻¹ *
    (Real.exp (τ₁ * neumannSylvesterSymbol L ε s m k l) *
        (RPrev * neumannPhysToModal L m ΨPrev k l) -
      etdModeQuad tₙ (tₙ + τ₁) (neumannSylvesterSymbol L ε s m k l) nodes (fun j ↦
        neumannNonlinearForcing L s nodesX nodesY f
          (((Fin.cons RNextIter RPast : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ΨIter ΨPast : Fin (r + 1) → _) j)) k l))
  refine ⟨neumannModalToPhys L m modalSol, ?_, fun Ψ' hΨ' ↦ ?_⟩
  · dsimp only; rw [isNeumannPicardModeStep_iff]; intro k l
    rw [neumannPhysToModal_neumannModalToPhys hL]
    dsimp only [modalSol]; rw [Matrix.of_apply, mul_inv_cancel_left₀ hR]
  · dsimp only at hΨ'; rw [isNeumannPicardModeStep_iff] at hΨ'
    rw [← neumannModalToPhys_neumannPhysToModal hL m Ψ', show neumannPhysToModal L m Ψ' = modalSol
      by ext k l; rw [← inv_mul_cancel_left₀ hR (neumannPhysToModal L m Ψ' k l), hΨ' k l]
         dsimp only [modalSol]; rw [Matrix.of_apply]]
end PicardSolvability
private def witnessNodes4 (L : ℝ) (i : Fin 4) : ℝ := (i.1 : ℝ) * (L / 3)
private def witnessPurePhase1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
private lemma injective_witnessNodes4 {L : ℝ} (hL : 0 < L) :
    Function.Injective (witnessNodes4 L) := fun i j hij ↦ by
  dsimp only [witnessNodes4] at hij
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by positivity : L / 3 ≠ 0) hij))
private lemma purePhase1_properties {L : ℝ} (hL : 0 < L) :
    witnessPurePhase1 ≠ 0 ∧ (∀ x y, neumannGalerkinField L witnessPurePhase1 x y = 1) ∧
      neumannPhysToModal L 1 witnessPurePhase1 =
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then L else 0) ∧
      neumannChemPotMatrix L 1 2 (witnessNodes4 L) (witnessNodes4 L)
        doubleWellDeriv witnessPurePhase1 = 0 ∧
      ∀ k l : Fin 2, neumannNonlinearForcing L 2 (witnessNodes4 L) (witnessNodes4 L)
        doubleWellDeriv witnessPurePhase1 k l = 0 := by
  have hΨ₁_ne : witnessPurePhase1 ≠ 0 := fun h0 ↦ by
    have h := congr_fun₂ h0 0 0; simp [witnessPurePhase1] at h
  have hfield (x y : ℝ) : neumannGalerkinField L witnessPurePhase1 x y = 1 := by
    rw [neumannGalerkinField_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessPurePhase1]
  let Ψbar₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then L else 0
  have hmod_eq : neumannModalToPhys L 1 Ψbar₁ = witnessPurePhase1 := by
    ext i j
    rw [neumannModalToPhys_def, neumannEigenMatrix1D_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.transpose_apply]
    have hP00 := shenNeumannEigenMatrix_zero_zero L 1
    have hP01 : shenNeumannEigenMatrix L 1 0 1 = 0 := shenNeumannEigenMatrix_zero_succ L (0 : Fin 1)
    have hP10 : shenNeumannEigenMatrix L 1 1 0 = 0 := shenNeumannEigenMatrix_succ_zero L (0 : Fin 1)
    have hsqrt : (Real.sqrt L)⁻¹ * L * (Real.sqrt L)⁻¹ = 1 := by
      rw [show (Real.sqrt L)⁻¹ * L * (Real.sqrt L)⁻¹ = L / (Real.sqrt L * Real.sqrt L) by ring,
        Real.mul_self_sqrt hL.le, div_self hL.ne']
    fin_cases i <;> fin_cases j <;> simp [Ψbar₁, witnessPurePhase1, hP00, hP01, hP10, hsqrt]
  have hphys_to_mod : neumannPhysToModal L 1 witnessPurePhase1 = Ψbar₁ := by
    rw [← hmod_eq, neumannPhysToModal_neumannModalToPhys hL]
  have hSΨ : neumannStiff1D L 1 * witnessPurePhase1 = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : neumannStiff1D L 1 1 0 = 0 := (isDiag_neumannStiff1D hL 1) (by decide)
    fin_cases i <;> fin_cases j <;> simp [witnessPurePhase1, neumannStiff1D_zero_zero, h10]
  have hΨS : witnessPurePhase1 * neumannStiff1D L 1 = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : neumannStiff1D L 1 0 1 = 0 := (isDiag_neumannStiff1D hL 1) (by decide)
    fin_cases i <;> fin_cases j <;> simp [witnessPurePhase1, neumannStiff1D_zero_zero, h01]
  have hdw1 : doubleWellDeriv 1 = 0 := by rw [doubleWellDeriv_def]; ring
  have hnodes := injective_witnessNodes4 hL
  have hchem0 : neumannChemPotMatrix L 1 2 (witnessNodes4 L) (witnessNodes4 L)
      doubleWellDeriv witnessPurePhase1 = 0 := by
    rw [neumannChemPotMatrix_eq_unshifted hL 1 2 (by decide) (by decide) hnodes hnodes
      doubleWellDeriv witnessPurePhase1,
      show (fun x y ↦ doubleWellDeriv (neumannGalerkinField L witnessPurePhase1 x y)) =
        fun _ _ ↦ 0 by ext x y; rw [hfield, hdw1],
      show (neumannMass1D L 1)⁻¹ * neumannStiff1D L 1 * witnessPurePhase1 = 0 by
        rw [Matrix.mul_assoc, hSΨ, Matrix.mul_zero],
      hΨS, Matrix.zero_mul, add_zero, smul_zero, zero_add, neumannInterpLoadMatrix_zero,
      Matrix.mul_zero, Matrix.zero_mul]
  have hforc0 (k l : Fin 2) : neumannNonlinearForcing L 2 (witnessNodes4 L) (witnessNodes4 L)
      doubleWellDeriv witnessPurePhase1 k l = 0 := by
    rw [neumannNonlinearForcing_apply, neumannModalForcing_apply]
    have hstab : (fun x y ↦ stabilizedBulkTerm 2 doubleWellDeriv
        (neumannGalerkinField L witnessPurePhase1 x y)) =
        fun x y ↦ neumannGalerkinField L ((-2 : ℝ) • witnessPurePhase1) x y := by
      ext x y; rw [hfield, stabilizedBulkTerm_apply, hdw1, neumannGalerkinField_smul, hfield]; ring
    have hload : neumannInterpLoadMatrix L 1 (witnessNodes4 L) (witnessNodes4 L)
        (neumannGalerkinField L ((-2 : ℝ) • witnessPurePhase1)) =
        (-2 : ℝ) • (neumannMass1D L 1 * witnessPurePhase1 * neumannMass1D L 1) := by
      ext a b; rw [neumannInterpLoadMatrix_apply, Matrix.smul_apply, smul_eq_mul,
        ← neumannGalerkinField_test_mass, neumannL2Pairing_def, neumannL2Pairing_def]
      simp_rw [tensorLagrangeInterp2D_neumannGalerkinField L (by decide) (by decide) hnodes hnodes
        ((-2 : ℝ) • witnessPurePhase1), neumannGalerkinField_smul, mul_assoc,
        intervalIntegral.integral_const_mul]
    rw [hstab, hload, neumannLoadTransform_eq_transpose_mul hL,
      show (neumannEigenMatrix1D L 1).transpose *
          ((-2 : ℝ) • (neumannMass1D L 1 * witnessPurePhase1 * neumannMass1D L 1)) *
          neumannEigenMatrix1D L 1 = (-2 : ℝ) • Ψbar₁ by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← hphys_to_mod, neumannPhysToModal_def]
        simp only [Matrix.mul_assoc]]
    fin_cases k <;> fin_cases l <;> simp [Ψbar₁]
  exact ⟨hΨ₁_ne, hfield, hphys_to_mod, hchem0, hforc0⟩

/-- Genuinely nonzero positive and negative physical-basis step witnesses (`ΨPos ≠ 0`, `ΨNeg ≠ 0`)
for `IsDoubleWellNeumannTDSRETDStep` on `Matrix (Fin 2) (Fin 2) ℝ` (`0 < L`). -/
theorem exists_isDoubleWellNeumannTDSRETDStep_and_not {L : ℝ} (hL : 0 < L) :
    ∃ (nodes1D : Fin 4 → ℝ) (ΨPos ΨNeg : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective nodes1D ∧ (∀ i, nodes1D i ∈ Set.Icc 0 L) ∧ ΨPos ≠ 0 ∧
      IsDoubleWellNeumannTDSRETDStep L 1 2 1 nodes1D nodes1D 0 1 (etdAMNodes0 0 1)
        1 1 ΨPos ΨPos Fin.elim0 Fin.elim0 ∧ ΨNeg ≠ 0 ∧
      ¬ IsDoubleWellNeumannTDSRETDStep L 1 2 1 nodes1D nodes1D 0 1 (etdAMNodes0 0 1)
        1 1 ΨPos ΨNeg Fin.elim0 Fin.elim0 := by
  obtain ⟨hΨ₁_ne, _, hphys_mod, hchem0, hforc0⟩ := purePhase1_properties hL
  have hmem (i : Fin 4) : witnessNodes4 L i ∈ Set.Icc 0 L := by
    have hi : (i.1 : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
    exact ⟨by dsimp [witnessNodes4]; positivity, by dsimp [witnessNodes4]; nlinarith⟩
  have hstep : IsDoubleWellNeumannTDSRETDStep L 1 2 1 (witnessNodes4 L) (witnessNodes4 L) 0 1
      (etdAMNodes0 0 1) 1 1 witnessPurePhase1 witnessPurePhase1 Fin.elim0 Fin.elim0 := by
    rw [isDoubleWellNeumannTDSRETDStep_iff, isNeumannTDSRETDStep_iff]; refine ⟨fun k l ↦ ?_, ?_⟩
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, one_smul, hforc0, mul_zero,
        sub_zero, one_mul, one_mul, hphys_mod]
      fin_cases k <;> fin_cases l <;> simp
    · rw [etdScalarQuad_etdAMNodes0]; simp only [Fin.cons_zero, one_smul]
      rw [neumannChemPotDissipation_def, neumannChemPot2D_def, hchem0,
        funext₂ (neumannGalerkinField_zero L), neumannDirichletEnergy_zero_fun,
        mul_zero, max_self, neg_zero]; ring
  refine ⟨witnessNodes4 L, witnessPurePhase1, (2 : ℝ) • witnessPurePhase1,
    injective_witnessNodes4 hL, hmem, hΨ₁_ne, hstep, smul_ne_zero two_ne_zero hΨ₁_ne, fun hbad ↦ ?_⟩
  have hmass := neumann_zero_mode_eq_of_step hL hbad
  simp only [Matrix.smul_apply, smul_eq_mul, one_mul, witnessPurePhase1, Matrix.of_apply, and_self,
    ↓reduceIte] at hmass
  linarith
/-- Genuinely nonzero positive and negative physical-basis fixed-point witnesses (`ΨPos ≠ 0`,
`ΨNeg ≠ 0`) for `IsNeumannPicardStep` on the quartic double-well system (`0 < L`). -/
theorem exists_isNeumannPicardStep_and_not {L : ℝ} (hL : 0 < L) :
    ∃ (nodes1D : Fin 4 → ℝ) (ΨPos ΨNeg : Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective nodes1D ∧ ΨPos ≠ 0 ∧
      IsNeumannPicardStep L 1 2 1 doubleWellPotential doubleWellDeriv nodes1D nodes1D 0 1
        (etdAMNodes0 0 1) 1 ΨPos Fin.elim0 Fin.elim0 1 ΨPos 1 ΨPos ∧ ΨNeg ≠ 0 ∧
      ¬ IsNeumannPicardStep L 1 2 1 doubleWellPotential doubleWellDeriv nodes1D nodes1D 0 1
        (etdAMNodes0 0 1) 1 ΨPos Fin.elim0 Fin.elim0 1 ΨNeg 1 ΨNeg := by
  obtain ⟨nodes1D, ΨPos, ΨNeg, hinj, _, hPos_ne, hPos, hNeg_ne, hNeg⟩ :=
    exists_isDoubleWellNeumannTDSRETDStep_and_not hL
  exact ⟨nodes1D, ΨPos, ΨNeg, hinj, hPos_ne, (isNeumannPicardStep_self_iff_step ..).mpr hPos,
    hNeg_ne, fun h ↦ hNeg ((isNeumannPicardStep_self_iff_step ..).mp h)⟩
/-- Genuinely nonzero positive and negative trajectory witnesses (`ΨPos 0 ≠ 0`, `ΨNeg 0 ≠ 0`) for
`IsNeumannCHWeakSemidiscrete` on the quartic double-well system over `(0, 1)` (`0 < L`). -/
theorem exists_isNeumannCHWeakSemidiscrete_and_not {L : ℝ} (hL : 0 < L) :
    ∃ (nodes1D : Fin 4 → ℝ) (ΨPos ΨNeg : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective nodes1D ∧ ΨPos 0 ≠ 0 ∧
      IsNeumannCHWeakSemidiscrete L 1 2 1 doubleWellPotential doubleWellDeriv nodes1D nodes1D
        (fun _ ↦ 1) ΨPos (Set.Ioo 0 1) ∧ ΨNeg 0 ≠ 0 ∧
      ¬ IsNeumannCHWeakSemidiscrete L 1 2 1 doubleWellPotential doubleWellDeriv nodes1D nodes1D
        (fun _ ↦ 1) ΨNeg (Set.Ioo 0 1) := by
  obtain ⟨hΨ₁_ne, _, hphys_mod, hchem0, hforc0⟩ := purePhase1_properties hL
  refine ⟨witnessNodes4 L, fun _ ↦ witnessPurePhase1, fun t ↦ (t + 1) • witnessPurePhase1,
    injective_witnessNodes4 hL, hΨ₁_ne, ?_, by simpa using hΨ₁_ne, ?_⟩
  · rw [isNeumannCHWeakSemidiscrete_iff_modal hL, isNeumannCHModalSemidiscrete_iff]; intro t _
    simp only [one_smul, one_mul, one_pow, mul_one]
    rw [neumannChemPot2D_def, hchem0, funext₂ (neumannGalerkinField_zero L),
      neumannDirichletEnergy_zero_fun, neg_zero]
    refine ⟨fun k l ↦ ?_, hasDerivAt_const t _⟩
    rw [hforc0, sub_zero, show neumannSylvesterSymbol L 1 2 1 k l *
        neumannPhysToModal L 1 witnessPurePhase1 k l = 0 by
      rw [hphys_mod]; fin_cases k <;> fin_cases l <;> simp]
    exact hasDerivAt_const t _
  · rw [isNeumannCHWeakSemidiscrete_iff_modal hL, isNeumannCHModalSemidiscrete_iff]; intro hbad
    have hd1 := (hbad (1 / 2) ⟨by norm_num, by norm_num⟩).1 0 0
    simp only [one_mul, neumannSylvesterSymbol_zero_zero, zero_mul,
      neumannNonlinearForcing_zero_zero, sub_zero, neumannPhysToModal_smul,
      Matrix.smul_apply, smul_eq_mul] at hd1
    rw [neumannPhysToModal_zero_zero hL] at hd1
    have hΨ00 : witnessPurePhase1 0 0 = 1 := by simp [witnessPurePhase1]
    simp only [hΨ00, mul_one] at hd1
    have hd2 : HasDerivAt (fun τ : ℝ ↦ (τ + 1) * L) L (1 / 2) := by
      simpa only [one_mul] using ((hasDerivAt_id' (1 / 2)).add_const (1 : ℝ)).mul_const L
    exact hL.ne' (hd2.unique hd1)

private def witnessNodes6 (L : ℝ) (i : Fin 6) : ℝ := (i.1 : ℝ) * (L / 5)

private lemma injective_witnessNodes6 {L : ℝ} (hL : 0 < L) :
    Function.Injective (witnessNodes6 L) := fun i j hij ↦ by
  dsimp only [witnessNodes6] at hij
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (by positivity : L / 5 ≠ 0) hij))

/-- **Spatially non-constant, non-commuting ($m = 3$, $4 \times 4$ Shen--Legendre matrices,
$M S \ne S M$) positive and negative step witnesses** for `IsDoubleWellNeumannTDSRETDStep`
(`0 < L`): constructs `0 < θ`, `0 < RPos`, `0 < RNeg`, `ΨPrev`, `ΨPos ≠ 0` with zero spatial mean
(`ΨPos 0 0 = 0`), nonzero modal entry `(neumannPhysToModal L 3 ΨPos) 1 0 ≠ 0`, and nonzero
higher-degree physical coefficient `∃ i : Fin 3, ΨPos i.succ 0 ≠ 0` such that `(RPos, ΨPos)`
satisfies `IsDoubleWellNeumannTDSRETDStep` whereas `(RNeg, ΨNeg)` does not. -/
theorem exists_isDoubleWellNeumannTDSRETDStep_noncommuting_and_not {L : ℝ} (hL : 0 < L) :
    ∃ (θ RPos RNeg : ℝ) (nodes1D : Fin 6 → ℝ) (ΨPrev ΨPos ΨNeg : Matrix (Fin 4) (Fin 4) ℝ),
      neumannMass1D L 3 * neumannStiff1D L 3 ≠ neumannStiff1D L 3 * neumannMass1D L 3 ∧
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ Function.Injective nodes1D ∧
      (∀ i, nodes1D i ∈ Set.Icc 0 L) ∧ ΨPos ≠ 0 ∧ ΨNeg ≠ 0 ∧
      ΨPos 0 0 = 0 ∧ neumannPhysToModal L 3 ΨPos 1 0 ≠ 0 ∧ (∃ i : Fin 3, ΨPos i.succ 0 ≠ 0) ∧
      IsDoubleWellNeumannTDSRETDStep L 1 2 θ nodes1D nodes1D 0 1 (etdAMNodes0 0 1)
        1 RPos ΨPrev ΨPos Fin.elim0 Fin.elim0 ∧
      ¬ IsDoubleWellNeumannTDSRETDStep L 1 2 θ nodes1D nodes1D 0 1 (etdAMNodes0 0 1)
          1 RNeg ΨPrev ΨNeg Fin.elim0 Fin.elim0 := by
  have hmem (i : Fin 6) : witnessNodes6 L i ∈ Set.Icc 0 L := by
    have hi : (i.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ i.2
    exact ⟨by dsimp [witnessNodes6]; positivity, by dsimp [witnessNodes6]; nlinarith⟩
  let M₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l ↦ if k = 1 ∧ l = 0 then 1 else 0
  let Φ₁ : Matrix (Fin 4) (Fin 4) ℝ := neumannModalToPhys L 3 M₁
  have hΦ₁_mod : neumannPhysToModal L 3 Φ₁ = M₁ := neumannPhysToModal_neumannModalToPhys hL 3 M₁
  have hΦ₁_entry (i j : Fin 4) :
      Φ₁ i j = neumannEigenMatrix1D L 3 i 1 * neumannEigenMatrix1D L 3 j 0 := by
    dsimp only [Φ₁]; rw [neumannModalToPhys_def, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, M₁, Matrix.of_apply]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · intro b _ hb; simp [hb]
    · simp
  have hΦ₁_zero_row (j : Fin 4) : Φ₁ 0 j = 0 := by
    rw [hΦ₁_entry, neumannEigenMatrix1D_def]
    have h01 : shenNeumannEigenMatrix L 3 0 1 = 0 := shenNeumannEigenMatrix_zero_succ L (0 : Fin 3)
    rw [h01, zero_mul]
  have hΦ₁_succ_col (i : Fin 4) (j : Fin 3) : Φ₁ i j.succ = 0 := by
    rw [hΦ₁_entry, neumannEigenMatrix1D_def, shenNeumannEigenMatrix_succ_zero L j, mul_zero]
  have hΦ₁_ne : Φ₁ ≠ 0 := fun h0 ↦ by
    have h10 := congr_fun₂ hΦ₁_mod 1 0
    rw [h0, neumannPhysToModal_zero] at h10; simp [M₁] at h10
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l ↦
    Real.exp (-neumannSylvesterSymbol L 1 2 3 k l) *
      (M₁ k l + etdMoment 0 1 (neumannSylvesterSymbol L 1 2 3 k l) *
        neumannNonlinearForcing L 2 (witnessNodes6 L) (witnessNodes6 L) doubleWellDeriv Φ₁ k l)
  let ΨPrev : Matrix (Fin 4) (Fin 4) ℝ := neumannModalToPhys L 3 M₀
  have hΨPrev_mod : neumannPhysToModal L 3 ΨPrev = M₀ :=
    neumannPhysToModal_neumannModalToPhys hL 3 M₀
  let D₁ : ℝ :=
    neumannChemPotDissipation L 1 2 (witnessNodes6 L) (witnessNodes6 L) doubleWellDeriv Φ₁
  have hD₁_nn : 0 ≤ D₁ := neumannChemPotDissipation_nonneg hL.le 1 2 _ _ _ Φ₁
  let ΔE : ℝ := neumannDiscreteEnergy L 1 doubleWellPotential Φ₁ -
    neumannDiscreteEnergy L 1 doubleWellPotential ((1 : ℝ) • ΨPrev) + D₁
  let θ : ℝ := |ΔE| + 1
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hnum_pos : 0 < θ - ΔE := by dsimp only [θ]; linarith [le_abs_self ΔE]
  let RPos : ℝ := Real.sqrt ((θ - ΔE) / θ)
  have hRPos_pos : 0 < RPos := Real.sqrt_pos.2 (div_pos hnum_pos hθ_pos)
  have hRPos_sq : RPos ^ 2 = (θ - ΔE) / θ := Real.sq_sqrt (div_nonneg hnum_pos.le hθ_pos.le)
  let ΨPos : Matrix (Fin 4) (Fin 4) ℝ := RPos⁻¹ • Φ₁
  have hprod : RPos • ΨPos = Φ₁ := by
    dsimp only [ΨPos]; rw [smul_smul, mul_inv_cancel₀ hRPos_pos.ne', one_smul]
  have hΨPos_ne : ΨPos ≠ 0 := smul_ne_zero (inv_ne_zero hRPos_pos.ne') hΦ₁_ne
  have hΨPos_mod10 : neumannPhysToModal L 3 ΨPos 1 0 ≠ 0 := by
    dsimp only [ΨPos]
    rw [neumannPhysToModal_smul, Matrix.smul_apply, smul_eq_mul, hΦ₁_mod]
    simp [M₁, hRPos_pos.ne']
  have hΨPos_high : ∃ i : Fin 3, ΨPos i.succ 0 ≠ 0 := by
    by_contra! hall
    refine hΨPos_ne ?_
    ext i j
    cases i using Fin.cases with
    | zero => dsimp only [ΨPos]; simp [hΦ₁_zero_row j]
    | succ i' =>
      cases j using Fin.cases with
      | zero => simpa using hall i'
      | succ j' => dsimp only [ΨPos]; simp [hΦ₁_succ_col i'.succ j']
  let RNeg : ℝ := 2 * RPos
  let ΨNeg : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ)⁻¹ • ΨPos
  have hprod_neg : RNeg • ΨNeg = Φ₁ := by
    dsimp only [RNeg, ΨNeg]
    rw [smul_smul, show (2 : ℝ) * RPos * (2 : ℝ)⁻¹ = RPos by ring, hprod]
  have hstep : IsDoubleWellNeumannTDSRETDStep L 1 2 θ (witnessNodes6 L) (witnessNodes6 L) 0 1
      (etdAMNodes0 0 1) 1 RPos ΨPrev ΨPos Fin.elim0 Fin.elim0 := by
    rw [isDoubleWellNeumannTDSRETDStep_iff, isNeumannTDSRETDStep_iff]
    refine ⟨fun k l ↦ ?_, ?_⟩
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul, one_mul,
        hΨPrev_mod, ← smul_eq_mul, ← Matrix.smul_apply, ← neumannPhysToModal_smul, hprod, hΦ₁_mod]
      dsimp only [M₀]; rw [Matrix.of_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]; ring
    · rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul,
        max_eq_left hD₁_nn]
      have hθR : θ * (RPos ^ 2 - 1 ^ 2) = -ΔE := by
        rw [hRPos_sq, one_pow, mul_sub, mul_div_cancel₀ _ hθ_pos.ne']; ring
      dsimp only [ΔE, D₁] at hθR ⊢; linarith
  refine ⟨θ, RPos, RNeg, witnessNodes6 L, ΨPrev, ΨPos, ΨNeg,
    by
      rw [neumannMass1D_def, neumannStiff1D_def]
      exact shenNeumannMass_mul_stiff_ne_stiff_mul_mass hL,
    hθ_pos, hRPos_pos,
    mul_pos zero_lt_two hRPos_pos, injective_witnessNodes6 hL, hmem, hΨPos_ne,
    smul_ne_zero (inv_ne_zero two_ne_zero) hΨPos_ne,
    by dsimp only [ΨPos]; simp [hΦ₁_zero_row 0], hΨPos_mod10, hΨPos_high, hstep, fun hbad ↦ ?_⟩
  have hb1 := (isDoubleWellNeumannTDSRETDStep_iff ..).1 hstep |>.2
  have hb2 := (isDoubleWellNeumannTDSRETDStep_iff ..).1 hbad |>.2
  rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod] at hb1
  rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod_neg] at hb2
  have hsq_eq : RNeg ^ 2 = 4 * RPos ^ 2 := by dsimp only [RNeg]; ring
  nlinarith [mul_pos hθ_pos (sq_pos_of_pos hRPos_pos)]

/-- **Spatially non-constant, non-commuting ($m = 3$, $4 \times 4$ matrices, $M S \ne S M$)
fixed-point witnesses** for `IsNeumannPicardStep` on the quartic double-well system (`0 < L`). -/
theorem exists_isNeumannPicardStep_noncommuting_and_not {L : ℝ} (hL : 0 < L) :
    ∃ (θ RPos RNeg : ℝ) (nodes1D : Fin 6 → ℝ) (ΨPrev ΨPos ΨNeg : Matrix (Fin 4) (Fin 4) ℝ),
      neumannMass1D L 3 * neumannStiff1D L 3 ≠ neumannStiff1D L 3 * neumannMass1D L 3 ∧
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ Function.Injective nodes1D ∧
      ΨPos ≠ 0 ∧ ΨNeg ≠ 0 ∧ ΨPos 0 0 = 0 ∧ neumannPhysToModal L 3 ΨPos 1 0 ≠ 0 ∧
      (∃ i : Fin 3, ΨPos i.succ 0 ≠ 0) ∧
      IsNeumannPicardStep L 1 2 θ doubleWellPotential doubleWellDeriv nodes1D nodes1D 0 1
        (etdAMNodes0 0 1) 1 ΨPrev Fin.elim0 Fin.elim0 RPos ΨPos RPos ΨPos ∧
      ¬ IsNeumannPicardStep L 1 2 θ doubleWellPotential doubleWellDeriv nodes1D nodes1D 0 1
          (etdAMNodes0 0 1) 1 ΨPrev Fin.elim0 Fin.elim0 RNeg ΨNeg RNeg ΨNeg := by
  obtain ⟨θ, RPos, RNeg, nodes1D, ΨPrev, ΨPos, ΨNeg, hne_comm, hθ, hRP, hRN, hinj, _,
      hPos_ne, hNeg_ne, h00, hmod10, hhigh, hPos, hNeg⟩ :=
    exists_isDoubleWellNeumannTDSRETDStep_noncommuting_and_not hL
  exact ⟨θ, RPos, RNeg, nodes1D, ΨPrev, ΨPos, ΨNeg, hne_comm, hθ, hRP, hRN, hinj,
    hPos_ne, hNeg_ne, h00, hmod10, hhigh, (isNeumannPicardStep_self_iff_step ..).mpr hPos,
    fun h ↦ hNeg ((isNeumannPicardStep_self_iff_step ..).mp h)⟩

end PicardAndWitnesses
end Papers.arxiv_2310_00824
