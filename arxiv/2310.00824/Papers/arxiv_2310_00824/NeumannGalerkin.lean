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

public import PaperLib.NumericalAnalysis.Approximation.ShenLegendre
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2310_00824.PeriodicScheme

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shen--Legendre Homogeneous Neumann Galerkin Formulation and Spectral Decoupling

This module formalizes the compact Shen--Legendre homogeneous Neumann trial basis on $[0, L]$ and
$[0, L]^2$, continuous homogeneous Neumann Cahn--Hilliard mass conservation and Dirichlet energy
dissipation on the trial space, 2D tensor-product Lagrange interpolation and the interpolated
nonlinear load matrix, the weak-to-matrix Galerkin equivalence, and the **Erratum 3** spectral
non-symmetry counterexample alongside its $M$-orthonormal congruence repair from Section 2.2 of
Dianming Hou, Lili Ju, and Zhonghua Qiao (`arXiv:2310.00824`,
`ETD-TDSR.tex`, lines 313--398).

## Main declarations

* **1D basis, matrices, and Erratum 3**: `neumannBasisFun1D`, `deriv_neumannBasisFun1D_zero`,
  `deriv_neumannBasisFun1D_self`, `integral_neumannBasisFun1D`, `neumannMass1D`, `neumannStiff1D`,
  `neumannEigenMatrix1D`, `neumannEigenvalues1D`, `transpose_neumannEigenMatrix1D_mul_mass_mul`,
  `transpose_neumannEigenMatrix1D_mul_stiff_mul`, `inv_neumannMass1D_mul_stiff_eq`,
  `erratum3_shen_neumann_spectral_counterexample`, `erratum3_neumannEigenMatrix1D_not_orthogonal`.
* **2D trial fields, conservation, and dissipation**: `neumannBasisFun2D`, `neumannL2Pairing`,
  `neumannGradPairing`, `neumannGalerkinField`, `neumannGalerkinField_integral`,
  `neumannGalerkinField_test_mass`, `neumannGalerkinField_test_stiff`, `neumannDirichletEnergy`,
  `neumannGinzburgLandauEnergy`, `neumann_box_integral_conserved_of_weak_flow`,
  `hasDerivAt_energy_eq_neg_dirichlet_of_neumann_flow`.
* **2D Lagrange interpolation, chemical potential, and weak equivalence**: `tensorLagrangeInterp2D`,
  `tensorLagrangeInterp2D_eval_nodes`, `tensorLagrangeInterp2D_neumannGalerkinField`,
  `neumannInterpLoadMatrix`, `neumannChemPotMatrix`, `neumannChemPotMatrix_eq_unshifted`,
  `neumannChemPot2D`, `IsNeumannCHWeakSemidiscrete`, `IsNeumannCHMatrixSemidiscrete`,
  `neumannL2Pairing_forall_trial_iff_basis`, `isNeumannCHWeakSemidiscrete_iff_matrix`.

## Source correspondence

* `ETD-TDSR.tex`, Section 2.2 (`\label{case_II}`, lines 313--398):
  * `\label{prob22}`, `\label{N_B}` (lines 317--328):
    `neumannGalerkinField_deriv_x_zero`, `neumannGalerkinField_deriv_x_self`,
    `neumannGalerkinField_deriv_y_zero`, `neumannGalerkinField_deriv_y_self`,
    `neumann_box_integral_conserved_of_weak_flow`,
    `hasDerivAt_energy_eq_neg_dirichlet_of_neumann_flow`.
  * `\label{sem-lp}`, `\label{eq2}`
    (lines 331--349): `neumannBasisFun1D`, `neumannBasisFun2D`, `neumannGalerkinField`,
    `tensorLagrangeInterp2D`, `tensorLagrangeInterp2D_eval_nodes`, `neumannInterpLoadMatrix`,
    `neumannChemPot2D`, `IsNeumannCHWeakSemidiscrete`, `neumannL2Pairing_forall_trial_iff_basis`.
  * `\label{sem-lp1}`, `\label{EG}` (lines 350--378): `neumannMass1D`,
    `neumannStiff1D`, `neumannEigenMatrix1D`, `neumannEigenvalues1D`, `neumannChemPotMatrix`,
    `IsNeumannCHMatrixSemidiscrete`, `isNeumannCHWeakSemidiscrete_iff_matrix`,
    `inv_neumannMass1D_mul_stiff_eq`, `erratum3_shen_neumann_spectral_counterexample`.

## Formalization Notes

* **Erratum 3 (`arXiv:2310.00824`, `ETD-TDSR.tex`, Section 2.2, lines 365 & 374--379)**:
  1. Line 365 states $S$ has positive diagonal entries and line 374 writes
     $\{\lambda_k > 0\}_{k=0}^{N-2}$, whereas $h_0(x) = 1$ gives $S_{0, 0} = \lambda_0 = 0$
     (`neumannStiff1D_zero_zero`, `neumannEigenvalues1D_zero`), yielding exact mass conservation.
  2. Lines 374--379 assume Euclidean-orthogonal $P$ ($P^T P = I$) with $P^T M^{-1} S P = \Lambda$
     (`\eqref{EG}`) and $\overline{\Psi} = P^T \widehat{\Psi} P$. At $m + 1 = 4$ ($N = 5$),
     $M^{-1} S$ is non-symmetric and admits no Euclidean-orthogonal congruence diagonalization
     (`erratum3_shen_neumann_spectral_counterexample`), nor is $P$ Euclidean-orthogonal for
     $L \ne 1$ (`erratum3_neumannEigenMatrix1D_not_orthogonal`).
  3. The $M$-orthonormal eigenmatrix $P$ satisfies $P^T M P = I$ and $P^T S P = \Lambda$
     (`transpose_neumannEigenMatrix1D_mul_mass_mul`,
     `transpose_neumannEigenMatrix1D_mul_stiff_mul`), giving $M^{-1} S = P \Lambda P^T M$
     (`inv_neumannMass1D_mul_stiff_eq`) and the dual modal map $\overline{\Psi} = P^T M \Phi M P$.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_00824

open Approximation MeasureTheory NumericalAnalysis Set Topology UnitAddTorus
open scoped Matrix Polynomial

/-! ### 1. Scaled 1D Shen--Legendre Homogeneous Neumann Basis, Matrices, and Erratum 3 -/

section Basis1D

/-- Scaled 1D Shen--Legendre homogeneous Neumann trial basis function on `[0, L]`. -/
def neumannBasisFun1D (L : ℝ) {m : ℕ} (k : Fin (m + 1)) (x : ℝ) : ℝ := shenNeumannFun L k.1 x
theorem neumannBasisFun1D_def (L : ℝ) {m : ℕ} (k : Fin (m + 1)) :
    neumannBasisFun1D L k = shenNeumannFun L k.1 := by rfl
@[simp, grind =] theorem neumannBasisFun1D_zero (L : ℝ) {m : ℕ} (x : ℝ) :
    neumannBasisFun1D L (0 : Fin (m + 1)) x = 1 := shenNeumannFun_zero L x

/-- Homogeneous Neumann boundary condition `(neumannBasisFun1D L k)'(0) = 0` at `x = 0`. -/
@[simp] theorem deriv_neumannBasisFun1D_zero (L : ℝ) {m : ℕ} (k : Fin (m + 1)) :
    deriv (neumannBasisFun1D L k) 0 = 0 := deriv_shenNeumannFun_zero L k.1
/-- Homogeneous Neumann boundary condition `(neumannBasisFun1D L k)'(L) = 0` (`L ≠ 0`). -/
theorem deriv_neumannBasisFun1D_self {L : ℝ} (hL : L ≠ 0) {m : ℕ} (k : Fin (m + 1)) :
    deriv (neumannBasisFun1D L k) L = 0 := deriv_shenNeumannFun_self hL k.1
/-- Exact interval integral of `neumannBasisFun1D L k` over `[0, L]` (`0 < L`). -/
theorem integral_neumannBasisFun1D {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin (m + 1)) :
    (∫ x in (0 : ℝ)..L, neumannBasisFun1D L k x) = if k.1 = 0 then L else 0 :=
  integral_shenNeumannFun hL k.1

private lemma continuous_neumannBasisFun1D (L : ℝ) {m : ℕ} (k : Fin (m + 1)) :
    Continuous (neumannBasisFun1D L k) := by
  rw [neumannBasisFun1D_def, shenNeumannFun_def]
  exact (shenNeumannPoly k.1).continuous.comp
    (((continuous_const.mul continuous_id).div_const L).sub continuous_const)
private lemma continuous_deriv_neumannBasisFun1D (L : ℝ) {m : ℕ} (k : Fin (m + 1)) :
    Continuous (deriv (neumannBasisFun1D L k)) := by
  rw [neumannBasisFun1D_def, funext (deriv_shenNeumannFun L k.1)]
  exact continuous_const.mul ((Polynomial.derivative (shenNeumannPoly k.1)).continuous.comp
    (((continuous_const.mul continuous_id).div_const L).sub continuous_const))

/-- One-dimensional `(m + 1) × (m + 1)` Shen--Legendre mass matrix on `[0, L]`. -/
def neumannMass1D (L : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  shenNeumannMass L (m + 1)
theorem neumannMass1D_def (L : ℝ) (m : ℕ) : neumannMass1D L m = shenNeumannMass L (m + 1) := by rfl
/-- Symmetry $M^T = M$ of `neumannMass1D L m`. -/
theorem isSymm_neumannMass1D (L : ℝ) (m : ℕ) : (neumannMass1D L m).IsSymm :=
  isSymm_shenNeumannMass L (m + 1)
/-- Strict positive-definiteness of `neumannMass1D L m` for `0 < L`. -/
theorem posDef_neumannMass1D {L : ℝ} (hL : 0 < L) (m : ℕ) : (neumannMass1D L m).PosDef :=
  posDef_shenNeumannMass hL (m + 1)
/-- Invertibility of `neumannMass1D L m` for `0 < L`. -/
theorem isUnit_neumannMass1D {L : ℝ} (hL : 0 < L) (m : ℕ) : IsUnit (neumannMass1D L m) :=
  isUnit_shenNeumannMass hL (m + 1)

/-- One-dimensional `(m + 1) × (m + 1)` Shen--Legendre stiffness matrix on `[0, L]`. -/
def neumannStiff1D (L : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  shenNeumannStiff L (m + 1)
theorem neumannStiff1D_def (L : ℝ) (m : ℕ) :
    neumannStiff1D L m = shenNeumannStiff L (m + 1) := by rfl
/-- Diagonal structure of `neumannStiff1D L m` for `0 < L`. -/
theorem isDiag_neumannStiff1D {L : ℝ} (hL : 0 < L) (m : ℕ) : (neumannStiff1D L m).IsDiag :=
  isDiag_shenNeumannStiff hL (m + 1)
/-- Symmetry $S^T = S$ of `neumannStiff1D L m`. -/
theorem isSymm_neumannStiff1D (L : ℝ) (m : ℕ) : (neumannStiff1D L m).IsSymm :=
  isSymm_shenNeumannStiff L (m + 1)
/-- Positive-semidefiniteness of `neumannStiff1D L m` for `0 < L`. -/
theorem posSemidef_neumannStiff1D {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (neumannStiff1D L m).PosSemidef := posSemidef_shenNeumannStiff hL (m + 1)
/-- The `(0, 0)` entry of `neumannStiff1D L m` vanishes because $\varphi_0 \equiv 1$. -/
@[simp, grind =] theorem neumannStiff1D_zero_zero (L : ℝ) (m : ℕ) : neumannStiff1D L m 0 0 = 0 :=
  shenNeumannStiff_zero_zero L m

/-- $M$-orthonormal generalized eigenvector matrix $P$ of $(S, M)$ on `[0, L]`. -/
def neumannEigenMatrix1D (L : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  shenNeumannEigenMatrix L m
theorem neumannEigenMatrix1D_def (L : ℝ) (m : ℕ) :
    neumannEigenMatrix1D L m = shenNeumannEigenMatrix L m := by rfl

/-- Generalized Shen--Legendre Neumann eigenvalues $\lambda_0, \dots, \lambda_m$ on `[0, L]`. -/
def neumannEigenvalues1D (L : ℝ) (m : ℕ) : Fin (m + 1) → ℝ := shenNeumannEigenvalues L m
theorem neumannEigenvalues1D_def (L : ℝ) (m : ℕ) :
    neumannEigenvalues1D L m = shenNeumannEigenvalues L m := by rfl
/-- The constant Neumann mode has zero generalized eigenvalue $\lambda_0 = 0$. -/
@[simp, grind =] theorem neumannEigenvalues1D_zero (L : ℝ) (m : ℕ) :
    neumannEigenvalues1D L m 0 = 0 := shenNeumannEigenvalues_zero L m
/-- Every non-constant generalized eigenvalue $\lambda_{k+1}$ is strictly positive for `0 < L`. -/
theorem neumannEigenvalues1D_succ_pos {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin m) :
    0 < neumannEigenvalues1D L m k.succ := shenNeumannEigenvalues_succ_pos hL k

/-- Nonnegativity $0 \le \lambda_k$ of all Shen--Legendre Neumann eigenvalues (`0 < L`). -/
theorem neumannEigenvalues1D_nonneg {L : ℝ} (hL : 0 < L) (m : ℕ) (k : Fin (m + 1)) :
    0 ≤ neumannEigenvalues1D L m k := by
  cases k using Fin.cases with
  | zero => simp
  | succ j => exact (neumannEigenvalues1D_succ_pos hL j).le

/-- $M$-orthonormality congruence identity $P^T M P = I$ for `0 < L`. -/
theorem transpose_neumannEigenMatrix1D_mul_mass_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (neumannEigenMatrix1D L m).transpose * neumannMass1D L m * neumannEigenMatrix1D L m = 1 :=
  transpose_shenNeumannEigenMatrix_mul_mass_mul hL m

/-- Stiffness congruence diagonalization $P^T S P = \mathrm{diag}(\lambda)$ for `0 < L`. -/
theorem transpose_neumannEigenMatrix1D_mul_stiff_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (neumannEigenMatrix1D L m).transpose * neumannStiff1D L m * neumannEigenMatrix1D L m =
      Matrix.diagonal (neumannEigenvalues1D L m) :=
  transpose_shenNeumannEigenMatrix_mul_stiff_mul hL m

/-- Repaired spectral factorization $M^{-1} S = P \Lambda P^T M$ for `0 < L`. -/
theorem inv_neumannMass1D_mul_stiff_eq {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (neumannMass1D L m)⁻¹ * neumannStiff1D L m =
      neumannEigenMatrix1D L m * Matrix.diagonal (neumannEigenvalues1D L m) *
        (neumannEigenMatrix1D L m).transpose * neumannMass1D L m := by
  have h1 := mul_eq_one_comm.mp (transpose_neumannEigenMatrix1D_mul_mass_mul hL m)
  have hinv : (neumannMass1D L m)⁻¹ =
      neumannEigenMatrix1D L m * (neumannEigenMatrix1D L m).transpose :=
    Matrix.inv_eq_right_inv (by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_neumannMass1D L m).eq,
        Matrix.transpose_one, Matrix.mul_assoc] using congr_arg Matrix.transpose h1)
  calc
    (neumannMass1D L m)⁻¹ * neumannStiff1D L m
      = (neumannEigenMatrix1D L m * (neumannEigenMatrix1D L m).transpose) * neumannStiff1D L m *
          (neumannEigenMatrix1D L m *
            ((neumannEigenMatrix1D L m).transpose * neumannMass1D L m)) := by
          rw [hinv, h1, Matrix.mul_one]
    _ = neumannEigenMatrix1D L m * Matrix.diagonal (neumannEigenvalues1D L m) *
          (neumannEigenMatrix1D L m).transpose * neumannMass1D L m := by
          simp only [Matrix.mul_assoc, ← transpose_neumannEigenMatrix1D_mul_stiff_mul hL m]

/-- Spectral non-symmetry and Euclidean non-diagonalizability at modal dimension `m + 1 = 4` for
`0 < L`: `S_{0,0} = λ_0 = 0`, `M⁻¹ * S` is not symmetric, and no Euclidean-orthogonal `P` satisfies
`Pᵀ * (M⁻¹ * S) * P = diag(eig)`. -/
theorem erratum3_shen_neumann_spectral_counterexample {L : ℝ} (hL : 0 < L) :
    neumannStiff1D L 3 0 0 = 0 ∧ neumannEigenvalues1D L 3 0 = 0 ∧
      ¬ ((neumannMass1D L 3)⁻¹ * neumannStiff1D L 3).IsSymm ∧
      ¬ ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (eig : Fin 4 → ℝ), P.transpose * P = 1 ∧
          P.transpose * ((neumannMass1D L 3)⁻¹ * neumannStiff1D L 3) * P = Matrix.diagonal eig :=
  ⟨neumannStiff1D_zero_zero L 3, neumannEigenvalues1D_zero L 3,
    not_isSymm_inv_shenNeumannMass_mul_stiff hL,
    not_exists_orthogonal_diag_inv_shenNeumannMass_mul_stiff hL⟩

/-- For `0 < L` and `L ≠ 1`, `neumannEigenMatrix1D L m` is not Euclidean-orthogonal (`Pᵀ * P ≠ 1`).
-/
theorem erratum3_neumannEigenMatrix1D_not_orthogonal {L : ℝ} (hL : 0 < L) (hL1 : L ≠ 1) (m : ℕ) :
    (neumannEigenMatrix1D L m).transpose * neumannEigenMatrix1D L m ≠ 1 := by
  intro h; have h00 := congr_fun₂ h 0 0
  rw [neumannEigenMatrix1D_def, Matrix.mul_apply, Fin.sum_univ_succ] at h00
  simp only [Matrix.transpose_apply, shenNeumannEigenMatrix_zero_zero,
    shenNeumannEigenMatrix_succ_zero, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.one_apply_eq] at h00
  have hsq := Real.mul_self_sqrt hL.le
  have hs_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  exact hL1 (calc
    (1 : ℝ) = (1 / Real.sqrt L * (1 / Real.sqrt L)) * (Real.sqrt L * Real.sqrt L) := by
        field_simp [hs_ne]
    _ = L := by rw [h00, hsq, one_mul]).symm

end Basis1D

/-! ### 2. 2D Shen--Legendre Fields, Boundary Conditions, Mass, Energy, and Continuous Flow Laws -/

section Galerkin2D
/-- Tensor-product 2D Shen--Legendre basis function on `[0, L]²`. -/
def neumannBasisFun2D (L : ℝ) {m : ℕ} (k l : Fin (m + 1)) (x y : ℝ) : ℝ :=
  neumannBasisFun1D L k x * neumannBasisFun1D L l y
@[simp, grind =] theorem neumannBasisFun2D_apply (L : ℝ) {m : ℕ} (k l : Fin (m + 1)) (x y : ℝ) :
    neumannBasisFun2D L k l x y = neumannBasisFun1D L k x * neumannBasisFun1D L l y := by rfl
/-- Two-dimensional $L^2([0, L]^2)$ bilinear integral pairing on `[0, L]²`. -/
def neumannL2Pairing (L : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * v x y
theorem neumannL2Pairing_def (L : ℝ) (u v : ℝ → ℝ → ℝ) :
    neumannL2Pairing L u v = ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * v x y := by rfl
/-- Two-dimensional Dirichlet gradient bilinear pairing on `[0, L]²`. -/
def neumannGradPairing (L : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    (deriv (fun ξ ↦ u ξ y) x * deriv (fun ξ ↦ v ξ y) x +
      deriv (fun η ↦ u x η) y * deriv (fun η ↦ v x η) y)
/-- Two-dimensional Shen--Legendre homogeneous Neumann trial field on `[0, L]²`. -/
def neumannGalerkinField (L : ℝ) {m : ℕ} (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x y : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    Ψhat k l * neumannBasisFun1D L k x * neumannBasisFun1D L l y
@[grind =] theorem neumannGalerkinField_apply (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    neumannGalerkinField L Ψhat x y = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      Ψhat k l * neumannBasisFun1D L k x * neumannBasisFun1D L l y := by rfl
@[simp, grind =] theorem neumannGalerkinField_zero (L : ℝ) {m : ℕ} (x y : ℝ) :
    neumannGalerkinField L (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) x y = 0 := by
  simp [neumannGalerkinField_apply]
@[simp, grind =] theorem neumannGalerkinField_smul (L c : ℝ) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    neumannGalerkinField L (c • A) x y = c * neumannGalerkinField L A x y := by
  simp only [neumannGalerkinField_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
private lemma neumannGalerkinField_transpose (L : ℝ) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    neumannGalerkinField L A.transpose y x = neumannGalerkinField L A x y := by
  rw [neumannGalerkinField_apply, neumannGalerkinField_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.transpose_apply]; ring

/-- Pointwise partial derivative in `x` of `neumannGalerkinField`. -/
theorem neumannGalerkinField_deriv_x (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    deriv (fun ξ ↦ neumannGalerkinField L Ψhat ξ y) x = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      Ψhat k l * deriv (neumannBasisFun1D L k) x * neumannBasisFun1D L l y := by
  refine HasDerivAt.deriv ?_
  rw [show (fun ξ ↦ neumannGalerkinField L Ψhat ξ y) = fun ξ ↦ ∑ k : Fin (m + 1),
      ∑ l : Fin (m + 1), (Ψhat k l * neumannBasisFun1D L l y) * neumannBasisFun1D L k ξ by
    ext ξ; rw [neumannGalerkinField_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
    ((hasDerivAt_shenNeumannFun L k.1 x).const_mul
      (Ψhat k l * neumannBasisFun1D L l y))).congr_deriv
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [neumannBasisFun1D_def L k, deriv_shenNeumannFun]; ring
/-- Pointwise partial derivative in `y` of `neumannGalerkinField`. -/
theorem neumannGalerkinField_deriv_y (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    deriv (fun η ↦ neumannGalerkinField L Ψhat x η) y = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      Ψhat k l * neumannBasisFun1D L k x * deriv (neumannBasisFun1D L l) y := by
  simp_rw [← neumannGalerkinField_transpose L Ψhat x]
  rw [neumannGalerkinField_deriv_x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.transpose_apply]; ring
/-- Homogeneous Neumann boundary condition along the left edge `x = 0`. -/
@[simp] theorem neumannGalerkinField_deriv_x_zero (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : ℝ) :
    deriv (fun ξ ↦ neumannGalerkinField L Ψhat ξ y) 0 = 0 := by
  rw [neumannGalerkinField_deriv_x]; simp
/-- Homogeneous Neumann boundary condition along the right edge `x = L` (`L ≠ 0`). -/
theorem neumannGalerkinField_deriv_x_self {L : ℝ} (hL : L ≠ 0) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : ℝ) :
    deriv (fun ξ ↦ neumannGalerkinField L Ψhat ξ y) L = 0 := by
  rw [neumannGalerkinField_deriv_x]; simp [deriv_neumannBasisFun1D_self hL]
/-- Homogeneous Neumann boundary condition along the bottom edge `y = 0`. -/
@[simp] theorem neumannGalerkinField_deriv_y_zero (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : ℝ) :
    deriv (fun η ↦ neumannGalerkinField L Ψhat x η) 0 = 0 := by
  rw [neumannGalerkinField_deriv_y]; simp
/-- Homogeneous Neumann boundary condition along the top edge `y = L` (`L ≠ 0`). -/
theorem neumannGalerkinField_deriv_y_self {L : ℝ} (hL : L ≠ 0) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : ℝ) :
    deriv (fun η ↦ neumannGalerkinField L Ψhat x η) L = 0 := by
  rw [neumannGalerkinField_deriv_y]; simp [deriv_neumannBasisFun1D_self hL]

private lemma continuous_uncurry_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i))) :
    Continuous (Function.uncurry fun x y ↦ ∑ i ∈ s, f i x y) := by
  change Continuous fun p : ℝ × ℝ ↦ ∑ i ∈ s, Function.uncurry (f i) p
  exact continuous_finsetSum s hf
private lemma continuous_uncurry_separable_sum {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) (fx : Fin n₁ → ℝ → ℝ) (fy : Fin n₂ → ℝ → ℝ)
    (hfx : ∀ i, Continuous (fx i)) (hfy : ∀ j, Continuous (fy j)) :
    Continuous (Function.uncurry fun x y ↦ ∑ i : Fin n₁, ∑ j : Fin n₂, A i j * fx i x * fy j y) :=
  continuous_uncurry_finsetSum Finset.univ _ fun i _ ↦
    continuous_uncurry_finsetSum Finset.univ _ fun j _ ↦
      (continuous_const.mul ((hfx i).comp continuous_fst)).mul ((hfy j).comp continuous_snd)
/-- Continuity of `(x, y) ↦ neumannGalerkinField L Ψhat x y` on `ℝ × ℝ`. -/
theorem continuous_uncurry_neumannGalerkinField (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Continuous (Function.uncurry (neumannGalerkinField L Ψhat)) :=
  continuous_uncurry_separable_sum Ψhat (fun k ↦ neumannBasisFun1D L k)
    (fun l ↦ neumannBasisFun1D L l) (fun k ↦ continuous_neumannBasisFun1D L k)
    (fun l ↦ continuous_neumannBasisFun1D L l)
private lemma integral_2d_add (L : ℝ) (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, (f x y + g x y)) =
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f x y) +
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g x y := by
  have hy (x : ℝ) : (∫ y in (0 : ℝ)..L, (f x y + g x y)) =
      (∫ y in (0 : ℝ)..L, f x y) + ∫ y in (0 : ℝ)..L, g x y :=
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
  simp_rw [hy]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0
      L).intervalIntegrable 0 L)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0
      L).intervalIntegrable 0 L)
private lemma integral_2d_finsetSum {ι : Type*} (s : Finset ι) (L : ℝ) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i))) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, ∑ i ∈ s, f i x y) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_2d_add L (f a) (fun x y ↦ ∑ i ∈ s, f i x y) (hf a (Finset.mem_insert_self a s))
      (continuous_uncurry_finsetSum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
private lemma integral_2d_separable_sum (L : ℝ) {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) (fx : Fin n₁ → ℝ → ℝ) (fy : Fin n₂ → ℝ → ℝ)
    (hfx : ∀ i, Continuous (fx i)) (hfy : ∀ j, Continuous (fy j)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, ∑ i : Fin n₁, ∑ j : Fin n₂, A i j * fx i x * fy j y) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
        A i j * (∫ x in (0 : ℝ)..L, fx i x) * (∫ y in (0 : ℝ)..L, fy j y) := by
  have htc (i : Fin n₁) (j : Fin n₂) :
      Continuous (Function.uncurry fun x y ↦ A i j * fx i x * fy j y) :=
    (continuous_const.mul ((hfx i).comp continuous_fst)).mul ((hfy j).comp continuous_snd)
  rw [integral_2d_finsetSum Finset.univ L _ fun i _ ↦
    continuous_uncurry_finsetSum Finset.univ _ fun j _ ↦ htc i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_2d_finsetSum Finset.univ L _ fun j _ ↦ htc i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hy (x : ℝ) : (∫ y in (0 : ℝ)..L, A i j * fx i x * fy j y) =
      (A i j * ∫ y in (0 : ℝ)..L, fy j y) * fx i x := by
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hy, intervalIntegral.integral_const_mul]; ring
/-- Exact 2D spatial integral `∫₀ᴸ ∫₀ᴸ ψ_N(x, y) dy dx = L² * Ψhat 0 0` for `0 < L`. -/
theorem neumannGalerkinField_integral {L : ℝ} (hL : 0 < L) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L Ψhat x y) =
      L ^ 2 * Ψhat 0 0 := by
  simp_rw [neumannGalerkinField_apply]
  rw [integral_2d_separable_sum L Ψhat (fun i ↦ neumannBasisFun1D L i)
    (fun j ↦ neumannBasisFun1D L j) (fun i ↦ continuous_neumannBasisFun1D L i)
    (fun j ↦ continuous_neumannBasisFun1D L j)]
  simp only [integral_neumannBasisFun1D hL, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  ring
private lemma integral_2d_basis_sandwich (L : ℝ) {m : ℕ}
    (A Bx By : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hBy : By.IsSymm)
    (fx fy : Fin (m + 1) → ℝ → ℝ) (hfx : ∀ i, Continuous (fx i)) (hfy : ∀ j, Continuous (fy j))
    (hBx : ∀ i k, (∫ x in (0 : ℝ)..L, fx i x * fx k x) = Bx k i)
    (hBy_int : ∀ j l, (∫ y in (0 : ℝ)..L, fy j y * fy l y) = By l j) (k l : Fin (m + 1)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * fx i x * fy j y) * (fx k x * fy l y)) =
      (Bx * A * By) k l := by
  have hrew (x y : ℝ) :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * fx i x * fy j y) * (fx k x * fy l y) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * (fx i x * fx k x) * (fy j y * fy l y) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrew]
  rw [integral_2d_separable_sum L A (fun i x ↦ fx i x * fx k x) (fun j y ↦ fy j y * fy l y)
    (fun i ↦ (hfx i).mul (hfx k)) (fun j ↦ (hfy j).mul (hfy l))]
  simp_rw [hBx, hBy_int]; rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hjl : By l j = By j l := by simpa only [Matrix.transpose_apply] using congr_fun₂ hBy j l
  rw [hjl]; ring
private lemma neumannL2Pairing_galerkin_right (L : ℝ) (u : ℝ → ℝ → ℝ)
    (hu : Continuous (Function.uncurry u)) {m : ℕ} (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannL2Pairing L u (neumannGalerkinField L B) = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      B k l * neumannL2Pairing L u (neumannBasisFun2D L k l) := by
  rw [neumannL2Pairing_def]
  have hrew (x y : ℝ) : u x y * neumannGalerkinField L B x y =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), B k l * (u x y * neumannBasisFun2D L k l x y) := by
    rw [neumannGalerkinField_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [neumannBasisFun2D_apply]; ring
  simp_rw [hrew]
  have htc (k l : Fin (m + 1)) :
      Continuous (Function.uncurry fun x y ↦ B k l * (u x y * neumannBasisFun2D L k l x y)) :=
    continuous_const.mul (hu.mul (((continuous_neumannBasisFun1D L k).comp continuous_fst).mul
      ((continuous_neumannBasisFun1D L l).comp continuous_snd)))
  rw [integral_2d_finsetSum Finset.univ L _ fun k _ ↦
    continuous_uncurry_finsetSum Finset.univ _ fun l _ ↦ htc k l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_2d_finsetSum Finset.univ L _ fun l _ ↦ htc k l]
  exact Finset.sum_congr rfl fun l _ ↦ by simp_rw [intervalIntegral.integral_const_mul]; rfl

/-- Testing `u` against every trial field `neumannGalerkinField L Q` equals testing `v` against
every trial field if and only if all basis pairings against `neumannBasisFun2D L k l` agree. -/
theorem neumannL2Pairing_forall_trial_iff_basis (L : ℝ) {u v : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v)) (m : ℕ) :
    (∀ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        neumannL2Pairing L u (neumannGalerkinField L Q) =
          neumannL2Pairing L v (neumannGalerkinField L Q)) ↔
      ∀ k l : Fin (m + 1), neumannL2Pairing L u (neumannBasisFun2D L k l) =
        neumannL2Pairing L v (neumannBasisFun2D L k l) := by
  simp_rw [neumannL2Pairing_galerkin_right L u hu, neumannL2Pairing_galerkin_right L v hv]
  refine ⟨fun h k l ↦ ?_, fun h Q ↦ by simp_rw [h]⟩
  classical simpa [Matrix.single_apply, ite_and] using h (Matrix.single k l 1)

/-- Exact 2D $L^2([0, L]^2)$ Galerkin mass pairing against $\varphi_{k, l}$, producing
`(M * Ψhat * M) k l`. -/
theorem neumannGalerkinField_test_mass (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin (m + 1)) :
    neumannL2Pairing L (neumannGalerkinField L Ψhat) (neumannBasisFun2D L k l) =
      (neumannMass1D L m * Ψhat * neumannMass1D L m) k l :=
  integral_2d_basis_sandwich L Ψhat (neumannMass1D L m) (neumannMass1D L m)
    (isSymm_neumannMass1D L m) (fun i ↦ neumannBasisFun1D L i) (fun j ↦ neumannBasisFun1D L j)
    (fun i ↦ continuous_neumannBasisFun1D L i) (fun j ↦ continuous_neumannBasisFun1D L j)
    (fun i k' ↦ (shenNeumannMass_apply L k' i).symm)
    (fun j l' ↦ (shenNeumannMass_apply L l' j).symm) k l

private lemma deriv_neumannBasisFun2D_x (L : ℝ) {m : ℕ} (k l : Fin (m + 1)) (x y : ℝ) :
    deriv (fun ξ ↦ neumannBasisFun2D L k l ξ y) x =
      deriv (neumannBasisFun1D L k) x * neumannBasisFun1D L l y := by
  simpa only [neumannBasisFun2D_apply, neumannBasisFun1D_def L k, deriv_shenNeumannFun] using
    ((hasDerivAt_shenNeumannFun L k.1 x).mul_const (neumannBasisFun1D L l y)).deriv

private lemma deriv_neumannBasisFun2D_y (L : ℝ) {m : ℕ} (k l : Fin (m + 1)) (x y : ℝ) :
    deriv (fun η ↦ neumannBasisFun2D L k l x η) y =
      neumannBasisFun1D L k x * deriv (neumannBasisFun1D L l) y := by
  simpa only [neumannBasisFun2D_apply, neumannBasisFun1D_def L l, deriv_shenNeumannFun] using
    ((hasDerivAt_shenNeumannFun L l.1 y).const_mul (neumannBasisFun1D L k x)).deriv

/-- Exact 2D Dirichlet Galerkin stiffness pairing of `neumannGalerkinField L Ψhat` against
`neumannBasisFun2D L k l` on `[0, L]²`, producing `(S * Ψhat * M + M * Ψhat * S) k l`. -/
theorem neumannGalerkinField_test_stiff (L : ℝ) {m : ℕ}
    (Ψhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin (m + 1)) :
    neumannGradPairing L (neumannGalerkinField L Ψhat) (neumannBasisFun2D L k l) =
      (neumannStiff1D L m * Ψhat * neumannMass1D L m +
        neumannMass1D L m * Ψhat * neumannStiff1D L m) k l := by
  unfold neumannGradPairing
  simp_rw [deriv_neumannBasisFun2D_x, deriv_neumannBasisFun2D_y,
    neumannGalerkinField_deriv_x, neumannGalerkinField_deriv_y]
  have hsep (fx fy : Fin (m + 1) → ℝ → ℝ) (hfx : ∀ i, Continuous (fx i))
      (hfy : ∀ j, Continuous (fy j)) (gx gy : ℝ → ℝ) (hgx : Continuous gx) (hgy : Continuous gy) :
      Continuous (Function.uncurry fun x y ↦
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Ψhat i j * fx i x * fy j y) * (gx x * gy y)) :=
    (continuous_uncurry_separable_sum Ψhat fx fy hfx hfy).mul
      ((hgx.comp continuous_fst).mul (hgy.comp continuous_snd))
  rw [integral_2d_add L _ _
    (hsep _ _ (fun i ↦ continuous_deriv_neumannBasisFun1D L i)
      (fun j ↦ continuous_neumannBasisFun1D L j) _ _
      (continuous_deriv_neumannBasisFun1D L k) (continuous_neumannBasisFun1D L l))
    (hsep _ _ (fun i ↦ continuous_neumannBasisFun1D L i)
      (fun j ↦ continuous_deriv_neumannBasisFun1D L j) _ _
      (continuous_neumannBasisFun1D L k) (continuous_deriv_neumannBasisFun1D L l)),
    Matrix.add_apply]
  exact congr_arg₂ (· + ·)
    (integral_2d_basis_sandwich L Ψhat (neumannStiff1D L m) (neumannMass1D L m)
      (isSymm_neumannMass1D L m) _ _ (fun i ↦ continuous_deriv_neumannBasisFun1D L i)
      (fun j ↦ continuous_neumannBasisFun1D L j)
      (fun i k' ↦ (shenNeumannStiff_integral L k' i).symm)
      (fun j l' ↦ (shenNeumannMass_apply L l' j).symm) k l)
    (integral_2d_basis_sandwich L Ψhat (neumannMass1D L m) (neumannStiff1D L m)
      (isSymm_neumannStiff1D L m) _ _ (fun i ↦ continuous_neumannBasisFun1D L i)
      (fun j ↦ continuous_deriv_neumannBasisFun1D L j)
      (fun i k' ↦ (shenNeumannMass_apply L k' i).symm)
      (fun j l' ↦ (shenNeumannStiff_integral L l' j).symm) k l)

/-- Squared $L^2([0, L]^2)$ gradient seminorm $\|\nabla u\|^2$ on `[0, L]²`. -/
def neumannDirichletEnergy (L : ℝ) (u : ℝ → ℝ → ℝ) : ℝ := neumannGradPairing L u u
@[simp, grind =] theorem neumannDirichletEnergy_zero_fun (L : ℝ) :
    neumannDirichletEnergy L (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp [neumannDirichletEnergy, neumannGradPairing]

/-- Nonnegativity of `neumannDirichletEnergy L u` whenever `0 ≤ L`. -/
theorem neumannDirichletEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) (u : ℝ → ℝ → ℝ) :
    0 ≤ neumannDirichletEnergy L u := by
  unfold neumannDirichletEnergy neumannGradPairing
  exact intervalIntegral.integral_nonneg hL fun x _ ↦
    intervalIntegral.integral_nonneg hL fun y _ ↦ by
      nlinarith [sq_nonneg (deriv (fun ξ ↦ u ξ y) x), sq_nonneg (deriv (fun η ↦ u x η) y)]

/-- Ginzburg--Landau free energy functional on `[0, L]²`. -/
def neumannGinzburgLandauEnergy (L ε : ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  (ε ^ 2 / 2) * neumannDirichletEnergy L u + ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (u x y)
theorem neumannGinzburgLandauEnergy_def (L ε : ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    neumannGinzburgLandauEnergy L ε F u = (ε ^ 2 / 2) * neumannDirichletEnergy L u +
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, F (u x y) := by rfl

/-- Quadratic-form Dirichlet energy of `neumannGalerkinField L A` in physical Shen coordinates. -/
theorem neumannDirichletEnergy_galerkin (L : ℝ) {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannDirichletEnergy L (neumannGalerkinField L A) = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      A k l * (neumannStiff1D L m * A * neumannMass1D L m +
        neumannMass1D L m * A * neumannStiff1D L m) k l := by
  let pairFun (k l : Fin (m + 1)) (x y : ℝ) : ℝ :=
    deriv (fun ξ ↦ neumannGalerkinField L A ξ y) x * deriv (fun ξ ↦ neumannBasisFun2D L k l ξ y) x +
      deriv (fun η ↦ neumannGalerkinField L A x η) y * deriv (fun η ↦ neumannBasisFun2D L k l x η) y
  have hdx : Continuous (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ neumannGalerkinField L A ξ p.2) p.1) := by
    simp_rw [neumannGalerkinField_deriv_x]
    exact continuous_uncurry_separable_sum A _ _ (fun i ↦ continuous_deriv_neumannBasisFun1D L i)
      (fun j ↦ continuous_neumannBasisFun1D L j)
  have hdy : Continuous (fun p : ℝ × ℝ ↦ deriv (fun η ↦ neumannGalerkinField L A p.1 η) p.2) := by
    simp_rw [neumannGalerkinField_deriv_y]
    exact continuous_uncurry_separable_sum A _ _ (fun i ↦ continuous_neumannBasisFun1D L i)
      (fun j ↦ continuous_deriv_neumannBasisFun1D L j)
  have htc (k l : Fin (m + 1)) :
      Continuous (Function.uncurry fun x y ↦ A k l * pairFun k l x y) := by
    change Continuous fun p : ℝ × ℝ ↦ A k l * pairFun k l p.1 p.2
    dsimp only [pairFun]; simp_rw [deriv_neumannBasisFun2D_x, deriv_neumannBasisFun2D_y]
    exact continuous_const.mul
      ((hdx.mul (((continuous_deriv_neumannBasisFun1D L k).comp continuous_fst).mul
          ((continuous_neumannBasisFun1D L l).comp continuous_snd))).add
        (hdy.mul (((continuous_neumannBasisFun1D L k).comp continuous_fst).mul
          ((continuous_deriv_neumannBasisFun1D L l).comp continuous_snd))))
  have hrew (x y : ℝ) :
      deriv (fun ξ ↦ neumannGalerkinField L A ξ y) x *
          deriv (fun ξ ↦ neumannGalerkinField L A ξ y) x +
        deriv (fun η ↦ neumannGalerkinField L A x η) y *
          deriv (fun η ↦ neumannGalerkinField L A x η) y =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), A k l * pairFun k l x y := by
    dsimp only [pairFun]; simp_rw [deriv_neumannBasisFun2D_x, deriv_neumannBasisFun2D_y]
    nth_rw 2 [neumannGalerkinField_deriv_x L A x y]; nth_rw 2 [neumannGalerkinField_deriv_y L A x y]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  unfold neumannDirichletEnergy neumannGradPairing; simp_rw [hrew]
  rw [integral_2d_finsetSum Finset.univ L _ fun k _ ↦
    continuous_uncurry_finsetSum Finset.univ _ fun l _ ↦ htc k l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_2d_finsetSum Finset.univ L _ fun l _ ↦ htc k l]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp_rw [intervalIntegral.integral_const_mul]
    exact congr_arg (A k l * ·) (neumannGalerkinField_test_stiff L A k l)

private lemma hasDerivAt_neumannGalerkinField_time (L : ℝ) {m : ℕ}
    {Φ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {DΦ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {t : ℝ} (hΦ : ∀ k l, HasDerivAt (fun τ ↦ Φ τ k l) (DΦ k l) t) (x y : ℝ) :
    HasDerivAt (fun τ ↦ neumannGalerkinField L (Φ τ) x y) (neumannGalerkinField L DΦ x y) t := by
  rw [show (fun τ ↦ neumannGalerkinField L (Φ τ) x y) = fun τ ↦ ∑ k : Fin (m + 1),
      ∑ l : Fin (m + 1), (neumannBasisFun1D L k x * neumannBasisFun1D L l y) * Φ τ k l by
    ext τ; rw [neumannGalerkinField_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
    (hΦ k l).const_mul (neumannBasisFun1D L k x * neumannBasisFun1D L l y)).congr_deriv ?_
  rw [neumannGalerkinField_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Continuous box-integral mass conservation on the homogeneous Neumann Shen--Legendre trial space:
any trajectory `Φ` on `[t₀, t₁]` (`0 < L`, `t₀ ≤ t₁`) evolving on `(t₀, t₁)` by the weak Neumann
$H^{-1}$ relation `∀ k l, (∂_t φ, φ_{k,l}) = -(∇μ_N, ∇φ_{k,l})` satisfies `Φ t₁ 0 0 = Φ t₀ 0 0` and
`∫₀ᴸ ∫₀ᴸ φ(t₁) = ∫₀ᴸ ∫₀ᴸ φ(t₀) = L² * Φ t₀ 0 0`. -/
theorem neumann_box_integral_conserved_of_weak_flow {L t₀ t₁ : ℝ} (hL : 0 < L) (ht : t₀ ≤ t₁)
    {m : ℕ} {Φ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΦ00_cont : ContinuousOn (fun τ ↦ Φ τ 0 0) (Set.Icc t₀ t₁))
    (hflow : ∀ τ ∈ Set.Ioo t₀ t₁, ∃ DΦ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ k l, HasDerivAt (fun s ↦ Φ s k l) (DΦ k l) τ) ∧ ∀ k l : Fin (m + 1),
        neumannL2Pairing L (neumannGalerkinField L DΦ) (neumannBasisFun2D L k l) =
          -neumannGradPairing L (neumannGalerkinField L U) (neumannBasisFun2D L k l)) :
    Φ t₁ 0 0 = Φ t₀ 0 0 ∧
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (Φ t₁) x y) =
        L ^ 2 * Φ t₀ 0 0 ∧
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (Φ t₁) x y) =
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, neumannGalerkinField L (Φ t₀) x y := by
  have hd0 : ∀ τ ∈ Set.Ioo t₀ t₁, HasDerivAt (fun s ↦ Φ s 0 0) 0 τ := fun τ hτ ↦ by
    obtain ⟨DΦ, U, hderiv, hweak⟩ := hflow τ hτ
    have h00 := hweak 0 0
    unfold neumannL2Pairing neumannGradPairing at h00
    simp_rw [deriv_neumannBasisFun2D_x, deriv_neumannBasisFun2D_y] at h00
    have hconst : deriv (neumannBasisFun1D L (0 : Fin (m + 1))) = fun _ ↦ 0 := by
      ext z; rw [funext (neumannBasisFun1D_zero L)]; exact deriv_const z 1
    simp only [neumannBasisFun2D_apply, neumannBasisFun1D_zero, mul_one, hconst, mul_zero,
      add_zero, intervalIntegral.integral_zero, neg_zero, neumannGalerkinField_integral hL] at h00
    exact ((mul_eq_zero.mp h00).resolve_left (pow_ne_zero 2 hL.ne')) ▸ hderiv 0 0
  have heq : Φ t₁ 0 0 = Φ t₀ 0 0 := le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hΦ00_cont
      (fun τ hτ ↦ (hd0 τ (by rwa [interior_Icc] at hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁) hΦ00_cont
      (fun τ hτ ↦ (hd0 τ (by rwa [interior_Icc] at hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
      (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht)
  exact ⟨heq, by rw [neumannGalerkinField_integral hL, heq],
    by rw [neumannGalerkinField_integral hL, neumannGalerkinField_integral hL, heq]⟩

private lemma symm_sandwich_trace_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (∑ k : Fin n, ∑ l : Fin n, X k l * (A * Y * B) k l) =
      ∑ k : Fin n, ∑ l : Fin n, Y k l * (A * X * B) k l := by
  have htr_sum (U V : Matrix (Fin n) (Fin n) ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, U i j * V i j) = Matrix.trace (U.transpose * V) := by
    rw [Matrix.trace, Finset.sum_comm]
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr_sum, htr_sum, ← Matrix.trace_transpose (X.transpose * (A * Y * B))]
  have htr : (X.transpose * (A * Y * B)).transpose = B * (Y.transpose * (A * X)) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, hB.eq, Matrix.mul_assoc]
  rw [htr, Matrix.trace_mul_comm B]; simp only [Matrix.mul_assoc]

private lemma hasDerivAt_intervalIntegral_const {L : ℝ} (hL : 0 ≤ L) (g gt : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (hgt : Continuous (Function.uncurry gt))
    (hd : ∀ z τ, HasDerivAt (g z) (gt z τ) τ) (t₀ : ℝ) :
    HasDerivAt (fun τ ↦ ∫ z in (0 : ℝ)..L, g z τ) (∫ z in (0 : ℝ)..L, gt z t₀) t₀ := by
  simpa only [mul_zero, sub_self, zero_add] using
    intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := g) (Ft := gt) (r := fun _ ↦ 0) (s := fun _ ↦ L) (A := 0) (B := L) (δ := 1)
      (t₀ := t₀) (r' := 0) (s' := 0) zero_lt_one hg.continuousOn hgt.continuousOn
      (fun z _ τ _ ↦ hd z τ) (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hL⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨hL, le_rfl⟩)
      (hasDerivAt_const t₀ 0) (hasDerivAt_const t₀ L)

private lemma hasDerivAt_integral_2d {L : ℝ} (hL : 0 ≤ L) (H Ht : ℝ × ℝ × ℝ → ℝ)
    (hH : Continuous H) (hHt : Continuous Ht)
    (hd : ∀ x y τ, HasDerivAt (fun s ↦ H (x, y, s)) (Ht (x, y, τ)) τ) (t₀ : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, H (x, y, τ))
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, Ht (x, y, t₀)) t₀ := by
  have hy_d (x t : ℝ) := hasDerivAt_intervalIntegral_const hL
    (fun y τ ↦ H (x, y, τ)) (fun y τ ↦ Ht (x, y, τ))
    (hH.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    (hHt.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) (hd x ·) t
  have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2, q.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  exact hasDerivAt_intervalIntegral_const hL
    (fun x τ ↦ ∫ y in (0 : ℝ)..L, H (x, y, τ)) (fun x τ ↦ ∫ y in (0 : ℝ)..L, Ht (x, y, τ))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ H (p.1, y, p.2)) (hH.comp hswap) 0 L)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ Ht (p.1, y, p.2)) (hHt.comp hswap) 0 L) hy_d t₀

/-- Exact continuous Dirichlet energy dissipation law on the homogeneous Neumann Shen--Legendre
trial space: if a $C^1$ trajectory `Φ` satisfies the Galerkin Neumann Cahn--Hilliard variational
relations with discrete chemical potential `μ_N = neumannGalerkinField L U` at `t₀`, then
`(E[φ_N])'(t₀) = -neumannDirichletEnergy L μ_N ≤ 0`. -/
theorem hasDerivAt_energy_eq_neg_dirichlet_of_neumann_flow {L : ℝ} (hL : 0 ≤ L) (ε : ℝ)
    {F f : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (f u) u) (hf_cont : Continuous f) {m : ℕ}
    {Φ DΦ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hΦ_cont : ∀ k l, Continuous (fun t ↦ Φ t k l))
    (hDΦ_cont : ∀ k l, Continuous (fun t ↦ DΦ t k l))
    (hΦ_deriv : ∀ t k l, HasDerivAt (fun τ ↦ Φ τ k l) (DΦ t k l) t)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {t₀ : ℝ}
    (hflow : ∀ k l : Fin (m + 1),
      neumannL2Pairing L (neumannGalerkinField L (DΦ t₀)) (neumannBasisFun2D L k l) =
        -neumannGradPairing L (neumannGalerkinField L U) (neumannBasisFun2D L k l))
    (hchem : ∀ k l : Fin (m + 1),
      neumannL2Pairing L (neumannGalerkinField L U) (neumannBasisFun2D L k l) =
        ε ^ 2 * neumannGradPairing L (neumannGalerkinField L (Φ t₀)) (neumannBasisFun2D L k l) +
          neumannL2Pairing L (fun x y ↦ f (neumannGalerkinField L (Φ t₀) x y))
            (neumannBasisFun2D L k l)) :
    HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (Φ τ)))
      (-neumannDirichletEnergy L (neumannGalerkinField L U)) t₀ ∧
    -neumannDirichletEnergy L (neumannGalerkinField L U) ≤ 0 := by
  set M := neumannMass1D L m; set S := neumannStiff1D L m
  have hF_cont : Continuous F := Differentiable.continuous fun u ↦ (hF u).differentiableAt
  have hsylv_d (k l : Fin (m + 1)) : HasDerivAt (fun τ ↦ (S * Φ τ * M + M * Φ τ * S) k l)
      ((S * DΦ t₀ * M + M * DΦ t₀ * S) k l) t₀ := by
    rw [show (fun τ ↦ (S * Φ τ * M + M * Φ τ * S) k l) = fun τ ↦ ∑ j : Fin (m + 1),
        ∑ i : Fin (m + 1), (S k i * M j l + M k i * S j l) * Φ τ i j by
      ext τ; simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
    refine (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
      (hΦ_deriv t₀ i j).const_mul (S k i * M j l + M k i * S j l)).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hdir_deriv : HasDerivAt
      (fun τ ↦ (ε ^ 2 / 2) * neumannDirichletEnergy L (neumannGalerkinField L (Φ τ)))
      (ε ^ 2 * ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        DΦ t₀ k l * (S * Φ t₀ * M + M * Φ t₀ * S) k l) t₀ := by
    simp_rw [neumannDirichletEnergy_galerkin]
    refine ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        (hΦ_deriv t₀ k l).mul (hsylv_d k l)).const_mul (ε ^ 2 / 2)).congr_deriv ?_
    have hsymm : (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        Φ t₀ k l * (S * DΦ t₀ * M + M * DΦ t₀ * S) k l) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), DΦ t₀ k l * (S * Φ t₀ * M + M * Φ t₀ * S) k l := by
      simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      rw [symm_sandwich_trace_comm (isSymm_neumannStiff1D L m) (isSymm_neumannMass1D L m),
        symm_sandwich_trace_comm (isSymm_neumannMass1D L m) (isSymm_neumannStiff1D L m)]
    simp_rw [Finset.sum_add_distrib]; rw [hsymm]; ring
  have h3_cont {A : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      (hA : ∀ k l, Continuous (fun t ↦ A t k l)) :
      Continuous (fun p : ℝ × ℝ × ℝ ↦ neumannGalerkinField L (A p.2.2) p.1 p.2.1) := by
    change Continuous fun p : ℝ × ℝ × ℝ ↦ ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      A p.2.2 k l * neumannBasisFun1D L k p.1 * neumannBasisFun1D L l p.2.1
    exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
      (((hA k l).comp (continuous_snd.comp continuous_snd)).mul
        ((continuous_neumannBasisFun1D L k).comp continuous_fst)).mul
        ((continuous_neumannBasisFun1D L l).comp (continuous_fst.comp continuous_snd))
  have hE_deriv := (hdir_deriv.add (hasDerivAt_integral_2d hL
    (fun p ↦ F (neumannGalerkinField L (Φ p.2.2) p.1 p.2.1))
    (fun p ↦ f (neumannGalerkinField L (Φ p.2.2) p.1 p.2.1) *
      neumannGalerkinField L (DΦ p.2.2) p.1 p.2.1)
    (hF_cont.comp (h3_cont hΦ_cont)) ((hf_cont.comp (h3_cont hΦ_cont)).mul (h3_cont hDΦ_cont))
    (fun x y τ ↦ (hF _).comp τ (hasDerivAt_neumannGalerkinField_time L (hΦ_deriv τ) x y))
    t₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
      neumannGinzburgLandauEnergy_def L ε F (neumannGalerkinField L (Φ τ)))
  refine ⟨hE_deriv.congr_deriv ?_, neg_nonpos.mpr (neumannDirichletEnergy_nonneg hL _)⟩
  have hfc : Continuous (Function.uncurry fun x y ↦ f (neumannGalerkinField L (Φ t₀) x y)) :=
    hf_cont.comp (continuous_uncurry_neumannGalerkinField L (Φ t₀))
  rw [← neumannL2Pairing_def, neumannL2Pairing_galerkin_right L _ hfc (DΦ t₀), Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      (ε ^ 2 * (DΦ t₀ k l * (S * Φ t₀ * M + M * Φ t₀ * S) k l) +
        DΦ t₀ k l * neumannL2Pairing L (fun x y ↦ f (neumannGalerkinField L (Φ t₀) x y))
          (neumannBasisFun2D L k l))) =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), DΦ t₀ k l * (M * U * M) k l := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hc := hchem k l
    rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff] at hc
    linarith [congr_arg (DΦ t₀ k l * ·) hc]
  rw [h1, symm_sandwich_trace_comm (isSymm_neumannMass1D L m) (isSymm_neumannMass1D L m),
    neumannDirichletEnergy_galerkin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hf_kl := hflow k l
  rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff] at hf_kl
  rw [hf_kl]; ring

end Galerkin2D

/-! ### 3. 2D Lagrange Interpolation, Load Matrix, Chemical Potential, and Weak Equivalence -/

section LagrangeAndWeakEquiv

/-- Two-dimensional tensor-product Lagrange polynomial interpolation operator associated with 1D
node tuples `nodesX : Fin nX → ℝ` and `nodesY : Fin nY → ℝ` (for pairwise distinct nodes). -/
def tensorLagrangeInterp2D {nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin nX, ∑ j : Fin nY, g (nodesX i) (nodesY j) *
    (Lagrange.basis Finset.univ nodesX i).eval x * (Lagrange.basis Finset.univ nodesY j).eval y
@[grind =] theorem tensorLagrangeInterp2D_apply {nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    tensorLagrangeInterp2D nodesX nodesY g x y = ∑ i : Fin nX, ∑ j : Fin nY,
      g (nodesX i) (nodesY j) * (Lagrange.basis Finset.univ nodesX i).eval x *
        (Lagrange.basis Finset.univ nodesY j).eval y := by rfl

private lemma tensorLagrangeInterp2D_sub {nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (g₁ g₂ : ℝ → ℝ → ℝ) (x y : ℝ) :
    tensorLagrangeInterp2D nodesX nodesY (fun ξ η ↦ g₁ ξ η - g₂ ξ η) x y =
      tensorLagrangeInterp2D nodesX nodesY g₁ x y -
        tensorLagrangeInterp2D nodesX nodesY g₂ x y := by
  simp only [tensorLagrangeInterp2D_apply, sub_mul, Finset.sum_sub_distrib]

private lemma tensorLagrangeInterp2D_smul {nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (c : ℝ) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    tensorLagrangeInterp2D nodesX nodesY (fun ξ η ↦ c * g ξ η) x y =
      c * tensorLagrangeInterp2D nodesX nodesY g x y := by
  simp only [tensorLagrangeInterp2D_apply, mul_assoc, Finset.mul_sum]

/-- Exact nodal interpolation property: for injective 1D node tuples `nodesX` and `nodesY`,
`tensorLagrangeInterp2D` reproduces `g` at every grid point `(nodesX i, nodesY j)`. -/
@[simp] theorem tensorLagrangeInterp2D_eval_nodes {nX nY : ℕ} {nodesX : Fin nX → ℝ}
    {nodesY : Fin nY → ℝ} (hX : Function.Injective nodesX) (hY : Function.Injective nodesY)
    (g : ℝ → ℝ → ℝ) (i : Fin nX) (j : Fin nY) :
    tensorLagrangeInterp2D nodesX nodesY g (nodesX i) (nodesY j) = g (nodesX i) (nodesY j) := by
  rw [tensorLagrangeInterp2D_apply, Fintype.sum_eq_single i fun i' hi' ↦ ?_,
    Fintype.sum_eq_single j fun j' hj' ↦ ?_]
  · rw [Lagrange.eval_basis_self hX.injOn (Finset.mem_univ i),
      Lagrange.eval_basis_self hY.injOn (Finset.mem_univ j), mul_one, mul_one]
  · rw [Lagrange.eval_basis_of_ne hj' (Finset.mem_univ j), mul_zero]
  · refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [Lagrange.eval_basis_of_ne hi' (Finset.mem_univ i), mul_zero, zero_mul]

private lemma tensorLagrangeInterp2D_poly_mul {nX nY : ℕ} {nodesX : Fin nX → ℝ}
    {nodesY : Fin nY → ℝ} (hX : Function.Injective nodesX) (hY : Function.Injective nodesY)
    {px py : ℝ[X]} (hpx : px.degree < nX) (hpy : py.degree < nY) (x y : ℝ) :
    tensorLagrangeInterp2D nodesX nodesY (fun ξ η ↦ px.eval ξ * py.eval η) x y =
      px.eval x * py.eval y := by
  have hx_eq : px = Lagrange.interpolate Finset.univ nodesX (fun i ↦ px.eval (nodesX i)) :=
    Lagrange.eq_interpolate hX.injOn (by simpa using hpx)
  have hy_eq : py = Lagrange.interpolate Finset.univ nodesY (fun j ↦ py.eval (nodesY j)) :=
    Lagrange.eq_interpolate hY.injOn (by simpa using hpy)
  calc
    tensorLagrangeInterp2D nodesX nodesY (fun ξ η ↦ px.eval ξ * py.eval η) x y
      = (Lagrange.interpolate Finset.univ nodesX (fun i ↦ px.eval (nodesX i))).eval x *
          (Lagrange.interpolate Finset.univ nodesY (fun j ↦ py.eval (nodesY j))).eval y := by
        rw [tensorLagrangeInterp2D_apply, Lagrange.interpolate_apply, Lagrange.interpolate_apply,
          Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    _ = px.eval x * py.eval y := by rw [← hx_eq, ← hy_eq]

/-- Exact idempotence $\Pi_{LP} \phi_N = \phi_N$ on `neumannGalerkinField L Φ` whenever `nodesX`
and `nodesY` have at least `m + 3` pairwise distinct nodes (`N + 1` for degree `N = m + 2`). -/
theorem tensorLagrangeInterp2D_neumannGalerkinField (L : ℝ) {m nX nY : ℕ}
    (hmX : m + 3 ≤ nX) (hmY : m + 3 ≤ nY) {nodesX : Fin nX → ℝ} {nodesY : Fin nY → ℝ}
    (hX : Function.Injective nodesX) (hY : Function.Injective nodesY)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) :
    tensorLagrangeInterp2D nodesX nodesY (neumannGalerkinField L Φ) x y =
      neumannGalerkinField L Φ x y := by
  let aff : ℝ[X] := Polynomial.C (2 / L) * Polynomial.X - Polynomial.C 1
  have haff_deg : aff.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  have hbasis_poly (k : Fin (m + 1)) : ∃ pk : ℝ[X], pk.degree < ((m + 3 : ℕ) : WithBot ℕ) ∧
      ∀ z : ℝ, pk.eval z = neumannBasisFun1D L k z := by
    refine ⟨(shenNeumannPoly k.1).comp aff, ?_, fun z ↦ ?_⟩
    · have hk : (shenNeumannPoly k.1).natDegree ≤ m + 2 := by
        rw [natDegree_shenNeumannPoly]; split_ifs <;> omega
      have hnd : ((shenNeumannPoly k.1).comp aff).natDegree < m + 3 :=
        lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hk haff_deg)) (by omega)
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnd)
    · simp only [aff, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, neumannBasisFun1D_def, shenNeumannFun_apply]; ring_nf
  have hsum (g : Fin (m + 1) → ℝ → ℝ → ℝ) :
      tensorLagrangeInterp2D nodesX nodesY (fun ξ η ↦ ∑ a : Fin (m + 1), g a ξ η) x y =
        ∑ a : Fin (m + 1), tensorLagrangeInterp2D nodesX nodesY (g a) x y := by
    simp only [tensorLagrangeInterp2D_apply, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [funext₂ (neumannGalerkinField_apply L Φ), hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨pk, hpk_deg, hpk_eval⟩ := hbasis_poly k; obtain ⟨pl, hpl_deg, hpl_eval⟩ := hbasis_poly l
  have hrew : (fun ξ η ↦ Φ k l * neumannBasisFun1D L k ξ * neumannBasisFun1D L l η) =
      fun ξ η ↦ Φ k l * (pk.eval ξ * pl.eval η) := by ext ξ η; rw [hpk_eval, hpl_eval]; ring
  rw [hrew, tensorLagrangeInterp2D_smul, tensorLagrangeInterp2D_poly_mul hX hY
    (hpk_deg.trans_le (WithBot.coe_le_coe.mpr hmX))
    (hpl_deg.trans_le (WithBot.coe_le_coe.mpr hmY)), hpk_eval, hpl_eval, mul_assoc]

private lemma continuous_uncurry_tensorLagrangeInterp2D {nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (g : ℝ → ℝ → ℝ) :
    Continuous (Function.uncurry (tensorLagrangeInterp2D nodesX nodesY g)) :=
  continuous_uncurry_separable_sum (Matrix.of fun i j ↦ g (nodesX i) (nodesY j))
    (fun i x ↦ (Lagrange.basis Finset.univ nodesX i).eval x)
    (fun j y ↦ (Lagrange.basis Finset.univ nodesY j).eval y)
    (fun i ↦ (Lagrange.basis Finset.univ nodesX i).continuous)
    (fun j ↦ (Lagrange.basis Finset.univ nodesY j).continuous)

/-- Concrete 2D interpolated Shen--Legendre Galerkin load matrix on `[0, L]²`. -/
def neumannInterpLoadMatrix (L : ℝ) (m : ℕ) {nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (v : ℝ → ℝ → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k l ↦ neumannL2Pairing L (tensorLagrangeInterp2D nodesX nodesY v)
    (neumannBasisFun2D L k l)
@[simp, grind =] theorem neumannInterpLoadMatrix_apply (L : ℝ) (m : ℕ) {nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (v : ℝ → ℝ → ℝ) (k l : Fin (m + 1)) :
    neumannInterpLoadMatrix L m nodesX nodesY v k l =
      neumannL2Pairing L (tensorLagrangeInterp2D nodesX nodesY v)
        (neumannBasisFun2D L k l) := by rfl
@[simp, grind =] theorem neumannInterpLoadMatrix_zero (L : ℝ) (m : ℕ) {nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) :
    neumannInterpLoadMatrix L m nodesX nodesY (fun _ _ ↦ 0) = 0 := by
  ext k l; simp [neumannL2Pairing_def, tensorLagrangeInterp2D_apply]

/-- Discrete Shen--Legendre chemical potential coefficient matrix associated with `Φ`. -/
def neumannChemPotMatrix (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (ε ^ 2) • ((neumannMass1D L m)⁻¹ * neumannStiff1D L m * Φ +
      Φ * neumannStiff1D L m * (neumannMass1D L m)⁻¹) + s • Φ +
    (neumannMass1D L m)⁻¹ * neumannInterpLoadMatrix L m nodesX nodesY
      (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y)) * (neumannMass1D L m)⁻¹
theorem neumannChemPotMatrix_def (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ)
    (nodesY : Fin nY → ℝ) (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannChemPotMatrix L ε s nodesX nodesY f Φ =
      (ε ^ 2) • ((neumannMass1D L m)⁻¹ * neumannStiff1D L m * Φ +
          Φ * neumannStiff1D L m * (neumannMass1D L m)⁻¹) + s • Φ +
        (neumannMass1D L m)⁻¹ * neumannInterpLoadMatrix L m nodesX nodesY
          (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y)) *
          (neumannMass1D L m)⁻¹ := by rfl

private lemma inv_mass1D_sandwich {L : ℝ} (hL : 0 < L) {m : ℕ}
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (neumannMass1D L m)⁻¹ * (neumannMass1D L m * X * neumannMass1D L m) *
      (neumannMass1D L m)⁻¹ = X := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neumannMass1D hL m)
  rw [show (neumannMass1D L m)⁻¹ * (neumannMass1D L m * X * neumannMass1D L m) *
      (neumannMass1D L m)⁻¹ = ((neumannMass1D L m)⁻¹ * neumannMass1D L m) * X *
      (neumannMass1D L m * (neumannMass1D L m)⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]

/-- Stabilization-independence identity: when `0 < L` and `nodesX, nodesY` have at least `m + 3`
pairwise distinct nodes, `neumannChemPotMatrix` equals the unshifted Galerkin chemical potential
matrix `ε² (M⁻¹ S Φ + Φ S M⁻¹) + M⁻¹ F^Φ M⁻¹`. -/
theorem neumannChemPotMatrix_eq_unshifted {L : ℝ} (hL : 0 < L) (ε s : ℝ) {m nX nY : ℕ}
    (hmX : m + 3 ≤ nX) (hmY : m + 3 ≤ nY) {nodesX : Fin nX → ℝ} {nodesY : Fin nY → ℝ}
    (hX : Function.Injective nodesX) (hY : Function.Injective nodesY) (f : ℝ → ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannChemPotMatrix L ε s nodesX nodesY f Φ =
      (ε ^ 2) • ((neumannMass1D L m)⁻¹ * neumannStiff1D L m * Φ +
          Φ * neumannStiff1D L m * (neumannMass1D L m)⁻¹) +
        (neumannMass1D L m)⁻¹ * neumannInterpLoadMatrix L m nodesX nodesY
          (fun x y ↦ f (neumannGalerkinField L Φ x y)) * (neumannMass1D L m)⁻¹ := by
  have hload : neumannInterpLoadMatrix L m nodesX nodesY
        (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y)) =
      neumannInterpLoadMatrix L m nodesX nodesY (fun x y ↦ f (neumannGalerkinField L Φ x y)) -
        s • (neumannMass1D L m * Φ * neumannMass1D L m) := by
    ext k l
    simp only [neumannInterpLoadMatrix_apply, neumannL2Pairing_def, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, stabilizedBulkTerm_apply, tensorLagrangeInterp2D_sub,
      tensorLagrangeInterp2D_smul, tensorLagrangeInterp2D_neumannGalerkinField L hmX hmY hX hY Φ]
    let f₁ (x y : ℝ) := tensorLagrangeInterp2D nodesX nodesY
      (fun ξ η ↦ f (neumannGalerkinField L Φ ξ η)) x y * neumannBasisFun2D L k l x y
    let f₂ (x y : ℝ) := -(s * (neumannGalerkinField L Φ x y * neumannBasisFun2D L k l x y))
    have hc_b : Continuous (Function.uncurry (neumannBasisFun2D L k l)) :=
      ((continuous_neumannBasisFun1D L k).comp continuous_fst).mul
        ((continuous_neumannBasisFun1D L l).comp continuous_snd)
    simp_rw [show ∀ x y, (tensorLagrangeInterp2D nodesX nodesY
        (fun ξ η ↦ f (neumannGalerkinField L Φ ξ η)) x y -
        s * neumannGalerkinField L Φ x y) * neumannBasisFun2D L k l x y = f₁ x y + f₂ x y from
      fun x y ↦ by dsimp only [f₁, f₂]; ring]
    rw [integral_2d_add L f₁ f₂ ((continuous_uncurry_tensorLagrangeInterp2D _ _ _).mul hc_b)
      ((continuous_const.mul ((continuous_uncurry_neumannGalerkinField L Φ).mul hc_b)).neg)]
    dsimp only [f₁, f₂]
    simp_rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [← neumannL2Pairing_def L (neumannGalerkinField L Φ) (neumannBasisFun2D L k l),
      neumannGalerkinField_test_mass]; ring
  rw [neumannChemPotMatrix_def, hload, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, inv_mass1D_sandwich hL Φ]; abel
/-- Concrete 2D discrete chemical potential field in the homogeneous Neumann trial space. -/
def neumannChemPot2D (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : ℝ) : ℝ :=
  neumannGalerkinField L (neumannChemPotMatrix L ε s nodesX nodesY f Φ) x y
theorem neumannChemPot2D_def (L ε s : ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (f : ℝ → ℝ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    neumannChemPot2D L ε s nodesX nodesY f Φ =
      neumannGalerkinField L (neumannChemPotMatrix L ε s nodesX nodesY f Φ) := by rfl
/-- Exact weak Galerkin pairing of `neumannChemPot2D` against $\varphi_{k, l}$ (`0 < L`). -/
theorem neumannChemPot2D_test_mass {L : ℝ} (hL : 0 < L) (ε s : ℝ) {m nX nY : ℕ}
    (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ) (f : ℝ → ℝ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin (m + 1)) :
    neumannL2Pairing L (neumannChemPot2D L ε s nodesX nodesY f Φ) (neumannBasisFun2D L k l) =
      (neumannMass1D L m * neumannChemPotMatrix L ε s nodesX nodesY f Φ *
        neumannMass1D L m) k l ∧
    neumannMass1D L m * neumannChemPotMatrix L ε s nodesX nodesY f Φ * neumannMass1D L m =
      (ε ^ 2) • (neumannStiff1D L m * Φ * neumannMass1D L m +
          neumannMass1D L m * Φ * neumannStiff1D L m) +
        s • (neumannMass1D L m * Φ * neumannMass1D L m) +
        neumannInterpLoadMatrix L m nodesX nodesY
          (fun x y ↦ stabilizedBulkTerm s f (neumannGalerkinField L Φ x y)) := by
  set M := neumannMass1D L m; set S := neumannStiff1D L m
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_neumannMass1D hL m)
  have hMMi := Matrix.mul_nonsing_inv M hdet; have hMiM := Matrix.nonsing_inv_mul M hdet
  refine ⟨neumannGalerkinField_test_mass L _ k l, ?_⟩
  rw [neumannChemPotMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]
  have h1 : M * (M⁻¹ * S * Φ) * M = S * Φ * M := by
    simpa only [Matrix.mul_assoc, Matrix.one_mul] using congr_arg (· * (S * Φ * M)) hMMi
  have h2 : M * (Φ * S * M⁻¹) * M = M * Φ * S := by
    simpa only [Matrix.mul_assoc, Matrix.mul_one] using congr_arg (M * Φ * S * ·) hMiM
  have h3 (Nhat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : M * (M⁻¹ * Nhat * M⁻¹) * M = Nhat := by
    rw [show M * (M⁻¹ * Nhat * M⁻¹) * M = (M * M⁻¹) * Nhat * (M⁻¹ * M) by
      simp only [Matrix.mul_assoc], hMMi, hMiM, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2, h3]

section WeakAndMatrixPredicates
variable (L ε s θ : ℝ) (F f : ℝ → ℝ) {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
  (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Set ℝ)

/-- Weak Shen--Legendre Galerkin semi-discrete homogeneous Neumann Cahn--Hilliard TDSR formulation
on `I ⊆ ℝ`: tests the $H^{-1}$ flow equation and interpolated chemical-potential equation against
every basis product $\varphi_{k, l}$ alongside the enforced energy dissipation rate. -/
def IsNeumannCHWeakSemidiscrete : Prop :=
  ∀ t ∈ I, ∃ DΦ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
    (∀ k l, HasDerivAt (fun τ ↦ R τ * Ψ τ k l) (DΦ k l) t) ∧
    (∀ k l : Fin (m + 1), neumannL2Pairing L (neumannGalerkinField L DΦ) (neumannBasisFun2D L k l) =
      -neumannGradPairing L (neumannGalerkinField L U) (neumannBasisFun2D L k l)) ∧
    (∀ k l : Fin (m + 1), neumannL2Pairing L (neumannGalerkinField L U) (neumannBasisFun2D L k l) =
      ε ^ 2 * neumannGradPairing L (neumannGalerkinField L (R t • Ψ t)) (neumannBasisFun2D L k l) +
        s * neumannL2Pairing L (neumannGalerkinField L (R t • Ψ t)) (neumannBasisFun2D L k l) +
        neumannL2Pairing L (tensorLagrangeInterp2D nodesX nodesY
          (fun ξ η ↦ stabilizedBulkTerm s f (neumannGalerkinField L (R t • Ψ t) ξ η)))
          (neumannBasisFun2D L k l)) ∧
    HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R τ • Ψ τ)) +
      θ * (R τ) ^ 2) (-neumannDirichletEnergy L (neumannGalerkinField L U)) t
@[simp, grind =] theorem isNeumannCHWeakSemidiscrete_iff :
    IsNeumannCHWeakSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      ∀ t ∈ I, ∃ DΦ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (∀ k l, HasDerivAt (fun τ ↦ R τ * Ψ τ k l) (DΦ k l) t) ∧
        (∀ k l : Fin (m + 1), neumannL2Pairing L (neumannGalerkinField L DΦ)
          (neumannBasisFun2D L k l) = -neumannGradPairing L (neumannGalerkinField L U)
          (neumannBasisFun2D L k l)) ∧
        (∀ k l : Fin (m + 1), neumannL2Pairing L (neumannGalerkinField L U)
          (neumannBasisFun2D L k l) = ε ^ 2 * neumannGradPairing L
            (neumannGalerkinField L (R t • Ψ t)) (neumannBasisFun2D L k l) +
            s * neumannL2Pairing L (neumannGalerkinField L (R t • Ψ t)) (neumannBasisFun2D L k l) +
            neumannL2Pairing L (tensorLagrangeInterp2D nodesX nodesY
              (fun ξ η ↦ stabilizedBulkTerm s f (neumannGalerkinField L (R t • Ψ t) ξ η)))
              (neumannBasisFun2D L k l)) ∧
        HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R τ • Ψ τ)) +
          θ * (R τ) ^ 2) (-neumannDirichletEnergy L (neumannGalerkinField L U)) t := by rfl

/-- Coupled generalized Sylvester matrix ODE semi-discrete formulation on `I ⊆ ℝ`:
$M \Phi' M + S \mathcal{U} M + M \mathcal{U} S = 0$ with enforced energy dissipation rate. -/
def IsNeumannCHMatrixSemidiscrete : Prop :=
  ∀ t ∈ I, (∃ DΦ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ k l, HasDerivAt (fun τ ↦ R τ * Ψ τ k l) (DΦ k l) t) ∧
      neumannMass1D L m * DΦ * neumannMass1D L m +
        (neumannStiff1D L m * neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t) *
            neumannMass1D L m +
          neumannMass1D L m * neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t) *
            neumannStiff1D L m) = 0) ∧
    HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R τ • Ψ τ)) +
      θ * (R τ) ^ 2)
      (-neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R t • Ψ t))) t
@[simp, grind =] theorem isNeumannCHMatrixSemidiscrete_iff :
    IsNeumannCHMatrixSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      ∀ t ∈ I, (∃ DΦ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
          (∀ k l, HasDerivAt (fun τ ↦ R τ * Ψ τ k l) (DΦ k l) t) ∧
          neumannMass1D L m * DΦ * neumannMass1D L m +
            (neumannStiff1D L m * neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t) *
                neumannMass1D L m +
              neumannMass1D L m * neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t) *
                neumannStiff1D L m) = 0) ∧
        HasDerivAt (fun τ ↦ neumannGinzburgLandauEnergy L ε F (neumannGalerkinField L (R τ • Ψ τ)) +
          θ * (R τ) ^ 2)
          (-neumannDirichletEnergy L (neumannChemPot2D L ε s nodesX nodesY f (R t • Ψ t))) t := by
  rfl
end WeakAndMatrixPredicates

/-- Exact equivalence between the weak Shen--Legendre Galerkin semi-discrete formulation
`IsNeumannCHWeakSemidiscrete` and the coupled generalized Sylvester matrix ODE system
`IsNeumannCHMatrixSemidiscrete` for `0 < L`. -/
theorem isNeumannCHWeakSemidiscrete_iff_matrix {L : ℝ} (hL : 0 < L) (ε s θ : ℝ) (F f : ℝ → ℝ)
    {m nX nY : ℕ} (nodesX : Fin nX → ℝ) (nodesY : Fin nY → ℝ)
    (R : ℝ → ℝ) (Ψ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (I : Set ℝ) :
    IsNeumannCHWeakSemidiscrete L ε s θ F f nodesX nodesY R Ψ I ↔
      IsNeumannCHMatrixSemidiscrete L ε s θ F f nodesX nodesY R Ψ I := by
  rw [isNeumannCHWeakSemidiscrete_iff, isNeumannCHMatrixSemidiscrete_iff]
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  let U₀ := neumannChemPotMatrix L ε s nodesX nodesY f (R t • Ψ t)
  have hU₀ := (neumannChemPot2D_test_mass hL ε s nodesX nodesY f (R t • Ψ t) 0 0).2
  constructor
  · rintro ⟨DΦ, U, hderiv, heq1, heq2, henergy⟩
    have hMU : neumannMass1D L m * U * neumannMass1D L m =
        neumannMass1D L m * U₀ * neumannMass1D L m := by
      rw [hU₀]; ext k l; have hk := heq2 k l
      rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff,
        neumannGalerkinField_test_mass, ← neumannInterpLoadMatrix_apply] at hk
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hk
    have hU_eq : U = U₀ := by
      simpa only [inv_mass1D_sandwich hL] using
        congr_arg (fun Z ↦ (neumannMass1D L m)⁻¹ * Z * (neumannMass1D L m)⁻¹) hMU
    subst hU_eq; refine ⟨⟨DΦ, hderiv, Matrix.ext fun k l ↦ ?_⟩, henergy⟩
    have hk := heq1 k l; rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff] at hk
    dsimp only [U₀] at hk; simp only [Matrix.add_apply, Matrix.zero_apply] at hk ⊢; linarith
  · rintro ⟨⟨DΦ, hderiv, hmat⟩, henergy⟩
    refine ⟨DΦ, U₀, hderiv, fun k l ↦ ?_, fun k l ↦ ?_, henergy⟩
    · rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff]
      have hk := congr_fun₂ hmat k l; dsimp only [U₀]
      simp only [Matrix.add_apply, Matrix.zero_apply] at hk ⊢; linarith
    · rw [neumannGalerkinField_test_mass, neumannGalerkinField_test_stiff,
        neumannGalerkinField_test_mass, ← neumannInterpLoadMatrix_apply]
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using congr_fun₂ hU₀ k l

end LagrangeAndWeakEquiv

end Papers.arxiv_2310_00824
