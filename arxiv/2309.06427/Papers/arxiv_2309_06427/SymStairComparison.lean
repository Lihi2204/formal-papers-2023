module

/- Source paper attribution (adapted work):
   Adapted from: Xueyi Bu and Brian Plancher, "Symmetric Stair Preconditioning of Linear Systems
   for Parallel Trajectory Optimization", arXiv:2309.06427 (2023-09-12),
   https://arxiv.org/abs/2309.06427. Copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2309_06427.SymStairSpectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Conditioning Comparison Between `\Phi_{sym}` and `\Phi_{add}` and Trajectory Witness

Formalization of the Section 4 (`tex/5_symstair.tex`) spectral
range comparison and condition-number inequalities `\eqref{eq:max}`, `\eqref{eq:min}`, and
`\eqref{eq:finalVals}`, together with a concrete `N = 2, nx = 2, nu = 1` Euler-discretized
trajectory-optimization non-vacuity witness:

1. **Stair and additive preconditioner eigenvalue intervals** (`\eqref{eq:finalVals}`):
   - `Papers.«arxiv-2309.06427».mem_Ico_of_isEigenpair_stairLeftIter` (`\lambda ∈ [0, 1)` for
     `\Psi_l^{-1} P_l`),
   - `Papers.«arxiv-2309.06427».isReal_and_mem_Ioc_of_isEigenpair_addStairPrecondInv_mul`
     (`\mu ∈ (0, 9/8]`),
   - `Papers.«arxiv-2309.06427».mem_Ioc_of_real_isEigenpair_addStairPrecondInv_mul`.
2. **Symmetric preconditioned operators**:
   - `Papers.«arxiv-2309.06427».posDef_symPrecond_symStair` (`S^{1/2} \Phi_{sym}^{-1} S^{1/2}`),
   - `Papers.«arxiv-2309.06427».posDef_symPrecond_addStair` (`S^{1/2} \Phi_{add}^{-1} S^{1/2}`).
3. **Maximal, minimal, and condition-number comparisons** (`\eqref{eq:max}`, `\eqref{eq:min}`,
   `\eqref{eq:finalVals}`):
   - `Papers.«arxiv-2309.06427».isSymm_one_sub_symPrecond_symStair`,
   - `Papers.«arxiv-2309.06427».symStair_maxEigenvalue_le_addStair`
     (`\lambda_max(\Phi_{sym}^{-1} S) ≤ 1 ≤ \lambda_max(\Phi_{add}^{-1} S) ≤ 9/8`),
   - `Papers.«arxiv-2309.06427».symStair_maxEigenvalue_chain_of_isEigenpair_stairLeftIter` (full
     `\eqref{eq:max}` chain for every nonzero eigenvalue `\lambda` of `\Psi_l^{-1} P_l`),
   - `Papers.«arxiv-2309.06427».addStair_minEigenvalue_le_symStair`
     (`0 < \lambda_min(\Phi_{add}^{-1} S) ≤ \lambda_min(\Phi_{sym}^{-1} S)`),
   - `Papers.«arxiv-2309.06427».symStair_minEigenvalue_chain_of_ne_blockDiagPart` (full
     `\eqref{eq:min}` chain and exact formula `1 - (\lambda_{\max}^+ + \sqrt{\lambda_{\max}^+})/2`),
   - `Papers.«arxiv-2309.06427».exists_nonzero_isEigenpair_stairLeftIter_of_ne_blockDiagPart`,
   - `Papers.«arxiv-2309.06427».symStair_spectralCond_le_addStair`
     (`\kappa(\Phi_{sym}) ≤ \kappa(\Phi_{add})`),
   - `Papers.«arxiv-2309.06427».symStair_lt_addStair_of_ne_blockDiagPart`: strict inequalities in
     `\eqref{eq:max}`, `\eqref{eq:min}`, and condition number whenever `S ≠ blockDiagPart S`.
4. **Domain-authentic trajectory-optimization non-vacuity witness**:
   - `Papers.«arxiv-2309.06427».trajOpt_symStair_nonvacuity_witness`: concrete
     `N = 2, nx = 2, nu = 1` discrete-time trajectory optimization Schur complement
     `-trajOptSchurMatrix A B Q R` satisfying all hypotheses jointly with strict condition-number
     improvement.

## Main declarations

- `Papers.«arxiv-2309.06427».mem_Ico_of_isEigenpair_stairLeftIter`,
  `Papers.«arxiv-2309.06427».isReal_and_mem_Ioc_of_isEigenpair_addStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».mem_Ioc_of_real_isEigenpair_addStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».posDef_symPrecond_symStair`,
  `Papers.«arxiv-2309.06427».posDef_symPrecond_addStair`,
  `Papers.«arxiv-2309.06427».isSymm_one_sub_symPrecond_symStair`,
  `Papers.«arxiv-2309.06427».symStair_maxEigenvalue_le_addStair`,
  `Papers.«arxiv-2309.06427».symStair_maxEigenvalue_chain_of_isEigenpair_stairLeftIter`,
  `Papers.«arxiv-2309.06427».addStair_minEigenvalue_le_symStair`,
  `Papers.«arxiv-2309.06427».symStair_minEigenvalue_chain_of_ne_blockDiagPart`,
  `Papers.«arxiv-2309.06427».exists_nonzero_isEigenpair_stairLeftIter_of_ne_blockDiagPart`,
  `Papers.«arxiv-2309.06427».symStair_spectralCond_le_addStair`,
  `Papers.«arxiv-2309.06427».symStair_lt_addStair_of_ne_blockDiagPart`,
  `Papers.«arxiv-2309.06427».trajOpt_symStair_nonvacuity_witness`.

## Source correspondence

- `tex/5_symstair.tex`: `\label{eq:max}`, `\label{eq:min}`,
  `\label{eq:finalVals}`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06427

open scoped Matrix MatrixOrder


/-! ### 1. Symmetric preconditioned operators and eigenpair bridges -/

section PrecondSymm
variable {n m : ℕ}

/-- Positive-definiteness of the symmetric preconditioned matrix
`S^{1/2} \Phi_{sym}^{-1} S^{1/2}`. -/
theorem posDef_symPrecond_symStair {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S).PosDef :=
  posDef_sqrt_mul_symStairPrecondInv_mul_sqrt hS hT

/-- Positive-definiteness of the symmetric preconditioned matrix
`S^{1/2} \Phi_{add}^{-1} S^{1/2}`. -/
theorem posDef_symPrecond_addStair {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (CFC.sqrt S * addStairPrecondInv S * CFC.sqrt S).PosDef := by
  let Sh := CFC.sqrt S
  have hSh_unit : IsUnit Sh := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hSh_herm : Sh.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hSh_star : star Sh = Sh := by rw [Matrix.star_eq_conjTranspose, hSh_herm.eq]
  have hphi := posDef_addStairPrecondInv hS hT
  have heq : Sh * addStairPrecondInv S * Sh = star Sh * addStairPrecondInv S * Sh := by
    rw [hSh_star]
  change (Sh * addStairPrecondInv S * Sh).PosDef
  rw [heq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSh_unit).mpr hphi

private lemma isEigenpair_symPrecond_of_mul {S Pinv : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (Pinv * S) μ v) :
    IsEigenpair (CFC.sqrt S * Pinv * CFC.sqrt S) μ (CFC.sqrt S *ᵥ v) := by
  let Sh := CFC.sqrt S
  have hSh_unit : IsUnit Sh := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hSh_sq : Sh * Sh = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hv_ne : Sh *ᵥ v ≠ 0 := fun h0 ↦
    h.ne_zero (Matrix.mulVec_injective_of_isUnit hSh_unit (h0.trans (Matrix.mulVec_zero Sh).symm))
  refine ⟨hv_ne, ?_⟩
  calc (Sh * Pinv * Sh) *ᵥ (Sh *ᵥ v)
      = (Sh * (Pinv * (Sh * Sh))) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = Sh *ᵥ ((Pinv * S) *ᵥ v) := by
          rw [hSh_sq, ← Matrix.mulVec_mulVec]
    _ = μ • (Sh *ᵥ v) := by rw [h.mulVec_eq, Matrix.mulVec_smul]

private lemma isEigenpair_mul_of_symPrecond {S Pinv : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) {μ : ℝ} {w : Fin n × Fin m → ℝ}
    (h : IsEigenpair (CFC.sqrt S * Pinv * CFC.sqrt S) μ w) :
    IsEigenpair (Pinv * S) μ ((CFC.sqrt S)⁻¹ *ᵥ w) := by
  let Sh := CFC.sqrt S
  have hSh_unit : IsUnit Sh := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hSh_det : IsUnit Sh.det := (Matrix.isUnit_iff_isUnit_det Sh).mp hSh_unit
  have hSh_inv_unit : IsUnit Sh⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hSh_unit
  have hSh_sq : Sh * Sh = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hv_ne : Sh⁻¹ *ᵥ w ≠ 0 := fun h0 ↦
    h.ne_zero (Matrix.mulVec_injective_of_isUnit hSh_inv_unit
      (h0.trans (Matrix.mulVec_zero Sh⁻¹).symm))
  refine ⟨hv_ne, ?_⟩
  calc (Pinv * S) *ᵥ (Sh⁻¹ *ᵥ w)
      = (Pinv * (Sh * Sh)) *ᵥ (Sh⁻¹ *ᵥ w) := by rw [hSh_sq]
    _ = ((Pinv * Sh * Sh) * Sh⁻¹) *ᵥ w := by
          rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = (Sh⁻¹ * (Sh * Pinv * Sh)) *ᵥ w := by
          congr 1
          calc Pinv * Sh * Sh * Sh⁻¹
              = Pinv * Sh := by
                  rw [Matrix.mul_assoc (Pinv * Sh) Sh Sh⁻¹,
                    Matrix.mul_nonsing_inv Sh hSh_det, Matrix.mul_one]
            _ = (Sh⁻¹ * Sh) * Pinv * Sh := by
                  rw [Matrix.nonsing_inv_mul Sh hSh_det, Matrix.one_mul]
            _ = Sh⁻¹ * (Sh * Pinv * Sh) := by simp only [Matrix.mul_assoc]
    _ = Sh⁻¹ *ᵥ ((Sh * Pinv * Sh) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = μ • (Sh⁻¹ *ᵥ w) := by rw [h.mulVec_eq, Matrix.mulVec_smul]

private lemma isEigenpair_blockJacobi_of_symmK {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) :
    let hD := posDef_blockDiagPart_of_posDef hS
    let Dh := hD.invSqrt
    let K_tilde := 1 - Dh * S * Dh
    K_tilde.IsSymm ∧
      (∀ i : Fin n, IsUnit (block S i i)) ∧
      Dh * K_tilde * Dh⁻¹ = blockJacobiIter S ∧
      Dh * (K_tilde ^ 2) * Dh⁻¹ = (blockJacobiIter S) ^ 2 ∧
      stairAlternatingSign * Dh = Dh * stairAlternatingSign := by
  intro hD Dh K_tilde
  have hS_tilde : (Dh * S * Dh).PosDef := hD.posDef_invSqrt_mul_mul_invSqrt hS
  have hK_symm : K_tilde.IsSymm :=
    (Matrix.isSymm_one : (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ).IsSymm).sub
      hS_tilde.isHermitian.isSymm
  have hDunit : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  have hdetDh : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit_invSqrt
  have hK : Dh * K_tilde * Dh⁻¹ = blockJacobiIter S := by
    rw [blockJacobiIter_def]
    calc Dh * (1 - Dh * S * Dh) * Dh⁻¹
        = Dh * Dh⁻¹ - (Dh * Dh) * S * (Dh * Dh⁻¹) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 - (blockDiagPart S)⁻¹ * S := by
            rw [Matrix.mul_nonsing_inv _ hdetDh, hD.invSqrt_mul_invSqrt, Matrix.mul_one]
  have hK2 : Dh * (K_tilde ^ 2) * Dh⁻¹ = (blockJacobiIter S) ^ 2 := by
    calc Dh * (K_tilde ^ 2) * Dh⁻¹
        = Dh * (K_tilde * K_tilde) * Dh⁻¹ := by rw [sq]
      _ = (Dh * K_tilde * Dh⁻¹) * (Dh * K_tilde * Dh⁻¹) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Dh⁻¹ Dh, Matrix.nonsing_inv_mul _ hdetDh, Matrix.one_mul]
      _ = (blockJacobiIter S) ^ 2 := by rw [hK, sq]
  let J : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := stairAlternatingSign
  have hJ_sq : J * J = 1 := stairAlternatingSign_mul_self
  have hJ_herm : Jᴴ = J := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_stairAlternatingSign.eq]
  have hJDinvJ : J * (blockDiagPart S)⁻¹ * J = (blockDiagPart S)⁻¹ := by
    rw [stairAlternatingSign_mul_inv_blockDiagPart S, Matrix.mul_assoc, hJ_sq, Matrix.mul_one]
  have hconj_nn : (0 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ≤ J * Dh * J := by
    have h := hD.posDef_invSqrt.posSemidef.conjTranspose_mul_mul_same J
    rw [hJ_herm] at h
    exact h.nonneg
  have hconj_sq : (J * Dh * J) * (J * Dh * J) = (blockDiagPart S)⁻¹ := by
    calc (J * Dh * J) * (J * Dh * J)
        = J * Dh * (J * J) * Dh * J := by simp only [Matrix.mul_assoc]
      _ = J * (Dh * Dh) * J := by rw [hJ_sq, Matrix.mul_one, Matrix.mul_assoc J Dh Dh]
      _ = J * (blockDiagPart S)⁻¹ * J := by rw [hD.invSqrt_mul_invSqrt]
      _ = (blockDiagPart S)⁻¹ := hJDinvJ
  have hDh_eq_sqrt : Dh = CFC.sqrt (blockDiagPart S)⁻¹ :=
    ((CFC.sqrt_eq_iff (blockDiagPart S)⁻¹ Dh
      hD.inv.posSemidef.nonneg hD.posDef_invSqrt.posSemidef.nonneg).mpr
      hD.invSqrt_mul_invSqrt).symm
  have hJ_Dh_J : J * Dh * J = Dh := by
    calc J * Dh * J = CFC.sqrt (blockDiagPart S)⁻¹ :=
          ((CFC.sqrt_eq_iff (blockDiagPart S)⁻¹ (J * Dh * J)
            hD.inv.posSemidef.nonneg hconj_nn).mpr hconj_sq).symm
      _ = Dh := hDh_eq_sqrt.symm
  have hcomm : J * Dh = Dh * J := by
    calc J * Dh = (J * Dh * J) * J := by rw [Matrix.mul_assoc, hJ_sq, Matrix.mul_one]
      _ = Dh * J := by rw [hJ_Dh_J]
  exact ⟨hK_symm, hDunit, hK, hK2, hcomm⟩

private lemma stairAlternatingSign_mul_symmK_eq_neg {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    stairAlternatingSign * (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
        (posDef_blockDiagPart_of_posDef hS).invSqrt) =
      -(1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
        (posDef_blockDiagPart_of_posDef hS).invSqrt) * stairAlternatingSign := by
  let hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  change stairAlternatingSign * K_tilde = -K_tilde * stairAlternatingSign
  have ⟨_, _, _, _, hcomm⟩ := isEigenpair_blockJacobi_of_symmK hS
  let J : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := stairAlternatingSign
  have hJ_sq : J * J = 1 := stairAlternatingSign_mul_self
  have hJSJ : J * S * J = 2 • blockDiagPart S - S := stairAlternatingSign_conj_eq hT
  have hJKJ : J * K_tilde * J = -K_tilde := by
    calc J * (1 - Dh * S * Dh) * J
        = J * J - (J * Dh) * S * (Dh * J) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 - (Dh * J) * S * (J * Dh) := by rw [hJ_sq, hcomm]
      _ = 1 - Dh * (J * S * J) * Dh := by simp only [Matrix.mul_assoc]
      _ = 1 - Dh * (2 • blockDiagPart S - S) * Dh := by rw [hJSJ]
      _ = 1 - (2 • (Dh * blockDiagPart S * Dh) - Dh * S * Dh) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = -(1 - Dh * S * Dh) := by
            rw [hD.invSqrt_mul_self_mul_invSqrt, two_smul]
            ext p q; simp; ring
  calc J * K_tilde = (J * K_tilde * J) * J := by rw [Matrix.mul_assoc, hJ_sq, Matrix.mul_one]
    _ = -K_tilde * J := by rw [hJKJ]

private lemma invSqrt_inv_mul_conj_invSqrt {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (X : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    let Dh := (posDef_blockDiagPart_of_posDef hS).invSqrt
    Dh⁻¹ * (Dh * X * Dh⁻¹) * Dh = X := by
  intro Dh
  have hdetDh : IsUnit Dh.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blockDiagPart_of_posDef hS).isUnit_invSqrt
  calc Dh⁻¹ * (Dh * X * Dh⁻¹) * Dh
      = (Dh⁻¹ * Dh) * X * (Dh⁻¹ * Dh) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [Matrix.nonsing_inv_mul _ hdetDh, Matrix.one_mul, Matrix.mul_one]

private lemma inv_invSqrt_mul_addStair_mul_eq {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_blockDiagPart_of_posDef hS).invSqrt⁻¹ * (addStairPrecondInv S * S) *
        (posDef_blockDiagPart_of_posDef hS).invSqrt =
      1 - (1 / 2 : ℝ) •
        ((1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
            (posDef_blockDiagPart_of_posDef hS).invSqrt) +
          (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
            (posDef_blockDiagPart_of_posDef hS).invSqrt) ^ 2) := by
  let hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  change Dh⁻¹ * (addStairPrecondInv S * S) * Dh = 1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)
  have ⟨_, hDunit, hK, hK2, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hdetDh : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit_invSqrt
  have hadd : addStairPrecondInv S * S =
      (1 / 2 : ℝ) • ((1 - blockJacobiIter S ^ 2) + (1 - blockJacobiIter S)) := by
    have h2 : (2 : ℝ) • addStairPrecondInv S = symStairPrecondInv S + (blockDiagPart S)⁻¹ := by
      ext p q; simp [addStairPrecondInv_def, symStairPrecondInv_def]; ring
    calc addStairPrecondInv S * S
        = (1 / 2 : ℝ) • (((2 : ℝ) • addStairPrecondInv S) * S) := by
            rw [Matrix.smul_mul, smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • (symStairPrecondInv S * S + (blockDiagPart S)⁻¹ * S) := by
            rw [h2, Matrix.add_mul]
      _ = (1 / 2 : ℝ) • ((1 - blockJacobiIter S ^ 2) + (1 - blockJacobiIter S)) := by
            rw [symStairPrecondInv_mul_eq_one_sub_sq hDunit hT,
              show (blockDiagPart S)⁻¹ * S = 1 - blockJacobiIter S by
                rw [blockJacobiIter_def, sub_sub_cancel]]
  have hDhK : Dh⁻¹ * blockJacobiIter S * Dh = K_tilde := by
    rw [← hK]
    exact invSqrt_inv_mul_conj_invSqrt hS K_tilde
  have hDhK2 : Dh⁻¹ * (blockJacobiIter S) ^ 2 * Dh = K_tilde ^ 2 := by
    rw [← hK2]
    exact invSqrt_inv_mul_conj_invSqrt hS (K_tilde ^ 2)
  have hconj1 : Dh⁻¹ * (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) * Dh = 1 := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetDh]
  have hsub1 : Dh⁻¹ * (1 - blockJacobiIter S) * Dh = 1 - K_tilde := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj1, hDhK]
  have hsub2 : Dh⁻¹ * (1 - blockJacobiIter S ^ 2) * Dh = 1 - K_tilde ^ 2 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hconj1, hDhK2]
  rw [hadd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hsub1, hsub2]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]; ring

private lemma inv_invSqrt_mul_symStair_mul_eq {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_blockDiagPart_of_posDef hS).invSqrt⁻¹ * (symStairPrecondInv S * S) *
        (posDef_blockDiagPart_of_posDef hS).invSqrt =
      1 - (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
        (posDef_blockDiagPart_of_posDef hS).invSqrt) ^ 2 := by
  let hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  change Dh⁻¹ * (symStairPrecondInv S * S) * Dh = 1 - K_tilde ^ 2
  have ⟨_, hDunit, _, hK2, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hdetDh : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit_invSqrt
  rw [symStairPrecondInv_mul_eq_one_sub_sq hDunit hT, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hdetDh, ← hK2]
  congr 1
  exact invSqrt_inv_mul_conj_invSqrt hS (K_tilde ^ 2)

private lemma symmK_eigenvalue_mem_Ioo {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {σ : ℝ} {w : Fin n × Fin m → ℝ}
    (h : IsEigenpair (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
      (posDef_blockDiagPart_of_posDef hS).invSqrt) σ w) :
    σ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  let J : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := stairAlternatingSign
  have hS_tilde : (Dh * S * Dh).PosDef := hD.posDef_invSqrt_mul_mul_invSqrt hS
  have h2_sub_pd : (2 • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) - Dh * S * Dh).PosDef := by
    have ⟨_, _, _, _, hcomm⟩ := isEigenpair_blockJacobi_of_symmK hS
    have hJ_unit : IsUnit J := isUnit_stairAlternatingSign
    have hJ_star : star J = J := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        isSymm_stairAlternatingSign.eq]
    have heq : star J * (Dh * S * Dh) * J = 2 • 1 - Dh * S * Dh := by
      calc star J * (Dh * S * Dh) * J
          = (J * Dh) * S * (Dh * J) := by rw [hJ_star]; simp only [Matrix.mul_assoc]
        _ = (Dh * J) * S * (J * Dh) := by rw [hcomm]
        _ = Dh * (J * S * J) * Dh := by simp only [Matrix.mul_assoc]
        _ = Dh * (2 • blockDiagPart S - S) * Dh := by rw [stairAlternatingSign_conj_eq hT]
        _ = 2 • 1 - Dh * S * Dh := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                hD.invSqrt_mul_self_mul_invSqrt]
    rw [← heq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hJ_unit).mpr hS_tilde
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr h.ne_zero
  have hdot : w ⬝ᵥ (K_tilde *ᵥ w) = σ * (w ⬝ᵥ w) := by
    rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hlt1 : σ < 1 := by
    have hpos := hS_tilde.dotProduct_mulVec_pos h.ne_zero
    rw [star_trivial] at hpos
    have hsub : w ⬝ᵥ ((Dh * S * Dh) *ᵥ w) = w ⬝ᵥ w - w ⬝ᵥ (K_tilde *ᵥ w) := by
      rw [show Dh * S * Dh = 1 - K_tilde by ext p q; simp [K_tilde], Matrix.sub_mulVec,
        Matrix.one_mulVec, dotProduct_sub]
    rw [hsub, hdot] at hpos
    nlinarith
  have hgt_neg1 : -1 < σ := by
    have hpos := h2_sub_pd.dotProduct_mulVec_pos h.ne_zero
    rw [star_trivial] at hpos
    have hadd : w ⬝ᵥ ((2 • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) - Dh * S * Dh) *ᵥ w) =
        w ⬝ᵥ w + w ⬝ᵥ (K_tilde *ᵥ w) := by
      rw [show 2 • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) - Dh * S * Dh = 1 + K_tilde by
        rw [two_smul]; ext p q; simp [K_tilde]; ring, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_add]
    rw [hadd, hdot] at hpos
    nlinarith
  exact ⟨hgt_neg1, hlt1⟩

private lemma isEigenpair_symmK_neg {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {σ : ℝ} {w : Fin n × Fin m → ℝ}
    (h : IsEigenpair (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
      (posDef_blockDiagPart_of_posDef hS).invSqrt) σ w) :
    IsEigenpair (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
      (posDef_blockDiagPart_of_posDef hS).invSqrt) (-σ) (stairAlternatingSign *ᵥ w) := by
  let Dh := (posDef_blockDiagPart_of_posDef hS).invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have hJK : stairAlternatingSign * K_tilde = -K_tilde * stairAlternatingSign :=
    stairAlternatingSign_mul_symmK_eq_neg hS hT
  have hKJ : K_tilde * stairAlternatingSign = -(stairAlternatingSign * K_tilde) := by
    rw [hJK, Matrix.neg_mul, neg_neg]
  have hJ_unit : IsUnit (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :=
    isUnit_stairAlternatingSign
  refine ⟨fun h0 ↦ h.ne_zero (Matrix.mulVec_injective_of_isUnit hJ_unit
    (h0.trans (Matrix.mulVec_zero _).symm)), ?_⟩
  rw [Matrix.mulVec_mulVec]
  change (K_tilde * stairAlternatingSign) *ᵥ w = (-σ) • (stairAlternatingSign *ᵥ w)
  rw [hKJ, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h.mulVec_eq, Matrix.mulVec_smul, neg_smul]

end PrecondSymm

/-! ### 2. Spectrum intervals for `\Psi_l^{-1} P_l` and `\Phi_{add}^{-1} S`
(`\eqref{eq:finalVals}`) -/

section SpectrumIntervals
variable {n m : ℕ}

private lemma complex_eigenpair_of_real {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {lam : ℝ} {v : ι → ℝ} (h : IsEigenpair A lam v) :
    IsEigenpair (A.map Complex.ofReal) (lam : ℂ) (Complex.ofReal ∘ v) := by
  refine ⟨fun h0 ↦ h.ne_zero (funext fun p ↦ Complex.ofReal_injective (congrFun h0 p)), ?_⟩
  ext p
  have hmul := (Complex.ofRealHom.map_mulVec A v p).symm
  change (A.map ⇑Complex.ofRealHom *ᵥ (⇑Complex.ofRealHom ∘ v)) p =
    ((lam : ℂ) • (Complex.ofReal ∘ v)) p
  rw [hmul, h.mulVec_eq]
  simp [Complex.ofRealHom_eq_coe]

/-- For symmetric positive-definite block-tridiagonal `S`, every real eigenvalue `\lambda` of
`\Psi_l^{-1} P_l` satisfies `\lambda ∈ [0, 1)`. -/
theorem mem_Ico_of_isEigenpair_stairLeftIter {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {lam : ℝ} {v : Fin n × Fin m → ℝ} (h : IsEigenpair (stairLeftIter S) lam v) :
    lam ∈ Set.Ico (0 : ℝ) 1 := by
  have hD : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  by_cases hlam : lam = 0
  · subst hlam; exact ⟨le_rfl, zero_lt_one⟩
  · have hsplit : IsEigenpair (symStairSplit S) lam (evenBlockVec v) :=
      h.symStairSplit_even_of_stairLeftIter hD hT hlam
    simpa using (isReal_and_mem_Ico_of_isEigenpair_symStairSplit hS hT
      (complex_eigenpair_of_real hsplit)).2

private lemma symmK_le_nine_eighths_rayleigh
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (w : Fin n × Fin m → ℝ) :
    w ⬝ᵥ ((1 - (1 / 2 : ℝ) •
        ((1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
            (posDef_blockDiagPart_of_posDef hS).invSqrt) +
          (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
            (posDef_blockDiagPart_of_posDef hS).invSqrt) ^ 2)) *ᵥ w) ≤
      (9 / 8 : ℝ) * (w ⬝ᵥ w) := by
  have ⟨hK_symm, _, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  let Dh := (posDef_blockDiagPart_of_posDef hS).invSqrt
  let K_tilde := 1 - Dh * S * Dh
  change w ⬝ᵥ ((1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) *ᵥ w) ≤ (9 / 8 : ℝ) * (w ⬝ᵥ w)
  have hK_self : w ⬝ᵥ ((K_tilde ^ 2) *ᵥ w) = (K_tilde *ᵥ w) ⬝ᵥ (K_tilde *ᵥ w) := by
    rw [sq, ← Matrix.mulVec_mulVec, ← hK_symm.dotProduct_mulVec_comm]
  have h1 : w ⬝ᵥ ((1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) *ᵥ w) =
      w ⬝ᵥ w - (1 / 2 : ℝ) * (w ⬝ᵥ (K_tilde *ᵥ w) + (K_tilde *ᵥ w) ⬝ᵥ (K_tilde *ᵥ w)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hK_self]
  let z : Fin n × Fin m → ℝ := (1 / 2 : ℝ) • w + K_tilde *ᵥ w
  have hsq : 0 ≤ z ⬝ᵥ z := by
    have hnn := dotProduct_self_star_nonneg z
    simpa [star_trivial] using hnn
  have hexp : z ⬝ᵥ z =
      (1 / 4 : ℝ) * (w ⬝ᵥ w) + w ⬝ᵥ (K_tilde *ᵥ w) + (K_tilde *ᵥ w) ⬝ᵥ (K_tilde *ᵥ w) := by
    simp only [z]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (K_tilde *ᵥ w) w]
    ring
  rw [h1]
  linarith [hsq, hexp]

private lemma addStair_real_eigenvalue_mem_Ioc
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (addStairPrecondInv S * S) μ v) :
    μ ∈ Set.Ioc (0 : ℝ) (9 / 8 : ℝ) := by
  have hpos := pos_of_real_isEigenpair_addStairPrecondInv_mul hS hT h
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  let w : Fin n × Fin m → ℝ := Dh⁻¹ *ᵥ v
  have hB : IsEigenpair (1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) μ w := by
    have hconj := h.inv_conj_isUnit hD.isUnit_invSqrt
    rwa [inv_invSqrt_mul_addStair_mul_eq hS hT] at hconj
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hB.ne_zero
  have hray := symmK_le_nine_eighths_rayleigh hS w
  rw [hB.mulVec_eq, dotProduct_smul, smul_eq_mul] at hray
  exact ⟨hpos, le_of_mul_le_mul_right hray hw_pos⟩

/-- For symmetric positive-definite block-tridiagonal `S`, every complex eigenpair `(\mu, v)` of
`(\Phi_{add}^{-1} S).map Complex.ofReal` has real eigenvalue `\mu.im = 0` with
`\mu.re ∈ (0, 9/8]`. -/
theorem isReal_and_mem_Ioc_of_isEigenpair_addStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℂ} {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair ((addStairPrecondInv S * S).map Complex.ofReal) μ v) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc (0 : ℝ) (9 / 8 : ℝ) := by
  have ⟨him, hpos⟩ := isReal_and_pos_of_isEigenpair_addStairPrecondInv_mul hS hT h
  have hre : ((addStairPrecondInv S * S) *ᵥ (Complex.re ∘ v) = μ.re • (Complex.re ∘ v)) ∧
      ((addStairPrecondInv S * S) *ᵥ (Complex.im ∘ v) = μ.re • (Complex.im ∘ v)) := by
    have hmu : μ = (μ.re : ℂ) := Complex.ext rfl him
    have hv := h.mulVec_eq
    rw [hmu] at hv
    refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
    · have h0 := congrArg Complex.re (congrFun hv p)
      change (((addStairPrecondInv S * S).map Complex.ofReal *ᵥ v) p).re =
        ((μ.re : ℂ) * v p).re at h0
      rw [Matrix.mulVec, dotProduct] at h0 ⊢
      simp only [Matrix.map_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h0
      simpa [Function.comp_apply, Complex.ofReal_re, smul_eq_mul] using h0
    · have h0 := congrArg Complex.im (congrFun hv p)
      change (((addStairPrecondInv S * S).map Complex.ofReal *ᵥ v) p).im =
        ((μ.re : ℂ) * v p).im at h0
      rw [Matrix.mulVec, dotProduct] at h0 ⊢
      simp only [Matrix.map_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at h0
      simpa [Function.comp_apply, Complex.ofReal_im, smul_eq_mul] using h0
  by_cases hre0 : Complex.re ∘ v ≠ 0
  · exact ⟨him, addStair_real_eigenvalue_mem_Ioc hS hT ⟨hre0, hre.1⟩⟩
  · push Not at hre0
    have him0 : Complex.im ∘ v ≠ 0 := fun h0 ↦ h.ne_zero (funext fun p ↦
      Complex.ext (congrFun hre0 p) (congrFun h0 p))
    exact ⟨him, addStair_real_eigenvalue_mem_Ioc hS hT ⟨him0, hre.2⟩⟩

/-- For symmetric positive-definite block-tridiagonal `S`, every real eigenpair `(\mu, v)` of
`\Phi_{add}^{-1} S` satisfies `\mu ∈ (0, 9/8]`. -/
theorem mem_Ioc_of_real_isEigenpair_addStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (addStairPrecondInv S * S) μ v) :
    μ ∈ Set.Ioc (0 : ℝ) (9 / 8 : ℝ) :=
  addStair_real_eigenvalue_mem_Ioc hS hT h

end SpectrumIntervals

/-! ### 3. Extremal eigenvalue comparisons and condition-number reduction
(`\eqref{eq:max}`, `\eqref{eq:min}`) -/

section Comparison
variable {n m : ℕ}

private lemma invSqrt_mul_conj_inv_eq {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (X : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    let Dh := (posDef_blockDiagPart_of_posDef hS).invSqrt
    Dh * (Dh⁻¹ * X * Dh) * Dh⁻¹ = X := by
  intro Dh
  have hdetDh : IsUnit Dh.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_blockDiagPart_of_posDef hS).isUnit_invSqrt
  calc Dh * (Dh⁻¹ * X * Dh) * Dh⁻¹
      = (Dh * Dh⁻¹) * X * (Dh * Dh⁻¹) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [Matrix.mul_nonsing_inv _ hdetDh, Matrix.one_mul, Matrix.mul_one]

private lemma isEigenpair_symPrecond_symmK {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {σ : ℝ} {w : Fin n × Fin m → ℝ}
    (hK : IsEigenpair (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
      (posDef_blockDiagPart_of_posDef hS).invSqrt) σ w) :
    IsEigenpair (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S) (1 - σ ^ 2)
        (CFC.sqrt S *ᵥ ((posDef_blockDiagPart_of_posDef hS).invSqrt *ᵥ w)) ∧
      IsEigenpair (CFC.sqrt S * addStairPrecondInv S * CFC.sqrt S)
        (1 - (1 / 2 : ℝ) * (σ + σ ^ 2))
        (CFC.sqrt S *ᵥ ((posDef_blockDiagPart_of_posDef hS).invSqrt *ᵥ w)) := by
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have hK2 : (K_tilde ^ 2) *ᵥ w = (σ ^ 2) • w := by
    rw [sq, ← Matrix.mulVec_mulVec, hK.mulVec_eq, Matrix.mulVec_smul, hK.mulVec_eq, smul_smul,
      ← sq]
  have hB_sym : IsEigenpair (1 - K_tilde ^ 2) (1 - σ ^ 2) w :=
    ⟨hK.ne_zero, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hK2, sub_smul, one_smul]⟩
  have hB_add : IsEigenpair (1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2))
      (1 - (1 / 2 : ℝ) * (σ + σ ^ 2)) w := by
    refine ⟨hK.ne_zero, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, hK.mulVec_eq,
      hK2, sub_smul, one_smul]
    ext p
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hmul_sym : IsEigenpair (symStairPrecondInv S * S) (1 - σ ^ 2) (Dh *ᵥ w) := by
    have hconj := hB_sym.conj_isUnit hD.isUnit_invSqrt
    have hsim : Dh * (1 - K_tilde ^ 2) * Dh⁻¹ = symStairPrecondInv S * S := by
      rw [← inv_invSqrt_mul_symStair_mul_eq hS hT]
      exact invSqrt_mul_conj_inv_eq hS (symStairPrecondInv S * S)
    rwa [hsim] at hconj
  have hmul_add : IsEigenpair (addStairPrecondInv S * S) (1 - (1 / 2 : ℝ) * (σ + σ ^ 2))
      (Dh *ᵥ w) := by
    have hconj := hB_add.conj_isUnit hD.isUnit_invSqrt
    have hsim : Dh * (1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) * Dh⁻¹ =
        addStairPrecondInv S * S := by
      rw [← inv_invSqrt_mul_addStair_mul_eq hS hT]
      exact invSqrt_mul_conj_inv_eq hS (addStairPrecondInv S * S)
    rwa [hsim] at hconj
  exact ⟨isEigenpair_symPrecond_of_mul hS hmul_sym, isEigenpair_symPrecond_of_mul hS hmul_add⟩

private lemma maxEigenvalue_symStair_le_one (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.maxEigenvalue ≤ 1 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  obtain ⟨w, hw1, heig⟩ :=
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  have hmem := mem_Ioc_of_real_isEigenpair_symStairPrecondInv_mul hS hT
    (isEigenpair_mul_of_symPrecond hS ⟨hw0, heig⟩)
  exact hmem.2

private lemma maxEigenvalue_addStair_le_nine_eighths (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ≤ 9 / 8 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  obtain ⟨w, hw1, heig⟩ :=
    (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
  have hmem := mem_Ioc_of_real_isEigenpair_addStairPrecondInv_mul hS hT
    (isEigenpair_mul_of_symPrecond hS ⟨hw0, heig⟩)
  exact hmem.2

private lemma one_le_maxEigenvalue_addStair (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    1 ≤ (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue := by
  classical
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  let Dh := (posDef_blockDiagPart_of_posDef hS).invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have ⟨hK_symm, _, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hH := Matrix.isHermitian_iff_isSymm.mpr hK_symm
  let i0 : Fin n × Fin m := (⟨0, hn⟩, ⟨0, hm⟩)
  let σ : ℝ := hH.eigenvalues i0
  let w : Fin n × Fin m → ℝ := ⇑(hH.eigenvectorBasis i0)
  have hw0 : w ≠ 0 := by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i0
    intro h0
    have h0' : hH.eigenvectorBasis i0 = 0 := PiLp.ext fun p ↦ congrFun h0 p
    rw [h0', norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hK : IsEigenpair K_tilde σ w := ⟨hw0, hH.mulVec_eigenvectorBasis i0⟩
  have hIoo := symmK_eigenvalue_mem_Ioo hS hT hK
  rcases le_total σ 0 with _ | _
  · have hpos := (isEigenpair_symPrecond_symmK hS hT hK).2
    have hIcc :=
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
        hpos.ne_zero hpos.mulVec_eq
    have hμ_ge : 1 ≤ 1 - (1 / 2 : ℝ) * (σ + σ ^ 2) := by
      have : σ + σ ^ 2 ≤ 0 := by nlinarith [hIoo.1]
      linarith
    exact hμ_ge.trans hIcc.2
  · have hKneg := isEigenpair_symmK_neg hS hT hK
    have hpos := (isEigenpair_symPrecond_symmK hS hT hKneg).2
    have hIcc :=
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
        hpos.ne_zero hpos.mulVec_eq
    have hμ_ge : 1 ≤ 1 - (1 / 2 : ℝ) * (-σ + (-σ) ^ 2) := by
      have : -σ + (-σ) ^ 2 ≤ 0 := by nlinarith [hIoo.2]
      linarith
    exact hμ_ge.trans hIcc.2

/-- **Maximal eigenvalue comparison between `\Phi_{sym}^{-1} S` and `\Phi_{add}^{-1} S`**: when
`0 < n` and `0 < m`, `\lambda_{\max}(S^{1/2} \Phi_{sym}^{-1} S^{1/2}) \le 1 \le
\lambda_{\max}(S^{1/2} \Phi_{add}^{-1} S^{1/2}) \le 9/8`. -/
theorem symStair_maxEigenvalue_le_addStair (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.maxEigenvalue ≤ 1 ∧
      1 ≤ (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ∧
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ≤ 9 / 8 :=
  ⟨maxEigenvalue_symStair_le_one hn hm hS hT,
    one_le_maxEigenvalue_addStair hn hm hS hT,
    maxEigenvalue_addStair_le_nine_eighths hn hm hS hT⟩

private lemma exists_symmK_eigenpair_of_symStair_eigenpair
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S) μ v) :
    ∃ σ ∈ Set.Ioo (-1 : ℝ) 1, ∃ w : Fin n × Fin m → ℝ,
      IsEigenpair (1 - (posDef_blockDiagPart_of_posDef hS).invSqrt * S *
        (posDef_blockDiagPart_of_posDef hS).invSqrt) σ w ∧
      μ = 1 - σ ^ 2 ∧ 0 ≤ σ := by
  classical
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have hmul : IsEigenpair (symStairPrecondInv S * S) μ ((CFC.sqrt S)⁻¹ *ᵥ v) :=
    isEigenpair_mul_of_symPrecond hS h
  have hK2_eig : IsEigenpair (1 - K_tilde ^ 2) μ (Dh⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ v)) := by
    have hconj := hmul.inv_conj_isUnit hD.isUnit_invSqrt
    rwa [inv_invSqrt_mul_symStair_mul_eq hS hT] at hconj
  let u := Dh⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ v)
  have hu_ne : u ≠ 0 := hK2_eig.ne_zero
  have hu_sq : (K_tilde ^ 2) *ᵥ u = (1 - μ) • u := by
    have heq := hK2_eig.mulVec_eq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at heq
    ext p
    have hp := congrFun heq p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  have ⟨hK_symm, _, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hH := Matrix.isHermitian_iff_isSymm.mpr hK_symm
  let b := hH.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 u
  have hx0 : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrepr0 : b.repr x = 0 := PiLp.ext hall
    have hx_zero : x = 0 := b.repr.injective (hrepr0.trans (map_zero b.repr).symm)
    exact hu_ne (funext fun p ↦ congrFun (congrArg WithLp.ofLp hx_zero) p)
  obtain ⟨i, hi⟩ := hx0
  have hcoord : (hH.eigenvalues i) ^ 2 * b.repr x i = (1 - μ) * b.repr x i := by
    have hK_repr : ∀ z : Fin n × Fin m → ℝ,
        b.repr (WithLp.toLp 2 (K_tilde *ᵥ z)) i = hH.eigenvalues i * b.repr (WithLp.toLp 2 z) i :=
      fun z ↦ by
        rw [b.repr_apply_apply, b.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [dotProduct_comm, ← hK_symm.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
          dotProduct_smul, smul_eq_mul]
    have h1 : b.repr (WithLp.toLp 2 ((K_tilde ^ 2) *ᵥ u)) i =
        (hH.eigenvalues i) ^ 2 * b.repr x i := by
      rw [sq, ← Matrix.mulVec_mulVec, hK_repr, hK_repr]
      change hH.eigenvalues i * (hH.eigenvalues i * b.repr x i) = _
      ring
    have h2 : b.repr (WithLp.toLp 2 ((1 - μ) • u)) i = (1 - μ) * b.repr x i := by
      change b.repr ((1 - μ) • x) i = _
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [← h1, hu_sq, h2]
  have hlam_eq : (hH.eigenvalues i) ^ 2 = 1 - μ := mul_right_cancel₀ hi hcoord
  have hw0 : (⇑(hH.eigenvectorBasis i) : Fin n × Fin m → ℝ) ≠ 0 := by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    intro h0
    have h0' : hH.eigenvectorBasis i = 0 := PiLp.ext fun p ↦ congrFun h0 p
    rw [h0', norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hK : IsEigenpair K_tilde (hH.eigenvalues i) ⇑(hH.eigenvectorBasis i) :=
    ⟨hw0, hH.mulVec_eigenvectorBasis i⟩
  have hIoo := symmK_eigenvalue_mem_Ioo hS hT hK
  rcases le_total 0 (hH.eigenvalues i) with hge | _
  · exact ⟨hH.eigenvalues i, hIoo, ⇑(hH.eigenvectorBasis i), hK, by linarith, hge⟩
  · have hKneg := isEigenpair_symmK_neg hS hT hK
    have hIoo_neg := symmK_eigenvalue_mem_Ioo hS hT hKneg
    refine ⟨-hH.eigenvalues i, hIoo_neg, stairAlternatingSign *ᵥ ⇑(hH.eigenvectorBasis i),
      hKneg, ?_, by linarith⟩
    have : (-hH.eigenvalues i) ^ 2 = (hH.eigenvalues i) ^ 2 := neg_sq _
    linarith

/-- Symmetry of the preconditioned splitting operator
`S^{1/2} (\Phi_{sym}^{-1} P) S^{-1/2} = I - S^{1/2} \Phi_{sym}^{-1} S^{1/2}`. -/
theorem isSymm_one_sub_symPrecond_symStair {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (1 - CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S).IsSymm :=
  (Matrix.isSymm_one : (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ).IsSymm).sub
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm

private lemma isSymm_one_sub_eigenvalues_add_symm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) [Nonempty ι] :
    (Matrix.isSymm_one.sub hA).minEigenvalue = 1 - hA.maxEigenvalue ∧
      (Matrix.isSymm_one.sub hA).maxEigenvalue = 1 - hA.minEigenvalue := by
  have h1A := Matrix.isSymm_one.sub hA
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have heig' : (1 - A) *ᵥ w = (1 - hA.maxEigenvalue) • w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, sub_smul, one_smul]
    exact (h1A.eigenvalue_mem_Icc_of_mulVec_eq_smul hw0 heig').1
  · refine h1A.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_mul, one_mul]
    linarith [hA.dotProduct_mulVec_le_maxEigenvalue_mul c]
  · refine h1A.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_mul, one_mul]
    linarith [hA.minEigenvalue_mul_dotProduct_le c]
  · obtain ⟨w, hw1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have heig' : (1 - A) *ᵥ w = (1 - hA.minEigenvalue) • w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, sub_smul, one_smul]
    exact (h1A.eigenvalue_mem_Icc_of_mulVec_eq_smul hw0 heig').2

/-- When `S` is SPD block-tridiagonal with `S ≠ blockDiagPart S`, `\Psi_l^{-1} P_l` admits a
nonzero real eigenpair `(\lambda, v)` with `\lambda ∈ (0, 1)`. -/
theorem exists_nonzero_isEigenpair_stairLeftIter_of_ne_blockDiagPart
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) (hne : S ≠ blockDiagPart S) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ v : Fin n × Fin m → ℝ, IsEigenpair (stairLeftIter S) lam v := by
  classical
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have hDh_det : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit_invSqrt
  have hK_ne : K_tilde ≠ 0 := by
    intro hK0
    apply hne
    have hK0' : Dh * S * Dh = 1 := by
      have : 1 - Dh * S * Dh = 0 := hK0
      ext p q
      have := congrFun (congrFun this p) q
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply] at this ⊢
      linarith
    calc S = (Dh⁻¹ * Dh) * S * (Dh * Dh⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hDh_det, Matrix.mul_nonsing_inv _ hDh_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = Dh⁻¹ * (Dh * S * Dh) * Dh⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Dh⁻¹ * 1 * Dh⁻¹ := by rw [hK0']
      _ = blockDiagPart S := by
          rw [Matrix.mul_one]
          calc Dh⁻¹ * Dh⁻¹ = (Dh * Dh)⁻¹ := (Matrix.mul_inv_rev Dh Dh).symm
            _ = ((blockDiagPart S)⁻¹)⁻¹ := by rw [hD.invSqrt_mul_invSqrt]
            _ = blockDiagPart S := Matrix.nonsing_inv_nonsing_inv _
                ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
  have ⟨hK_symm, hDunit, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hH_K := Matrix.isHermitian_iff_isSymm.mpr hK_symm
  obtain ⟨w₀, σ₀, hσ₀_ne, hw₀_ne, heig₀⟩ := hH_K.exists_eigenvector_of_ne_zero hK_ne
  have hK₀ : IsEigenpair K_tilde σ₀ w₀ := ⟨hw₀_ne, heig₀⟩
  have hIoo₀ := symmK_eigenvalue_mem_Ioo hS hT hK₀
  have hsym := (isEigenpair_symPrecond_symmK hS hT hK₀).1
  have hsim_back : IsEigenpair (symStairSplit S) (σ₀ ^ 2)
      ((CFC.sqrt S)⁻¹ *ᵥ (CFC.sqrt S *ᵥ (Dh *ᵥ w₀))) := by
    have heig_mul := isEigenpair_mul_of_symPrecond hS hsym
    have h1 := heig_mul.one_sub
    have hlam_eq : 1 - (1 - σ₀ ^ 2) = σ₀ ^ 2 := by ring
    rwa [← symStairSplit_def, hlam_eq] at h1
  have hσ_sq_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀_ne
  have hσ_sq_lt : σ₀ ^ 2 < 1 := by
    have habs : |σ₀| < 1 := abs_lt.mpr hIoo₀
    nlinarith [abs_nonneg σ₀, sq_abs σ₀]
  obtain ⟨v, hv⟩ := hsim_back.stairLeftIter_of_symStairSplit hDunit hT hσ_sq_pos.ne'
  exact ⟨σ₀ ^ 2, ⟨hσ_sq_pos, hσ_sq_lt⟩, v, hv⟩

/-- **Full maximal-eigenvalue chain for every nonzero eigenvalue `\lambda` of `\Psi_l^{-1} P_l`**:
`\lambda_{\max}(\Phi_{sym}^{-1} S) = 1 - \lambda_{\min}(\Phi_{sym}^{-1} P) \le 1 <
1 - (\lambda - \sqrt{\lambda}) / 2 \le \lambda_{\max}(\Phi_{add}^{-1} S) \le 9 / 8`. -/
theorem symStair_maxEigenvalue_chain_of_isEigenpair_stairLeftIter (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {lam : ℝ} (hlam : lam ≠ 0) {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.maxEigenvalue =
        1 - (isSymm_one_sub_symPrecond_symStair hS hT).minEigenvalue ∧
      1 - (isSymm_one_sub_symPrecond_symStair hS hT).minEigenvalue ≤ 1 ∧
      1 < 1 - (1 / 2 : ℝ) * (lam - Real.sqrt lam) ∧
      1 - (1 / 2 : ℝ) * (lam - Real.sqrt lam) ≤
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ∧
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ≤ 9 / 8 := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have hmem := mem_Ico_of_isEigenpair_stairLeftIter hS hT h
  have hlam_pos : 0 < lam := lt_of_le_of_ne hmem.1 hlam.symm
  have hsymm_eq := isSymm_one_sub_eigenvalues_add_symm_eq_one
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm
  have hmax_eq : (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.maxEigenvalue =
      1 - (isSymm_one_sub_symPrecond_symStair hS hT).minEigenvalue := by
    linarith [hsymm_eq.1]
  have hsym_le : 1 - (isSymm_one_sub_symPrecond_symStair hS hT).minEigenvalue ≤ 1 := by
    rw [← hmax_eq]
    exact maxEigenvalue_symStair_le_one hn hm hS hT
  have hsqrt_gt : lam < Real.sqrt lam := by
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
    nlinarith [hmem.2]
  have h1_lt : 1 < 1 - (1 / 2 : ℝ) * (lam - Real.sqrt lam) := by linarith
  have hD : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  have hadd_eig := (h.addStairPrecondInv_mul_real_sqrt hD hT hlam_pos).2
  have hsym_add_eig := isEigenpair_symPrecond_of_mul hS hadd_eig
  have hIcc :=
    (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      hsym_add_eig.ne_zero hsym_add_eig.mulVec_eq
  have hle_max : 1 - (1 / 2 : ℝ) * (lam - Real.sqrt lam) ≤
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue := by
    simpa [one_div] using hIcc.2
  exact ⟨hmax_eq, hsym_le, h1_lt, hle_max, maxEigenvalue_addStair_le_nine_eighths hn hm hS hT⟩

/-- **Minimal eigenvalue comparison between `\Phi_{add}^{-1} S` and `\Phi_{sym}^{-1} S`**: when
`0 < n` and `0 < m`, `0 < \lambda_{\min}(S^{1/2} \Phi_{add}^{-1} S^{1/2}) \le
\lambda_{\min}(S^{1/2} \Phi_{sym}^{-1} S^{1/2})`. -/
theorem addStair_minEigenvalue_le_symStair (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    0 < (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue ∧
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue ≤
        (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have hadd_pos := (posDef_symPrecond_addStair hS hT).isSymm_minEigenvalue_pos
  obtain ⟨v, hv1, heig⟩ :=
    (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨σ, hσ, w, hK, hμ, hσ_nn⟩ :=
    exists_symmK_eigenpair_of_symStair_eigenpair hS hT ⟨hv0, heig⟩
  have hadd_eig := (isEigenpair_symPrecond_symmK hS hT hK).2
  have hIcc :=
    (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      hadd_eig.ne_zero hadd_eig.mulVec_eq
  have hle : 1 - (1 / 2 : ℝ) * (σ + σ ^ 2) ≤ 1 - σ ^ 2 := by
    have hdiff : (1 - σ ^ 2) - (1 - (1 / 2 : ℝ) * (σ + σ ^ 2)) =
        (1 / 2 : ℝ) * σ * (1 - σ) := by ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * σ * (1 - σ) :=
      mul_nonneg (mul_nonneg (by norm_num) hσ_nn) (sub_nonneg.mpr hσ.2.le)
    linarith
  exact ⟨hadd_pos, hIcc.1.trans (hle.trans hμ.symm.le)⟩

/-- **Full minimal-eigenvalue chain (`\lambda^+_{\max}` formula)**: when `0 < n`, `0 < m`, and
`S ≠ blockDiagPart S`, `\lambda^+_{\max} = \lambda_{\max}(\Phi_{sym}^{-1} P) ∈ (0, 1)` is a
nonzero eigenvalue of `\Psi_l^{-1} P_l` satisfying
`\lambda_{\min}(\Phi_{sym}^{-1} S) = 1 - \lambda^+_{\max} >
1 - (\lambda^+_{\max} + \sqrt{\lambda^+_{\max}}) / 2 = \lambda_{\min}(\Phi_{add}^{-1} S) > 0`. -/
theorem symStair_minEigenvalue_chain_of_ne_blockDiagPart (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) (hne : S ≠ blockDiagPart S) :
    let lamPlusMax := (isSymm_one_sub_symPrecond_symStair hS hT).maxEigenvalue
    lamPlusMax ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃ v : Fin n × Fin m → ℝ, IsEigenpair (stairLeftIter S) lamPlusMax v) ∧
      (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue = 1 - lamPlusMax ∧
      1 - (1 / 2 : ℝ) * (lamPlusMax + Real.sqrt lamPlusMax) < 1 - lamPlusMax ∧
      1 - (1 / 2 : ℝ) * (lamPlusMax + Real.sqrt lamPlusMax) =
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue ∧
      0 < (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue := by
  classical
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  dsimp only
  set lamPlusMax := (isSymm_one_sub_symPrecond_symStair hS hT).maxEigenvalue
  have hsymm_eq :=
    isSymm_one_sub_eigenvalues_add_symm_eq_one (posDef_symPrecond_symStair hS hT).isHermitian.isSymm
  have hmin_sym_eq : (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue =
      1 - lamPlusMax := by
    linarith [hsymm_eq.2]
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have ⟨hK_symm, hDunit, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hH_K := Matrix.isHermitian_iff_isSymm.mpr hK_symm
  obtain ⟨lam0, hlam0_Ioo, v0, hv0⟩ :=
    exists_nonzero_isEigenpair_stairLeftIter_of_ne_blockDiagPart hS hT hne
  have hv0_sym := (hv0.symStairPrecondInv_mul_even_of_stairLeftIter hDunit hT hlam0_Ioo.1.ne')
  have hv0_pre := isEigenpair_symPrecond_of_mul hS hv0_sym
  have hv0_one_sub : IsEigenpair (1 - CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S) lam0
      (CFC.sqrt S *ᵥ evenBlockVec v0) := by
    simpa [sub_sub_cancel] using hv0_pre.one_sub
  have hIcc_lam0 := (isSymm_one_sub_symPrecond_symStair hS hT).eigenvalue_mem_Icc_of_mulVec_eq_smul
    hv0_one_sub.ne_zero hv0_one_sub.mulVec_eq
  have hlamPlus_pos : 0 < lamPlusMax := hlam0_Ioo.1.trans_le hIcc_lam0.2
  have hmin_sym_pos : 0 < (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue :=
    (posDef_symPrecond_symStair hS hT).isSymm_minEigenvalue_pos
  have hlamPlus_lt1 : lamPlusMax < 1 := by linarith [hmin_sym_eq, hmin_sym_pos]
  obtain ⟨uMax, huMax1, heigMax⟩ :=
    (isSymm_one_sub_symPrecond_symStair hS hT).exists_unit_eigenvector_maxEigenvalue
  have huMax0 : uMax ≠ 0 := fun h0 ↦ by simp [h0] at huMax1
  have heig_sym_min : IsEigenpair (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S)
      (1 - lamPlusMax) uMax := by
    refine ⟨huMax0, ?_⟩
    have hmul : (1 - CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S) *ᵥ uMax = lamPlusMax • uMax :=
      heigMax
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    ext p
    have hp := congrFun hmul p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  have heig_split : IsEigenpair (symStairSplit S) lamPlusMax ((CFC.sqrt S)⁻¹ *ᵥ uMax) := by
    have heig_mul := isEigenpair_mul_of_symPrecond hS heig_sym_min
    have h1 := heig_mul.one_sub
    have hlam_eq : 1 - (1 - lamPlusMax) = lamPlusMax := by ring
    rwa [← symStairSplit_def, hlam_eq] at h1
  have hex_left : ∃ v : Fin n × Fin m → ℝ, IsEigenpair (stairLeftIter S) lamPlusMax v :=
    heig_split.stairLeftIter_of_symStairSplit hDunit hT hlamPlus_pos.ne'
  have hsqrt_gt : lamPlusMax < Real.sqrt lamPlusMax := by
    have hsqrt_pos : 0 < Real.sqrt lamPlusMax := Real.sqrt_pos.mpr hlamPlus_pos
    have hsq : Real.sqrt lamPlusMax ^ 2 = lamPlusMax := Real.sq_sqrt hlamPlus_pos.le
    nlinarith [hlamPlus_lt1]
  have hlt_expr : 1 - (1 / 2 : ℝ) * (lamPlusMax + Real.sqrt lamPlusMax) < 1 - lamPlusMax := by
    linarith
  have hmin_add_eq : 1 - (1 / 2 : ℝ) * (lamPlusMax + Real.sqrt lamPlusMax) =
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue := by
    refine le_antisymm ?_ ?_
    · obtain ⟨v_min, hv_min1, heig_min⟩ :=
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
      have hv_min0 : v_min ≠ 0 := fun h0 ↦ by simp [h0] at hv_min1
      let μ_add := (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue
      have hmul_add : IsEigenpair (addStairPrecondInv S * S) μ_add ((CFC.sqrt S)⁻¹ *ᵥ v_min) :=
        isEigenpair_mul_of_symPrecond hS ⟨hv_min0, heig_min⟩
      have hB_add : IsEigenpair (1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) μ_add
          (Dh⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ v_min)) := by
        have hconj := hmul_add.inv_conj_isUnit hD.isUnit_invSqrt
        rwa [inv_invSqrt_mul_addStair_mul_eq hS hT] at hconj
      let u_add := Dh⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ v_min)
      let x : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 u_add
      let b := hH_K.eigenvectorBasis
      have hx0 : ∃ i, b.repr x i ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx_zero : x = 0 :=
          b.repr.injective ((PiLp.ext hall).trans (map_zero b.repr).symm)
        exact hB_add.ne_zero (funext fun p ↦ congrFun (congrArg WithLp.ofLp hx_zero) p)
      obtain ⟨i, hi⟩ := hx0
      have hK_repr : ∀ z : Fin n × Fin m → ℝ,
          b.repr (WithLp.toLp 2 (K_tilde *ᵥ z)) i =
            hH_K.eigenvalues i * b.repr (WithLp.toLp 2 z) i :=
        fun z ↦ by
          rw [b.repr_apply_apply, b.repr_apply_apply]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          rw [dotProduct_comm, ← hK_symm.dotProduct_mulVec_comm, hH_K.mulVec_eigenvectorBasis,
            dotProduct_smul, smul_eq_mul]
      have hK2_repr : b.repr (WithLp.toLp 2 ((K_tilde ^ 2) *ᵥ u_add)) i =
          (hH_K.eigenvalues i) ^ 2 * b.repr x i := by
        rw [sq, ← Matrix.mulVec_mulVec, hK_repr, hK_repr]
        change hH_K.eigenvalues i * (hH_K.eigenvalues i * b.repr x i) = _
        ring
      have hB_repr :
          b.repr (WithLp.toLp 2 ((1 - (1 / 2 : ℝ) • (K_tilde + K_tilde ^ 2)) *ᵥ u_add)) i =
          (1 - (1 / 2 : ℝ) * (hH_K.eigenvalues i + (hH_K.eigenvalues i) ^ 2)) * b.repr x i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec]
        have hsub :
            b.repr (WithLp.toLp 2
              (u_add - (1 / 2 : ℝ) • (K_tilde *ᵥ u_add + (K_tilde ^ 2) *ᵥ u_add))) i =
            b.repr x i - (1 / 2 : ℝ) * (b.repr (WithLp.toLp 2 (K_tilde *ᵥ u_add)) i +
              b.repr (WithLp.toLp 2 ((K_tilde ^ 2) *ᵥ u_add)) i) := by
          change b.repr (x - (1 / 2 : ℝ) • (WithLp.toLp 2 (K_tilde *ᵥ u_add) +
            WithLp.toLp 2 ((K_tilde ^ 2) *ᵥ u_add))) i = _
          rw [map_sub, map_smul, map_add, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
            smul_eq_mul]
        rw [hsub, hK_repr, hK2_repr]
        ring
      have hμ_repr : b.repr (WithLp.toLp 2 (μ_add • u_add)) i = μ_add * b.repr x i := by
        change b.repr (μ_add • x) i = _
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      have hcoord :
          (1 - (1 / 2 : ℝ) * (hH_K.eigenvalues i + (hH_K.eigenvalues i) ^ 2)) * b.repr x i =
          μ_add * b.repr x i := by
        rw [← hB_repr, hB_add.mulVec_eq, hμ_repr]
      have hμ_eq : μ_add = 1 - (1 / 2 : ℝ) * (hH_K.eigenvalues i + (hH_K.eigenvalues i) ^ 2) :=
        (mul_right_cancel₀ hi hcoord).symm
      have hw0 : (⇑(b i) : Fin n × Fin m → ℝ) ≠ 0 := by
        have hnorm := b.orthonormal.1 i
        intro h0
        have h0' : b i = 0 := PiLp.ext fun p ↦ congrFun h0 p
        rw [h0', norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hK_i : IsEigenpair K_tilde (hH_K.eigenvalues i) ⇑(b i) :=
        ⟨hw0, hH_K.mulVec_eigenvectorBasis i⟩
      have hsym_i := (isEigenpair_symPrecond_symmK hS hT hK_i).1
      have hsplit_i : IsEigenpair (1 - CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S)
          ((hH_K.eigenvalues i) ^ 2) (CFC.sqrt S *ᵥ (Dh *ᵥ ⇑(b i))) := by
        simpa [sub_sub_cancel] using hsym_i.one_sub
      have hIcc_i :=
        (isSymm_one_sub_symPrecond_symStair hS hT).eigenvalue_mem_Icc_of_mulVec_eq_smul
          hsplit_i.ne_zero hsplit_i.mulVec_eq
      have hsq_le : (hH_K.eigenvalues i) ^ 2 ≤ lamPlusMax := hIcc_i.2
      have hsqrt_le : hH_K.eigenvalues i ≤ Real.sqrt lamPlusMax := by
        rcases le_total (hH_K.eigenvalues i) 0 with hle0 | hge0
        · exact hle0.trans (Real.sqrt_nonneg _)
        · exact (Real.sqrt_sq hge0).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
      have hsum_le : hH_K.eigenvalues i + (hH_K.eigenvalues i) ^ 2 ≤
          Real.sqrt lamPlusMax + lamPlusMax := add_le_add hsqrt_le hsq_le
      linarith
    · obtain ⟨vMax, hvMax⟩ := hex_left
      have hadd := (hvMax.addStairPrecondInv_mul_real_sqrt hDunit hT hlamPlus_pos).1
      have hsym_add := isEigenpair_symPrecond_of_mul hS hadd
      have hIcc :=
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
          hsym_add.ne_zero hsym_add.mulVec_eq
      simpa [one_div] using hIcc.1
  exact ⟨⟨hlamPlus_pos, hlamPlus_lt1⟩, hex_left, hmin_sym_eq, hlt_expr, hmin_add_eq,
    (posDef_symPrecond_addStair hS hT).isSymm_minEigenvalue_pos⟩

/-- **Condition-number comparison between `\Phi_{sym}^{-1} S` and `\Phi_{add}^{-1} S`**: when
`0 < n` and `0 < m`,
`\kappa_2(S^{1/2} \Phi_{sym}^{-1} S^{1/2}) \le \kappa_2(S^{1/2} \Phi_{add}^{-1} S^{1/2})`. -/
theorem symStair_spectralCond_le_addStair (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (posDef_symPrecond_symStair hS hT).spectralCond ≤
      (posDef_symPrecond_addStair hS hT).spectralCond := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have ⟨hmax_sym, hmax_add, _⟩ := symStair_maxEigenvalue_le_addStair hn hm hS hT
  have ⟨hmin_add_pos, hmin_le⟩ := addStair_minEigenvalue_le_symStair hn hm hS hT
  have hmin_sym_pos := (posDef_symPrecond_symStair hS hT).isSymm_minEigenvalue_pos
  have hmax_sym_pos := (posDef_symPrecond_symStair hS hT).maxEigenvalue_pos
  rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
    div_le_div_iff₀ hmin_sym_pos hmin_add_pos]
  nlinarith [hmax_sym.trans hmax_add, hmin_le, hmin_add_pos, hmin_sym_pos, hmax_sym_pos]

/-- **Strict spectral and condition-number improvement**: when `0 < n`, `0 < m`, and `S` is not
already block diagonal (`S ≠ blockDiagPart S`), both extremal eigenvalue inequalities and the
condition-number inequality hold strictly:
`1 < \lambda_{\max}(S^{1/2} \Phi_{add}^{-1} S^{1/2})`,
`\lambda_{\min}(S^{1/2} \Phi_{add}^{-1} S^{1/2}) < \lambda_{\min}(S^{1/2} \Phi_{sym}^{-1} S^{1/2})`,
and `\kappa_2(S^{1/2} \Phi_{sym}^{-1} S^{1/2}) < \kappa_2(S^{1/2} \Phi_{add}^{-1} S^{1/2})`. -/
theorem symStair_lt_addStair_of_ne_blockDiagPart (hn : 0 < n) (hm : 0 < m)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) (hne : S ≠ blockDiagPart S) :
    1 < (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue ∧
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue <
        (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue ∧
      (posDef_symPrecond_symStair hS hT).spectralCond <
        (posDef_symPrecond_addStair hS hT).spectralCond := by
  let _ : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let K_tilde := 1 - Dh * S * Dh
  have hDh_unit : IsUnit Dh := hD.isUnit_invSqrt
  have hDh_det : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hDh_unit
  have hK_ne : K_tilde ≠ 0 := by
    intro hK0
    apply hne
    have hK0' : Dh * S * Dh = 1 := by
      have : 1 - Dh * S * Dh = 0 := hK0
      ext p q
      have := congrFun (congrFun this p) q
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply] at this ⊢
      linarith
    have hS_eq_D : S = blockDiagPart S := by
      calc S = (Dh⁻¹ * Dh) * S * (Dh * Dh⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hDh_det, Matrix.mul_nonsing_inv _ hDh_det,
              Matrix.one_mul, Matrix.mul_one]
        _ = Dh⁻¹ * (Dh * S * Dh) * Dh⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Dh⁻¹ * 1 * Dh⁻¹ := by rw [hK0']
        _ = blockDiagPart S := by
            rw [Matrix.mul_one]
            calc Dh⁻¹ * Dh⁻¹ = (Dh * Dh)⁻¹ := (Matrix.mul_inv_rev Dh Dh).symm
              _ = ((blockDiagPart S)⁻¹)⁻¹ := by rw [hD.invSqrt_mul_invSqrt]
              _ = blockDiagPart S := Matrix.nonsing_inv_nonsing_inv _
                  ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)
    exact hS_eq_D
  have ⟨hK_symm, _, _, _, _⟩ := isEigenpair_blockJacobi_of_symmK hS
  have hH_K := Matrix.isHermitian_iff_isSymm.mpr hK_symm
  obtain ⟨w₀, σ₀, hσ₀_ne, hw₀_ne, heig₀⟩ := hH_K.exists_eigenvector_of_ne_zero hK_ne
  have hK₀ : IsEigenpair K_tilde σ₀ w₀ := ⟨hw₀_ne, heig₀⟩
  have hIoo₀ := symmK_eigenvalue_mem_Ioo hS hT hK₀
  have hmax_lt : 1 < (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.maxEigenvalue := by
    rcases lt_trichotomy σ₀ 0 with _ | hσ₀_eq | _
    · have hadd := (isEigenpair_symPrecond_symmK hS hT hK₀).2
      have hIcc :=
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
          hadd.ne_zero hadd.mulVec_eq
      have h1_lt : 1 < 1 - (1 / 2 : ℝ) * (σ₀ + σ₀ ^ 2) := by
        have : σ₀ + σ₀ ^ 2 < 0 := by nlinarith [hIoo₀.1]
        linarith
      exact h1_lt.trans_le hIcc.2
    · exact absurd hσ₀_eq hσ₀_ne
    · have hK₀_neg := isEigenpair_symmK_neg hS hT hK₀
      have hadd := (isEigenpair_symPrecond_symmK hS hT hK₀_neg).2
      have hIcc :=
        (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
          hadd.ne_zero hadd.mulVec_eq
      have h1_lt : 1 < 1 - (1 / 2 : ℝ) * (-σ₀ + (-σ₀) ^ 2) := by
        have : -σ₀ + (-σ₀) ^ 2 < 0 := by nlinarith [hIoo₀.2]
        linarith
      exact h1_lt.trans_le hIcc.2
  have hmin_lt : (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.minEigenvalue <
      (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue := by
    obtain ⟨v, hv1, heig_sym⟩ :=
      (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    obtain ⟨σ, hσ, w, hK, hμ, hσ_nn⟩ :=
      exists_symmK_eigenpair_of_symStair_eigenpair hS hT ⟨hv0, heig_sym⟩
    have hσ_pos : 0 < σ := by
      rcases eq_or_lt_of_le hσ_nn with rfl | hpos
      · exfalso
        have hsym_min_eq1 :
            (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.minEigenvalue = 1 := by
          linarith
        have hpos₀ := (isEigenpair_symPrecond_symmK hS hT hK₀).1
        have hIcc₀ :=
          (posDef_symPrecond_symStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
            hpos₀.ne_zero hpos₀.mulVec_eq
        have hlt1 : 1 - σ₀ ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hσ₀_ne]
        linarith [hIcc₀.1]
      · exact hpos
    have hadd := (isEigenpair_symPrecond_symmK hS hT hK).2
    have hIcc :=
      (posDef_symPrecond_addStair hS hT).isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
        hadd.ne_zero hadd.mulVec_eq
    have hlt : 1 - (1 / 2 : ℝ) * (σ + σ ^ 2) < 1 - σ ^ 2 := by
      have hdiff : (1 - σ ^ 2) - (1 - (1 / 2 : ℝ) * (σ + σ ^ 2)) =
          (1 / 2 : ℝ) * σ * (1 - σ) := by ring
      have hpos_diff : 0 < (1 / 2 : ℝ) * σ * (1 - σ) :=
        mul_pos (mul_pos (by norm_num) hσ_pos) (sub_pos.mpr hσ.2)
      linarith
    exact hIcc.1.trans_lt (hlt.trans_eq hμ.symm)
  have hmax_sym := maxEigenvalue_symStair_le_one hn hm hS hT
  have hmin_add_pos := (posDef_symPrecond_addStair hS hT).isSymm_minEigenvalue_pos
  have hmin_sym_pos := (posDef_symPrecond_symStair hS hT).isSymm_minEigenvalue_pos
  have hmax_sym_pos := (posDef_symPrecond_symStair hS hT).maxEigenvalue_pos
  have hcond_lt : (posDef_symPrecond_symStair hS hT).spectralCond <
      (posDef_symPrecond_addStair hS hT).spectralCond := by
    rw [Matrix.PosDef.spectralCond_def, Matrix.PosDef.spectralCond_def,
      div_lt_div_iff₀ hmin_sym_pos hmin_add_pos]
    nlinarith [hmax_sym.trans_lt hmax_lt, hmin_lt, hmin_add_pos, hmin_sym_pos, hmax_sym_pos]
  exact ⟨hmax_lt, hmin_lt, hcond_lt⟩

end Comparison

/-! ### 4. Trajectory-optimization non-vacuity witness (`N = 2`, `nx = 2`, `nu = 1`) -/

section Witness

open scoped Matrix.Norms.Frobenius in
/-- Concrete `N = 2`, `nx = 2`, `nu = 1` Euler-discretized trajectory optimization instance
jointly inhabiting the Schur complement, block-tridiagonal positive definiteness, off-diagonal
nonvanishing, and strict spectral condition-number improvement
`\kappa_2(\Phi_{sym}^{-1} S) < \kappa_2(\Phi_{add}^{-1} S)`. -/
theorem trajOpt_symStair_nonvacuity_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (hS : (-trajOptSchurMatrix A B Q R).PosDef)
      (hT : IsBlockTridiagonal (-trajOptSchurMatrix A B Q R)),
      (∀ k : Fin 2, IsUnit (A k)) ∧
      (-trajOptSchurMatrix A B Q R) ≠ blockDiagPart (-trajOptSchurMatrix A B Q R) ∧
      (posDef_symPrecond_symStair hS hT).spectralCond <
        (posDef_symPrecond_addStair hS hT).spectralCond := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (1 / 4 : ℝ) • M
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Q : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hQ : ∀ k, (Q k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hR : ∀ k, (R k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hS : (-trajOptSchurMatrix A B Q R).PosDef := posDef_neg_trajOptSchurMatrix A B hQ hR
  have hT : IsBlockTridiagonal (-trajOptSchurMatrix A B Q R) :=
    isBlockTridiagonal_neg_trajOptSchurMatrix A B Q R
  have hA : ∀ k : Fin 2, IsUnit (A k) := fun k ↦ by
    have hM_norm_sq : ‖M‖ ^ 2 = 2 := by
      have hsum_nonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsum_nonneg]
      simp [M, Fin.sum_univ_two]
      norm_num
    have hM_norm : ‖M‖ < 2 := by
      nlinarith [norm_nonneg M, hM_norm_sq]
    have hnorm : |(1 / 4 : ℝ)| * ‖M‖ < 1 := by
      rw [abs_of_pos (by norm_num)]
      linarith
    exact isUnit_one_add_smul_of_frobenius_lt_one hnorm
  have hne : (-trajOptSchurMatrix A B Q R) ≠ blockDiagPart (-trajOptSchurMatrix A B Q R) := by
    intro h0
    have hblk := congrArg (fun X ↦ block X (0 : Fin 3) (1 : Fin 3) (0 : Fin 2) (0 : Fin 2)) h0
    have hzero : block (blockDiagPart (-trajOptSchurMatrix A B Q R)) (0 : Fin 3) (1 : Fin 3)
        (0 : Fin 2) (0 : Fin 2) = 0 := by
      rw [block_blockDiagPart]
      simp
    have hleft : block (-trajOptSchurMatrix A B Q R) (0 : Fin 3) (1 : Fin 3)
        (0 : Fin 2) (0 : Fin 2) = -1 := by
      rw [neg_trajOptSchurMatrix,
        block_symBlockTridiag_of_add_one _ _ (by simp : (0 : Fin 3).1 + 1 = (1 : Fin 3).1)]
      simp [trajOptPhi_def, A, Q, M, Function.swap]
    rw [hleft, hzero] at hblk
    norm_num at hblk
  exact ⟨A, B, Q, R, hS, hT, hA, hne,
    (symStair_lt_addStair_of_ne_blockDiagPart (by decide) (by decide) hS hT hne).2.2⟩

end Witness

end Papers.arxiv_2309_06427
