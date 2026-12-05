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

public import Papers.arxiv_2309_06427.StairSpectrum
public import Papers.arxiv_2309_06427.TrajOpt
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Spectral Analysis of the Symmetric Stair Preconditioner

Formalization of Theorems 4.1, 4.2, and 4.3 from Section 4
(`tex/5_symstair.tex`) on the symmetric stair preconditioner
`\Phi_{sym}^{-1} = \Psi_l^{-1} + \Psi_r^{-1} - D^{-1}`:

1. **Block-Jacobi bridge**: `Papers.«arxiv-2309.06427».blockJacobiIter`,
   `Papers.«arxiv-2309.06427».symStairPrecondInv_mul_eq_one_sub_sq`,
   `Papers.«arxiv-2309.06427».symStairSplit_eq_sq`,
   `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairLeftSplit_add_stairRightSplit`, and
   `Papers.«arxiv-2309.06427».one_sub_addStairPrecondInv_mul`.
2. **Theorem 4.1 (`\label{thm4.1}`)**: zero-eigenvalue lift from type-2 null vectors
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_of_stairLeftIter_zero` and
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_of_stairRightIter_zero`.
3. **Repaired Theorem 4.2 (`\label{thm4.2}`, requiring `\lambda \neq 0`)**:
   nonzero eigenpair doubling
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_even_of_stairLeftIter`,
   `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_odd_of_stairLeftIter`, and converse
   `Papers.«arxiv-2309.06427».IsEigenpair.stairLeftIter_of_symStairSplit`.
4. **Theorem 4.3 (`\label{thm4.3}`)**: for symmetric positive-definite block-tridiagonal `S`,
   `\Phi_{sym}^{-1} S` has real eigenvalues in `(0, 1]`, `\Phi_{sym}^{-1} P` has nonnegative real
   eigenvalues and spectral radius `< 1` (so the splitting converges), `\Phi_{sym}^{-1}` and
   `S^{1/2} \Phi_{sym}^{-1} S^{1/2}` are positive definite (PCG admissibility), and
   `0 < v^T S \Phi_{sym}^{-1} S v` for `v ≠ 0`.

## Main declarations

- `Papers.«arxiv-2309.06427».blockJacobiIter`, `Papers.«arxiv-2309.06427».blockJacobiIter_def`,
  `Papers.«arxiv-2309.06427».symStairPrecondInv_mul_eq_one_sub_sq`,
  `Papers.«arxiv-2309.06427».symStairSplit_eq_sq`,
  `Papers.«arxiv-2309.06427».inv_blockDiagPart_mul_stairLeftSplit_add_stairRightSplit`,
  `Papers.«arxiv-2309.06427».one_sub_addStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».map_blockJacobiIter`.
- `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_of_stairLeftIter_zero`,
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_of_stairRightIter_zero`,
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_even_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_odd_of_stairLeftIter`,
  `Papers.«arxiv-2309.06427».IsEigenpair.stairLeftIter_of_symStairSplit`.
- `Papers.«arxiv-2309.06427».posDef_symStairPrecondInv`,
  `Papers.«arxiv-2309.06427».posDef_sqrt_mul_symStairPrecondInv_mul_sqrt`,
  `Papers.«arxiv-2309.06427».isReal_of_isEigenpair_symStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».isReal_and_mem_Ico_of_isEigenpair_symStairSplit`,
  `Papers.«arxiv-2309.06427».spectralRadius_symStairSplit_lt_one`,
  `Papers.«arxiv-2309.06427».tendsto_symStair_neumann_sum`,
  `Papers.«arxiv-2309.06427».isReal_and_mem_Ioc_of_isEigenpair_symStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».mem_Ioc_of_real_isEigenpair_symStairPrecondInv_mul`,
  `Papers.«arxiv-2309.06427».symStairPrecondInv_pcg_admissible`.

## Source correspondence

- `tex/5_symstair.tex`: `\label{thm4.1}`, `\label{thm4.2}`,
  `\label{thm4.3}`. Theorem 4.2 (`tex/5_symstair.tex`, lines 58–61) omits `\lambda \neq 0`; the
  repaired theorems require `\lambda \neq 0` (see `Papers/arxiv-2309.06427/Errata.lean` and
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2309_06427

open Filter
open scoped Matrix ComplexOrder MatrixOrder Topology


/-! ### 1. Block-Jacobi iteration operator and algebraic splitting identities -/

section BlockJacobiBridge
variable {n m : ℕ} {R : Type*}

/-- Block-Jacobi iteration matrix `I - D^{-1} S`. -/
noncomputable def blockJacobiIter [CommRing R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  1 - (blockDiagPart S)⁻¹ * S

/-- Definitional unfolding of `Papers.«arxiv-2309.06427».blockJacobiIter`. -/
theorem blockJacobiIter_def [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    blockJacobiIter S = 1 - (blockDiagPart S)⁻¹ * S := rfl

private lemma inv_stairLeftMatrix_sub_inv_blockDiagPart_eq [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹ =
      (blockDiagPart S)⁻¹ * stairRightSplit S * (blockDiagPart S)⁻¹ := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  rw [inv_stairLeftMatrix hD, show 2 • blockDiagPart S - stairLeftMatrix S =
      blockDiagPart S + (blockDiagPart S - stairLeftMatrix S) by rw [two_smul]; abel,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetD,
    Matrix.mul_one, add_sub_cancel_left, blockDiagPart_sub_stairLeftMatrix hT]

/-- Identity `\Phi_{sym}^{-1} S = I - (I - D^{-1} S)^2` for block-tridiagonal `S` with invertible
diagonal blocks. -/
theorem symStairPrecondInv_mul_eq_one_sub_sq [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    symStairPrecondInv S * S = 1 - (blockJacobiIter S) ^ 2 := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  have hDinvS : (blockDiagPart S)⁻¹ * S = 1 - blockJacobiIter S := by
    rw [blockJacobiIter_def, sub_sub_cancel]
  have h2 : (blockDiagPart S)⁻¹ * (2 • blockDiagPart S - S) = 2 • 1 - (blockDiagPart S)⁻¹ * S := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdetD]
  rw [symStairPrecondInv_eq hD hT, h2, Matrix.mul_assoc]
  calc (2 • 1 - (blockDiagPart S)⁻¹ * S) * ((blockDiagPart S)⁻¹ * S)
      = (2 • 1 - (1 - blockJacobiIter S)) * (1 - blockJacobiIter S) := by rw [hDinvS]
    _ = (1 + blockJacobiIter S) * (1 - blockJacobiIter S) := by
          rw [show (2 : ℕ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) R) -
            (1 - blockJacobiIter S) = 1 + blockJacobiIter S by rw [two_smul]; abel]
    _ = 1 - (blockJacobiIter S) ^ 2 := by rw [sq]; noncomm_ring

/-- Splitting error identity `\Phi_{sym}^{-1} P = I - \Phi_{sym}^{-1} S = (I - D^{-1} S)^2`. -/
theorem symStairSplit_eq_sq [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    symStairSplit S = (blockJacobiIter S) ^ 2 := by
  rw [symStairSplit_def, symStairPrecondInv_mul_eq_one_sub_sq hD hT, sub_sub_cancel]

/-- Relationship between `(I - D^{-1} S)` and the left/right stair remainders:
`D^{-1} P_l + D^{-1} P_r = I - D^{-1} S` for block-tridiagonal `S`. -/
theorem inv_blockDiagPart_mul_stairLeftSplit_add_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (blockDiagPart S)⁻¹ * stairLeftSplit S + (blockDiagPart S)⁻¹ * stairRightSplit S =
      blockJacobiIter S := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  rw [← Matrix.mul_add, ← blockDiagPart_sub_stairRightMatrix hT,
    ← blockDiagPart_sub_stairLeftMatrix hT, show blockDiagPart S - stairRightMatrix S +
      (blockDiagPart S - stairLeftMatrix S) = blockDiagPart S - S by
      have hs := stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart hT
      calc blockDiagPart S - stairRightMatrix S + (blockDiagPart S - stairLeftMatrix S)
          = blockDiagPart S - (stairLeftMatrix S + stairRightMatrix S - blockDiagPart S) := by
            abel
        _ = blockDiagPart S - S := by rw [hs],
    Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetD, blockJacobiIter_def]

/-- Bridge identity for the additive stair preconditioner:
`I - \Phi_{add}^{-1} S = (1/2) (\Psi_l^{-1} P_l + \Psi_r^{-1} P_r)`. -/
theorem one_sub_addStairPrecondInv_mul {K : Type*} [Field K]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (h2 : (2 : K) ≠ 0) :
    1 - addStairPrecondInv S * S = (2 : K)⁻¹ • (stairLeftIter S + stairRightIter S) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  have hL : (stairLeftMatrix S)⁻¹ * S = 1 - stairLeftIter S := by
    conv_lhs => arg 2; rw [← stairLeftMatrix_sub_stairLeftSplit S]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def]
  have hR : (stairRightMatrix S)⁻¹ * S = 1 - stairRightIter S := by
    conv_lhs => arg 2; rw [← stairRightMatrix_sub_stairRightSplit S]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]
  rw [addStairPrecondInv_def, Matrix.smul_mul, Matrix.add_mul, hL, hR]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [h2]; ring

/-- Applying a ring homomorphism commutes with `blockJacobiIter` when diagonal blocks are units. -/
theorem map_blockJacobiIter [CommRing R] {R' : Type*} [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (blockJacobiIter S).map f = blockJacobiIter (S.map f) := by
  rw [blockJacobiIter_def, blockJacobiIter_def, ← RingHom.mapMatrix_apply, map_sub, map_one,
    map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_inv_blockDiagPart f hD]

end BlockJacobiBridge

/-! ### 2. Theorem 4.1 & Repaired Theorem 4.2: Eigenpairs of `\Phi_{sym}^{-1} S` -/

section SymStairEigenpairs
variable {n m : ℕ} {K : Type*} [Field K]

/-- **Left type-2 zero eigenpair for `\Phi_{sym}^{-1} S`**: if `(0, v_e)` is an eigenpair of
`\Psi_l^{-1} P_l`, then `(1, v_e)` is an eigenpair of `\Phi_{sym}^{-1} S`. -/
theorem IsEigenpair.symStairPrecondInv_mul_of_stairLeftIter_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {v : Fin n × Fin m → K} (h : IsEigenpair (stairLeftIter S) 0 (evenBlockVec v)) :
    IsEigenpair (symStairPrecondInv S * S) 1 (evenBlockVec v) := by
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  have hR : ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v = evenBlockVec v := by
    calc ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v
        = ((stairRightMatrix S)⁻¹ * (stairRightMatrix S - stairRightSplit S)) *ᵥ
            evenBlockVec v := by
            rw [stairRightMatrix_sub_stairRightSplit]
      _ = (1 - stairRightIter S) *ᵥ evenBlockVec v := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]
      _ = evenBlockVec v := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairRightIter_mulVec_evenBlockVec hT,
              sub_zero]
  have hLD : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ
      evenBlockVec v = 0 := by
    rw [← inv_blockDiagPart_mul_stairRightSplit hD hT, ← Matrix.mulVec_mulVec,
      stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero]
  have hLP : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
      evenBlockVec v = 0 := by
    have hsum : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
        evenBlockVec v + ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec v = 0 := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mul, sub_add_cancel, ← stairLeftIter_def, h.mulVec_eq,
        zero_smul]
    have heven := congrArg evenBlockVec hsum
    simp only [evenBlockVec_add, evenBlockVec_zero,
      evenBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit hD,
      evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT, add_zero] at heven
    exact heven
  refine ⟨h.ne_zero, ?_⟩
  rw [one_smul, symStairPrecondInv_def, show (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ -
      (blockDiagPart S)⁻¹ = (stairRightMatrix S)⁻¹ +
        ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) by abel,
    Matrix.add_mul, Matrix.add_mulVec, hR]
  have hS : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * S) *ᵥ evenBlockVec v = 0 := by
    calc (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * S) *ᵥ evenBlockVec v
        = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) *
            (stairLeftMatrix S - stairLeftSplit S)) *ᵥ evenBlockVec v := by
            rw [stairLeftMatrix_sub_stairLeftSplit]
      _ = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ evenBlockVec v -
            (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
              evenBlockVec v := by
            rw [Matrix.mul_sub, Matrix.sub_mulVec]
      _ = 0 := by rw [hLD, hLP, sub_zero]
  rw [hS, add_zero]

/-- **Right type-2 zero eigenpair for `\Phi_{sym}^{-1} S`**: if `(0, u_o)` is an eigenpair of
`\Psi_r^{-1} P_r`, then `(1, u_o)` is an eigenpair of `\Phi_{sym}^{-1} S`. -/
theorem IsEigenpair.symStairPrecondInv_mul_of_stairRightIter_zero
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {u : Fin n × Fin m → K} (h : IsEigenpair (stairRightIter S) 0 (oddBlockVec u)) :
    IsEigenpair (symStairPrecondInv S * S) 1 (oddBlockVec u) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  have hL : ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec u = oddBlockVec u := by
    calc ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec u
        = ((stairLeftMatrix S)⁻¹ * (stairLeftMatrix S - stairLeftSplit S)) *ᵥ oddBlockVec u := by
            rw [stairLeftMatrix_sub_stairLeftSplit]
      _ = (1 - stairLeftIter S) *ᵥ oddBlockVec u := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def]
      _ = oddBlockVec u := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairLeftIter_mulVec_oddBlockVec hT, sub_zero]
  have hRD : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ
      oddBlockVec u = 0 := by
    rw [← inv_blockDiagPart_mul_stairLeftSplit hD hT, ← Matrix.mulVec_mulVec,
      stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero]
  have hRP : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ
      oddBlockVec u = 0 := by
    have hsum : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ
        oddBlockVec u + ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec u = 0 := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mul, sub_add_cancel, ← stairRightIter_def, h.mulVec_eq,
        zero_smul]
    have hodd := congrArg oddBlockVec hsum
    simp only [oddBlockVec_add, oddBlockVec_zero,
      oddBlockVec_inv_stairRightMatrix_sub_mul_stairRightSplit hD hT,
      oddBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT, add_zero] at hodd
    exact hodd
  refine ⟨h.ne_zero, ?_⟩
  rw [one_smul, symStairPrecondInv_def, show (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ -
      (blockDiagPart S)⁻¹ = (stairLeftMatrix S)⁻¹ +
        ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) by abel,
    Matrix.add_mul, Matrix.add_mulVec, hL]
  have hS : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * S) *ᵥ oddBlockVec u = 0 := by
    calc (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * S) *ᵥ oddBlockVec u
        = (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) *
            (stairRightMatrix S - stairRightSplit S)) *ᵥ oddBlockVec u := by
            rw [stairRightMatrix_sub_stairRightSplit]
      _ = (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ
              oddBlockVec u -
            (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ
              oddBlockVec u := by
            rw [Matrix.mul_sub, Matrix.sub_mulVec]
      _ = 0 := by rw [hRD, hRP, sub_zero]
  rw [hS, add_zero]

/-- **Even-block eigenvector transport to `\Phi_{sym}^{-1} S`**: if `(\lambda, v)` is an
eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `(1 - \lambda, v_e)` is an
eigenpair of `\Phi_{sym}^{-1} S`. -/
theorem IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (symStairPrecondInv S * S) (1 - lam) (evenBlockVec v) := by
  have hdetΨr : IsUnit (stairRightMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairRightMatrix_iff S).mpr hD)
  refine ⟨h.evenBlockVec_ne_zero_of_stairLeftIter hT hlam, ?_⟩
  have hR : ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v = evenBlockVec v := by
    calc ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v
        = ((stairRightMatrix S)⁻¹ * (stairRightMatrix S - stairRightSplit S)) *ᵥ
            evenBlockVec v := by
            rw [stairRightMatrix_sub_stairRightSplit]
      _ = (1 - stairRightIter S) *ᵥ evenBlockVec v := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨr, ← stairRightIter_def]
      _ = evenBlockVec v := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairRightIter_mulVec_evenBlockVec hT,
              sub_zero]
  have hLD : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ
      evenBlockVec v = 0 := by
    rw [← inv_blockDiagPart_mul_stairRightSplit hD hT, ← Matrix.mulVec_mulVec,
      stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero]
  have hLP : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
      evenBlockVec v = lam • evenBlockVec v := by
    have hzero : (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
        oddBlockVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero]
    calc (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ evenBlockVec v
        = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
            evenBlockVec v + (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) *
              stairLeftSplit S) *ᵥ oddBlockVec v := by rw [hzero, add_zero]
      _ = (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v := by
            rw [← Matrix.mulVec_add, evenBlockVec_add_oddBlockVec]
      _ = lam • evenBlockVec v := inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq hD hT h
  calc (symStairPrecondInv S * S) *ᵥ evenBlockVec v
      = ((stairRightMatrix S)⁻¹ * S +
          ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * (stairLeftMatrix S - stairLeftSplit S)) *ᵥ
            evenBlockVec v := by
          rw [symStairPrecondInv_def, stairLeftMatrix_sub_stairLeftSplit,
            show (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹ =
              (stairRightMatrix S)⁻¹ + ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) by abel,
            Matrix.add_mul]
    _ = ((stairRightMatrix S)⁻¹ * S) *ᵥ evenBlockVec v +
          (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S) *ᵥ evenBlockVec v -
          (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ
            evenBlockVec v := by
          rw [Matrix.add_mulVec, Matrix.mul_sub, Matrix.sub_mulVec, add_sub_assoc]
    _ = (1 - lam) • evenBlockVec v := by
          rw [hR, hLD, hLP, add_zero, sub_smul, one_smul]

/-- **Odd-block eigenvector transport to `\Phi_{sym}^{-1} S`**: if `(\lambda, v)` is an
eigenpair of `\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `(1 - \lambda, v_o)` is an
eigenpair of `\Phi_{sym}^{-1} S`. -/
theorem IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (symStairPrecondInv S * S) (1 - lam) (oddBlockVec v) := by
  have hdetΨl : IsUnit (stairLeftMatrix S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_stairLeftMatrix_iff S).mpr hD)
  refine ⟨h.oddBlockVec_ne_zero_of_stairLeftIter hD hT hlam, ?_⟩
  have hL : ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec v = oddBlockVec v := by
    calc ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec v
        = ((stairLeftMatrix S)⁻¹ * (stairLeftMatrix S - stairLeftSplit S)) *ᵥ oddBlockVec v := by
            rw [stairLeftMatrix_sub_stairLeftSplit]
      _ = (1 - stairLeftIter S) *ᵥ oddBlockVec v := by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdetΨl, ← stairLeftIter_def]
      _ = oddBlockVec v := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, stairLeftIter_mulVec_oddBlockVec hT, sub_zero]
  have hRD : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ
      oddBlockVec v = 0 := by
    rw [← inv_blockDiagPart_mul_stairLeftSplit hD hT, ← Matrix.mulVec_mulVec,
      stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero]
  have hPr_vo : ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec v = evenBlockVec v := by
    have hzero : ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ evenBlockVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero]
    calc ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec v
        = ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ evenBlockVec v +
            ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec v := by
            rw [hzero, zero_add]
      _ = ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ v := by
            rw [← Matrix.mulVec_add, evenBlockVec_add_oddBlockVec]
      _ = evenBlockVec v :=
            inv_blockDiagPart_mul_stairRightSplit_mulVec_of_stairLeftIter hD hT hlam h
  have hRP : (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ
      oddBlockVec v = lam • oddBlockVec v := by
    calc (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ oddBlockVec v
        = stairRightIter S *ᵥ oddBlockVec v -
            ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec v := by
            rw [Matrix.sub_mul, Matrix.sub_mulVec, ← stairRightIter_def]
      _ = (evenBlockVec v + lam • oddBlockVec v) - evenBlockVec v := by
            rw [stairRightIter_mulVec_oddBlockVec hD hT hlam h, hPr_vo]
      _ = lam • oddBlockVec v := by rw [add_comm, add_sub_cancel_right]
  calc (symStairPrecondInv S * S) *ᵥ oddBlockVec v
      = ((stairLeftMatrix S)⁻¹ * S +
          ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) *
            (stairRightMatrix S - stairRightSplit S)) *ᵥ oddBlockVec v := by
          rw [symStairPrecondInv_def, stairRightMatrix_sub_stairRightSplit,
            show (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹ =
              (stairLeftMatrix S)⁻¹ + ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) by abel,
            Matrix.add_mul]
    _ = ((stairLeftMatrix S)⁻¹ * S) *ᵥ oddBlockVec v +
          (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S) *ᵥ
            oddBlockVec v -
          (((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightSplit S) *ᵥ
            oddBlockVec v := by
          rw [Matrix.add_mulVec, Matrix.mul_sub, Matrix.sub_mulVec, add_sub_assoc]
    _ = (1 - lam) • oddBlockVec v := by
          rw [hL, hRD, hRP, add_zero, sub_smul, one_smul]

/-- Even-block splitting eigenvector transport: if `(\lambda, v)` is an eigenpair of
`\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `(\lambda, v_e)` is an eigenpair of
`\Phi_{sym}^{-1} P`. -/
theorem IsEigenpair.symStairSplit_even_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (symStairSplit S) lam (evenBlockVec v) := by
  simpa [symStairSplit_def] using
    (h.symStairPrecondInv_mul_even_of_stairLeftIter hD hT hlam).one_sub

/-- Odd-block splitting eigenvector transport: if `(\lambda, v)` is an eigenpair of
`\Psi_l^{-1} P_l` with `\lambda \neq 0`, then `(\lambda, v_o)` is an eigenpair of
`\Phi_{sym}^{-1} P`. -/
theorem IsEigenpair.symStairSplit_odd_of_stairLeftIter
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {v : Fin n × Fin m → K}
    (h : IsEigenpair (stairLeftIter S) lam v) :
    IsEigenpair (symStairSplit S) lam (oddBlockVec v) := by
  simpa [symStairSplit_def] using
    (h.symStairPrecondInv_mul_odd_of_stairLeftIter hD hT hlam).one_sub

private lemma inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq_blockJacobiIter_sq
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (w : Fin n × Fin m → K) :
    stairLeftIter S *ᵥ evenBlockVec w =
      ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec w +
        ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec w := by
  have hzero_eo : ((blockDiagPart S)⁻¹ * stairRightSplit S * (blockDiagPart S)⁻¹ *
      stairLeftSplit S) *ᵥ evenBlockVec w =
      ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec w := by
    have hr_e : ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ evenBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero]
    have hl_o : ((blockDiagPart S)⁻¹ * stairLeftSplit S *
        ((blockDiagPart S)⁻¹ * stairLeftSplit S)) *ᵥ evenBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec,
        ← oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT (evenBlockVec w),
        ← Matrix.mulVec_mulVec, stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero]
    have hlr : ((blockDiagPart S)⁻¹ * stairLeftSplit S *
        ((blockDiagPart S)⁻¹ * stairRightSplit S)) *ᵥ evenBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, hr_e, Matrix.mulVec_zero]
    have hrr : ((blockDiagPart S)⁻¹ * stairRightSplit S *
        ((blockDiagPart S)⁻¹ * stairRightSplit S)) *ᵥ evenBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, hr_e, Matrix.mulVec_zero]
    have hsum : ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec w =
        ((blockDiagPart S)⁻¹ * stairLeftSplit S *
          ((blockDiagPart S)⁻¹ * stairLeftSplit S)) *ᵥ evenBlockVec w +
          ((blockDiagPart S)⁻¹ * stairLeftSplit S *
            ((blockDiagPart S)⁻¹ * stairRightSplit S)) *ᵥ evenBlockVec w +
          ((blockDiagPart S)⁻¹ * stairRightSplit S *
            ((blockDiagPart S)⁻¹ * stairLeftSplit S)) *ᵥ evenBlockVec w +
          ((blockDiagPart S)⁻¹ * stairRightSplit S *
            ((blockDiagPart S)⁻¹ * stairRightSplit S)) *ᵥ evenBlockVec w := by
      have hmat : (blockJacobiIter S) ^ 2 =
          ((blockDiagPart S)⁻¹ * stairLeftSplit S + (blockDiagPart S)⁻¹ * stairRightSplit S) *
            ((blockDiagPart S)⁻¹ * stairLeftSplit S + (blockDiagPart S)⁻¹ * stairRightSplit S) := by
        rw [← inv_blockDiagPart_mul_stairLeftSplit_add_stairRightSplit hD hT, sq]
      rw [hmat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mulVec,
        Matrix.add_mulVec, Matrix.add_mulVec]
      abel
    rw [hl_o, hlr, hrr, zero_add, zero_add, add_zero] at hsum
    simpa only [Matrix.mul_assoc] using hsum.symm
  have hdecomp : stairLeftIter S =
      ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S +
        (blockDiagPart S)⁻¹ * stairLeftSplit S := by
    rw [stairLeftIter_def, ← Matrix.add_mul, sub_add_cancel]
  rw [hdecomp, Matrix.add_mulVec, inv_stairLeftMatrix_sub_inv_blockDiagPart_eq hD hT, hzero_eo]

private lemma blockJacobiIter_even_odd_swap {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (w : Fin n × Fin m → K) :
    evenBlockVec (blockJacobiIter S *ᵥ w) =
      ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec w ∧
    oddBlockVec (blockJacobiIter S *ᵥ w) =
      ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec w := by
  have hsplit : blockJacobiIter S *ᵥ w =
      ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec w +
        ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec w := by
    rw [← inv_blockDiagPart_mul_stairLeftSplit_add_stairRightSplit hD hT, Matrix.add_mulVec]
    have hlo : ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ oddBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, stairLeftSplit_mulVec_oddBlockVec hT, Matrix.mulVec_zero]
    have hre : ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ evenBlockVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, stairRightSplit_mulVec_evenBlockVec hT, Matrix.mulVec_zero]
    have hL : ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ w =
        ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec w := by
      conv_lhs => rw [← evenBlockVec_add_oddBlockVec w, Matrix.mulVec_add, hlo, add_zero]
    have hR : ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ w =
        ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec w := by
      conv_lhs => rw [← evenBlockVec_add_oddBlockVec w, Matrix.mulVec_add, hre, zero_add]
    rw [hL, hR]
  refine ⟨?_, ?_⟩
  · have := congrArg evenBlockVec hsplit
    simpa [evenBlockVec_add, evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT,
      evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT] using this
  · have := congrArg oddBlockVec hsplit
    simpa [oddBlockVec_add, oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT,
      oddBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT] using this

/-- **Converse eigenpair transfer from `\Phi_{sym}^{-1} P` to `\Psi_l^{-1} P_l`**: if
`(\lambda, u)` is a nonzero eigenpair of `\Phi_{sym}^{-1} P`, then `\lambda` is an eigenvalue of
`\Psi_l^{-1} P_l`. -/
theorem IsEigenpair.stairLeftIter_of_symStairSplit
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    {lam : K} (hlam : lam ≠ 0) {u : Fin n × Fin m → K}
    (h : IsEigenpair (symStairSplit S) lam u) :
    ∃ v : Fin n × Fin m → K, IsEigenpair (stairLeftIter S) lam v := by
  have hsq : ((blockJacobiIter S) ^ 2) *ᵥ u = lam • u := by
    rw [← symStairSplit_eq_sq hD hT]; exact h.mulVec_eq
  have hK_swap := blockJacobiIter_even_odd_swap hD hT
  have hK2_comm : ∀ f : Fin n × Fin m → K,
      ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec f =
        evenBlockVec (((blockJacobiIter S) ^ 2) *ᵥ f) ∧
      ((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec f =
        oddBlockVec (((blockJacobiIter S) ^ 2) *ᵥ f) := by
    intro f
    have he1 : blockJacobiIter S *ᵥ evenBlockVec f =
        ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec f := by
      rw [← evenBlockVec_add_oddBlockVec (blockJacobiIter S *ᵥ evenBlockVec f),
        (hK_swap (evenBlockVec f)).1, (hK_swap (evenBlockVec f)).2,
        oddBlockVec_evenBlockVec, evenBlockVec_evenBlockVec, Matrix.mulVec_zero, zero_add]
    have he2 : ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec f =
        ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ
          (((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec f) := by
      rw [sq, ← Matrix.mulVec_mulVec, he1,
        ← evenBlockVec_add_oddBlockVec (blockJacobiIter S *ᵥ _),
        (hK_swap _).1, (hK_swap _).2,
        evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT, Matrix.mulVec_zero,
        oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT, add_zero]
    have ho1 : blockJacobiIter S *ᵥ oddBlockVec f =
        ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec f := by
      rw [← evenBlockVec_add_oddBlockVec (blockJacobiIter S *ᵥ oddBlockVec f),
        (hK_swap (oddBlockVec f)).1, (hK_swap (oddBlockVec f)).2,
        evenBlockVec_oddBlockVec, oddBlockVec_oddBlockVec, Matrix.mulVec_zero, add_zero]
    have ho2 : ((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec f =
        ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ
          (((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec f) := by
      rw [sq, ← Matrix.mulVec_mulVec, ho1,
        ← evenBlockVec_add_oddBlockVec (blockJacobiIter S *ᵥ _),
        (hK_swap _).1, (hK_swap _).2,
        oddBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT, Matrix.mulVec_zero,
        evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT, zero_add]
    have hsum : ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec f +
        ((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec f = ((blockJacobiIter S) ^ 2) *ᵥ f := by
      rw [← Matrix.mulVec_add, evenBlockVec_add_oddBlockVec]
    have he_mem : evenBlockVec (((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec f) =
        ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec f := by
      rw [he2, evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT]
    have ho_mem : oddBlockVec (((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec f) =
        ((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec f := by
      rw [ho2, oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT]
    refine ⟨?_, ?_⟩
    · have := congrArg evenBlockVec hsum
      rw [evenBlockVec_add, he_mem, ← ho_mem, evenBlockVec_oddBlockVec, add_zero] at this
      exact this
    · have := congrArg oddBlockVec hsum
      rw [oddBlockVec_add, ← he_mem, oddBlockVec_evenBlockVec, ho_mem, zero_add] at this
      exact this
  have hue : ((blockJacobiIter S) ^ 2) *ᵥ evenBlockVec u = lam • evenBlockVec u := by
    rw [(hK2_comm u).1, hsq, evenBlockVec_smul]
  have huo : ((blockJacobiIter S) ^ 2) *ᵥ oddBlockVec u = lam • oddBlockVec u := by
    rw [(hK2_comm u).2, hsq, oddBlockVec_smul]
  by_cases he0 : evenBlockVec u ≠ 0
  · let v : Fin n × Fin m → K :=
      evenBlockVec u + lam⁻¹ • (((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ evenBlockVec u)
    refine ⟨v, fun hv0 ↦ he0 ?_, ?_⟩
    · have := congrArg evenBlockVec hv0
      simpa [v, evenBlockVec_add, evenBlockVec_smul, evenBlockVec_evenBlockVec,
        evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT] using this
    · have hve : evenBlockVec v = evenBlockVec u := by
        simp [v, evenBlockVec_add, evenBlockVec_smul,
          evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT]
      have hmul : stairLeftIter S *ᵥ v = stairLeftIter S *ᵥ evenBlockVec u := by
        rw [← stairLeftIter_mulVec_evenBlockVec hT v, hve]
      rw [hmul, inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq_blockJacobiIter_sq hD hT u, hue,
        smul_add, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  · push Not at he0
    have ho0 : oddBlockVec u ≠ 0 := fun ho ↦ h.ne_zero
      (evenBlockVec_eq_zero_and_oddBlockVec_eq_zero.mp ⟨he0, ho⟩)
    let w : Fin n × Fin m → K :=
      ((blockDiagPart S)⁻¹ * stairRightSplit S) *ᵥ oddBlockVec u
    have hK1 : blockJacobiIter S *ᵥ oddBlockVec u = w := by
      rw [← evenBlockVec_add_oddBlockVec (blockJacobiIter S *ᵥ oddBlockVec u),
        (hK_swap (oddBlockVec u)).1, (hK_swap (oddBlockVec u)).2,
        evenBlockVec_oddBlockVec, oddBlockVec_oddBlockVec, Matrix.mulVec_zero, add_zero]
    have hKw : blockJacobiIter S *ᵥ w = lam • oddBlockVec u := by
      rw [← hK1, Matrix.mulVec_mulVec, ← sq, huo]
    have hK_w : ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ w = lam • oddBlockVec u := by
      have h2 := congrArg oddBlockVec hKw
      rw [(hK_swap w).2, evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT,
        oddBlockVec_smul, oddBlockVec_oddBlockVec] at h2
      exact h2
    have hw_sq : ((blockJacobiIter S) ^ 2) *ᵥ w = lam • w := by
      calc ((blockJacobiIter S) ^ 2) *ᵥ w
          = blockJacobiIter S *ᵥ (blockJacobiIter S *ᵥ w) := by rw [sq, ← Matrix.mulVec_mulVec]
        _ = blockJacobiIter S *ᵥ (lam • oddBlockVec u) := by rw [hKw]
        _ = lam • (blockJacobiIter S *ᵥ oddBlockVec u) := Matrix.mulVec_smul _ _ _
        _ = lam • w := by rw [hK1]
    let v : Fin n × Fin m → K := w + oddBlockVec u
    refine ⟨v, fun hv0 ↦ ho0 ?_, ?_⟩
    · have := congrArg oddBlockVec hv0
      simpa [v, w, oddBlockVec_add, oddBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT] using
        this
    · have hve : evenBlockVec v = w := by
        simp [v, w, evenBlockVec_add, evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT]
      have hwe : evenBlockVec w = w := evenBlockVec_inv_blockDiagPart_mul_stairRightSplit hD hT _
      rw [← stairLeftIter_mulVec_evenBlockVec hT v, hve, ← hwe,
        inv_stairLeftMatrix_sub_mul_stairLeftSplit_eq_blockJacobiIter_sq hD hT w, hwe, hw_sq, hK_w,
        smul_add]

end SymStairEigenpairs

/-! ### 3. Theorem 4.3: Real positive eigenvalues in `(0, 1]`, splitting convergence, and PCG -/

section Theorem43
variable {n m : ℕ}

private lemma blockJacobiIter_similarity_symm {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    let hD := posDef_blockDiagPart_of_posDef hS
    let Dh := hD.invSqrt
    let S_tilde := Dh * S * Dh
    let K_tilde := 1 - S_tilde
    K_tilde.IsSymm ∧ S_tilde.PosDef ∧ (2 • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) -
        S_tilde).PosDef ∧
      Dh * (1 - K_tilde ^ 2) * Dh⁻¹ = symStairPrecondInv S * S ∧
      Dh * (K_tilde ^ 2) * Dh⁻¹ = symStairSplit S ∧
      Dh * K_tilde * Dh⁻¹ = blockJacobiIter S := by
  intro hD Dh S_tilde K_tilde
  have hS_tilde : S_tilde.PosDef := hD.posDef_invSqrt_mul_mul_invSqrt hS
  have hK_symm : K_tilde.IsSymm :=
    (Matrix.isSymm_one : (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ).IsSymm).sub
      hS_tilde.isHermitian.isSymm
  have hdetDh : IsUnit Dh.det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit_invSqrt
  have hDhDh : Dh * Dh = (blockDiagPart S)⁻¹ := hD.invSqrt_mul_invSqrt
  have hK_conj : Dh * K_tilde * Dh⁻¹ = blockJacobiIter S := by
    calc Dh * (1 - Dh * S * Dh) * Dh⁻¹
        = Dh * Dh⁻¹ - (Dh * Dh) * S * (Dh * Dh⁻¹) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 1 - (blockDiagPart S)⁻¹ * S := by
            rw [Matrix.mul_nonsing_inv _ hdetDh, hDhDh, Matrix.mul_one]
  have hK2_conj : Dh * K_tilde ^ 2 * Dh⁻¹ = (blockJacobiIter S) ^ 2 := by
    calc Dh * K_tilde ^ 2 * Dh⁻¹
        = Dh * (K_tilde * K_tilde) * Dh⁻¹ := by rw [sq]
      _ = (Dh * K_tilde * Dh⁻¹) * (Dh * K_tilde * Dh⁻¹) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Dh⁻¹ Dh, Matrix.nonsing_inv_mul _ hdetDh, Matrix.one_mul]
      _ = (blockJacobiIter S) ^ 2 := by rw [hK_conj, sq]
  have hDunit : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  let J : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := stairAlternatingSign
  have hJ_unit : IsUnit J := isUnit_stairAlternatingSign
  have hJ_sq : J * J = 1 := stairAlternatingSign_mul_self
  have hJ_herm : Jᴴ = J := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_stairAlternatingSign.eq]
  have hJ_star : star J = J := by rw [Matrix.star_eq_conjTranspose, hJ_herm]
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
  have hDh_eq_sqrt : Dh = CFC.sqrt (blockDiagPart S)⁻¹ := by
    refine ((CFC.sqrt_eq_iff (blockDiagPart S)⁻¹ Dh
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
  have h2_sub_pd : (2 • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) - S_tilde).PosDef := by
    have hconj_S_tilde : star J * S_tilde * J = 2 • 1 - S_tilde := by
      calc star J * (Dh * S * Dh) * J
          = J * Dh * S * Dh * J := by rw [hJ_star]; simp only [Matrix.mul_assoc]
        _ = (Dh * J) * S * (J * Dh) := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = Dh * (J * S * J) * Dh := by simp only [Matrix.mul_assoc]
        _ = Dh * (2 • blockDiagPart S - S) * Dh := by rw [stairAlternatingSign_conj_eq hT]
        _ = 2 • (Dh * blockDiagPart S * Dh) - Dh * S * Dh := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = 2 • 1 - Dh * S * Dh := by rw [hD.invSqrt_mul_self_mul_invSqrt]
    rw [← hconj_S_tilde]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hJ_unit).mpr hS_tilde
  have h1_sub_K2 : Dh * (1 - K_tilde ^ 2) * Dh⁻¹ = symStairPrecondInv S * S := by
    calc Dh * (1 - K_tilde ^ 2) * Dh⁻¹
        = Dh * Dh⁻¹ - Dh * K_tilde ^ 2 * Dh⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one]
      _ = 1 - (blockJacobiIter S) ^ 2 := by rw [Matrix.mul_nonsing_inv _ hdetDh, hK2_conj]
      _ = symStairPrecondInv S * S := (symStairPrecondInv_mul_eq_one_sub_sq hDunit hT).symm
  refine ⟨hK_symm, hS_tilde, h2_sub_pd, h1_sub_K2, ?_, hK_conj⟩
  rw [hK2_conj, ← symStairSplit_eq_sq hDunit hT]

/-- **Positive definiteness of `\Phi_{sym}^{-1}`**: if `S` is symmetric block-tridiagonal and
positive definite, then `symStairPrecondInv S` is positive definite. -/
theorem posDef_symStairPrecondInv {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) : (symStairPrecondInv S).PosDef := by
  have hD := posDef_blockDiagPart_of_posDef hS
  have hDunit : ∀ i : Fin n, IsUnit (block S i i) := fun i ↦ (posDef_block_of_posDef hS i).isUnit
  let J : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := stairAlternatingSign
  have hJ_unit : IsUnit J := isUnit_stairAlternatingSign
  have hJ_star : star J = J := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      isSymm_stairAlternatingSign.eq]
  have hJSJ : (J * S * J).PosDef := by
    have hJSJ' : (star J * S * J).PosDef :=
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hJ_unit).mpr hS
    rwa [hJ_star] at hJSJ'
  have hDinv_star : star (blockDiagPart S)⁻¹ = (blockDiagPart S)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hD.inv.isHermitian.isSymm.eq]
  rw [symStairPrecondInv_eq_conj hDunit hT]
  have heq : (blockDiagPart S)⁻¹ * J * S * J * (blockDiagPart S)⁻¹ =
      star (blockDiagPart S)⁻¹ * (J * S * J) * (blockDiagPart S)⁻¹ := by
    rw [hDinv_star]; simp only [Matrix.mul_assoc]
  rw [heq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hD.inv.isUnit).mpr hJSJ

/-- **PCG preconditioned symmetric form `S^{1/2} \Phi_{sym}^{-1} S^{1/2}`**: if `S` is symmetric
block-tridiagonal and positive definite, then `S^{1/2} \Phi_{sym}^{-1} S^{1/2}` is positive
definite. -/
theorem posDef_sqrt_mul_symStairPrecondInv_mul_sqrt
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S).PosDef := by
  let Sh := CFC.sqrt S
  have hSh_unit : IsUnit Sh := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hSh_herm : Sh.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hSh_star : star Sh = Sh := by rw [Matrix.star_eq_conjTranspose, hSh_herm.eq]
  have hphi := posDef_symStairPrecondInv hS hT
  have heq : Sh * symStairPrecondInv S * Sh = star Sh * symStairPrecondInv S * Sh := by
    rw [hSh_star]
  change (Sh * symStairPrecondInv S * Sh).PosDef
  rw [heq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSh_unit).mpr hphi

/-- **Positive definiteness of `I - (I - A)^2`**: if `A` and `2 • I - A` are positive definite,
then `1 - (1 - A) ^ 2` is positive definite. -/
private lemma one_sub_sq_one_sub_posDef_of_posDef_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (h2A : (2 • (1 : Matrix ι ι ℝ) - A).PosDef) :
    (1 - (1 - A) ^ 2).PosDef := by
  let Ah := CFC.sqrt A
  have hAh_unit : IsUnit Ah := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hAh_herm : Ah.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hAh_star : star Ah = Ah := by rw [Matrix.star_eq_conjTranspose, hAh_herm.eq]
  have hAh_sq : Ah * Ah = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hcomm : Ah * (2 • (1 : Matrix ι ι ℝ) - A) = (2 • (1 : Matrix ι ι ℝ) - A) * Ah := by
    have hcommA : Ah * A = A * Ah := by
      calc Ah * A = Ah * (Ah * Ah) := by rw [hAh_sq]
        _ = (Ah * Ah) * Ah := by simp only [Matrix.mul_assoc]
        _ = A * Ah := by rw [hAh_sq]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hcommA]
  have hprod : 1 - (1 - A) ^ 2 = star Ah * (2 • (1 : Matrix ι ι ℝ) - A) * Ah := by
    have h1 : 1 - (1 - A) ^ 2 = A * (2 • (1 : Matrix ι ι ℝ) - A) := by
      rw [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, two_smul]
      noncomm_ring
    rw [h1, hAh_star]
    calc A * (2 • (1 : Matrix ι ι ℝ) - A)
        = (Ah * Ah) * (2 • (1 : Matrix ι ι ℝ) - A) := by rw [hAh_sq]
      _ = Ah * (Ah * (2 • (1 : Matrix ι ι ℝ) - A)) := Matrix.mul_assoc _ _ _
      _ = Ah * ((2 • (1 : Matrix ι ι ℝ) - A) * Ah) := by rw [hcomm]
      _ = Ah * (2 • (1 : Matrix ι ι ℝ) - A) * Ah := (Matrix.mul_assoc _ _ _).symm
  rw [hprod]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hAh_unit).mpr h2A

/-- **Reality of eigenvalues of `\Phi_{sym}^{-1} S`**: for symmetric positive-definite
block-tridiagonal `S`, every complex eigenpair `(\mu, v)` of
`(\Phi_{sym}^{-1} S).map Complex.ofReal` has real eigenvalue (`\mu.im = 0`). -/
theorem isReal_of_isEigenpair_symStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℂ} {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair ((symStairPrecondInv S * S).map Complex.ofReal) μ v) :
    μ.im = 0 := by
  let Sh := CFC.sqrt S
  let M := Sh * symStairPrecondInv S * Sh
  have hSh_unit : IsUnit Sh := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have hSh_det : IsUnit Sh.det := (Matrix.isUnit_iff_isUnit_det Sh).mp hSh_unit
  have hSh_sq : Sh * Sh = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hM_pd : M.PosDef := posDef_sqrt_mul_symStairPrecondInv_mul_sqrt hS hT
  have hsim : symStairPrecondInv S * S = Sh⁻¹ * M * Sh := by
    calc symStairPrecondInv S * S
        = (Sh⁻¹ * Sh) * symStairPrecondInv S * (Sh * Sh) := by
            rw [Matrix.nonsing_inv_mul Sh hSh_det, Matrix.one_mul, hSh_sq]
      _ = Sh⁻¹ * M * Sh := by simp only [M, Matrix.mul_assoc]
  let ShC := Sh.map Complex.ofReal
  let MC := M.map Complex.ofReal
  have hShC_unit : IsUnit ShC := Matrix.isUnit_map_ofReal_iff.mpr hSh_unit
  have hShC_inv : (Sh⁻¹).map Complex.ofReal = ShC⁻¹ := (Matrix.inv_map_ofReal hSh_unit).symm
  have hsimC : (symStairPrecondInv S * S).map Complex.ofReal = ShC⁻¹ * MC * ShC := by
    rw [hsim]
    change Complex.ofRealHom.mapMatrix (Sh⁻¹ * M * Sh) = ShC⁻¹ * MC * ShC
    rw [map_mul, map_mul]
    change (Sh⁻¹).map Complex.ofReal * M.map Complex.ofReal * Sh.map Complex.ofReal = _
    rw [hShC_inv]
  let w : Fin n × Fin m → ℂ := ShC *ᵥ v
  have hw : IsEigenpair MC μ w := by
    have h' := h
    rw [hsimC] at h'
    have hconj := h'.conj_isUnit hShC_unit
    let _ := hShC_unit.invertible
    simpa [w, Matrix.mul_assoc] using hconj
  have hdot : star w ⬝ᵥ (MC *ᵥ w) = μ * star w ⬝ᵥ w := by
    rw [hw.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
    hM_pd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal w] at hdot
  have hnorm_pos : 0 < Matrix.complexNormSq w :=
    Matrix.complexNormSq_pos_iff.mpr hw.ne_zero
  have him : μ.im * Matrix.complexNormSq w = 0 := by
    have := congrArg Complex.im hdot
    simpa using this.symm
  exact (mul_eq_zero.mp him).resolve_right hnorm_pos.ne'

/-- **Splitting eigenvalues of `\Phi_{sym}^{-1} P` in `[0, 1)`**: for symmetric positive-definite
block-tridiagonal `S`, every complex eigenpair `(\lambda, v)` of
`(\Phi_{sym}^{-1} P).map Complex.ofReal` has real eigenvalue `\lambda.im = 0` with
`\lambda.re ∈ [0, 1)`. -/
theorem isReal_and_mem_Ico_of_isEigenpair_symStairSplit
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {lam : ℂ} {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair ((symStairSplit S).map Complex.ofReal) lam v) :
    lam.im = 0 ∧ lam.re ∈ Set.Ico (0 : ℝ) 1 := by
  have ⟨hK_symm, hS_tilde, h2_sub_pd, _, hK2_eq, _⟩ := blockJacobiIter_similarity_symm hS hT
  have hD := posDef_blockDiagPart_of_posDef hS
  let Dh := hD.invSqrt
  let S_tilde := Dh * S * Dh
  let K_tilde := 1 - S_tilde
  have hDh_unit : IsUnit Dh := hD.isUnit_invSqrt
  have hDhC_unit : IsUnit (Dh.map Complex.ofReal) := Matrix.isUnit_map_ofReal_iff.mpr hDh_unit
  have hDhC_inv : (Dh⁻¹).map Complex.ofReal = (Dh.map Complex.ofReal)⁻¹ :=
    (Matrix.inv_map_ofReal hDh_unit).symm
  have hK2C_sim : (symStairSplit S).map Complex.ofReal =
      Dh.map Complex.ofReal * (K_tilde ^ 2).map Complex.ofReal * (Dh.map Complex.ofReal)⁻¹ := by
    rw [← hK2_eq]
    change Complex.ofRealHom.mapMatrix (Dh * K_tilde ^ 2 * Dh⁻¹) = _
    rw [map_mul, map_mul]
    change Dh.map Complex.ofReal * (K_tilde ^ 2).map Complex.ofReal * (Dh⁻¹).map Complex.ofReal = _
    rw [hDhC_inv]
  let u : Fin n × Fin m → ℂ := (Dh.map Complex.ofReal)⁻¹ *ᵥ v
  have hu_eig : IsEigenpair ((K_tilde ^ 2).map Complex.ofReal) lam u := by
    have h' := h
    rw [hK2C_sim] at h'
    have hconj := h'.inv_conj_isUnit hDhC_unit
    let _ := hDhC_unit.invertible
    simpa [u, Matrix.mul_assoc] using hconj
  have hK2_psd : (K_tilde ^ 2).PosSemidef := by
    rw [sq]
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same Matrix.PosSemidef.one K_tilde
    have hK_herm : K_tildeᴴ = K_tilde := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK_symm.eq]
    rw [Matrix.mul_one, hK_herm] at h
    exact h
  have hK2_symm : (K_tilde ^ 2).IsSymm := hK2_psd.isHermitian.isSymm
  have hnorm_pos : 0 < Matrix.complexNormSq u :=
    Matrix.complexNormSq_pos_iff.mpr hu_eig.ne_zero
  have hdot_K2 : star u ⬝ᵥ (((K_tilde ^ 2).map Complex.ofReal) *ᵥ u) = lam * star u ⬝ᵥ u := by
    rw [hu_eig.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
    hK2_symm.star_dotProduct_map_ofReal_mulVec_eq_ofReal u] at hdot_K2
  have him : lam.im = 0 := by
    have := congrArg Complex.im hdot_K2
    have him0 : lam.im * Matrix.complexNormSq u = 0 := by simpa using this.symm
    exact (mul_eq_zero.mp him0).resolve_right hnorm_pos.ne'
  have hre_eq : lam.re * Matrix.complexNormSq u = Matrix.complexQuadForm (K_tilde ^ 2) u := by
    have := congrArg Complex.re hdot_K2
    simpa using this.symm
  have hre_ge : 0 ≤ lam.re := by
    have hnn : 0 ≤ Matrix.complexQuadForm (K_tilde ^ 2) u := hK2_psd.complexQuadForm_nonneg u
    rw [← hre_eq] at hnn
    exact (mul_nonneg_iff_of_pos_right hnorm_pos).mp hnn
  have hre_lt : lam.re < 1 := by
    have h1_sub_K2_pd : (1 - K_tilde ^ 2).PosDef :=
      one_sub_sq_one_sub_posDef_of_posDef_sub hS_tilde h2_sub_pd
    have hpos : 0 < Matrix.complexQuadForm (1 - K_tilde ^ 2) u :=
      h1_sub_K2_pd.complexQuadForm_pos hu_eig.ne_zero
    have hquad_sub : Matrix.complexQuadForm (1 - K_tilde ^ 2) u =
        Matrix.complexNormSq u - Matrix.complexQuadForm (K_tilde ^ 2) u := by
      rw [Matrix.complexQuadForm_def]
      have hmap : (1 - K_tilde ^ 2).map Complex.ofReal = 1 - (K_tilde ^ 2).map Complex.ofReal := by
        change Complex.ofRealHom.mapMatrix (1 - K_tilde ^ 2) = 1 - Complex.ofRealHom.mapMatrix _
        rw [map_sub, map_one]
      rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
        hK2_symm.star_dotProduct_map_ofReal_mulVec_eq_ofReal u]
      simp [Matrix.complexQuadForm_def]
    rw [hquad_sub, ← hre_eq] at hpos
    nlinarith
  exact ⟨him, hre_ge, hre_lt⟩

/-- **Spectral radius bound for `\Phi_{sym}^{-1} P`**: for symmetric positive-definite
block-tridiagonal `S`, `spectralRadius ℂ ((symStairSplit S).map Complex.ofReal) < 1`. -/
theorem spectralRadius_symStairSplit_lt_one
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    spectralRadius ℂ ((symStairSplit S).map Complex.ofReal) < 1 := by
  refine (Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one).mpr
    fun μ v hv hmul ↦ ?_
  have ⟨him, hge, hlt⟩ := isReal_and_mem_Ico_of_isEigenpair_symStairSplit hS hT ⟨hv, hmul⟩
  have hnorm : ‖μ‖ = μ.re := by
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hge]
  linarith

/-- **Neumann-series convergence of the symmetric stair splitting**: for symmetric
positive-definite block-tridiagonal `S`, the symmetric stair splitting converges in Neumann
series to `S⁻¹`. -/
theorem tendsto_symStair_neumann_sum
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    Tendsto (fun k : ℕ ↦
        (∑ j ∈ Finset.range k, (symStairSplit S) ^ j) * symStairPrecondInv S)
      atTop (nhds S⁻¹) := by
  have hP := posDef_symStairPrecondInv hS hT
  have hPunit : IsUnit (symStairPrecondInv S) := hP.isUnit
  have hdetP : IsUnit (symStairPrecondInv S).det := (Matrix.isUnit_iff_isUnit_det _).mp hPunit
  let Φ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := (symStairPrecondInv S)⁻¹
  let P : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := Φ - S
  have hsplit : S.IsMatrixSplitting Φ P :=
    Matrix.isMatrixSplitting_iff.mpr ⟨Matrix.isUnit_nonsing_inv_iff.mpr hPunit,
      (sub_sub_cancel Φ S).symm⟩
  have hinvPhi : Φ⁻¹ = symStairPrecondInv S :=
    Matrix.nonsing_inv_nonsing_inv _ hdetP
  have hiter : Matrix.splittingIterMatrix Φ P = symStairSplit S := by
    rw [Matrix.splittingIterMatrix_def, hinvPhi]
    change symStairPrecondInv S * (Φ - S) = symStairSplit S
    rw [Matrix.mul_sub, show symStairPrecondInv S * Φ = 1 from
      Matrix.mul_nonsing_inv _ hdetP, symStairSplit_def]
  have hrho : spectralRadius ℂ ((Matrix.splittingIterMatrix Φ P).map Complex.ofReal) < 1 := by
    rw [hiter]
    exact spectralRadius_symStairSplit_lt_one hS hT
  have ht := (tendsto_neumann_sum_of_spectralRadius_lt_one hsplit hrho).2
  rwa [hiter, hinvPhi] at ht

/-- **Complex eigenvalues of `\Phi_{sym}^{-1} S` lie in `(0, 1]`**: for symmetric
positive-definite block-tridiagonal `S`, every complex eigenpair `(\mu, v)` of
`(\Phi_{sym}^{-1} S).map Complex.ofReal` has real eigenvalue `\mu.im = 0` with
`\mu.re ∈ (0, 1]`. -/
theorem isReal_and_mem_Ioc_of_isEigenpair_symStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℂ} {v : Fin n × Fin m → ℂ}
    (h : IsEigenpair ((symStairPrecondInv S * S).map Complex.ofReal) μ v) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : IsEigenpair ((symStairSplit S).map Complex.ofReal) (1 - μ) v := by
    have hmap : (symStairSplit S).map Complex.ofReal =
        1 - (symStairPrecondInv S * S).map Complex.ofReal := by
      rw [symStairSplit_def]
      change Complex.ofRealHom.mapMatrix (1 - symStairPrecondInv S * S) = 1 - _
      rw [map_sub, map_one]
      rfl
    rw [hmap]
    exact h.one_sub
  have ⟨him, hge, hlt⟩ := isReal_and_mem_Ico_of_isEigenpair_symStairSplit hS hT h1
  have him_mu : μ.im = 0 := by
    have hsub : (1 - μ).im = -μ.im := by simp
    linarith
  have hre_mu : (1 - μ).re = 1 - μ.re := by simp
  rw [hre_mu] at hge hlt
  exact ⟨him_mu, by linarith, by linarith⟩

/-- **Real eigenvalues of `\Phi_{sym}^{-1} S` lie in `(0, 1]`**: for symmetric positive-definite
block-tridiagonal `S`, every real eigenpair `(\mu, v)` of `\Phi_{sym}^{-1} S` satisfies
`\mu ∈ (0, 1]`. -/
theorem mem_Ioc_of_real_isEigenpair_symStairPrecondInv_mul
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S)
    {μ : ℝ} {v : Fin n × Fin m → ℝ}
    (h : IsEigenpair (symStairPrecondInv S * S) μ v) :
    μ ∈ Set.Ioc (0 : ℝ) 1 := by
  let vC : Fin n × Fin m → ℂ := Complex.ofReal ∘ v
  have hvC : vC ≠ 0 := fun h0 ↦ h.ne_zero (funext fun p ↦
    Complex.ofReal_injective (congrFun h0 p))
  have hC : IsEigenpair ((symStairPrecondInv S * S).map Complex.ofReal) (μ : ℂ) vC := by
    refine ⟨hvC, ?_⟩
    ext p
    have hmul := (Complex.ofRealHom.map_mulVec (symStairPrecondInv S * S) v p).symm
    change ((symStairPrecondInv S * S).map ⇑Complex.ofRealHom *ᵥ
      (⇑Complex.ofRealHom ∘ v)) p = ((μ : ℂ) • vC) p
    rw [hmul, h.mulVec_eq]
    simp [vC, Complex.ofRealHom_eq_coe]
  simpa using (isReal_and_mem_Ioc_of_isEigenpair_symStairPrecondInv_mul hS hT hC).2

/-- **PCG admissibility bundle for `\Phi_{sym}^{-1}`**: for symmetric positive-definite
block-tridiagonal `S`, `\Phi_{sym}^{-1}` is positive definite, `S^{1/2} \Phi_{sym}^{-1} S^{1/2}`
is positive definite, and `0 < v ⬝ᵥ ((S * \Phi_{sym}^{-1} * S) *ᵥ v)` for every `v ≠ 0`. -/
theorem symStairPrecondInv_pcg_admissible
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : S.PosDef) (hT : IsBlockTridiagonal S) :
    (symStairPrecondInv S).PosDef ∧
      (CFC.sqrt S * symStairPrecondInv S * CFC.sqrt S).PosDef ∧
      ∀ v : Fin n × Fin m → ℝ, v ≠ 0 →
        0 < v ⬝ᵥ ((S * symStairPrecondInv S * S) *ᵥ v) := by
  have hphi := posDef_symStairPrecondInv hS hT
  refine ⟨hphi, posDef_sqrt_mul_symStairPrecondInv_mul_sqrt hS hT, fun v hv ↦ ?_⟩
  have hS_star : star S = S := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS.isHermitian.isSymm.eq]
  have hpd : (S * symStairPrecondInv S * S).PosDef := by
    have heq : S * symStairPrecondInv S * S = star S * symStairPrecondInv S * S := by rw [hS_star]
    rw [heq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hS.isUnit).mpr hphi
  simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv

end Theorem43

end Papers.arxiv_2309_06427
