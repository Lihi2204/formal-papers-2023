module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Generalized Information Bottleneck for Gaussian Variables", arXiv:2303.17762 (v1),
   https://arxiv.org/abs/2303.17762v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17762.Defs
public import Papers.arxiv_2303_17762.GaussianInformation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Linear Gaussian Encoder Rényi Information and Left Eigenbasis

First half of Section 4 of Ngampruetikorn and Schwab (`arXiv:2303.17762v1`): Sylvester's
determinant identity `det_one_add_mul_comm`, closed-form linear Gaussian encoder Rényi
$q$-information `gaussianEncoderRenyiTX` / `gaussianEncoderRenyiTY` (`gaussianEncoderRenyiTX_eq`,
`gaussianEncoderRenyiTY_eq`), noise whitening (`det_add_mul_transpose_div_det_eq`,
`whitening_det_outputCov`, `whitening_det_condCov`, `normRegMatrix_encoderTXCov_eq`,
`normRegMatrix_encoderTYCov_eq`), measure-level channel identities
(`toRealRenyiInfo_encoderTX_eq`, `toRealRenyiInfo_encoderTY_eq`,
`renyiIBLoss_gaussianEncoder_eq`), simultaneous left eigenbasis
`exists_leftEigenbasis_normRegMatrix`, and mixing-coordinate transforms
(`gaussianEncoderRenyiTX_eq_eigenbasis`, `gaussianEncoderRenyiTY_eq_eigenbasis`).

## Source correspondence

* `main.tex` (Section 4):
  Eqs. `\label{eq:q_IB_loss}`–`\label{eq:I_q_ty_w}` and lines 217–303.

## Formalization Notes

None.
-/

public section

open Matrix Real Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_17762

section LinearEncoderAlgebra

/-- **Sylvester's determinant identity**: $\det(I + AB) = \det(I + BA)$ over a commutative ring. -/
theorem det_one_add_mul_comm {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix m n R) (B : Matrix n m R) :
    (1 + A * B).det = (1 + B * A).det := by
  have h1 := Matrix.det_fromBlocks_one₁₁ (-A) B (1 : Matrix n n R)
  have h2 := Matrix.det_fromBlocks_one₂₂ (1 : Matrix m m R) (-A) B
  rw [Matrix.mul_neg, sub_neg_eq_add] at h1; rw [Matrix.neg_mul, sub_neg_eq_add] at h2
  exact h2.symm.trans h1

/-- Closed-form linear Gaussian encoder Rényi $q$-information $I_q(T; X)$. -/
noncomputable def gaussianEncoderRenyiTX {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) *
    Real.log (((encoderOutputCov A SX).det ^ q) / (1 + (1 - qbar ^ 2) • (A * SX * Aᵀ)).det)

/-- Definitional unfolding of `gaussianEncoderRenyiTX`. -/
theorem gaussianEncoderRenyiTX_def {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) :
    gaussianEncoderRenyiTX q A SX = let qbar := 1 - q
      (-1 / (2 * qbar)) * Real.log (((encoderOutputCov A SX).det ^ q) /
        (1 + (1 - qbar ^ 2) • (A * SX * Aᵀ)).det) := by rfl

/-- Closed-form linear Gaussian encoder Rényi $q$-information $I_q(T; Y)$. -/
noncomputable def gaussianEncoderRenyiTY {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) * Real.log ((((encoderCondCov A (condCov S)).det ^ qbar) *
      ((encoderOutputCov A S.toBlocks₁₁).det ^ q)) /
    (1 + A * (1 - qbar ^ 2 • (1 - normRegMatrix S)) * S.toBlocks₁₁ * Aᵀ).det)

/-- Definitional unfolding of `gaussianEncoderRenyiTY`. -/
theorem gaussianEncoderRenyiTY_def {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    gaussianEncoderRenyiTY q A S =
      let qbar := 1 - q; let SX := S.toBlocks₁₁; let SX_given_Y := condCov S
      (-1 / (2 * qbar)) * Real.log ((((encoderCondCov A SX_given_Y).det ^ qbar) *
          ((encoderOutputCov A SX).det ^ q)) /
        (1 + A * (1 - qbar ^ 2 • (1 - normRegMatrix S)) * SX * Aᵀ).det) := by rfl

private lemma rpow_one_sub_inv_eq {d q : ℝ} (hd : 0 < d) : (d⁻¹) ^ (1 - q) = (d ^ q) / d := by
  rw [Real.inv_rpow hd.le, Real.rpow_sub hd, Real.rpow_one, inv_div]

/-- Algebraic equivalence between `gaussianEncoderRenyiTX` and the normalized
conditional-covariance determinant formula with $\Sigma_{T|X} = I$. -/
theorem gaussianEncoderRenyiTX_eq {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) :
    let qbar := 1 - q
    gaussianEncoderRenyiTX q A SX = (-1 / (2 * qbar)) *
      Real.log ((((encoderOutputCov A SX)⁻¹).det ^ qbar) /
        (1 - qbar ^ 2 • (1 - (encoderOutputCov A SX)⁻¹)).det) := by
  dsimp only; rw [gaussianEncoderRenyiTX_def]; set covT := encoderOutputCov A SX
  have hd : 0 < covT.det := (posDef_encoderOutputCov A hX.posSemidef).det_pos
  have hinv : covT⁻¹ * covT = 1 := Matrix.nonsing_inv_mul covT (isUnit_iff_ne_zero.mpr hd.ne')
  have hmat : covT⁻¹ * (1 + (1 - (1 - q) ^ 2) • (A * SX * Aᵀ)) =
      1 - (1 - q) ^ 2 • (1 - covT⁻¹) := by
    rw [show A * SX * Aᵀ = covT - 1 by simp [covT, encoderOutputCov_def],
      show 1 + (1 - (1 - q) ^ 2) • (covT - 1) = covT - (1 - q) ^ 2 • (covT - 1) by
        rw [sub_smul, one_smul]; abel,
      Matrix.mul_sub, hinv, Matrix.mul_smul, Matrix.mul_sub, hinv, Matrix.mul_one]
  have hdet : (1 - (1 - q) ^ 2 • (1 - covT⁻¹)).det =
      covT.det⁻¹ * (1 + (1 - (1 - q) ^ 2) • (A * SX * Aᵀ)).det := by
    rw [← hmat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  dsimp only; change (-1 / (2 * (1 - q))) *
      Real.log ((covT.det ^ q) / (1 + (1 - (1 - q) ^ 2) • (A * SX * Aᵀ)).det) = _
  congr 2; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, rpow_one_sub_inv_eq hd, hdet]
  field_simp [hd.ne']

/-- Algebraic equivalence between `gaussianEncoderRenyiTY` and the normalized
conditional-covariance determinant formula in terms of $\Sigma_{T|Y} \Sigma_T^{-1}$. -/
theorem gaussianEncoderRenyiTY_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) (A : Matrix ιT ιX ℝ) {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    let qbar := 1 - q; let SX := S.toBlocks₁₁; let SX_given_Y := condCov S
    gaussianEncoderRenyiTY q A S = (-1 / (2 * qbar)) *
      Real.log ((((encoderCondCov A SX_given_Y * (encoderOutputCov A SX)⁻¹).det) ^ qbar) /
        (1 - qbar ^ 2 • (1 - encoderCondCov A SX_given_Y * (encoderOutputCov A SX)⁻¹)).det) := by
  dsimp only; rw [gaussianEncoderRenyiTY_def]
  set SX := S.toBlocks₁₁; set SX_given_Y := condCov S
  set covT := encoderOutputCov A SX; set covTY := encoderCondCov A SX_given_Y
  have hX := posDef_toBlocks₁₁ hS; have hdT := (posDef_encoderOutputCov A hX.posSemidef).det_pos
  have hdTY : 0 < covTY.det := (posDef_encoderCondCov A (posDef_condCov hS).posSemidef).det_pos
  have hinvX : SX⁻¹ * SX = 1 := Matrix.nonsing_inv_mul SX (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  have hinvT : covT⁻¹ * covT = 1 := Matrix.nonsing_inv_mul covT (isUnit_iff_ne_zero.mpr hdT.ne')
  have hreg : (1 - normRegMatrix S) * SX = SX - SX_given_Y := by
    rw [Matrix.sub_mul, Matrix.one_mul, normRegMatrix_def, Matrix.mul_assoc, hinvX, Matrix.mul_one]
  have hmat₁ : 1 + A * (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) * SX * Aᵀ =
      covT - (1 - q) ^ 2 • (covT - covTY) := by
    rw [Matrix.mul_assoc A _ SX, show (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) * SX =
        SX - (1 - q) ^ 2 • (SX - SX_given_Y) by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hreg],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, show A * SX * Aᵀ = covT - 1 by simp [covT, encoderOutputCov_def],
      show A * SX_given_Y * Aᵀ = covTY - 1 by simp [covTY, encoderCondCov_def]]; abel_nf
  have hdet_den : (1 - (1 - q) ^ 2 • (1 - covTY * covT⁻¹)).det * covT.det =
      (1 + A * (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) * SX * Aᵀ).det := by
    rw [← Matrix.det_mul, show (1 - (1 - q) ^ 2 • (1 - covTY * covT⁻¹)) * covT =
      covT - (1 - q) ^ 2 • (covT - covTY) by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hinvT, Matrix.mul_one], ← hmat₁]
  have hdet_num : ((covTY * covT⁻¹).det) ^ (1 - q) =
      (covTY.det ^ (1 - q) * covT.det ^ q) / covT.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Real.mul_rpow hdTY.le (inv_nonneg.mpr hdT.le), rpow_one_sub_inv_eq hdT, mul_div_assoc]
  dsimp only; change (-1 / (2 * (1 - q))) * Real.log ((covTY.det ^ (1 - q) * covT.det ^ q) /
      (1 + A * (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) * SX * Aᵀ).det) = _
  congr 2; rw [hdet_num, ← hdet_den]; field_simp [hdT.ne']

/-- **Whitening determinant identity**: for positive-definite noise covariance $\Sigma_\xi$,
$\det(\Sigma_\xi + A M A^\top) / \det(\Sigma_\xi) =
\det(I + (\Sigma_\xi^{-1/2} A) M (\Sigma_\xi^{-1/2} A)^\top)$. -/
theorem det_add_mul_transpose_div_det_eq {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) (A : Matrix ιT ιX ℝ) (M : Matrix ιX ιX ℝ) :
    (Sξ + A * M * Aᵀ).det / Sξ.det = (encoderOutputCov ((CFC.sqrt Sξ)⁻¹ * A) M).det := by
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hRT_inv : Rξ⁻¹ᵀ * Rξᵀ = 1 := by rw [← Matrix.transpose_mul, hR_inv, Matrix.transpose_one]
  have hconj : Rξ * encoderOutputCov (Rξ⁻¹ * A) M * Rξᵀ = Sξ + A * M * Aᵀ := by
    rw [encoderOutputCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR]; congr 1
    calc Rξ * (Rξ⁻¹ * A * M * (Rξ⁻¹ * A)ᵀ) * Rξᵀ
        = (Rξ * Rξ⁻¹) * A * M * Aᵀ * (Rξ⁻¹ᵀ * Rξᵀ) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A * M * Aᵀ := by rw [hR_inv, hRT_inv, Matrix.one_mul, Matrix.mul_one]
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm _ Rξᵀ.det,
    ← mul_assoc, ← Matrix.det_mul, hRR, mul_div_cancel_left₀ _ hξ.det_pos.ne']

/-- Whitening invariance of the encoder output covariance determinant ratio. -/
theorem whitening_det_outputCov {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) :
    (Sξ + A * SX * Aᵀ).det / Sξ.det = (encoderOutputCov ((CFC.sqrt Sξ)⁻¹ * A) SX).det :=
  det_add_mul_transpose_div_det_eq hξ A SX

/-- Whitening invariance of the conditional encoder covariance determinant ratio. -/
theorem whitening_det_condCov {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) (A : Matrix ιT ιX ℝ) (SX_given_Y : Matrix ιX ιX ℝ) :
    (Sξ + A * SX_given_Y * Aᵀ).det / Sξ.det =
      (encoderCondCov ((CFC.sqrt Sξ)⁻¹ * A) SX_given_Y).det := by
  simpa [encoderOutputCov_def, encoderCondCov_def] using
    det_add_mul_transpose_div_det_eq hξ A SX_given_Y

private lemma conj_sqrt_mul_transpose_sqrt {ιX ιT : Type*}
    [Fintype ιX] [Fintype ιT] [DecidableEq ιT]
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) (A : Matrix ιT ιX ℝ) (M : Matrix ιX ιX ℝ) :
    let Rξ := CFC.sqrt Sξ
    Rξ * encoderOutputCov (Rξ⁻¹ * A) M * Rξᵀ = Sξ + A * M * Aᵀ := by
  dsimp only
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hRT_inv : Rξ⁻¹ᵀ * Rξᵀ = 1 := by rw [← Matrix.transpose_mul, hR_inv, Matrix.transpose_one]
  rw [encoderOutputCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR]; congr 1
  calc Rξ * (Rξ⁻¹ * A * M * (Rξ⁻¹ * A)ᵀ) * Rξᵀ
      = (Rξ * Rξ⁻¹) * A * M * Aᵀ * (Rξ⁻¹ᵀ * Rξᵀ) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A * M * Aᵀ := by rw [hR_inv, hRT_inv, Matrix.one_mul, Matrix.mul_one]

private lemma inv_conj_sqrt {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) {C : Matrix ιT ιT ℝ} (hC : C.PosDef) :
    let Rξ := CFC.sqrt Sξ
    (Rξ * C * Rξᵀ)⁻¹ = Rξ⁻¹ᵀ * C⁻¹ * Rξ⁻¹ := by
  dsimp only
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_R : Rξ⁻¹ * Rξ = 1 := Matrix.nonsing_inv_mul Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_RT : Rξᵀ * Rξ⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_R, Matrix.transpose_one]
  have hC_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  refine Matrix.inv_eq_right_inv ?_
  calc (Rξ * C * Rξᵀ) * (Rξ⁻¹ᵀ * C⁻¹ * Rξ⁻¹)
      = Rξ * (C * ((Rξᵀ * Rξ⁻¹ᵀ) * C⁻¹)) * Rξ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Rξ * 1 * Rξ⁻¹ := by rw [hinv_RT, Matrix.one_mul, hC_inv]
    _ = 1 := by rw [Matrix.mul_one, hR_inv]

/-- Whitening similarity identity for `normRegMatrix (encoderTXCov A Sξ SX)`. -/
theorem normRegMatrix_encoderTXCov_eq {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) :
    let Rξ := CFC.sqrt Sξ
    normRegMatrix (encoderTXCov A Sξ SX) =
      Rξ * (encoderOutputCov (Rξ⁻¹ * A) SX)⁻¹ * Rξ⁻¹ := by
  dsimp only
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hinv_R : Rξ⁻¹ * Rξ = 1 := Matrix.nonsing_inv_mul Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_RT : Rξᵀ * Rξ⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_R, Matrix.transpose_one]
  have hcov : (encoderTXCov A Sξ SX).toBlocks₁₁ =
      Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξᵀ := by
    rw [encoderTXCov_def, Matrix.toBlocks_fromBlocks₁₁]
    exact (conj_sqrt_mul_transpose_sqrt hξ A SX).symm
  have hcov_pd : (encoderOutputCov (Rξ⁻¹ * A) SX).PosDef :=
    posDef_encoderOutputCov (Rξ⁻¹ * A) hX.posSemidef
  rw [normRegMatrix_def, condCov_encoderTXCov A Sξ hX, hcov, inv_conj_sqrt hξ hcov_pd]
  calc Sξ * (Rξ⁻¹ᵀ * (encoderOutputCov (Rξ⁻¹ * A) SX)⁻¹ * Rξ⁻¹)
      = (Rξ * Rξᵀ) * (Rξ⁻¹ᵀ * (encoderOutputCov (Rξ⁻¹ * A) SX)⁻¹ * Rξ⁻¹) := by rw [hRR]
    _ = Rξ * ((Rξᵀ * Rξ⁻¹ᵀ) * (encoderOutputCov (Rξ⁻¹ * A) SX)⁻¹) * Rξ⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Rξ * (encoderOutputCov (Rξ⁻¹ * A) SX)⁻¹ * Rξ⁻¹ := by rw [hinv_RT, Matrix.one_mul]

/-- Whitening similarity identity for `normRegMatrix (encoderTYCov A Sξ S)`. -/
theorem normRegMatrix_encoderTYCov_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    let Rξ := CFC.sqrt Sξ
    normRegMatrix (encoderTYCov A Sξ S) =
      Rξ * (encoderCondCov (Rξ⁻¹ * A) (condCov S) *
        (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁)⁻¹) * Rξ⁻¹ := by
  dsimp only
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hinv_R : Rξ⁻¹ * Rξ = 1 := Matrix.nonsing_inv_mul Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_RT : Rξᵀ * Rξ⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_R, Matrix.transpose_one]
  have hcovT : (encoderTYCov A Sξ S).toBlocks₁₁ =
      Rξ * encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ * Rξᵀ := by
    rw [encoderTYCov_def, Matrix.toBlocks_fromBlocks₁₁]
    exact (conj_sqrt_mul_transpose_sqrt hξ A S.toBlocks₁₁).symm
  have hcovTY : condCov (encoderTYCov A Sξ S) =
      Rξ * encoderCondCov (Rξ⁻¹ * A) (condCov S) * Rξᵀ := by
    rw [condCov_encoderTYCov, encoderCondCov_def, ← encoderOutputCov_def,
      conj_sqrt_mul_transpose_sqrt hξ A (condCov S)]
  have hcovT_pd : (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁).PosDef :=
    posDef_encoderOutputCov (Rξ⁻¹ * A) (posDef_toBlocks₁₁ hS).posSemidef
  rw [normRegMatrix_def, hcovTY, hcovT, inv_conj_sqrt hξ hcovT_pd]
  calc (Rξ * encoderCondCov (Rξ⁻¹ * A) (condCov S) * Rξᵀ) *
          (Rξ⁻¹ᵀ * (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁)⁻¹ * Rξ⁻¹)
      = Rξ * (encoderCondCov (Rξ⁻¹ * A) (condCov S) *
          ((Rξᵀ * Rξ⁻¹ᵀ) * (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁)⁻¹)) * Rξ⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Rξ * (encoderCondCov (Rξ⁻¹ * A) (condCov S) *
          (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁)⁻¹) * Rξ⁻¹ := by
        rw [hinv_RT, Matrix.one_mul]

private lemma det_conj_eq {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Rξ : Matrix ιT ιT ℝ} (hR : Rξ * Rξ⁻¹ = 1) (K : Matrix ιT ιT ℝ) :
    (Rξ * K * Rξ⁻¹).det = K.det := by
  have hdet1 : (Rξ * Rξ⁻¹).det = 1 := by rw [hR, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm K.det, ← mul_assoc,
    ← Matrix.det_mul, hdet1, one_mul]

private lemma det_one_sub_qbar_conj_eq {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Rξ : Matrix ιT ιT ℝ} (hR : Rξ * Rξ⁻¹ = 1) (qbar : ℝ) (K : Matrix ιT ιT ℝ) :
    (1 - qbar ^ 2 • (1 - Rξ * K * Rξ⁻¹)).det = (1 - qbar ^ 2 • (1 - K)).det := by
  have hconj : 1 - qbar ^ 2 • (1 - Rξ * K * Rξ⁻¹) =
      Rξ * (1 - qbar ^ 2 • (1 - K)) * Rξ⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]
  rw [hconj, det_conj_eq hR]

/-- **Measure-level Gaussian channel Rényi $q$-information $I_q(T; X)$**: for linear Gaussian
channel $T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ ($\Sigma_\xi \succ 0$) and
$X \sim \mathcal{N}(\mu_X, \Sigma_X)$ ($\Sigma_X \succ 0$), the measure-theoretic Rényi
$q$-information of `jointGaussianMeasure μ_TX (encoderTXCov A Sξ SX)` equals the closed-form
whitened formula `gaussianEncoderRenyiTX q ((CFC.sqrt Sξ)⁻¹ * A) SX` for
$q \in (0, 1) \cup (1, 2]$. -/
theorem toRealRenyiInfo_encoderTX_eq {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    (μ_TX : EuclideanSpace ℝ (ιT ⊕ ιX))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 2) :
    toRealRenyiInfo q (jointGaussianMeasure μ_TX (encoderTXCov A Sξ SX)) =
      gaussianEncoderRenyiTX q ((CFC.sqrt Sξ)⁻¹ * A) SX := by
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  rw [toRealRenyiInfo_gaussian μ_TX (posDef_encoderTXCov A hξ hX) hq,
    gaussianEncoderRenyiTX_eq q (Rξ⁻¹ * A) hX,
    normRegMatrix_encoderTXCov_eq A hξ hX, det_conj_eq hR_inv,
    det_one_sub_qbar_conj_eq hR_inv]

/-- **Measure-level Gaussian channel Rényi $q$-information $I_q(T; Y)$**: for linear Gaussian
channel $T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ ($\Sigma_\xi \succ 0$) and
$(X, Y) \sim \mathcal{N}(\mu, \Sigma)$ ($\Sigma \succ 0$), the measure-theoretic Rényi
$q$-information of `jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)` equals the closed-form
whitened formula `gaussianEncoderRenyiTY q ((CFC.sqrt Sξ)⁻¹ * A) S` for
$q \in (0, 1) \cup (1, 2]$. -/
theorem toRealRenyiInfo_encoderTY_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (μ_TY : EuclideanSpace ℝ (ιT ⊕ ιY))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 2) :
    toRealRenyiInfo q (jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)) =
      gaussianEncoderRenyiTY q ((CFC.sqrt Sξ)⁻¹ * A) S := by
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  rw [toRealRenyiInfo_gaussian μ_TY (posDef_encoderTYCov A hξ hS) hq,
    gaussianEncoderRenyiTY_eq q (Rξ⁻¹ * A) hS,
    normRegMatrix_encoderTYCov_eq A hξ hS, det_conj_eq hR_inv,
    det_one_sub_qbar_conj_eq hR_inv]

/-- **Measure-level Rényi IB Lagrangian on linear Gaussian channels**: for
$q \in (0, 1) \cup (1, 2]$, `renyiIBLoss (ENNReal.ofReal q) beta` evaluated on the joint Gaussian
laws of $(T, X)$ and $(T, Y)$ equals
`gaussianEncoderRenyiTX q B S.toBlocks₁₁ - beta * gaussianEncoderRenyiTY q B S` with whitened
encoder $B = \Sigma_\xi^{-1/2} A$. -/
theorem renyiIBLoss_gaussianEncoder_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (μ_TX : EuclideanSpace ℝ (ιT ⊕ ιX)) (μ_TY : EuclideanSpace ℝ (ιT ⊕ ιY))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 2) (beta : ℝ) :
    renyiIBLoss (ENNReal.ofReal q) beta
        (jointGaussianMeasure μ_TX (encoderTXCov A Sξ S.toBlocks₁₁))
        (jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)) =
      gaussianEncoderRenyiTX q ((CFC.sqrt Sξ)⁻¹ * A) S.toBlocks₁₁ -
        beta * gaussianEncoderRenyiTY q ((CFC.sqrt Sξ)⁻¹ * A) S := by
  rw [renyiIBLoss_def, ← toRealRenyiInfo_def, ← toRealRenyiInfo_def,
    toRealRenyiInfo_encoderTX_eq μ_TX A hξ (posDef_toBlocks₁₁ hS) hq,
    toRealRenyiInfo_encoderTY_eq μ_TY A hξ hS hq]

end LinearEncoderAlgebra

section LeftEigenbasis

private lemma vecMul_injective_of_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A * B = 1) : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* A) := by
  intro x y h0; dsimp only at h0
  calc x = (x ᵥ* A) ᵥ* B := by rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
    _ = (y ᵥ* A) ᵥ* B := by rw [h0]
    _ = y := by rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]

/-- **Existence of simultaneous left eigenbasis** $V, \Lambda, R$: for positive-definite joint
covariance $\Sigma$, there exist invertible $V$, eigenvalues $\lambda_i \in (0, 1]$, and positive
diagonal scales $r_i > 0$ with $V \Sigma_{X|Y} \Sigma_X^{-1} = \Lambda V$ and
$V \Sigma_X V^\top = R$. -/
theorem exists_leftEigenbasis_normRegMatrix {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    ∃ (V : Matrix ιX ιX ℝ) (lam r : ιX → ℝ), IsUnit V.det ∧
      V * normRegMatrix S = Matrix.diagonal lam * V ∧
      V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r ∧
      (∀ i, 0 < r i) ∧ (∀ i, lam i ∈ Set.Ioc 0 1) := by
  set SX := S.toBlocks₁₁; set SX_given_Y := condCov S
  have hX : SX.PosDef := posDef_toBlocks₁₁ hS
  have hXY : SX_given_Y.PosDef := posDef_condCov hS; have hY := posDef_toBlocks₂₂ hS
  set C := CFC.sqrt SX; have hCC : C * Cᵀ = SX := hX.posSemidef.sqrt_mul_transpose_sqrt
  have hdetC : C.det ≠ 0 := fun h0 ↦
    hX.det_pos.ne' (by rw [← hCC, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hinv_C : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hdetC)
  have hCT_inv : Cᵀ * C⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_C, Matrix.transpose_one]
  set M := C⁻¹ * SX_given_Y * C⁻¹ᵀ
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, show Mᵀ = (C⁻¹ᵀ)ᵀ *
        SX_given_Yᵀ * C⁻¹ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc],
      Matrix.transpose_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hXY.isHermitian.eq]
  set U : Matrix ιX ιX ℝ := (hM_herm.eigenvectorUnitary : Matrix ιX ιX ℝ)
  set lam : ιX → ℝ := hM_herm.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hspec : Uᵀ * M * U = Matrix.diagonal lam := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hUM : Uᵀ * M = Matrix.diagonal lam * Uᵀ := by
    rw [← hspec, Matrix.mul_assoc _ U, hUUT, Matrix.mul_one]
  refine ⟨Uᵀ * C⁻¹, lam, fun _ ↦ 1, ?_, ?_, ?_, fun _ ↦ zero_lt_one, ?_⟩
  · have hdetU : U.det ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by
      rw [← Matrix.det_one (n := ιX), ← hUTU, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdetU (inv_ne_zero hdetC))
  · calc (Uᵀ * C⁻¹) * normRegMatrix S = Uᵀ * (C⁻¹ * SX_given_Y * C⁻¹ᵀ) * C⁻¹ := by
          rw [normRegMatrix_def]; change (Uᵀ * C⁻¹) * (SX_given_Y * SX⁻¹) = _
          rw [show SX⁻¹ = C⁻¹ᵀ * C⁻¹ by rw [← hCC, Matrix.mul_inv_rev,
            Matrix.transpose_nonsing_inv]]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * (Uᵀ * C⁻¹) := by rw [hUM, Matrix.mul_assoc]
  · calc (Uᵀ * C⁻¹) * S.toBlocks₁₁ * (Uᵀ * C⁻¹)ᵀ = Uᵀ * (C⁻¹ * C) * (Cᵀ * C⁻¹ᵀ) * U := by
          change (Uᵀ * C⁻¹) * SX * (Uᵀ * C⁻¹)ᵀ = _
          rw [← hCC, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
          rw [hinv_C, hCT_inv, Matrix.mul_one, Matrix.mul_one, hUTU, Matrix.diagonal_one]
  · intro i
    have hM_pos : M.PosDef := by
      simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hXY.mul_mul_conjTranspose_same (vecMul_injective_of_right_inv hinv_C)
    have hdiag_pos : (Matrix.diagonal lam).PosDef := by
      rw [← hspec]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM_pos.mul_mul_conjTranspose_same (vecMul_injective_of_right_inv hUTU)
    have hdiff_psd : (SX - SX_given_Y).PosSemidef := by
      have hblk : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
        ext a b; exact (hS.isHermitian.apply (Sum.inr a) (Sum.inl b)).symm
      rw [show SX - SX_given_Y = S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₁₂ᵀ by
        dsimp only [SX, SX_given_Y]; rw [condCov_def, hblk, sub_sub_cancel]]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hY.inv.posSemidef.mul_mul_conjTranspose_same S.toBlocks₁₂
    have h1M_psd : (1 - M).PosSemidef := by
      have h1 : C⁻¹ * (C * Cᵀ) * C⁻¹ᵀ = 1 := by
        calc C⁻¹ * (C * Cᵀ) * C⁻¹ᵀ = (C⁻¹ * C) * (Cᵀ * C⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hinv_C, hCT_inv, Matrix.mul_one]
      rw [show 1 - M = C⁻¹ * (SX - SX_given_Y) * C⁻¹ᵀ by
        rw [Matrix.mul_sub, Matrix.sub_mul, ← hCC, h1]]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hdiff_psd.mul_mul_conjTranspose_same C⁻¹
    have hdiag_nonneg : (Matrix.diagonal (fun j ↦ 1 - lam j)).PosSemidef := by
      rw [show Matrix.diagonal (fun j ↦ 1 - lam j) = Uᵀ * (1 - M) * U by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUTU, hspec,
          ← Matrix.diagonal_one, Matrix.diagonal_sub]]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        h1M_psd.mul_mul_conjTranspose_same Uᵀ
    exact ⟨(Matrix.posDef_diagonal_iff.mp hdiag_pos) i,
      by linarith [(Matrix.posSemidef_diagonal_iff.mp hdiag_nonneg) i]⟩

private lemma mul_cov_transpose_of_leftEigenbasis {ιX ιT : Type*} [Fintype ιX] [DecidableEq ιX]
    {V SX : Matrix ιX ιX ℝ} {r : ιX → ℝ}
    (hV_cov : V * SX * Vᵀ = Matrix.diagonal r) (W : Matrix ιT ιX ℝ) :
    (W * V) * SX * (W * V)ᵀ = W * Matrix.diagonal r * Wᵀ := by
  rw [Matrix.transpose_mul, ← hV_cov]; simp only [Matrix.mul_assoc]

private lemma condCov_eq_normRegMatrix_mul {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    condCov S = normRegMatrix S * S.toBlocks₁₁ := by
  have hinvX := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_toBlocks₁₁ hS).det_pos.ne')
  rw [normRegMatrix_def, Matrix.mul_assoc, hinvX, Matrix.mul_one]

/-- Change of variables $A = W V$ for $A \Sigma_{X|Y} A^\top = W \Lambda R W^\top$. -/
theorem mul_condCov_transpose_of_leftEigenbasis {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {V : Matrix ιX ιX ℝ} {lam r : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r) (W : Matrix ιT ιX ℝ) :
    (W * V) * condCov S * (W * V)ᵀ = W * Matrix.diagonal lam * Matrix.diagonal r * Wᵀ := by
  calc (W * V) * condCov S * (W * V)ᵀ
        = W * ((V * normRegMatrix S) * S.toBlocks₁₁ * Vᵀ) * Wᵀ := by
          rw [condCov_eq_normRegMatrix_mul hS, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = W * Matrix.diagonal lam * Matrix.diagonal r * Wᵀ := by
          rw [hV_eig]; simp only [Matrix.mul_assoc, hV_cov]

/-- Change of variables $A = W V$ for the Rényi metric term in mixing coordinates. -/
theorem mul_renyiMetric_cov_transpose_of_leftEigenbasis {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {V : Matrix ιX ιX ℝ} {lam r : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r) (qbar : ℝ) (W : Matrix ιT ιX ℝ) :
    (W * V) * (1 - qbar ^ 2 • (1 - normRegMatrix S)) * S.toBlocks₁₁ * (W * V)ᵀ =
      W * (1 - qbar ^ 2 • (1 - Matrix.diagonal lam)) * Matrix.diagonal r * Wᵀ := by
  rw [show (W * V) * (1 - qbar ^ 2 • (1 - normRegMatrix S)) * S.toBlocks₁₁ * (W * V)ᵀ =
      (W * V) * S.toBlocks₁₁ * (W * V)ᵀ - qbar ^ 2 • ((W * V) * S.toBlocks₁₁ * (W * V)ᵀ -
        (W * V) * condCov S * (W * V)ᵀ) by
        rw [condCov_eq_normRegMatrix_mul hS]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
    show W * (1 - qbar ^ 2 • (1 - Matrix.diagonal lam)) * Matrix.diagonal r * Wᵀ =
      W * Matrix.diagonal r * Wᵀ - qbar ^ 2 • (W * Matrix.diagonal r * Wᵀ -
        W * Matrix.diagonal lam * Matrix.diagonal r * Wᵀ) by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
    mul_cov_transpose_of_leftEigenbasis hV_cov W,
    mul_condCov_transpose_of_leftEigenbasis hS hV_eig hV_cov W]

/-- Rényi $q$-information $I_q(T; X)$ in mixing coordinates $W, R$ when $A = W V$. -/
theorem gaussianEncoderRenyiTX_eq_eigenbasis {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) {V SX : Matrix ιX ιX ℝ} {r : ιX → ℝ}
    (hV_cov : V * SX * Vᵀ = Matrix.diagonal r) (W : Matrix ιT ιX ℝ) :
    let qbar := 1 - q; let R := Matrix.diagonal r
    gaussianEncoderRenyiTX q (W * V) SX = (-1 / (2 * qbar)) *
      Real.log (((1 + W * R * Wᵀ).det ^ q) / (1 + (1 - qbar ^ 2) • (W * R * Wᵀ)).det) := by
  dsimp only; rw [gaussianEncoderRenyiTX_def, encoderOutputCov_def,
    mul_cov_transpose_of_leftEigenbasis hV_cov W]

/-- Rényi $q$-information $I_q(T; Y)$ in mixing coordinates $W, \Lambda, R$ when $A = W V$. -/
theorem gaussianEncoderRenyiTY_eq_eigenbasis {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (q : ℝ) {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {V : Matrix ιX ιX ℝ} {lam r : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r) (W : Matrix ιT ιX ℝ) :
    let qbar := 1 - q; let Λ := Matrix.diagonal lam; let R := Matrix.diagonal r
    gaussianEncoderRenyiTY q (W * V) S = (-1 / (2 * qbar)) *
      Real.log ((((1 + W * Λ * R * Wᵀ).det ^ qbar) * ((1 + W * R * Wᵀ).det ^ q)) /
        (1 + W * (1 - qbar ^ 2 • (1 - Λ)) * R * Wᵀ).det) := by
  dsimp only; rw [gaussianEncoderRenyiTY_def]; dsimp only
  rw [encoderCondCov_def, encoderOutputCov_def,
    mul_condCov_transpose_of_leftEigenbasis hS hV_eig hV_cov W,
    mul_cov_transpose_of_leftEigenbasis hV_cov W,
    mul_renyiMetric_cov_transpose_of_leftEigenbasis hS hV_eig hV_cov (1 - q) W]

end LeftEigenbasis

end Papers.arxiv_2303_17762
