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
public import Papers.arxiv_2303_17762.RenyiEncoder

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Jeffreys Information Bottleneck for Gaussian Variables

This module formalizes Section 5 of Ngampruetikorn and Schwab (`arXiv:2303.17762v1`) under
standard Lean axioms:

1. **Linear Gaussian encoder Jeffreys information**: measure-theoretic bridges
   `toRealJeffreysInfo_encoderTX_eq`, `toRealJeffreysInfo_encoderTY_eq`, and
   `jeffreysIBLoss_gaussianEncoder_eq`, together with closed-form trace expressions
   $J(T; X) = \tfrac{1}{2} \tr(W R W^\top)$ and
   $J(T; Y) = \tfrac{1}{2} \tr((I + W R W^\top)(I + W \Lambda R W^\top)^{-1} - I)$ in the left
   eigenbasis of $\Sigma_{X|Y}\Sigma_X^{-1}$ (`gaussianEncoderJeffreysTX`,
   `gaussianEncoderJeffreysTY`, `gaussianEncoderJeffreysTX_eq_trace`,
   `gaussianEncoderJeffreysTY_eq_trace`).
2. **Stationarity and exact Jeffreys IB solution**: directional derivative of the Jeffreys IB
   objective in mixing coordinates (`hasDerivAt_jeffreysIB_mixing`), matrix stationarity
   equivalence (`jeffreysFirstOrder_stationarity_iff`, `jeffreysFirstOrder_diag_iff`), critical
   tradeoff thresholds $\beta_c^{(i)} = (1 - \lambda_i)^{-1}$ (`jeffreysOptWeight_pos_iff`),
   closed-form optimal Jeffreys frontier sums (`jeffreysFrontier_TX_eq_sum`,
   `jeffreysFrontier_TY_eq_sum`, `gaussianEncoderJeffreys_frontier_eq_sum`), and optimal encoder
   construction (`exists_optimal_jeffreysEncoder`).

## Source correspondence

* `main.tex` (Section 5):
  - `\label{eq:J_tx}`, `\label{eq:J_ty}`: `gaussianEncoderJeffreysTX`,
    `gaussianEncoderJeffreysTY`, `toRealJeffreysInfo_encoderTX_eq`,
    `toRealJeffreysInfo_encoderTY_eq`, `gaussianEncoderJeffreysTX_eq_trace`,
    `gaussianEncoderJeffreysTY_eq_trace`.
  - `\label{eq:JIB_u}`, lines 498–542:
    `hasDerivAt_jeffreysIB_mixing`, `jeffreysFirstOrder_stationarity_iff`,
    `jeffreysFirstOrder_diag_iff`, `jeffreysOptWeight_pos_iff`,
    `jeffreysFrontier_TX_eq_sum`, `jeffreysFrontier_TY_eq_sum`,
    `gaussianEncoderJeffreys_frontier_eq_sum`, `exists_optimal_jeffreysEncoder`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Real Set Topology
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2303_17762

/-! ### Linear Gaussian encoder Jeffreys information in eigenbasis coordinates -/

section EncoderJeffreys

variable {ιX ιT : Type*} [Fintype ιX] [Fintype ιT] [DecidableEq ιT]

/-- Closed-form Jeffreys information $J(T; X) = \tfrac{1}{2}\tr(\Sigma_T - I)$ for a
noisy linear Gaussian encoder $T = A X + \xi$, $\xi \sim \mathcal{N}(0, I)$. -/
noncomputable def gaussianEncoderJeffreysTX (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) : ℝ :=
  2⁻¹ * (encoderOutputCov A SX - 1).trace

/-- Definitional unfolding of `gaussianEncoderJeffreysTX`. -/
theorem gaussianEncoderJeffreysTX_def (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) :
    gaussianEncoderJeffreysTX A SX = 2⁻¹ * (encoderOutputCov A SX - 1).trace := by rfl

/-- Closed-form Jeffreys information $J(T; Y) = \tfrac{1}{2}\tr(\Sigma_T \Sigma_{T|Y}^{-1} - I)$
for a noisy linear Gaussian encoder $T = A X + \xi$, $\xi \sim \mathcal{N}(0, I)$. -/
noncomputable def gaussianEncoderJeffreysTY
    (A : Matrix ιT ιX ℝ) (SX SX_given_Y : Matrix ιX ιX ℝ) : ℝ :=
  2⁻¹ * (encoderOutputCov A SX * (encoderCondCov A SX_given_Y)⁻¹ - 1).trace

/-- Definitional unfolding of `gaussianEncoderJeffreysTY`. -/
theorem gaussianEncoderJeffreysTY_def
    (A : Matrix ιT ιX ℝ) (SX SX_given_Y : Matrix ιX ιX ℝ) :
    gaussianEncoderJeffreysTY A SX SX_given_Y =
      2⁻¹ * (encoderOutputCov A SX * (encoderCondCov A SX_given_Y)⁻¹ - 1).trace := by rfl

/-- Eigenbasis formula $J(T; X) = \tfrac{1}{2}\tr(W R W^\top)$ for $A = W V$ and
$V \Sigma_X V^\top = R$. -/
theorem gaussianEncoderJeffreysTX_eq_trace
    (W : Matrix ιT ιX ℝ) (V SX R : Matrix ιX ιX ℝ)
    (hR : V * SX * Vᵀ = R) :
    gaussianEncoderJeffreysTX (W * V) SX = 2⁻¹ * (W * R * Wᵀ).trace := by
  rw [gaussianEncoderJeffreysTX_def, encoderOutputCov_def, add_sub_cancel_left]
  congr 2
  calc
    (W * V) * SX * (W * V)ᵀ = W * (V * SX * Vᵀ) * Wᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = W * R * Wᵀ := by rw [hR]

/-- Eigenbasis formula
$J(T; Y) = \tfrac{1}{2}\tr((I + W R W^\top)(I + W \Lambda R W^\top)^{-1} - I)$ for
$A = W V$, $V \Sigma_X V^\top = R$, and $V \Sigma_{X|Y} V^\top = \Lambda R$. -/
theorem gaussianEncoderJeffreysTY_eq_trace
    (W : Matrix ιT ιX ℝ) (V SX SX_given_Y L R : Matrix ιX ιX ℝ)
    (hR : V * SX * Vᵀ = R) (hLR : V * SX_given_Y * Vᵀ = L * R) :
    gaussianEncoderJeffreysTY (W * V) SX SX_given_Y =
      2⁻¹ * ((1 + W * R * Wᵀ) * (1 + W * L * R * Wᵀ)⁻¹ - 1).trace := by
  have h1 : encoderOutputCov (W * V) SX = 1 + W * R * Wᵀ := by
    rw [encoderOutputCov_def]
    congr 1
    calc
      (W * V) * SX * (W * V)ᵀ = W * (V * SX * Vᵀ) * Wᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W * R * Wᵀ := by rw [hR]
  have h2 : encoderCondCov (W * V) SX_given_Y = 1 + W * L * R * Wᵀ := by
    rw [encoderCondCov_def]
    congr 1
    calc
      (W * V) * SX_given_Y * (W * V)ᵀ = W * (V * SX_given_Y * Vᵀ) * Wᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W * (L * R) * Wᵀ := by rw [hLR]
      _ = W * L * R * Wᵀ := by simp [Matrix.mul_assoc]
  rw [gaussianEncoderJeffreysTY_def, h1, h2]

end EncoderJeffreys

private lemma trace_conj_sub_one {ιT : Type*} [Fintype ιT] [DecidableEq ιT]
    {Rξ : Matrix ιT ιT ℝ} (hR : Rξ * Rξ⁻¹ = 1) (hinvR : Rξ⁻¹ * Rξ = 1)
    (M : Matrix ιT ιT ℝ) :
    (Rξ * M * Rξ⁻¹ - 1).trace = (M - 1).trace := by
  have hconj : Rξ * M * Rξ⁻¹ - 1 = Rξ * (M - 1) * Rξ⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]
  rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinvR, Matrix.one_mul]

/-- **Measure-level Gaussian channel Jeffreys information $J(T; X)$**: for linear Gaussian
channel $T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ ($\Sigma_\xi \succ 0$) and
$X \sim \mathcal{N}(\mu_X, \Sigma_X)$ ($\Sigma_X \succ 0$), the measure-theoretic Jeffreys
information of `jointGaussianMeasure μ_TX (encoderTXCov A Sξ SX)` equals the closed-form
whitened formula `gaussianEncoderJeffreysTX ((CFC.sqrt Sξ)⁻¹ * A) SX`. -/
theorem toRealJeffreysInfo_encoderTX_eq {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    (μ_TX : EuclideanSpace ℝ (ιT ⊕ ιX))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) :
    toRealJeffreysInfo (jointGaussianMeasure μ_TX (encoderTXCov A Sξ SX)) =
      gaussianEncoderJeffreysTX ((CFC.sqrt Sξ)⁻¹ * A) SX := by
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_R : Rξ⁻¹ * Rξ = 1 := Matrix.nonsing_inv_mul Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hRT_inv : Rξ⁻¹ᵀ * Rξᵀ = 1 := by rw [← Matrix.transpose_mul, hR_inv, Matrix.transpose_one]
  have hinv_RT : Rξᵀ * Rξ⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_R, Matrix.transpose_one]
  have hcov : (encoderTXCov A Sξ SX).toBlocks₁₁ =
      Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξᵀ := by
    rw [encoderTXCov_def, Matrix.toBlocks_fromBlocks₁₁, encoderOutputCov_def,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR]
    congr 1
    symm
    calc Rξ * (Rξ⁻¹ * A * SX * (Rξ⁻¹ * A)ᵀ) * Rξᵀ
        = (Rξ * Rξ⁻¹) * A * SX * Aᵀ * (Rξ⁻¹ᵀ * Rξᵀ) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A * SX * Aᵀ := by rw [hR_inv, hRT_inv, Matrix.one_mul, Matrix.mul_one]
  have hcond_inv : (condCov (encoderTXCov A Sξ SX))⁻¹ = Rξ⁻¹ᵀ * Rξ⁻¹ := by
    rw [condCov_encoderTXCov A Sξ hX, ← hRR]
    refine Matrix.inv_eq_right_inv ?_
    calc (Rξ * Rξᵀ) * (Rξ⁻¹ᵀ * Rξ⁻¹)
        = Rξ * ((Rξᵀ * Rξ⁻¹ᵀ) * Rξ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_RT, Matrix.one_mul, hR_inv]
  rw [toRealJeffreysInfo_gaussian μ_TX (posDef_encoderTXCov A hξ hX),
    gaussianEncoderJeffreysTX_def, hcov, hcond_inv]
  congr 1
  have hprod : (Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξᵀ) * (Rξ⁻¹ᵀ * Rξ⁻¹) =
      Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξ⁻¹ := by
    calc (Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξᵀ) * (Rξ⁻¹ᵀ * Rξ⁻¹)
        = Rξ * (encoderOutputCov (Rξ⁻¹ * A) SX * ((Rξᵀ * Rξ⁻¹ᵀ) * Rξ⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = Rξ * encoderOutputCov (Rξ⁻¹ * A) SX * Rξ⁻¹ := by
          rw [hinv_RT, Matrix.one_mul, Matrix.mul_assoc]
  rw [hprod, trace_conj_sub_one hR_inv hinv_R]

/-- **Measure-level Gaussian channel Jeffreys information $J(T; Y)$**: for linear Gaussian
channel $T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ ($\Sigma_\xi \succ 0$) and
$(X, Y) \sim \mathcal{N}(\mu, \Sigma)$ ($\Sigma \succ 0$), the measure-theoretic Jeffreys
information of `jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)` equals the closed-form
whitened formula `gaussianEncoderJeffreysTY ((CFC.sqrt Sξ)⁻¹ * A) S.toBlocks₁₁ (condCov S)`. -/
theorem toRealJeffreysInfo_encoderTY_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (μ_TY : EuclideanSpace ℝ (ιT ⊕ ιY))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    toRealJeffreysInfo (jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)) =
      gaussianEncoderJeffreysTY ((CFC.sqrt Sξ)⁻¹ * A) S.toBlocks₁₁ (condCov S) := by
  set Rξ := CFC.sqrt Sξ; have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hinv_R : Rξ⁻¹ * Rξ = 1 := Matrix.nonsing_inv_mul Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hRT_inv : Rξ⁻¹ᵀ * Rξᵀ = 1 := by rw [← Matrix.transpose_mul, hR_inv, Matrix.transpose_one]
  have hinv_RT : Rξᵀ * Rξ⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hinv_R, Matrix.transpose_one]
  have hconj_eq : ∀ M : Matrix ιX ιX ℝ,
      Rξ * encoderOutputCov (Rξ⁻¹ * A) M * Rξᵀ = Sξ + A * M * Aᵀ := by
    intro M
    rw [encoderOutputCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR]
    congr 1
    calc Rξ * (Rξ⁻¹ * A * M * (Rξ⁻¹ * A)ᵀ) * Rξᵀ
        = (Rξ * Rξ⁻¹) * A * M * Aᵀ * (Rξ⁻¹ᵀ * Rξᵀ) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = A * M * Aᵀ := by rw [hR_inv, hRT_inv, Matrix.one_mul, Matrix.mul_one]
  have hcovT : (encoderTYCov A Sξ S).toBlocks₁₁ =
      Rξ * encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ * Rξᵀ := by
    rw [encoderTYCov_def, Matrix.toBlocks_fromBlocks₁₁, hconj_eq]
  have hcovTY : condCov (encoderTYCov A Sξ S) =
      Rξ * encoderCondCov (Rξ⁻¹ * A) (condCov S) * Rξᵀ := by
    rw [condCov_encoderTYCov, encoderCondCov_def, ← encoderOutputCov_def, hconj_eq]
  have hcovTY_pd : (encoderCondCov (Rξ⁻¹ * A) (condCov S)).PosDef :=
    posDef_encoderCondCov (Rξ⁻¹ * A) (posDef_condCov hS).posSemidef
  have hcovTY_inv : (condCov (encoderTYCov A Sξ S))⁻¹ =
      Rξ⁻¹ᵀ * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹ * Rξ⁻¹ := by
    rw [hcovTY]
    have hC_inv := Matrix.mul_nonsing_inv (encoderCondCov (Rξ⁻¹ * A) (condCov S))
      (isUnit_iff_ne_zero.mpr hcovTY_pd.det_pos.ne')
    refine Matrix.inv_eq_right_inv ?_
    calc (Rξ * encoderCondCov (Rξ⁻¹ * A) (condCov S) * Rξᵀ) *
            (Rξ⁻¹ᵀ * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹ * Rξ⁻¹)
        = Rξ * (encoderCondCov (Rξ⁻¹ * A) (condCov S) *
            ((Rξᵀ * Rξ⁻¹ᵀ) * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹)) * Rξ⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_RT, Matrix.one_mul, hC_inv, Matrix.mul_one, hR_inv]
  rw [toRealJeffreysInfo_gaussian μ_TY (posDef_encoderTYCov A hξ hS),
    gaussianEncoderJeffreysTY_def, hcovT, hcovTY_inv]
  congr 1
  have hprod :
      (Rξ * encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ * Rξᵀ) *
        (Rξ⁻¹ᵀ * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹ * Rξ⁻¹) =
      Rξ * (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ *
        (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹) * Rξ⁻¹ := by
    calc (Rξ * encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ * Rξᵀ) *
            (Rξ⁻¹ᵀ * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹ * Rξ⁻¹)
        = Rξ * (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ *
            ((Rξᵀ * Rξ⁻¹ᵀ) * (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹)) * Rξ⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Rξ * (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁ *
            (encoderCondCov (Rξ⁻¹ * A) (condCov S))⁻¹) * Rξ⁻¹ := by
          rw [hinv_RT, Matrix.one_mul]
  rw [hprod, trace_conj_sub_one hR_inv hinv_R]

/-- **Measure-level Jeffreys IB Lagrangian on linear Gaussian channels**: `jeffreysIBLoss beta`
evaluated on the joint Gaussian laws of $(T, X)$ and $(T, Y)$ equals
`gaussianEncoderJeffreysTX B S.toBlocks₁₁ - beta * gaussianEncoderJeffreysTY B S.toBlocks₁₁
(condCov S)` with whitened encoder $B = \Sigma_\xi^{-1/2} A$. -/
theorem jeffreysIBLoss_gaussianEncoder_eq {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (μ_TX : EuclideanSpace ℝ (ιT ⊕ ιX)) (μ_TY : EuclideanSpace ℝ (ιT ⊕ ιY))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) (beta : ℝ) :
    jeffreysIBLoss beta
        (jointGaussianMeasure μ_TX (encoderTXCov A Sξ S.toBlocks₁₁))
        (jointGaussianMeasure μ_TY (encoderTYCov A Sξ S)) =
      gaussianEncoderJeffreysTX ((CFC.sqrt Sξ)⁻¹ * A) S.toBlocks₁₁ -
        beta * gaussianEncoderJeffreysTY ((CFC.sqrt Sξ)⁻¹ * A) S.toBlocks₁₁ (condCov S) := by
  rw [jeffreysIBLoss_def,
    toRealJeffreysInfo_encoderTX_eq μ_TX A hξ (posDef_toBlocks₁₁ hS),
    toRealJeffreysInfo_encoderTY_eq μ_TY A hξ hS]

/-- **Directional derivative of the Jeffreys IB objective in mixing coordinates**: along
$t \mapsto W + t H$ at $t = 0$, the derivative of
$J((W + t H) V X; X) - \beta J((W + t H) V X; Y)$ equals
$\mathrm{tr}(H^\top W \mathcal{M}_{\mathrm{J}}(W) R)$, where
$\mathcal{M}_{\mathrm{J}}(W) = I - \beta (I + \Lambda R W^\top W)^{-1}
(I - (I + R W^\top W)(I + \Lambda R W^\top W)^{-1} \Lambda)$. -/
theorem hasDerivAt_jeffreysIB_mixing {ιX ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιT] [DecidableEq ιT]
    {beta : ℝ} {V SX SX_given_Y : Matrix ιX ιX ℝ} {lam r : ιX → ℝ}
    (hR : V * SX * Vᵀ = Matrix.diagonal r)
    (hLR : V * SX_given_Y * Vᵀ = Matrix.diagonal lam * Matrix.diagonal r)
    (hlam : ∀ i, lam i ∈ Set.Ioc 0 1) (hr : ∀ i, 0 < r i)
    (W H : Matrix ιT ιX ℝ) :
    let R := Matrix.diagonal r; let Λ := Matrix.diagonal lam
    let M := (1 : Matrix ιX ιX ℝ) -
      beta • ((1 + Λ * R * (Wᵀ * W))⁻¹ *
        (1 - (1 + R * (Wᵀ * W)) * (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ))
    HasDerivAt
      (fun t : ℝ ↦
        gaussianEncoderJeffreysTX ((W + t • H) * V) SX -
          beta * gaussianEncoderJeffreysTY ((W + t • H) * V) SX SX_given_Y)
      ((Hᵀ * W * M * R).trace) 0 := by
  open scoped Matrix.Norms.Operator in
  dsimp only
  set R := Matrix.diagonal r
  set Λ := Matrix.diagonal lam
  have hR_psd : R.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ (hr i).le
  have hLR_psd : (Λ * R).PosSemidef := by
    dsimp [Λ, R]
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ mul_nonneg (hlam i).1.le (hr i).le
  have hR_symm : Rᵀ = R := Matrix.diagonal_transpose r
  have hLR_symm : (Λ * R)ᵀ = Λ * R := by
    dsimp [Λ, R]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  let A₀ := 1 + W * R * Wᵀ
  let A₁ := H * R * Wᵀ + W * R * Hᵀ
  let A₂ := H * R * Hᵀ
  let B₀ := 1 + W * (Λ * R) * Wᵀ
  let B₁ := H * (Λ * R) * Wᵀ + W * (Λ * R) * Hᵀ
  let B₂ := H * (Λ * R) * Hᵀ
  have hB₀_pd : B₀.PosDef := (Matrix.PosDef.one (R := ℝ)).add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hLR_psd.mul_mul_conjTranspose_same W)
  have hB₀_det : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hB₀_pd.det_pos.ne'
  have hB₀_unit : IsUnit B₀ :=
    ⟨⟨B₀, B₀⁻¹, Matrix.mul_nonsing_inv B₀ hB₀_det, Matrix.nonsing_inv_mul B₀ hB₀_det⟩, rfl⟩
  have hB₀_symm : B₀⁻¹ᵀ = B₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hB₀_pd.isHermitian.eq]
  have hA₀_symm : A₀ᵀ = A₀ := by
    dsimp [A₀]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hR_symm]
    simp only [Matrix.mul_assoc]
  have hA_exp (t : ℝ) : 1 + (W + t • H) * R * (W + t • H)ᵀ = A₀ + t • A₁ + (t ^ 2) • A₂ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    dsimp only [A₀, A₁, A₂]; rw [smul_add]; abel
  have hB_exp (t : ℝ) :
      1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ = B₀ + t • B₁ + (t ^ 2) • B₂ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    dsimp only [B₀, B₁, B₂]; rw [smul_add]; abel
  have hA_deriv : HasDerivAt (fun t : ℝ ↦ 1 + (W + t • H) * R * (W + t • H)ᵀ) A₁ 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const A₁).const_add A₀).congr_deriv (one_smul ℝ A₁)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • A₂) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const A₂).congr_deriv (by simp)
    exact ((h1.add h2).congr_deriv (add_zero A₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hA_exp)
  have hB_deriv :
      HasDerivAt (fun t : ℝ ↦ 1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ) B₁ 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const B₁).const_add B₀).congr_deriv (one_smul ℝ B₁)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • B₂) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const B₂).congr_deriv (by simp)
    exact ((h1.add h2).congr_deriv (add_zero B₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hB_exp)
  have hB0_eq : 1 + (W + (0 : ℝ) • H) * (Λ * R) * (W + (0 : ℝ) • H)ᵀ = B₀ := by simp [B₀]
  have hinv_eq_ring : ∀ M : Matrix ιT ιT ℝ, IsUnit M → M⁻¹ = Ring.inverse M := by
    intro M hM
    rcases hM with ⟨u, rfl⟩
    rw [Ring.inverse_unit]
    exact Matrix.inv_eq_right_inv u.mul_inv
  have hB_inv_eq : ∀ t : ℝ,
      (1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ)⁻¹ =
        Ring.inverse (1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ) := fun t ↦ by
    set Bt := 1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ
    have hBt_pd : Bt.PosDef :=
      (Matrix.PosDef.one (R := ℝ)).add_posSemidef (by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hLR_psd.mul_mul_conjTranspose_same (W + t • H))
    have hBt_det : IsUnit Bt.det := isUnit_iff_ne_zero.mpr hBt_pd.det_pos.ne'
    exact hinv_eq_ring Bt
      ⟨⟨Bt, Bt⁻¹, Matrix.mul_nonsing_inv Bt hBt_det, Matrix.nonsing_inv_mul Bt hBt_det⟩, rfl⟩
  have hBinv_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ)⁻¹)
        (-B₀⁻¹ * B₁ * B₀⁻¹) 0 := by
    have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) hB₀_unit.unit).comp_hasDerivAt_of_eq (0 : ℝ)
      hB_deriv (by rw [hB0_eq, IsUnit.unit_spec])
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hB_inv_eq)
    have hu_inv : (↑(hB₀_unit.unit⁻¹) : Matrix ιT ιT ℝ) = B₀⁻¹ := by
      have h1 := hinv_eq_ring B₀ hB₀_unit
      rw [← hB₀_unit.unit_spec, Ring.inverse_unit] at h1
      exact h1.symm
    simp [ContinuousLinearMap.mulLeftRight_apply, hu_inv, neg_mul]
  let trCLM : Matrix ιT ιT ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap ιT ℝ ℝ).toContinuousLinearMap
  have hTX_deriv :
      HasDerivAt (fun t : ℝ ↦ gaussianEncoderJeffreysTX ((W + t • H) * V) SX)
        (2⁻¹ * A₁.trace) 0 := by
    have heq_tx : ∀ t : ℝ, gaussianEncoderJeffreysTX ((W + t • H) * V) SX =
        2⁻¹ * trCLM ((1 + (W + t • H) * R * (W + t • H)ᵀ) - 1) := by
      intro t
      rw [gaussianEncoderJeffreysTX_eq_trace (W + t • H) V SX R hR]
      simp [trCLM]
    exact ((trCLM.hasFDerivAt.comp_hasDerivAt 0 (hA_deriv.sub_const 1)).const_mul
      2⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall heq_tx)
  have hTY_deriv :
      HasDerivAt (fun t : ℝ ↦ gaussianEncoderJeffreysTY ((W + t • H) * V) SX SX_given_Y)
        (2⁻¹ * (A₁ * B₀⁻¹ + A₀ * (-B₀⁻¹ * B₁ * B₀⁻¹)).trace) 0 := by
    have heq_ty : ∀ t : ℝ, gaussianEncoderJeffreysTY ((W + t • H) * V) SX SX_given_Y =
        2⁻¹ * trCLM ((1 + (W + t • H) * R * (W + t • H)ᵀ) *
          (1 + (W + t • H) * (Λ * R) * (W + t • H)ᵀ)⁻¹ - 1) := by
      intro t
      rw [gaussianEncoderJeffreysTY_eq_trace (W + t • H) V SX SX_given_Y Λ R hR hLR]
      simp [trCLM, Matrix.mul_assoc]
    have hprod := (hA_deriv.mul hBinv_deriv).sub_const 1
    refine ((trCLM.hasFDerivAt.comp_hasDerivAt 0 hprod).const_mul 2⁻¹).congr_deriv
      ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq_ty)
    rw [show A₁ * (1 + (W + (0 : ℝ) • H) * (Λ * R) * (W + (0 : ℝ) • H)ᵀ)⁻¹ +
        (1 + (W + (0 : ℝ) • H) * R * (W + (0 : ℝ) • H)ᵀ) * (-B₀⁻¹ * B₁ * B₀⁻¹) =
      A₁ * B₀⁻¹ + A₀ * (-B₀⁻¹ * B₁ * B₀⁻¹) by simp [A₀, B₀]]
    rfl
  have hcomm_B : B₀⁻¹ * W = W * (1 + Λ * R * (Wᵀ * W))⁻¹ := by
    have hBW : B₀ * W = W * (1 + Λ * R * (Wᵀ * W)) := by
      simp only [B₀, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    have hdet_eq : (1 + Λ * R * (Wᵀ * W)).det = B₀.det := by
      simpa [B₀, Matrix.mul_assoc] using det_one_add_mul_comm (Λ * R * Wᵀ) W
    have hdetQ : IsUnit (1 + Λ * R * (Wᵀ * W)).det := hdet_eq.symm ▸ hB₀_det
    calc B₀⁻¹ * W = (B₀⁻¹ * W) * ((1 + Λ * R * (Wᵀ * W)) * (1 + Λ * R * (Wᵀ * W))⁻¹) := by
          rw [Matrix.mul_nonsing_inv (1 + Λ * R * (Wᵀ * W)) hdetQ, Matrix.mul_one]
      _ = B₀⁻¹ * (B₀ * W) * (1 + Λ * R * (Wᵀ * W))⁻¹ := by simp only [Matrix.mul_assoc, hBW]
      _ = W * (1 + Λ * R * (Wᵀ * W))⁻¹ := by
          rw [← Matrix.mul_assoc B₀⁻¹ B₀ W, Matrix.nonsing_inv_mul B₀ hB₀_det, Matrix.one_mul]
  have hA₀_comm : A₀ * B₀⁻¹ * W = W * (1 + R * (Wᵀ * W)) * (1 + Λ * R * (Wᵀ * W))⁻¹ := by
    calc A₀ * B₀⁻¹ * W = A₀ * (B₀⁻¹ * W) := by simp only [Matrix.mul_assoc]
      _ = (A₀ * W) * (1 + Λ * R * (Wᵀ * W))⁻¹ := by rw [hcomm_B]; simp only [Matrix.mul_assoc]
      _ = W * (1 + R * (Wᵀ * W)) * (1 + Λ * R * (Wᵀ * W))⁻¹ := by
          congr 1
          simp only [A₀, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
  have htr_A1 : 2⁻¹ * A₁.trace = (Hᵀ * W * R).trace := by
    have h1 : (H * R * Wᵀ).trace = (Hᵀ * W * R).trace := by
      rw [← Matrix.trace_transpose (H * R * Wᵀ),
        show (H * R * Wᵀ)ᵀ = (W * R) * Hᵀ by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm]
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (W * R) Hᵀ]
      simp only [Matrix.mul_assoc]
    have h2 : (W * R * Hᵀ).trace = (Hᵀ * W * R).trace := by
      rw [Matrix.trace_mul_comm (W * R) Hᵀ]; simp only [Matrix.mul_assoc]
    dsimp only [A₁]
    rw [Matrix.trace_add, h1, h2]
    ring
  have htr_A1B : (A₁ * B₀⁻¹).trace =
      2 * (Hᵀ * W * (1 + Λ * R * (Wᵀ * W))⁻¹ * R).trace := by
    have hm1 : (Hᵀ * B₀⁻¹) * (W * R) = Hᵀ * W * (1 + Λ * R * (Wᵀ * W))⁻¹ * R := by
      calc (Hᵀ * B₀⁻¹) * (W * R) = Hᵀ * (B₀⁻¹ * W) * R := by simp only [Matrix.mul_assoc]
        _ = Hᵀ * W * (1 + Λ * R * (Wᵀ * W))⁻¹ * R := by rw [hcomm_B]; simp only [Matrix.mul_assoc]
    have h1 : (H * R * Wᵀ * B₀⁻¹).trace =
        (Hᵀ * W * (1 + Λ * R * (Wᵀ * W))⁻¹ * R).trace := by
      rw [← Matrix.trace_transpose (H * R * Wᵀ * B₀⁻¹),
        show (H * R * Wᵀ * B₀⁻¹)ᵀ = (B₀⁻¹ * W * R) * Hᵀ by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hB₀_symm, hR_symm]; simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (B₀⁻¹ * W * R) Hᵀ]
      simpa [Matrix.mul_assoc] using congrArg Matrix.trace hm1
    have h2 : (W * R * Hᵀ * B₀⁻¹).trace =
        (Hᵀ * W * (1 + Λ * R * (Wᵀ * W))⁻¹ * R).trace := by
      rw [show W * R * Hᵀ * B₀⁻¹ = ((W * R) * Hᵀ) * B₀⁻¹ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm ((W * R) * Hᵀ) B₀⁻¹,
        show B₀⁻¹ * ((W * R) * Hᵀ) = (B₀⁻¹ * (W * R)) * Hᵀ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (B₀⁻¹ * (W * R)) Hᵀ]
      simpa [Matrix.mul_assoc] using congrArg Matrix.trace hm1
    dsimp only [A₁]
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2, two_mul]
  have htr_AB1B : (A₀ * (-B₀⁻¹ * B₁ * B₀⁻¹)).trace =
      -(2 * (Hᵀ * W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * (1 + R * (Wᵀ * W)) *
        (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R).trace) := by
    set K := B₀⁻¹ * A₀ * B₀⁻¹
    have hK_symm : Kᵀ = K := by
      dsimp [K]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hB₀_symm, hA₀_symm]
      simp only [Matrix.mul_assoc]
    have hm2 : K * (W * (Λ * R)) =
        W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * (1 + R * (Wᵀ * W)) *
          (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R := by
      calc B₀⁻¹ * A₀ * B₀⁻¹ * (W * (Λ * R))
          = (B₀⁻¹ * (A₀ * B₀⁻¹ * W)) * Λ * R := by simp only [Matrix.mul_assoc]
        _ = (B₀⁻¹ * W) * (1 + R * (Wᵀ * W)) * (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ * R := by
            rw [hA₀_comm]; simp only [Matrix.mul_assoc]
        _ = W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * (1 + R * (Wᵀ * W)) *
              (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R := by
            rw [hcomm_B]; simp only [Matrix.mul_assoc]
    have h1 : (K * (H * (Λ * R) * Wᵀ)).trace =
        (Hᵀ * W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * (1 + R * (Wᵀ * W)) *
          (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R).trace := by
      rw [← Matrix.trace_transpose (K * (H * (Λ * R) * Wᵀ)),
        show (K * (H * (Λ * R) * Wᵀ))ᵀ = (W * (Λ * R)) * (Hᵀ * K) by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hLR_symm, hK_symm]; simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (W * (Λ * R)) (Hᵀ * K),
        show Hᵀ * K * (W * (Λ * R)) = Hᵀ * (K * (W * (Λ * R))) by simp only [Matrix.mul_assoc],
        hm2]
      simp only [Matrix.mul_assoc]
    have h2 : (K * (W * (Λ * R) * Hᵀ)).trace =
        (Hᵀ * W * ((1 + Λ * R * (Wᵀ * W))⁻¹ * (1 + R * (Wᵀ * W)) *
          (1 + Λ * R * (Wᵀ * W))⁻¹ * Λ) * R).trace := by
      rw [show K * (W * (Λ * R) * Hᵀ) = (K * (W * (Λ * R))) * Hᵀ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (K * (W * (Λ * R))) Hᵀ, hm2]
      simp only [Matrix.mul_assoc]
    have hcyc : (A₀ * (-B₀⁻¹ * B₁ * B₀⁻¹)).trace = -(K * B₁).trace := by
      have hneg : A₀ * (-B₀⁻¹ * B₁ * B₀⁻¹) = -(A₀ * (B₀⁻¹ * B₁ * B₀⁻¹)) := by
        simp [neg_mul, mul_neg]
      rw [hneg, Matrix.trace_neg,
        show A₀ * (B₀⁻¹ * B₁ * B₀⁻¹) = (A₀ * B₀⁻¹ * B₁) * B₀⁻¹ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (A₀ * B₀⁻¹ * B₁) B₀⁻¹]
      congr 1; dsimp [K]; simp only [Matrix.mul_assoc]
    rw [hcyc]
    dsimp only [B₁]
    rw [Matrix.mul_add, Matrix.trace_add, h1, h2, two_mul]
  refine (hTX_deriv.sub (hTY_deriv.const_mul beta)).congr_deriv ?_
  rw [htr_A1, Matrix.trace_add, htr_A1B, htr_AB1B]
  set Q := (1 + Λ * R * (Wᵀ * W))⁻¹
  set P := 1 + R * (Wᵀ * W)
  have hM_lin : (Hᵀ * W *
      ((1 : Matrix ιX ιX ℝ) - beta • (Q * (1 - P * Q * Λ))) * R).trace =
      (Hᵀ * W * R).trace -
        beta * (2⁻¹ * (2 * (Hᵀ * W * Q * R).trace +
          -(2 * (Hᵀ * W * (Q * P * Q * Λ) * R).trace))) := by
    have hsub1 : (Hᵀ * W * ((1 : Matrix ιX ιX ℝ) - beta • (Q * (1 - P * Q * Λ))) * R).trace =
        (Hᵀ * W * R).trace - beta * (Hᵀ * W * (Q * (1 - P * Q * Λ)) * R).trace := by
      rw [Matrix.mul_sub (Hᵀ * W), Matrix.sub_mul _ _ R, Matrix.trace_sub,
        Matrix.mul_one, Matrix.mul_smul (Hᵀ * W) beta, Matrix.smul_mul beta _ R,
        Matrix.trace_smul, smul_eq_mul]
    have hsub2 : (Hᵀ * W * (Q * (1 - P * Q * Λ)) * R).trace =
        (Hᵀ * W * Q * R).trace - (Hᵀ * W * (Q * P * Q * Λ) * R).trace := by
      rw [Matrix.mul_sub Q (1 : Matrix ιX ιX ℝ), Matrix.mul_one,
        Matrix.mul_sub (Hᵀ * W) Q, Matrix.sub_mul _ _ R, Matrix.trace_sub]
      simp only [Matrix.mul_assoc]
    rw [hsub1, hsub2]
    ring
  exact hM_lin.symm

/-- **Matrix first-order stationarity equivalence for Jeffreys IB**: for invertible square mixing
matrix $W$ and positive diagonal covariance $R = \mathrm{diag}(r_i)$ ($r_i > 0$), the directional
derivative $\mathrm{tr}(H^\top W \mathcal{M}_{\mathrm{J}} R)$ vanishes for every perturbation $H$
if and only if $\mathcal{M}_{\mathrm{J}} = 0$. -/
theorem jeffreysFirstOrder_stationarity_iff {ιX : Type*} [Fintype ιX] [DecidableEq ιX]
    {W M : Matrix ιX ιX ℝ} (hW : IsUnit W.det) {r : ιX → ℝ} (hr : ∀ i, 0 < r i) :
    (∀ H : Matrix ιX ιX ℝ, (Hᵀ * W * M * Matrix.diagonal r).trace = 0) ↔ M = 0 := by
  refine ⟨fun hall ↦ ?_, fun hM H ↦ by simp [hM]⟩
  have hR_det : IsUnit (Matrix.diagonal r).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hr i).ne')
  have hW_inv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW
  have hR_inv : Matrix.diagonal r * (Matrix.diagonal r)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Matrix.diagonal r) hR_det
  let H₀ : Matrix ιX ιX ℝ := ((Matrix.diagonal r)⁻¹ * Mᵀ * W⁻¹)ᵀ
  have htr0 : (H₀ᵀ * W * M * Matrix.diagonal r).trace = 0 := hall H₀
  have hprod : H₀ᵀ * W * M * Matrix.diagonal r =
      (Matrix.diagonal r)⁻¹ * ((Mᵀ * M) * Matrix.diagonal r) := by
    dsimp [H₀]
    rw [Matrix.transpose_transpose]
    calc (Matrix.diagonal r)⁻¹ * Mᵀ * W⁻¹ * W * M * Matrix.diagonal r
        = (Matrix.diagonal r)⁻¹ * (Mᵀ * (W⁻¹ * W) * M * Matrix.diagonal r) := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal r)⁻¹ * ((Mᵀ * M) * Matrix.diagonal r) := by
          rw [hW_inv, Matrix.mul_one]
  rw [hprod, Matrix.trace_mul_comm (Matrix.diagonal r)⁻¹ ((Mᵀ * M) * Matrix.diagonal r),
    Matrix.mul_assoc (Mᵀ * M), hR_inv, Matrix.mul_one] at htr0
  ext i j
  rw [Matrix.zero_apply]
  have hsum : ∑ a : ιX, ∑ b : ιX, M b a ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using htr0
  have ha : ∑ b : ιX, M b j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (M b a)).mp hsum j (Finset.mem_univ j)
  have hb : M i j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (M b j)).mp ha i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hb

/-! ### Diagonal matrix algebra and Jeffreys IB stationarity -/

section JeffreysStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma one_add_diagonal_inv {d : ι → ℝ} (hd : ∀ i, 1 + d i ≠ 0) :
    (1 + Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (1 + d i)⁻¹) := by
  have h1 : (1 : Matrix ι ι ℝ) + Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 + d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

omit [Fintype ι] in
private lemma one_sub_diagonal {d : ι → ℝ} :
    (1 : Matrix ι ι ℝ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 - d i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

omit [Fintype ι] in
private lemma diagonal_sub_one {d : ι → ℝ} :
    Matrix.diagonal d - (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun i ↦ d i - 1) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- **First-order stationarity and closed-form solution for Jeffreys Gaussian IB**: on diagonal
modes $R W^\top W = \mathrm{diag}(u_i)$ with $u_i > 0$, $\lambda_i \in (0, 1)$, and $\beta > 0$,
the matrix stationarity condition
$I = \beta (I + \Lambda R W^\top W)^{-1}(I - (I + R W^\top W)(I + \Lambda R W^\top W)^{-1}\Lambda)$
holds if and only if $u_i = u_{\mathrm{J}}(\beta, \lambda_i) =
(\sqrt{\beta(1 - \lambda_i)} - 1)/\lambda_i$ for every mode $i$. -/
theorem jeffreysFirstOrder_diag_iff
    {lam u : ι → ℝ} {beta : ℝ}
    (hbeta : 0 < beta) (hlam : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hu_pos : ∀ i, 0 < u i) :
    (1 : Matrix ι ι ℝ) =
      beta • ((1 + Matrix.diagonal lam * Matrix.diagonal u)⁻¹ *
        (1 - (1 + Matrix.diagonal u) *
          (1 + Matrix.diagonal lam * Matrix.diagonal u)⁻¹ * Matrix.diagonal lam)) ↔
      ∀ i, u i = jeffreysOptWeight beta (lam i) := by
  have hd_lam : ∀ i, 1 + lam i * u i ≠ 0 := fun i ↦ by
    have := (hlam i).1
    have := hu_pos i
    positivity
  have hinv :
      (1 + Matrix.diagonal lam * Matrix.diagonal u)⁻¹ =
        Matrix.diagonal (fun i ↦ (1 + lam i * u i)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    exact one_add_diagonal_inv hd_lam
  have h1u : (1 : Matrix ι ι ℝ) + Matrix.diagonal u = Matrix.diagonal (fun i ↦ 1 + u i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hrhs :
      beta • ((1 + Matrix.diagonal lam * Matrix.diagonal u)⁻¹ *
        (1 - (1 + Matrix.diagonal u) *
          (1 + Matrix.diagonal lam * Matrix.diagonal u)⁻¹ * Matrix.diagonal lam)) =
        Matrix.diagonal (fun i ↦ beta * (1 - lam i) / (1 + lam i * u i) ^ 2) := by
    rw [hinv, h1u, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, one_sub_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      have hd := hd_lam i
      field_simp [hd]
      ring
    · simp [hij]
  rw [hrhs]
  refine ⟨fun hmat i ↦ ?_, fun hopt ↦ ?_⟩
  · have hii : (1 : Matrix ι ι ℝ) i i =
        Matrix.diagonal (fun j ↦ beta * (1 - lam j) / (1 + lam j * u j) ^ 2) i i :=
      congrFun (congrFun hmat i) i
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at hii
    have hd := hd_lam i
    have hsq : (1 + lam i * u i) ^ 2 = beta * (1 - lam i) := by
      rw [eq_div_iff (pow_ne_zero 2 hd)] at hii
      linarith
    have h1lu_pos : 0 < 1 + lam i * u i := by
      have := (hlam i).1
      have := hu_pos i
      positivity
    have hsqrt : Real.sqrt (beta * (1 - lam i)) = 1 + lam i * u i := by
      rw [← hsq, Real.sqrt_sq h1lu_pos.le]
    rw [jeffreysOptWeight_def, hsqrt]
    have hlam_ne : lam i ≠ 0 := (hlam i).1.ne'
    field_simp [hlam_ne]
    ring
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      have hlam_ne : lam i ≠ 0 := (hlam i).1.ne'
      have h1mlam : 0 < 1 - lam i := sub_pos.mpr (hlam i).2
      have hprod_nonneg : 0 ≤ beta * (1 - lam i) := mul_nonneg hbeta.le h1mlam.le
      have h1lu : 1 + lam i * u i = Real.sqrt (beta * (1 - lam i)) := by
        rw [hopt i, jeffreysOptWeight_def]
        field_simp [hlam_ne]
        ring
      rw [h1lu, Real.sq_sqrt hprod_nonneg]
      have hprod_ne : beta * (1 - lam i) ≠ 0 := mul_ne_zero hbeta.ne' h1mlam.ne'
      field_simp [hprod_ne]
    · simp [hij]

/-- Positivity of `jeffreysOptWeight beta lam` holds if and only if $\beta > \beta_c(\lambda) =
(1 - \lambda)^{-1}$. -/
theorem jeffreysOptWeight_pos_iff {beta lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    0 < jeffreysOptWeight beta lam ↔ criticalBeta lam < beta := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam.2
  rw [jeffreysOptWeight_def, criticalBeta_def, div_pos_iff_of_pos_right hlam.1, sub_pos,
    Real.lt_sqrt (by norm_num), one_pow, inv_lt_iff_one_lt_mul₀ h1mlam]

/-- **Closed-form Jeffreys IB optimal compression information $J(T; X)$**: summing over all active
eigenmodes ($\lambda_i < 1$ and $\beta > \beta_c^{(i)}$). -/
theorem jeffreysFrontier_TX_eq_sum
    {r w lam : ι → ℝ} {beta : ℝ}
    (hw : ∀ i, r i * w i ^ 2 =
      if lam i < 1 ∧ criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0) :
    2⁻¹ * (Matrix.diagonal w * Matrix.diagonal r * (Matrix.diagonal w)ᵀ).trace =
      2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        (Real.sqrt (beta * (1 - lam i)) - 1) / lam i := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  congr 1
  have hrew :
      (∑ i : ι, w i * r i * w i) =
        ∑ i : ι, if lam i < 1 ∧ criticalBeta (lam i) < beta
          then jeffreysOptWeight beta (lam i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w i * r i * w i = r i * w i ^ 2 := by ring
    rw [hwi, hw i]
  rw [hrew, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jeffreysOptWeight_def]

/-- **Closed-form Jeffreys IB optimal relevant information $J(T; Y)$**: summing over all active
eigenmodes $\beta > \beta_c^{(i)}$. -/
theorem jeffreysFrontier_TY_eq_sum
    {r w lam : ι → ℝ} {beta : ℝ}
    (hbeta : 0 < beta) (hlam : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ i, r i * w i ^ 2 =
      if criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0) :
    2⁻¹ * ((1 + Matrix.diagonal w * Matrix.diagonal r * (Matrix.diagonal w)ᵀ) *
      (1 + Matrix.diagonal w * Matrix.diagonal lam * Matrix.diagonal r *
        (Matrix.diagonal w)ᵀ)⁻¹ - 1).trace =
      2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ criticalBeta (lam i) < beta),
        ((1 - lam i) / lam i) *
          ((Real.sqrt (beta * (1 - lam i)) - 1) / Real.sqrt (beta * (1 - lam i))) := by
  let u : ι → ℝ := fun i ↦ r i * w i ^ 2
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp [u]
    rw [hw i]
    split_ifs with hact
    · exact ((jeffreysOptWeight_pos_iff (hlam i)).mpr hact).le
    · exact le_rfl
  have hd_lam : ∀ i, 1 + lam i * u i ≠ 0 := fun i ↦ by
    have := (hlam i).1
    have := hu_nonneg i
    positivity
  have hWRW : Matrix.diagonal w * Matrix.diagonal r * (Matrix.diagonal w)ᵀ = Matrix.diagonal u := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    dsimp [u]
    ring
  have hWLRW :
      Matrix.diagonal w * Matrix.diagonal lam * Matrix.diagonal r * (Matrix.diagonal w)ᵀ =
        Matrix.diagonal (fun i ↦ lam i * u i) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    dsimp [u]
    ring
  have h1u : (1 : Matrix ι ι ℝ) + Matrix.diagonal u = Matrix.diagonal (fun i ↦ 1 + u i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hWRW, hWLRW, one_add_diagonal_inv hd_lam, h1u, Matrix.diagonal_mul_diagonal,
    diagonal_sub_one, Matrix.trace_diagonal]
  congr 1
  have hterm :
      (∑ i : ι, ((1 + u i) * (1 + lam i * u i)⁻¹ - 1)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ criticalBeta (lam i) < beta),
          ((1 - lam i) / lam i) *
            ((Real.sqrt (beta * (1 - lam i)) - 1) / Real.sqrt (beta * (1 - lam i))) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun i ↦ criticalBeta (lam i) < beta) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hact : criticalBeta (lam i) < beta := (Finset.mem_filter.mp hi).2
      have hui : u i = jeffreysOptWeight beta (lam i) := by
        dsimp [u]
        rw [hw i]
        split_ifs
        rfl
      have hlam_ne : lam i ≠ 0 := (hlam i).1.ne'
      have h1mlam : 0 < 1 - lam i := sub_pos.mpr (hlam i).2
      have hsqrt_pos : 0 < Real.sqrt (beta * (1 - lam i)) :=
        Real.sqrt_pos.mpr (mul_pos hbeta h1mlam)
      have h1lu : 1 + lam i * u i = Real.sqrt (beta * (1 - lam i)) := by
        rw [hui, jeffreysOptWeight_def]
        field_simp [hlam_ne]
        ring
      rw [h1lu, hui, jeffreysOptWeight_def]
      field_simp [hlam_ne, hsqrt_pos.ne']
      ring
    · intro i _ hi
      have hnot : ¬ criticalBeta (lam i) < beta := by
        simpa [Finset.mem_filter] using hi
      have hui0 : u i = 0 := by
        dsimp [u]
        rw [hw i]
        split_ifs
        rfl
      simp [hui0]
  exact hterm

/-- **Linear Gaussian encoder Jeffreys frontier formulas**: for $A = \mathrm{diag}(w) V$ in the
left eigenbasis $(V, \Lambda, R)$ with $r_i w_i^2 = u_{\mathrm{J}}(\beta, \lambda_i)$ on active
modes ($\beta > \beta_c^{(i)}$, $\lambda_i < 1$) and $0$ otherwise, `gaussianEncoderJeffreysTX` and
`gaussianEncoderJeffreysTY` equal the closed-form active-mode sums. -/
theorem gaussianEncoderJeffreys_frontier_eq_sum {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {beta : ℝ} (hbeta : 0 < beta)
    {V : Matrix ιX ιX ℝ} {lam r w : ιX → ℝ}
    (hV_eig : V * normRegMatrix S = Matrix.diagonal lam * V)
    (hV_cov : V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r)
    (hlam : ∀ i, lam i ∈ Set.Ioc (0 : ℝ) 1)
    (hw : ∀ i, r i * w i ^ 2 =
      if lam i < 1 ∧ criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0) :
    gaussianEncoderJeffreysTX (Matrix.diagonal w * V) S.toBlocks₁₁ =
      2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        (Real.sqrt (beta * (1 - lam i)) - 1) / lam i ∧
    gaussianEncoderJeffreysTY (Matrix.diagonal w * V) S.toBlocks₁₁ (condCov S) =
      2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        ((1 - lam i) / lam i) *
          ((Real.sqrt (beta * (1 - lam i)) - 1) / Real.sqrt (beta * (1 - lam i))) := by
  have hLR : V * condCov S * Vᵀ = Matrix.diagonal lam * Matrix.diagonal r := by
    have hinvX := Matrix.nonsing_inv_mul S.toBlocks₁₁
      (isUnit_iff_ne_zero.mpr (posDef_toBlocks₁₁ hS).det_pos.ne')
    calc V * condCov S * Vᵀ
        = (V * normRegMatrix S) * S.toBlocks₁₁ * Vᵀ := by
          rw [normRegMatrix_def]
          calc V * condCov S * Vᵀ
              = V * (condCov S * (S.toBlocks₁₁⁻¹ * S.toBlocks₁₁)) * Vᵀ := by
                rw [hinvX, Matrix.mul_one]
            _ = V * (condCov S * S.toBlocks₁₁⁻¹) * S.toBlocks₁₁ * Vᵀ := by
                simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * Matrix.diagonal r := by
          rw [hV_eig]; simp only [Matrix.mul_assoc, hV_cov]
  let u : ιX → ℝ := fun i ↦ r i * w i ^ 2
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp [u]; rw [hw i]; split_ifs with hact
    · exact ((jeffreysOptWeight_pos_iff ⟨(hlam i).1, hact.1⟩).mpr hact.2).le
    · exact le_rfl
  constructor
  · rw [gaussianEncoderJeffreysTX_eq_trace (Matrix.diagonal w) V S.toBlocks₁₁ _ hV_cov,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    congr 1
    have hrew : (∑ i : ιX, w i * r i * w i) =
        ∑ i : ιX, if lam i < 1 ∧ criticalBeta (lam i) < beta
          then jeffreysOptWeight beta (lam i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi : w i * r i * w i = r i * w i ^ 2 := by ring
      rw [hwi, hw i]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jeffreysOptWeight_def]
  · rw [gaussianEncoderJeffreysTY_eq_trace (Matrix.diagonal w) V S.toBlocks₁₁ (condCov S)
      (Matrix.diagonal lam) (Matrix.diagonal r) hV_cov hLR]
    have hd_lam : ∀ i, 1 + lam i * u i ≠ 0 := fun i ↦ by
      have := (hlam i).1; have := hu_nonneg i; positivity
    have hWRW : Matrix.diagonal w * Matrix.diagonal r * (Matrix.diagonal w)ᵀ =
        Matrix.diagonal u := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_); dsimp [u]; ring
    have hWLRW :
        Matrix.diagonal w * Matrix.diagonal lam * Matrix.diagonal r * (Matrix.diagonal w)ᵀ =
          Matrix.diagonal (fun i ↦ lam i * u i) := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_); dsimp [u]; ring
    have h1u : (1 : Matrix ιX ιX ℝ) + Matrix.diagonal u = Matrix.diagonal (fun i ↦ 1 + u i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hWRW, hWLRW, one_add_diagonal_inv hd_lam, h1u, Matrix.diagonal_mul_diagonal,
      diagonal_sub_one, Matrix.trace_diagonal]
    congr 1
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hact := (Finset.mem_filter.mp hi).2
      have hui : u i = jeffreysOptWeight beta (lam i) := by
        dsimp [u]; rw [hw i]; split_ifs; rfl
      have hlam_ne : lam i ≠ 0 := (hlam i).1.ne'
      have h1mlam : 0 < 1 - lam i := sub_pos.mpr hact.1
      have hsqrt_pos : 0 < Real.sqrt (beta * (1 - lam i)) :=
        Real.sqrt_pos.mpr (mul_pos hbeta h1mlam)
      have h1lu : 1 + lam i * u i = Real.sqrt (beta * (1 - lam i)) := by
        rw [hui, jeffreysOptWeight_def]; field_simp [hlam_ne]; ring
      rw [h1lu, hui, jeffreysOptWeight_def]
      field_simp [hlam_ne, hsqrt_pos.ne']; ring
    · intro i _ hi
      have hnot : ¬ (lam i < 1 ∧ criticalBeta (lam i) < beta) := by
        simpa [Finset.mem_filter] using hi
      have hui0 : u i = 0 := by
        dsimp [u]; rw [hw i]; split_ifs; rfl
      simp [hui0]

/-- **Existence and construction of an optimal Jeffreys IB linear Gaussian encoder**: for any
positive-definite joint Gaussian covariance $\Sigma$ and tradeoff parameter $\beta > 0$, there
exists a simultaneous left eigenbasis $(V, \Lambda, R)$ of $\Sigma_{X|Y}\Sigma_X^{-1}$ and
$\Sigma_X$ together with a square linear encoder $A = \mathrm{diag}(w) V$ ($r_i w_i^2 = u_i$)
attaining the optimal Jeffreys frontier sums for $J(T; X)$ and $J(T; Y)$. -/
theorem exists_optimal_jeffreysEncoder {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {beta : ℝ} (hbeta : 0 < beta) :
    ∃ (A V : Matrix ιX ιX ℝ) (lam r w u : ιX → ℝ),
      IsUnit V.det ∧
      V * normRegMatrix S = Matrix.diagonal lam * V ∧
      V * S.toBlocks₁₁ * Vᵀ = Matrix.diagonal r ∧
      (∀ i, 0 < r i) ∧
      (∀ i, lam i ∈ Set.Ioc 0 1) ∧
      A = Matrix.diagonal w * V ∧
      (∀ i, r i * w i ^ 2 = u i) ∧
      (∀ i, u i = if lam i < 1 ∧ criticalBeta (lam i) < beta
        then jeffreysOptWeight beta (lam i) else 0) ∧
      gaussianEncoderJeffreysTX A S.toBlocks₁₁ =
        2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          (Real.sqrt (beta * (1 - lam i)) - 1) / lam i ∧
      gaussianEncoderJeffreysTY A S.toBlocks₁₁ (condCov S) =
        2⁻¹ * ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          ((1 - lam i) / lam i) *
            ((Real.sqrt (beta * (1 - lam i)) - 1) / Real.sqrt (beta * (1 - lam i))) := by
  classical
  rcases exists_leftEigenbasis_normRegMatrix hS with ⟨V, lam, r, hV_unit, hV_eig, hV_cov, hr, hlam⟩
  let u : ιX → ℝ := fun i ↦
    if lam i < 1 ∧ criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp [u]; split_ifs with hact
    · exact ((jeffreysOptWeight_pos_iff ⟨(hlam i).1, hact.1⟩).mpr hact.2).le
    · exact le_rfl
  let w : ιX → ℝ := fun i ↦ Real.sqrt (u i / r i)
  have hw : ∀ i, r i * w i ^ 2 = u i := fun i ↦ by
    dsimp [w]
    rw [Real.sq_sqrt (div_nonneg (hu_nonneg i) (hr i).le), mul_div_cancel₀ _ (hr i).ne']
  exact ⟨Matrix.diagonal w * V, V, lam, r, w, u, hV_unit, hV_eig, hV_cov, hr, hlam, rfl, hw,
    fun _ ↦ rfl, gaussianEncoderJeffreys_frontier_eq_sum hS hbeta hV_eig hV_cov hlam hw⟩

end JeffreysStationarity

end Papers.arxiv_2303_17762
