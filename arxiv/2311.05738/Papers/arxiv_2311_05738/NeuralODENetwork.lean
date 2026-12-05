module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_05738.BarrierCost
public import Papers.arxiv_2311_05738.SIRModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Deep Neural Network Control Architecture and Forward Parameterized SIR Loss

This module formalizes under standard Lean axioms the four-hidden-layer hyperbolic-tangent deep
neural network control architecture ($m = 471$ scalar parameters), its joint $C^\infty$ smoothness
in $(\theta, t)$, the constant-bias benchmark parameter vector $\theta^*(u_0)$, the open admissible
parameter domain, and the forward parameterized SIR trajectory $\mathbf{x}_\theta$ and reduced
loss functional $\ell(\theta) := J(\mathbf{x}_\theta, u_\theta)$ from Alexandra Smirnova and
Xiaojing Ye, *On Optimal Control at the Onset of a New Viral Outbreak* (`arXiv:2311.05738`).

## Main declarations

* `Papers.arxiv_2311_05738.DNNParams`, `Papers.arxiv_2311_05738.DNNParamIndex`,
  `Papers.arxiv_2311_05738.dnnParamDim`, `Papers.arxiv_2311_05738.dnnParamIndexEquiv`,
  `Papers.arxiv_2311_05738.dnnParamsEquiv`, `Papers.arxiv_2311_05738.dnnOutputBiasIdx`:
  structured parameter bundle $(w_5, W_4, W_3, W_2, W_1, W_0, b_5, b_4, b_3, b_2, b_1, b_0)$ of
  dimension $471$, index flattening equivalence to `Fin 471`, and $\mathbb{R}$-linear equivalence
  with `EuclideanSpace ℝ (Fin 471)`.
* `Papers.arxiv_2311_05738.dnnActivation`, `Papers.arxiv_2311_05738.dnnHidden`,
  `Papers.arxiv_2311_05738.dnnControl`, `Papers.arxiv_2311_05738.contDiff_dnnControl`,
  `Papers.arxiv_2311_05738.constBiasDNNParam`,
  `Papers.arxiv_2311_05738.hasGradientAt_dnnControl_constBiasDNNParam`: $\tanh$ activation, four
  width-$10$ hidden layers, network output $u_\theta(t)$, joint $C^\infty$ smoothness in
  $(\theta, t)$, and constant-bias parameter $\theta^*(u_0)$ with gradient $e_{b_5}$.
* `Papers.arxiv_2311_05738.admissibleParamSet`,
  `Papers.arxiv_2311_05738.isOpen_admissibleParamSet`,
  `Papers.arxiv_2311_05738.nodeForwardTraj`, `Papers.arxiv_2311_05738.nodeLoss`: open set of
  admissible parameters on $[0, T]$, forward SIR trajectory $\mathbf{x}_\theta$, and reduced loss
  $\ell(\theta) = J(\mathbf{x}_\theta, u_\theta)$.

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`,
  Section 4, lines 222–240).
* Width-$10$ four-hidden-layer $\tanh$ network $u_\theta(t)$ with $m = 471$ (lines 224–231):
  `DNNParams`, `dnnParamDim`, `DNNParamIndex`, `card_dnnParamIndex`, `dnnParamsEquiv`,
  `dnnActivation`, `dnnHidden`, `dnnControl`, `contDiff_dnnControl`.
* Reduced objective $\ell(\theta)$ and forward ODE Eq. (4.1) (,
  lines 233–240): `admissibleParamSet`, `nodeForwardTraj`, `nodeLoss`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2311_05738

/-! ### Section 1: Four-Hidden-Layer Width-10 $\tanh$ Deep Neural Network ($m = 471$) -/

section DNNArchitecture

/-- Total scalar parameter dimension $m = 471$ of the four-hidden-layer width-$10$ network. -/
abbrev dnnParamDim : ℕ := 471

/-- Structured weights and biases $(w_5, W_4, W_3, W_2, W_1, W_0, b_5, b_4, b_3, b_2, b_1, b_0)$ of
the scalar-input, scalar-output deep neural network with four hidden layers of width $10$. -/
@[ext]
structure DNNParams where
  /-- Output-layer weight vector $w_5 \in \mathbb{R}^{10}$. -/
  w5 : Fin 10 → ℝ
  /-- Fourth hidden-layer weight matrix $W_4 \in \mathbb{R}^{10 \times 10}$. -/
  W4 : Matrix (Fin 10) (Fin 10) ℝ
  /-- Third hidden-layer weight matrix $W_3 \in \mathbb{R}^{10 \times 10}$. -/
  W3 : Matrix (Fin 10) (Fin 10) ℝ
  /-- Second hidden-layer weight matrix $W_2 \in \mathbb{R}^{10 \times 10}$. -/
  W2 : Matrix (Fin 10) (Fin 10) ℝ
  /-- First hidden-layer weight matrix $W_1 \in \mathbb{R}^{10 \times 10}$. -/
  W1 : Matrix (Fin 10) (Fin 10) ℝ
  /-- Input-layer weight vector $W_0 \in \mathbb{R}^{10 \times 1}$. -/
  W0 : Fin 10 → ℝ
  /-- Scalar output bias $b_5 \in \mathbb{R}$. -/
  b5 : ℝ
  /-- Fourth hidden-layer bias vector $b_4 \in \mathbb{R}^{10}$. -/
  b4 : Fin 10 → ℝ
  /-- Third hidden-layer bias vector $b_3 \in \mathbb{R}^{10}$. -/
  b3 : Fin 10 → ℝ
  /-- Second hidden-layer bias vector $b_2 \in \mathbb{R}^{10}$. -/
  b2 : Fin 10 → ℝ
  /-- First hidden-layer bias vector $b_1 \in \mathbb{R}^{10}$. -/
  b1 : Fin 10 → ℝ
  /-- Input-layer bias vector $b_0 \in \mathbb{R}^{10}$. -/
  b0 : Fin 10 → ℝ

instance : Zero DNNParams := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add DNNParams := ⟨fun P Q ↦ ⟨P.w5 + Q.w5, P.W4 + Q.W4, P.W3 + Q.W3, P.W2 + Q.W2,
  P.W1 + Q.W1, P.W0 + Q.W0, P.b5 + Q.b5, P.b4 + Q.b4, P.b3 + Q.b3, P.b2 + Q.b2, P.b1 + Q.b1,
  P.b0 + Q.b0⟩⟩
instance : Neg DNNParams := ⟨fun P ↦ ⟨-P.w5, -P.W4, -P.W3, -P.W2, -P.W1, -P.W0, -P.b5, -P.b4,
  -P.b3, -P.b2, -P.b1, -P.b0⟩⟩
instance : Sub DNNParams := ⟨fun P Q ↦ ⟨P.w5 - Q.w5, P.W4 - Q.W4, P.W3 - Q.W3, P.W2 - Q.W2,
  P.W1 - Q.W1, P.W0 - Q.W0, P.b5 - Q.b5, P.b4 - Q.b4, P.b3 - Q.b3, P.b2 - Q.b2, P.b1 - Q.b1,
  P.b0 - Q.b0⟩⟩
instance : SMul ℕ DNNParams := ⟨fun n P ↦ ⟨n • P.w5, n • P.W4, n • P.W3, n • P.W2, n • P.W1,
  n • P.W0, n • P.b5, n • P.b4, n • P.b3, n • P.b2, n • P.b1, n • P.b0⟩⟩
instance : SMul ℤ DNNParams := ⟨fun z P ↦ ⟨z • P.w5, z • P.W4, z • P.W3, z • P.W2, z • P.W1,
  z • P.W0, z • P.b5, z • P.b4, z • P.b3, z • P.b2, z • P.b1, z • P.b0⟩⟩
instance : SMul ℝ DNNParams := ⟨fun r P ↦ ⟨r • P.w5, r • P.W4, r • P.W3, r • P.W2, r • P.W1,
  r • P.W0, r • P.b5, r • P.b4, r • P.b3, r • P.b2, r • P.b1, r • P.b0⟩⟩

instance : AddCommGroup DNNParams where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n P := n • P
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z P := z • P
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ DNNParams where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul r s _ := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r _ _ := by ext <;> exact smul_add r _ _
  add_smul r s _ := by ext <;> exact add_smul r s _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Structured coordinate index for
$(w_5, W_4, W_3, W_2, W_1, W_0, b_5, b_4, b_3, b_2, b_1, b_0)$. -/
inductive DNNParamIndex where
  | w5 (i : Fin 10) | W4 (i j : Fin 10) | W3 (i j : Fin 10)
  | W2 (i j : Fin 10) | W1 (i j : Fin 10) | W0 (i : Fin 10)
  | b5 | b4 (i : Fin 10) | b3 (i : Fin 10)
  | b2 (i : Fin 10) | b1 (i : Fin 10) | b0 (i : Fin 10)
  deriving DecidableEq

/-- Block-ordered flattening map sending each structured `DNNParamIndex` to `Fin 471`. -/
def dnnParamIndexToFin : DNNParamIndex → Fin 471
  | .w5 i => ⟨i.1, by omega⟩
  | .W4 i j => ⟨10 + 10 * i.1 + j.1, by omega⟩
  | .W3 i j => ⟨110 + 10 * i.1 + j.1, by omega⟩
  | .W2 i j => ⟨210 + 10 * i.1 + j.1, by omega⟩
  | .W1 i j => ⟨310 + 10 * i.1 + j.1, by omega⟩
  | .W0 i => ⟨410 + i.1, by omega⟩
  | .b5 => ⟨420, by decide⟩
  | .b4 i => ⟨421 + i.1, by omega⟩
  | .b3 i => ⟨431 + i.1, by omega⟩
  | .b2 i => ⟨441 + i.1, by omega⟩
  | .b1 i => ⟨451 + i.1, by omega⟩
  | .b0 i => ⟨461 + i.1, by omega⟩

/-- Inverse un-flattening map from `Fin 471` to `DNNParamIndex`. -/
def finToDNNParamIndex (k : Fin 471) : DNNParamIndex :=
  if h0 : k.1 < 10 then .w5 ⟨k.1, h0⟩
  else if _ : k.1 < 110 then .W4 ⟨(k.1 - 10) / 10, by omega⟩ ⟨(k.1 - 10) % 10, by omega⟩
  else if _ : k.1 < 210 then .W3 ⟨(k.1 - 110) / 10, by omega⟩ ⟨(k.1 - 110) % 10, by omega⟩
  else if _ : k.1 < 310 then .W2 ⟨(k.1 - 210) / 10, by omega⟩ ⟨(k.1 - 210) % 10, by omega⟩
  else if _ : k.1 < 410 then .W1 ⟨(k.1 - 310) / 10, by omega⟩ ⟨(k.1 - 310) % 10, by omega⟩
  else if _ : k.1 < 420 then .W0 ⟨k.1 - 410, by omega⟩
  else if _ : k.1 < 421 then .b5
  else if _ : k.1 < 431 then .b4 ⟨k.1 - 421, by omega⟩
  else if _ : k.1 < 441 then .b3 ⟨k.1 - 431, by omega⟩
  else if _ : k.1 < 451 then .b2 ⟨k.1 - 441, by omega⟩
  else if _ : k.1 < 461 then .b1 ⟨k.1 - 451, by omega⟩
  else .b0 ⟨k.1 - 461, by omega⟩

/-- Explicit bijection between `DNNParamIndex` and `Fin 471` in block order
$(w_5, W_4, W_3, W_2, W_1, W_0, b_5, b_4, b_3, b_2, b_1, b_0)$. -/
def dnnParamIndexEquiv : DNNParamIndex ≃ Fin dnnParamDim where
  toFun := dnnParamIndexToFin
  invFun := finToDNNParamIndex
  left_inv idx := by
    cases idx with
    | w5 i =>
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_left i.2]
    | W4 i j =>
      have hi := i.2; have hj := j.2
      have hge : 10 ≤ 10 + 10 * i.1 + j.1 := (Nat.le_add_right 10 _).trans (Nat.le_add_right _ _)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left (by omega)]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
    | W3 i j =>
      have hi := i.2; have hj := j.2
      have hge : 110 ≤ 110 + 10 * i.1 + j.1 := (Nat.le_add_right 110 _).trans (Nat.le_add_right _ _)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left (by omega)]
      congr 1 <;> apply Fin.ext <;> simp <;> omega
    | W2 i j =>
      have hi := i.2; have hj := j.2
      have hge : 210 ≤ 210 + 10 * i.1 + j.1 := (Nat.le_add_right 210 _).trans (Nat.le_add_right _ _)
      have hlt : 210 + 10 * i.1 + j.1 < 310 :=
        Nat.add_assoc 210 _ _ ▸ Nat.add_lt_add_left (by omega : 10 * i.1 + j.1 < 100) 210
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt]
      have hfst : (⟨(210 + 10 * i.1 + j.1 - 210) / 10,
          by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega⟩ : Fin 10) = i :=
        Fin.ext (by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega)
      have hsnd : (⟨(210 + 10 * i.1 + j.1 - 210) % 10,
          by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega⟩ : Fin 10) = j :=
        Fin.ext (by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega)
      rw [hfst, hsnd]
    | W1 i j =>
      have hi := i.2; have hj := j.2
      have hge : 310 ≤ 310 + 10 * i.1 + j.1 := (Nat.le_add_right 310 _).trans (Nat.le_add_right _ _)
      have hlt : 310 + 10 * i.1 + j.1 < 410 :=
        Nat.add_assoc 310 _ _ ▸ Nat.add_lt_add_left (by omega : 10 * i.1 + j.1 < 100) 310
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt]
      have hfst : (⟨(310 + 10 * i.1 + j.1 - 310) / 10,
          by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega⟩ : Fin 10) = i :=
        Fin.ext (by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega)
      have hsnd : (⟨(310 + 10 * i.1 + j.1 - 310) % 10,
          by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega⟩ : Fin 10) = j :=
        Fin.ext (by simp only [Nat.add_assoc, Nat.add_sub_cancel_left]; omega)
      rw [hfst, hsnd]
    | W0 i =>
      have hge : 410 ≤ 410 + i.1 := Nat.le_add_right 410 _
      have hlt : 410 + i.1 < 420 :=
        Nat.le_trans (Nat.add_le_add_left i.2 410) (Nat.le_of_ble_eq_true rfl)
      have heq : (⟨410 + i.1 - 410, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 410 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt, heq]
    | b5 =>
      have hlt : 420 < 421 := Nat.le_of_ble_eq_true rfl
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_right (Nat.not_lt.mpr (Nat.le_of_ble_eq_true rfl)),
        dite_eq_left hlt]
    | b4 i =>
      have hge : 421 ≤ 421 + i.1 := Nat.le_add_right 421 _
      have hlt : 421 + i.1 < 431 :=
        Nat.le_trans (Nat.add_le_add_left i.2 421) (Nat.le_of_ble_eq_true rfl)
      have heq : (⟨421 + i.1 - 421, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 421 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt, heq]
    | b3 i =>
      have hge : 431 ≤ 431 + i.1 := Nat.le_add_right 431 _
      have hlt : 431 + i.1 < 441 :=
        Nat.le_trans (Nat.add_le_add_left i.2 431) (Nat.le_of_ble_eq_true rfl)
      have heq : (⟨431 + i.1 - 431, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 431 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt, heq]
    | b2 i =>
      have hge : 441 ≤ 441 + i.1 := Nat.le_add_right 441 _
      have hlt : 441 + i.1 < 451 :=
        Nat.le_trans (Nat.add_le_add_left i.2 441) (Nat.le_of_ble_eq_true rfl)
      have heq : (⟨441 + i.1 - 441, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 441 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt, heq]
    | b1 i =>
      have hge : 451 ≤ 451 + i.1 := Nat.le_add_right 451 _
      have hlt : 451 + i.1 < 461 :=
        Nat.le_trans (Nat.add_le_add_left i.2 451) (Nat.le_of_ble_eq_true rfl)
      have heq : (⟨451 + i.1 - 451, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 451 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), dite_eq_left hlt, heq]
    | b0 i =>
      have hge : 461 ≤ 461 + i.1 := Nat.le_add_right 461 _
      have heq : (⟨461 + i.1 - 461, by simp [i.2]⟩ : Fin 10) = i :=
        Fin.ext (Nat.add_sub_cancel_left 461 i.1)
      dsimp only [dnnParamIndexToFin, finToDNNParamIndex]
      rw [dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr (le_trans (Nat.le_of_ble_eq_true rfl) hge)),
        dite_eq_right (Nat.not_lt.mpr hge), heq]
  right_inv k := by
    apply Fin.ext
    dsimp only [finToDNNParamIndex]
    rcases lt_or_ge k.1 10 with h0 | h0
    · rw [dite_eq_left h0]; dsimp only [dnnParamIndexToFin]
    have h0' : ¬ k.1 < 10 := Nat.not_lt.mpr h0
    rcases lt_or_ge k.1 110 with h1 | h1
    · rw [dite_eq_right h0', dite_eq_left h1]; dsimp only [dnnParamIndexToFin]; omega
    have h1' : ¬ k.1 < 110 := Nat.not_lt.mpr h1
    rcases lt_or_ge k.1 210 with h2 | h2
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_left h2]
      dsimp only [dnnParamIndexToFin]; omega
    have h2' : ¬ k.1 < 210 := Nat.not_lt.mpr h2
    rcases lt_or_ge k.1 310 with h3 | h3
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_left h3]
      dsimp only [dnnParamIndexToFin]; omega
    have h3' : ¬ k.1 < 310 := Nat.not_lt.mpr h3
    rcases lt_or_ge k.1 410 with h4 | h4
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_left h4]
      dsimp only [dnnParamIndexToFin]; omega
    have h4' : ¬ k.1 < 410 := Nat.not_lt.mpr h4
    rcases lt_or_ge k.1 420 with h5 | h5
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_left h5]
      dsimp only [dnnParamIndexToFin]; omega
    have h5' : ¬ k.1 < 420 := Nat.not_lt.mpr h5
    rcases lt_or_ge k.1 421 with h6 | h6
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_right h5', dite_eq_left h6]
      dsimp only [dnnParamIndexToFin]; omega
    have h6' : ¬ k.1 < 421 := Nat.not_lt.mpr h6
    rcases lt_or_ge k.1 431 with h7 | h7
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_right h5', dite_eq_right h6', dite_eq_left h7]
      dsimp only [dnnParamIndexToFin]; omega
    have h7' : ¬ k.1 < 431 := Nat.not_lt.mpr h7
    rcases lt_or_ge k.1 441 with h8 | h8
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_right h5', dite_eq_right h6', dite_eq_right h7',
        dite_eq_left h8]
      dsimp only [dnnParamIndexToFin]; omega
    have h8' : ¬ k.1 < 441 := Nat.not_lt.mpr h8
    rcases lt_or_ge k.1 451 with h9 | h9
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_right h5', dite_eq_right h6', dite_eq_right h7',
        dite_eq_right h8', dite_eq_left h9]
      dsimp only [dnnParamIndexToFin]; omega
    have h9' : ¬ k.1 < 451 := Nat.not_lt.mpr h9
    rcases lt_or_ge k.1 461 with h10 | h10
    · rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
        dite_eq_right h4', dite_eq_right h5', dite_eq_right h6', dite_eq_right h7',
        dite_eq_right h8', dite_eq_right h9', dite_eq_left h10]
      dsimp only [dnnParamIndexToFin]; omega
    have h10' : ¬ k.1 < 461 := Nat.not_lt.mpr h10
    rw [dite_eq_right h0', dite_eq_right h1', dite_eq_right h2', dite_eq_right h3',
      dite_eq_right h4', dite_eq_right h5', dite_eq_right h6', dite_eq_right h7',
      dite_eq_right h8', dite_eq_right h9', dite_eq_right h10']
    dsimp only [dnnParamIndexToFin]; omega

instance : Fintype DNNParamIndex := Fintype.ofEquiv (Fin dnnParamDim) dnnParamIndexEquiv.symm

/-- The structured deep neural network index set has cardinality $471$. -/
theorem card_dnnParamIndex : Fintype.card DNNParamIndex = 471 :=
  (Fintype.card_congr dnnParamIndexEquiv).trans (Fintype.card_fin 471)

/-- Flattened coordinate index `420 : Fin 471` corresponding to the scalar output bias $b_5$. -/
def dnnOutputBiasIdx : Fin dnnParamDim := ⟨420, by decide⟩

theorem dnnOutputBiasIdx_def : dnnOutputBiasIdx = ⟨420, by decide⟩ := by rfl

@[simp, grind =]
theorem dnnParamIndexEquiv_b5 : dnnParamIndexEquiv .b5 = dnnOutputBiasIdx := by rfl

@[simp, grind =]
theorem dnnParamIndexEquiv_symm_outputBiasIdx :
    dnnParamIndexEquiv.symm dnnOutputBiasIdx = .b5 :=
  dnnParamIndexEquiv.symm_apply_apply .b5

/-- Read a scalar parameter entry from `DNNParams` at `DNNParamIndex`. -/
def DNNParams.coord (P : DNNParams) : DNNParamIndex → ℝ
  | .w5 i => P.w5 i | .W4 i j => P.W4 i j | .W3 i j => P.W3 i j
  | .W2 i j => P.W2 i j | .W1 i j => P.W1 i j | .W0 i => P.W0 i
  | .b5 => P.b5 | .b4 i => P.b4 i | .b3 i => P.b3 i
  | .b2 i => P.b2 i | .b1 i => P.b1 i | .b0 i => P.b0 i

/-- Assemble `DNNParams` from a scalar lookup table on `DNNParamIndex`. -/
def DNNParams.ofCoord (f : DNNParamIndex → ℝ) : DNNParams :=
  ⟨fun i ↦ f (.w5 i), Matrix.of fun i j ↦ f (.W4 i j), Matrix.of fun i j ↦ f (.W3 i j),
    Matrix.of fun i j ↦ f (.W2 i j), Matrix.of fun i j ↦ f (.W1 i j), fun i ↦ f (.W0 i),
    f .b5, fun i ↦ f (.b4 i), fun i ↦ f (.b3 i), fun i ↦ f (.b2 i), fun i ↦ f (.b1 i),
    fun i ↦ f (.b0 i)⟩

/-- Explicit $\mathbb{R}$-linear equivalence flattening `DNNParams` onto
`EuclideanSpace ℝ (Fin 471)` in block order
$(w_5, W_4, W_3, W_2, W_1, W_0, b_5, b_4, b_3, b_2, b_1, b_0)$. -/
noncomputable def dnnParamsEquiv : DNNParams ≃ₗ[ℝ] EuclideanSpace ℝ (Fin dnnParamDim) where
  toFun P := WithLp.toLp 2 fun k ↦ P.coord (dnnParamIndexEquiv.symm k)
  invFun θ := DNNParams.ofCoord fun idx ↦ θ (dnnParamIndexEquiv idx)
  map_add' P Q := by
    ext k
    change (P + Q).coord (dnnParamIndexEquiv.symm k) =
      P.coord (dnnParamIndexEquiv.symm k) + Q.coord (dnnParamIndexEquiv.symm k)
    cases dnnParamIndexEquiv.symm k <;> rfl
  map_smul' r P := by
    ext k
    change (r • P).coord (dnnParamIndexEquiv.symm k) = r * P.coord (dnnParamIndexEquiv.symm k)
    cases dnnParamIndexEquiv.symm k <;> rfl
  left_inv P := by ext <;> simp [DNNParams.ofCoord, DNNParams.coord]
  right_inv θ := by
    ext k
    change (DNNParams.ofCoord fun idx ↦ θ (dnnParamIndexEquiv idx)).coord
      (dnnParamIndexEquiv.symm k) = θ k
    generalize hidx : dnnParamIndexEquiv.symm k = idx
    have hk : dnnParamIndexEquiv idx = k :=
      (congrArg dnnParamIndexEquiv hidx).symm.trans (dnnParamIndexEquiv.apply_symm_apply k)
    cases idx <;> simp [DNNParams.ofCoord, DNNParams.coord, hk]

@[simp, grind =]
theorem dnnParamsEquiv_apply_outputBiasIdx (P : DNNParams) :
    dnnParamsEquiv P dnnOutputBiasIdx = P.b5 := by
  change P.coord (dnnParamIndexEquiv.symm dnnOutputBiasIdx) = P.b5
  rw [dnnParamIndexEquiv_symm_outputBiasIdx]; rfl

@[simp, grind =]
theorem dnnParamsEquiv_symm_b5 (θ : EuclideanSpace ℝ (Fin dnnParamDim)) :
    (dnnParamsEquiv.symm θ).b5 = θ dnnOutputBiasIdx := by rfl

@[simp, grind =]
theorem dnnParamsEquiv_symm_w5 (θ : EuclideanSpace ℝ (Fin dnnParamDim)) (i : Fin 10) :
    (dnnParamsEquiv.symm θ).w5 i = θ (dnnParamIndexEquiv (.w5 i)) := by rfl

/-- Scalar hyperbolic-tangent activation $\sigma(z) := \tanh(z)$. -/
noncomputable def dnnActivation (z : ℝ) : ℝ := Real.tanh z

theorem dnnActivation_def (z : ℝ) : dnnActivation z = Real.tanh z := by rfl

@[simp, grind =]
theorem dnnActivation_apply (z : ℝ) : dnnActivation z = Real.tanh z := by rfl

theorem dnnActivation_zero : dnnActivation 0 = 0 := by
  simp [dnnActivation, Real.tanh_eq_sinh_div_cosh]

/-- Smoothness ($C^\infty$) of `Real.tanh` and `dnnActivation` on $\mathbb{R}$. -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

theorem contDiff_dnnActivation {n : WithTop ℕ∞} : ContDiff ℝ n dnnActivation := contDiff_tanh

/-- Hidden-layer states $z_1, z_2, z_3, z_4 \in \mathbb{R}^{10}$ and output activation
$\sigma(W_4 z_4(t) + b_4) \in \mathbb{R}^{10}$ for $z_0 := t$. -/
noncomputable def dnnZ1 (P : DNNParams) (t : ℝ) : Fin 10 → ℝ :=
  fun i ↦ dnnActivation (P.W0 i * t + P.b0 i)

/-- Second hidden-layer activation vector $z_2(t) = \sigma(W_1 z_1(t) + b_1) \in \mathbb{R}^{10}$.
-/
noncomputable def dnnZ2 (P : DNNParams) (t : ℝ) : Fin 10 → ℝ :=
  fun i ↦ dnnActivation ((P.W1 *ᵥ dnnZ1 P t) i + P.b1 i)

/-- Third hidden-layer activation vector $z_3(t) = \sigma(W_2 z_2(t) + b_2) \in \mathbb{R}^{10}$. -/
noncomputable def dnnZ3 (P : DNNParams) (t : ℝ) : Fin 10 → ℝ :=
  fun i ↦ dnnActivation ((P.W2 *ᵥ dnnZ2 P t) i + P.b2 i)

/-- Fourth hidden-layer activation vector $z_4(t) = \sigma(W_3 z_3(t) + b_3) \in \mathbb{R}^{10}$.
-/
noncomputable def dnnZ4 (P : DNNParams) (t : ℝ) : Fin 10 → ℝ :=
  fun i ↦ dnnActivation ((P.W3 *ᵥ dnnZ3 P t) i + P.b3 i)

/-- Fifth-stage $\tanh$ activation vector $\sigma(W_4 z_4(t) + b_4) \in \mathbb{R}^{10}$. -/
noncomputable def dnnOutAct (P : DNNParams) (t : ℝ) : Fin 10 → ℝ :=
  fun i ↦ dnnActivation ((P.W4 *ᵥ dnnZ4 P t) i + P.b4 i)

/-- Indexed activation profile $(z_1, z_2, z_3, z_4, \sigma(W_4 z_4 + b_4))$ across all five
$\tanh$ stages of the network. -/
noncomputable def dnnHidden (P : DNNParams) (t : ℝ) : Fin 5 → (Fin 10 → ℝ) :=
  ![dnnZ1 P t, dnnZ2 P t, dnnZ3 P t, dnnZ4 P t, dnnOutAct P t]

theorem dnnHidden_def (P : DNNParams) (t : ℝ) :
    dnnHidden P t = ![dnnZ1 P t, dnnZ2 P t, dnnZ3 P t, dnnZ4 P t, dnnOutAct P t] := by rfl

@[simp, grind =]
theorem dnnHidden_zero (P : DNNParams) (t : ℝ) : dnnHidden P t 0 = dnnZ1 P t := by rfl
@[simp, grind =]
theorem dnnHidden_one (P : DNNParams) (t : ℝ) : dnnHidden P t 1 = dnnZ2 P t := by rfl
@[simp, grind =]
theorem dnnHidden_two (P : DNNParams) (t : ℝ) : dnnHidden P t 2 = dnnZ3 P t := by rfl
@[simp, grind =]
theorem dnnHidden_three (P : DNNParams) (t : ℝ) : dnnHidden P t 3 = dnnZ4 P t := by rfl
@[simp, grind =]
theorem dnnHidden_four (P : DNNParams) (t : ℝ) : dnnHidden P t 4 = dnnOutAct P t := by rfl

/-- Evaluation $u_P(t) = w_5^\top \sigma(W_4 z_4(t) + b_4) + b_5$ of the structured network. -/
noncomputable def dnnEval (P : DNNParams) (t : ℝ) : ℝ := P.w5 ⬝ᵥ dnnOutAct P t + P.b5

theorem dnnEval_def (P : DNNParams) (t : ℝ) : dnnEval P t = P.w5 ⬝ᵥ dnnOutAct P t + P.b5 := by rfl

/-- Flattened $471$-parameter deep neural network control
$u_\theta(t) = w_5^\top \sigma(W_4 z_4(t) + b_4) + b_5$ for $\theta \in \mathbb{R}^{471}$. -/
noncomputable def dnnControl (θ : EuclideanSpace ℝ (Fin dnnParamDim)) (t : ℝ) : ℝ :=
  dnnEval (dnnParamsEquiv.symm θ) t

theorem dnnControl_def (θ : EuclideanSpace ℝ (Fin dnnParamDim)) (t : ℝ) :
    dnnControl θ t =
      (dnnParamsEquiv.symm θ).w5 ⬝ᵥ dnnOutAct (dnnParamsEquiv.symm θ) t +
        (dnnParamsEquiv.symm θ).b5 := by rfl

@[simp, grind =]
theorem dnnControl_apply (θ : EuclideanSpace ℝ (Fin dnnParamDim)) (t : ℝ) :
    dnnControl θ t = dnnEval (dnnParamsEquiv.symm θ) t := by rfl

private noncomputable def paramProjCLM (k : Fin dnnParamDim) :
    EuclideanSpace ℝ (Fin dnnParamDim) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma contDiff_paramCoord (k : Fin dnnParamDim) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦ p.1 k) :=
  (paramProjCLM k).contDiff.comp contDiff_fst

private lemma contDiff_layerStep
    (wIdx : Fin 10 → Fin 10 → Fin dnnParamDim) (bIdx : Fin 10 → Fin dnnParamDim)
    {z : (EuclideanSpace ℝ (Fin dnnParamDim) × ℝ) → Fin 10 → ℝ}
    (hz : ∀ j : Fin 10, ContDiff ℝ ∞ (fun p ↦ z p j)) (i : Fin 10) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦
      dnnActivation ((∑ j : Fin 10, p.1 (wIdx i j) * z p j) + p.1 (bIdx i))) :=
  contDiff_dnnActivation.comp
    ((ContDiff.sum fun j _ ↦ (contDiff_paramCoord (wIdx i j)).mul (hz j)).add
      (contDiff_paramCoord (bIdx i)))

private lemma contDiff_dnnOutAct_coord (i : Fin 10) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦
      dnnOutAct (dnnParamsEquiv.symm p.1) p.2 i) := by
  have hz1 : ∀ j, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦
      dnnZ1 (dnnParamsEquiv.symm p.1) p.2 j) := fun j ↦
    contDiff_dnnActivation.comp
      (((contDiff_paramCoord (dnnParamIndexEquiv (.W0 j))).mul contDiff_snd).add
        (contDiff_paramCoord (dnnParamIndexEquiv (.b0 j))))
  have hz2 := contDiff_layerStep (fun r s ↦ dnnParamIndexEquiv (.W1 r s))
    (fun r ↦ dnnParamIndexEquiv (.b1 r)) hz1
  have hz3 := contDiff_layerStep (fun r s ↦ dnnParamIndexEquiv (.W2 r s))
    (fun r ↦ dnnParamIndexEquiv (.b2 r)) hz2
  have hz4 := contDiff_layerStep (fun r s ↦ dnnParamIndexEquiv (.W3 r s))
    (fun r ↦ dnnParamIndexEquiv (.b3 r)) hz3
  exact contDiff_layerStep (fun r s ↦ dnnParamIndexEquiv (.W4 r s))
    (fun r ↦ dnnParamIndexEquiv (.b4 r)) hz4 i

/-- Joint $C^\infty$ smoothness of $(\theta, t) \mapsto u_\theta(t)$ on
`EuclideanSpace ℝ (Fin 471) × ℝ`. -/
theorem contDiff_dnnControl :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦ dnnControl p.1 p.2) := by
  have hsum : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦
      (∑ i : Fin 10, p.1 (dnnParamIndexEquiv (.w5 i)) *
        dnnOutAct (dnnParamsEquiv.symm p.1) p.2 i) + p.1 dnnOutputBiasIdx) :=
    (ContDiff.sum fun i _ ↦
      (contDiff_paramCoord (dnnParamIndexEquiv (.w5 i))).mul
        (contDiff_dnnOutAct_coord i)).add (contDiff_paramCoord dnnOutputBiasIdx)
  have heq : (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦
      (∑ i : Fin 10, p.1 (dnnParamIndexEquiv (.w5 i)) *
        dnnOutAct (dnnParamsEquiv.symm p.1) p.2 i) + p.1 dnnOutputBiasIdx) =
      fun p ↦ dnnControl p.1 p.2 := funext fun p ↦ by simp [dnnControl, dnnEval, dotProduct]
  exact heq ▸ hsum

/-- Joint $C^1$ regularity of $(\theta, t) \mapsto u_\theta(t)$. -/
theorem contDiff_dnnControl_one :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin dnnParamDim) × ℝ ↦ dnnControl p.1 p.2) :=
  contDiff_dnnControl.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)

/-- Benchmark parameter vector $\theta^*(u_0) = u_0 e_{b_5} \in \mathbb{R}^{471}$ with all weights
and hidden biases set to $0$ and scalar output bias $b_5 = u_0$. -/
noncomputable def constBiasDNNParam (u₀ : ℝ) : EuclideanSpace ℝ (Fin dnnParamDim) :=
  EuclideanSpace.single dnnOutputBiasIdx u₀

theorem constBiasDNNParam_def (u₀ : ℝ) :
    constBiasDNNParam u₀ = EuclideanSpace.single dnnOutputBiasIdx u₀ := by rfl

@[simp, grind =]
theorem dnnParamsEquiv_symm_constBiasDNNParam (u₀ : ℝ) :
    dnnParamsEquiv.symm (constBiasDNNParam u₀) =
      { w5 := 0, W4 := 0, W3 := 0, W2 := 0, W1 := 0, W0 := 0,
        b5 := u₀, b4 := 0, b3 := 0, b2 := 0, b1 := 0, b0 := 0 } := by
  apply dnnParamsEquiv.injective
  rw [dnnParamsEquiv.apply_symm_apply]
  ext k
  change (EuclideanSpace.single dnnOutputBiasIdx u₀) k =
    DNNParams.coord _ (dnnParamIndexEquiv.symm k)
  rw [PiLp.single_apply]
  split_ifs with hk
  · subst hk; rw [dnnParamIndexEquiv_symm_outputBiasIdx]; rfl
  · generalize hidx : dnnParamIndexEquiv.symm k = idx
    have hne : idx ≠ .b5 := by
      rintro rfl
      exact hk ((congrArg dnnParamIndexEquiv hidx).symm.trans
        (dnnParamIndexEquiv.apply_symm_apply k)).symm
    cases idx <;> first | exact absurd rfl hne | rfl

/-- At $\theta^*(u_0)$, the network evaluates identically to the constant control $u_0$. -/
theorem dnnControl_constBiasDNNParam (u₀ t : ℝ) :
    dnnControl (constBiasDNNParam u₀) t = u₀ := by
  simp [dnnControl, dnnEval]

/-- Exact parameter gradient of $\theta \mapsto u_\theta(t)$ at $\theta^*(u_0)$: because
$w_5 = 0$ and $\sigma(W_4 z_4(t) + b_4) = \tanh(0) = 0$ both vanish at $\theta^*(u_0)$, the
product rule annihilates every weight and hidden-bias derivative, leaving $e_{b_5}$. -/
theorem hasGradientAt_dnnControl_constBiasDNNParam (u₀ t : ℝ) :
    HasGradientAt (fun θ ↦ dnnControl θ t) (EuclideanSpace.single dnnOutputBiasIdx 1)
      (constBiasDNNParam u₀) := by
  set θ₀ := constBiasDNNParam u₀
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm (i : Fin 10) :
      HasFDerivAt (𝕜 := ℝ) (fun θ : EuclideanSpace ℝ (Fin dnnParamDim) ↦
        θ (dnnParamIndexEquiv (.w5 i)) * dnnOutAct (dnnParamsEquiv.symm θ) t i) 0 θ₀ := by
    let f₁ : EuclideanSpace ℝ (Fin dnnParamDim) → ℝ := fun θ ↦ θ (dnnParamIndexEquiv (.w5 i))
    let f₂ : EuclideanSpace ℝ (Fin dnnParamDim) → ℝ :=
      fun θ ↦ dnnOutAct (dnnParamsEquiv.symm θ) t i
    have hf₁ : HasFDerivAt f₁ (paramProjCLM (dnnParamIndexEquiv (.w5 i))) θ₀ :=
      (paramProjCLM (dnnParamIndexEquiv (.w5 i))).hasFDerivAt
    have hf₂_cd : ContDiff ℝ ∞ f₂ :=
      (contDiff_dnnOutAct_coord i).comp
        (f := fun θ : EuclideanSpace ℝ (Fin dnnParamDim) ↦ (θ, t))
        (contDiff_id.prodMk contDiff_const)
    have hf₂ : HasFDerivAt f₂ (fderiv ℝ f₂ θ₀) θ₀ :=
      (hf₂_cd.differentiable (by decide) θ₀).hasFDerivAt
    have hf₁0 : f₁ θ₀ = 0 :=
      congrFun (congrArg DNNParams.w5 (dnnParamsEquiv_symm_constBiasDNNParam u₀)) i
    have hf₂0 : f₂ θ₀ = 0 := by simp [f₂, θ₀, dnnOutAct]
    have hmul := hf₁.mul hf₂
    rw [hf₁0, hf₂0, zero_smul, zero_smul, add_zero] at hmul
    exact hmul
  have hsum : HasFDerivAt (𝕜 := ℝ) (fun θ : EuclideanSpace ℝ (Fin dnnParamDim) ↦
      ∑ i : Fin 10, θ (dnnParamIndexEquiv (.w5 i)) *
        dnnOutAct (dnnParamsEquiv.symm θ) t i) 0 θ₀ := by
    exact ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦
        (Finset.sum_apply θ Finset.univ fun i (θ' : EuclideanSpace ℝ (Fin dnnParamDim)) ↦
          θ' (dnnParamIndexEquiv (.w5 i)) *
            dnnOutAct (dnnParamsEquiv.symm θ') t i).symm)).congr_fderiv
      (Finset.sum_const_zero)
  have hb5 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin dnnParamDim) ↦ θ dnnOutputBiasIdx)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dnnParamDim))
        (EuclideanSpace.single dnnOutputBiasIdx 1)) θ₀ := by
    refine (paramProjCLM dnnOutputBiasIdx).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [paramProjCLM, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  refine (hsum.add hb5).congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_) |>.congr_fderiv
    (zero_add _)
  simp [dnnControl, dnnEval, dotProduct]

theorem gradient_dnnControl_constBiasDNNParam (u₀ t : ℝ) :
    gradient (fun θ ↦ dnnControl θ t) (constBiasDNNParam u₀) =
      EuclideanSpace.single dnnOutputBiasIdx 1 :=
  (hasGradientAt_dnnControl_constBiasDNNParam u₀ t).gradient

end DNNArchitecture

/-! ### Section 2: Parameterized Controls, Open Admissible Domain, Forward ODE, and Loss -/

section ParameterizedForwardAndLoss

variable {m : ℕ} {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
  {uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin m)}

/-- Open set of parameters $\theta \in \mathbb{R}^m$ keeping $u_\theta(t) \in D \cap (-\infty, 1)$
across $[0, T]$. -/
def admissibleParamSet (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (D : Set ℝ) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {θ | ∀ t ∈ Icc 0 T, uParam θ t ∈ D ∩ Iio 1}

theorem admissibleParamSet_def (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (D : Set ℝ) (T : ℝ) :
    admissibleParamSet uParam D T = {θ | ∀ t ∈ Icc 0 T, uParam θ t ∈ D ∩ Iio 1} := by rfl

@[simp, grind =]
theorem mem_admissibleParamSet_iff :
    θ ∈ admissibleParamSet uParam D T ↔ ∀ t ∈ Icc 0 T, uParam θ t ∈ D ∩ Iio 1 := Iff.rfl

/-- Compactness of $[0, T]$ makes `admissibleParamSet uParam D T` open whenever $D$ is open and
$(\theta, t) \mapsto u_\theta(t)$ is jointly continuous. -/
theorem isOpen_admissibleParamSet (hOpen : IsOpen D)
    (hCont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam p.1 p.2)) :
    IsOpen (admissibleParamSet uParam D T) := by
  rw [isOpen_iff_forall_mem_open]
  intro θ hθ
  let Ω : Set (EuclideanSpace ℝ (Fin m) × ℝ) := (fun p ↦ uParam p.1 p.2) ⁻¹' (D ∩ Iio 1)
  have hsub : ({θ} : Set (EuclideanSpace ℝ (Fin m))) ×ˢ Icc 0 T ⊆ Ω := by
    rintro ⟨θ', t⟩ ⟨hθ', ht⟩
    have hθ_eq : θ' = θ := mem_singleton_iff.mp hθ'
    change uParam θ' t ∈ D ∩ Iio 1
    rw [hθ_eq]; exact hθ t ht
  obtain ⟨U, V, hU_open, -, hθU, hTV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc
      ((hOpen.inter isOpen_Iio).preimage hCont) hsub
  exact ⟨U, fun θ' hθ' t ht ↦ hUV (mk_mem_prod hθ' (hTV ht)), hU_open, hθU (mem_singleton θ)⟩

theorem isOpen_admissibleParamSet_dnnControl (hOpen : IsOpen D) :
    IsOpen (admissibleParamSet dnnControl D T) :=
  isOpen_admissibleParamSet hOpen contDiff_dnnControl.continuous

theorem constBiasDNNParam_mem_admissibleParamSet {u₀ : ℝ} (huD : u₀ ∈ D) (hu1 : u₀ < 1) :
    constBiasDNNParam u₀ ∈ admissibleParamSet dnnControl D T := fun t _ ↦ by
  rw [dnnControl_constBiasDNNParam]; exact ⟨huD, hu1⟩

theorem isClassicalAdmissibleControl_dnnControl_constBiasDNNParam (T : ℝ) {u₀ : ℝ}
    (hu0 : 0 ≤ u₀) (hu1 : u₀ < 1) :
    IsClassicalAdmissibleControl T (dnnControl (constBiasDNNParam u₀)) :=
  ⟨continuousOn_const.congr fun t _ ↦ dnnControl_constBiasDNNParam u₀ t,
    fun t _ ↦ by rw [dnnControl_constBiasDNNParam]; exact ⟨hu0, hu1⟩⟩

/-- Forward SIR trajectory $\mathbf{x}_\theta : \mathbb{R} \to \mathbb{R}^3$ on $[0, T]$ driven by
$u_\theta$. -/
noncomputable def nodeForwardTraj (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  sirTraj β γ T x₀ (uParam θ)

theorem nodeForwardTraj_def (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeForwardTraj β γ T x₀ uParam θ = sirTraj β γ T x₀ (uParam θ) := by rfl

@[simp, grind =]
theorem nodeForwardTraj_zero (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeForwardTraj β γ T x₀ uParam θ 0 = x₀ :=
  sirTraj_zero β γ T x₀ (uParam θ)

theorem isClassicalSIRSolution_nodeForwardTraj (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    IsClassicalSIRSolution β γ T (uParam θ) x₀ (nodeForwardTraj β γ T x₀ uParam θ) :=
  isClassicalSIRSolution_sirTraj hT hγ hx₀ hu

theorem continuousOn_nodeForwardTraj (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ContinuousOn (nodeForwardTraj β γ T x₀ uParam θ) (Icc 0 T) :=
  (isClassicalSIRSolution_nodeForwardTraj hT hγ hx₀ hu).2.1

theorem nodeForwardTraj_mem_probSimplex (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, nodeForwardTraj β γ T x₀ uParam θ t ∈ probSimplex :=
  sirTraj_mem_probSimplex hT hγ hx₀ hu.integrableOn_Icc

/-- Reduced parameterized objective functional $\ell(\theta) := J(\mathbf{x}_\theta, u_\theta)$. -/
noncomputable def nodeLoss (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sirObjective lam T c (nodeForwardTraj β γ T x₀ uParam θ) (uParam θ)

theorem nodeLoss_def (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeLoss β γ lam T c x₀ uParam θ =
      sirObjective lam T c (nodeForwardTraj β γ T x₀ uParam θ) (uParam θ) := by rfl

@[simp, grind =]
theorem nodeLoss_apply (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeLoss β γ lam T c x₀ uParam θ =
      x₀ 0 - nodeForwardTraj β γ T x₀ uParam θ T 0 + lam * ∫ t in 0..T, c (uParam θ t) := by
  rw [nodeLoss_def, sirObjective_def, nodeForwardTraj_zero]

theorem nodeLoss_eq_sirObjectiveRunning (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hc : ContinuousOn c D) (hu : ContinuousOn (uParam θ) (Icc 0 T))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    nodeLoss β γ lam T c x₀ uParam θ =
      sirObjectiveRunning β lam T c (nodeForwardTraj β γ T x₀ uParam θ) (uParam θ) := by
  have hcu : ContinuousOn (fun t ↦ c (uParam θ t)) (Icc 0 T) := hc.comp hu fun t ht ↦ (hθ t ht).1
  exact (sirObjectiveRunning_eq_sirObjective_of_isClassical hT hu.integrableOn_Icc
    hcu.integrableOn_Icc (isClassicalSIRSolution_nodeForwardTraj hT hγ hx₀ hu)).symm

end ParameterizedForwardAndLoss

end Papers.arxiv_2311_05738
end
