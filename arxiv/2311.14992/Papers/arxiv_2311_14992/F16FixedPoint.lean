module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiushan Jiang, Li Wang, Dongya Zhao, Ling
   Shi, "Model-free Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic
   Discrete-time Systems", arXiv:2311.14992 (v1), https://arxiv.org/abs/2311.14992. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StochasticH2HInfty.CoupledGARE

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Preconditioned Newton Contraction for Third-Order Coupled Stochastic GAREs

Establishes a division-free 18-dimensional Banach contraction certification theorem for stabilizing
solutions of third-order single-input single-disturbance coupled stochastic generalized algebraic
Riccati equations (GAREs) in Section IV of Jiang, Wang, Zhao, and Shi (`arXiv:2311.14992v1`) under
standard Lean axioms.

Candidate symmetric value matrices $(P_1, P_2) \in S_3(\mathbb{R})^2$ and feedback gains
$(K_1, K_2) \in M_{1 \times 3}(\mathbb{R})^2$ are represented in $\mathbb{R}^{18}$ by their 12
upper-triangular entries and 6 gain entries. Applying `ContractingWith.exists_fixedPoint'` to the
preconditioned polynomial residual map $G(x) = x - M_0 E(x)$ on an $\ell_\infty$ closed ball yields
an exact zero of $E$, from which coupled GARE solvability, definiteness, admissibility, and
closed-loop mean-square asymptotic stability follow algebraically.

## Main declarations

- `Papers.arxiv_2311_14992.symmMat3`, `Papers.arxiv_2311_14992.rowMat3`.
- `Papers.arxiv_2311_14992.unpackP1`, `Papers.arxiv_2311_14992.unpackP2`,
  `Papers.arxiv_2311_14992.unpackK1`, `Papers.arxiv_2311_14992.unpackK2`,
  `Papers.arxiv_2311_14992.pack18`.
- `Papers.arxiv_2311_14992.coupledGAREResidual18`,
  `Papers.arxiv_2311_14992.coupledGAREDiff18`.
- `Papers.arxiv_2311_14992.exists_stabilizingCoupledGARE_fin3_of_contraction`.

## Source correspondence

- `final_version.tex`, Section IV (`final_version.tex:942-957`):
  existence and localization of the stabilizing coupled GARE solution $(P_1^*, K_1^*, P_2^*, K_2^*)$
  for third-order single-input single-disturbance SDLTI systems with $C^\top C = I_3$ and
  $\gamma = 1$.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Topology Matrix NNReal

namespace Papers.arxiv_2311_14992

/-! ### Coordinate Unpacking and Packing on $\mathbb{R}^{18}$ -/

section Coordinates18

private lemma fin1_eq' (i : Fin 1) : i = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) i

private lemma fin3_eq' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  Fin.cases (Or.inl rfl) (fun j ↦ Fin.cases (Or.inr (Or.inl rfl))
    (fun k ↦ Fin.cases (Or.inr (Or.inr rfl)) (fun m ↦ Fin.elim0 m) k) j) i

/-- Symmetric $3 \times 3$ real matrix parameterized by its six upper-triangular entries
$(v_0, v_1, v_2, v_3, v_4, v_5)$ at $((0,0), (0,1), (0,2), (1,1), (1,2), (2,2))$. -/
def symmMat3 (v0 v1 v2 v3 v4 v5 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then v0 else if j.1 = 1 then v1 else v2)
    else if i.1 = 1 then (if j.1 = 0 then v1 else if j.1 = 1 then v3 else v4)
    else (if j.1 = 0 then v2 else if j.1 = 1 then v4 else v5)

/-- Entrywise evaluation of `symmMat3`. -/
@[simp] lemma symmMat3_apply (v0 v1 v2 v3 v4 v5 : ℝ) (i j : Fin 3) :
    symmMat3 v0 v1 v2 v3 v4 v5 i j =
      if i.1 = 0 then (if j.1 = 0 then v0 else if j.1 = 1 then v1 else v2)
      else if i.1 = 1 then (if j.1 = 0 then v1 else if j.1 = 1 then v3 else v4)
      else (if j.1 = 0 then v2 else if j.1 = 1 then v4 else v5) := rfl

/-- Symmetry of `symmMat3`. -/
theorem isSymm_symmMat3 (v0 v1 v2 v3 v4 v5 : ℝ) : (symmMat3 v0 v1 v2 v3 v4 v5).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- $1 \times 3$ real row matrix parameterized by $(w_0, w_1, w_2)$. -/
def rowMat3 (w0 w1 w2 : ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then w0 else if j.1 = 1 then w1 else w2

/-- Entrywise evaluation of `rowMat3`. -/
@[simp] lemma rowMat3_apply (w0 w1 w2 : ℝ) (i : Fin 1) (j : Fin 3) :
    rowMat3 w0 w1 w2 i j = if j.1 = 0 then w0 else if j.1 = 1 then w1 else w2 := rfl

/-- First symmetric value matrix $P_1 \in S_3(\mathbb{R})$ unpacked from coordinates `0..5`. -/
def unpackP1 (x : Fin 18 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmMat3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- Entrywise evaluation of `unpackP1`. -/
@[simp] lemma unpackP1_apply (x : Fin 18 → ℝ) (i j : Fin 3) :
    unpackP1 x i j = symmMat3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i j := rfl

/-- Second symmetric value matrix $P_2 \in S_3(\mathbb{R})$ unpacked from coordinates `6..11`. -/
def unpackP2 (x : Fin 18 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmMat3 (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)

/-- Entrywise evaluation of `unpackP2`. -/
@[simp] lemma unpackP2_apply (x : Fin 18 → ℝ) (i j : Fin 3) :
    unpackP2 x i j = symmMat3 (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) i j := rfl

/-- Disturbance gain $K_1 \in M_{1 \times 3}(\mathbb{R})$ unpacked from coordinates `12..14`. -/
def unpackK1 (x : Fin 18 → ℝ) : Matrix (Fin 1) (Fin 3) ℝ := rowMat3 (x 12) (x 13) (x 14)

/-- Entrywise evaluation of `unpackK1`. -/
@[simp] lemma unpackK1_apply (x : Fin 18 → ℝ) (i : Fin 1) (j : Fin 3) :
    unpackK1 x i j = rowMat3 (x 12) (x 13) (x 14) i j := rfl

/-- Control gain $K_2 \in M_{1 \times 3}(\mathbb{R})$ unpacked from coordinates `15..17`. -/
def unpackK2 (x : Fin 18 → ℝ) : Matrix (Fin 1) (Fin 3) ℝ := rowMat3 (x 15) (x 16) (x 17)

/-- Entrywise evaluation of `unpackK2`. -/
@[simp] lemma unpackK2_apply (x : Fin 18 → ℝ) (i : Fin 1) (j : Fin 3) :
    unpackK2 x i j = rowMat3 (x 15) (x 16) (x 17) i j := rfl

/-- Packs the upper triangles of `R₁, R₂` and rows of `RK₁, RK₂` into `Fin 18 → ℝ`. -/
def pack18 (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ) : Fin 18 → ℝ := fun k ↦
  if k.1 = 0 then R₁ 0 0 else if k.1 = 1 then R₁ 0 1 else if k.1 = 2 then R₁ 0 2
  else if k.1 = 3 then R₁ 1 1 else if k.1 = 4 then R₁ 1 2 else if k.1 = 5 then R₁ 2 2
  else if k.1 = 6 then R₂ 0 0 else if k.1 = 7 then R₂ 0 1 else if k.1 = 8 then R₂ 0 2
  else if k.1 = 9 then R₂ 1 1 else if k.1 = 10 then R₂ 1 2 else if k.1 = 11 then R₂ 2 2
  else if k.1 = 12 then RK₁ 0 0 else if k.1 = 13 then RK₁ 0 1 else if k.1 = 14 then RK₁ 0 2
  else if k.1 = 15 then RK₂ 0 0 else if k.1 = 16 then RK₂ 0 1 else RK₂ 0 2

/-- Coordinate evaluation of `pack18`. -/
@[simp] lemma pack18_apply (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ) (k : Fin 18) :
    pack18 R₁ R₂ RK₁ RK₂ k =
      if k.1 = 0 then R₁ 0 0 else if k.1 = 1 then R₁ 0 1 else if k.1 = 2 then R₁ 0 2
      else if k.1 = 3 then R₁ 1 1 else if k.1 = 4 then R₁ 1 2 else if k.1 = 5 then R₁ 2 2
      else if k.1 = 6 then R₂ 0 0 else if k.1 = 7 then R₂ 0 1 else if k.1 = 8 then R₂ 0 2
      else if k.1 = 9 then R₂ 1 1 else if k.1 = 10 then R₂ 1 2 else if k.1 = 11 then R₂ 2 2
      else if k.1 = 12 then RK₁ 0 0 else if k.1 = 13 then RK₁ 0 1 else if k.1 = 14 then RK₁ 0 2
      else if k.1 = 15 then RK₂ 0 0 else if k.1 = 16 then RK₂ 0 1 else RK₂ 0 2 := rfl

/-- Division-free polynomial residual map $E : \mathbb{R}^{18} \to \mathbb{R}^{18}$ for the
coupled GAREs on `(Fin 3, Fin 1, Fin 1)` with unit state-cost $Q = I_3$ and $\gamma = 1$. -/
def coupledGAREResidual18 (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (x : Fin 18 → ℝ) : Fin 18 → ℝ :=
  let P₁ := unpackP1 x; let P₂ := unpackP2 x; let K₁ := unpackK1 x; let K₂ := unpackK2 x
  let Acl₁ := A₁ + B₁ * K₂ + C₁ * K₁; let Acl₂ := A₂ + C₂ * K₁
  pack18 (Acl₁ᵀ * P₁ * Acl₁ + Acl₂ᵀ * P₁ * Acl₂ - 1 - K₂ᵀ * K₂ + K₁ᵀ * K₁ - P₁)
    (Acl₁ᵀ * P₂ * Acl₁ + Acl₂ᵀ * P₂ * Acl₂ + 1 + K₂ᵀ * K₂ - P₂)
    ((1 + C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂) * K₁ + C₁ᵀ * P₁ * B₁ * K₂ +
      (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂))
    (B₁ᵀ * P₂ * C₁ * K₁ + (1 + B₁ᵀ * P₂ * B₁) * K₂ + B₁ᵀ * P₂ * A₁)

/-- Definitional formula for `coupledGAREResidual18`. -/
theorem coupledGAREResidual18_def (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (x : Fin 18 → ℝ) :
    coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ x =
      let P₁ := unpackP1 x; let P₂ := unpackP2 x; let K₁ := unpackK1 x; let K₂ := unpackK2 x
      let Acl₁ := A₁ + B₁ * K₂ + C₁ * K₁; let Acl₂ := A₂ + C₂ * K₁
      pack18 (Acl₁ᵀ * P₁ * Acl₁ + Acl₂ᵀ * P₁ * Acl₂ - 1 - K₂ᵀ * K₂ + K₁ᵀ * K₁ - P₁)
        (Acl₁ᵀ * P₂ * Acl₁ + Acl₂ᵀ * P₂ * Acl₂ + 1 + K₂ᵀ * K₂ - P₂)
        ((1 + C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂) * K₁ + C₁ᵀ * P₁ * B₁ * K₂ +
          (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂))
        (B₁ᵀ * P₂ * C₁ * K₁ + (1 + B₁ᵀ * P₂ * B₁) * K₂ + B₁ᵀ * P₂ * A₁) := rfl

/-- Linearized directional differential model of `coupledGAREResidual18` around reference
closed-loop matrices `(Acl₁₀, Acl₂₀)` and tuple `x_lin`. -/
def coupledGAREDiff18 (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (x_lin dx : Fin 18 → ℝ) : Fin 18 → ℝ :=
  let P₁₀ := unpackP1 x_lin; let P₂₀ := unpackP2 x_lin
  let K₁₀ := unpackK1 x_lin; let K₂₀ := unpackK2 x_lin
  let dP₁ := unpackP1 dx; let dP₂ := unpackP2 dx; let dK₁ := unpackK1 dx; let dK₂ := unpackK2 dx
  let dAcl₁ := B₁ * dK₂ + C₁ * dK₁; let dAcl₂ := C₂ * dK₁
  pack18
    ((dAcl₁ᵀ * P₁₀ * Acl₁₀ + Acl₁₀ᵀ * dP₁ * Acl₁₀ + Acl₁₀ᵀ * P₁₀ * dAcl₁) +
      (dAcl₂ᵀ * P₁₀ * Acl₂₀ + Acl₂₀ᵀ * dP₁ * Acl₂₀ + Acl₂₀ᵀ * P₁₀ * dAcl₂) -
      (dK₂ᵀ * K₂₀ + K₂₀ᵀ * dK₂) + (dK₁ᵀ * K₁₀ + K₁₀ᵀ * dK₁) - dP₁)
    ((dAcl₁ᵀ * P₂₀ * Acl₁₀ + Acl₁₀ᵀ * dP₂ * Acl₁₀ + Acl₁₀ᵀ * P₂₀ * dAcl₁) +
      (dAcl₂ᵀ * P₂₀ * Acl₂₀ + Acl₂₀ᵀ * dP₂ * Acl₂₀ + Acl₂₀ᵀ * P₂₀ * dAcl₂) +
      (dK₂ᵀ * K₂₀ + K₂₀ᵀ * dK₂) - dP₂)
    (((C₁ᵀ * dP₁ * C₁ + C₂ᵀ * dP₁ * C₂) * K₁₀ + (1 + C₁ᵀ * P₁₀ * C₁ + C₂ᵀ * P₁₀ * C₂) * dK₁) +
      ((C₁ᵀ * dP₁ * B₁) * K₂₀ + (C₁ᵀ * P₁₀ * B₁) * dK₂) + (C₁ᵀ * dP₁ * A₁ + C₂ᵀ * dP₁ * A₂))
    (((B₁ᵀ * dP₂ * C₁) * K₁₀ + (B₁ᵀ * P₂₀ * C₁) * dK₁) +
      ((B₁ᵀ * dP₂ * B₁) * K₂₀ + (1 + B₁ᵀ * P₂₀ * B₁) * dK₂) + B₁ᵀ * dP₂ * A₁)

/-- Definitional formula for `coupledGAREDiff18`. -/
theorem coupledGAREDiff18_def (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (x_lin dx : Fin 18 → ℝ) :
    coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin dx =
      let P₁₀ := unpackP1 x_lin; let P₂₀ := unpackP2 x_lin
      let K₁₀ := unpackK1 x_lin; let K₂₀ := unpackK2 x_lin
      let dP₁ := unpackP1 dx; let dP₂ := unpackP2 dx; let dK₁ := unpackK1 dx; let dK₂ := unpackK2 dx
      let dAcl₁ := B₁ * dK₂ + C₁ * dK₁; let dAcl₂ := C₂ * dK₁
      pack18
        ((dAcl₁ᵀ * P₁₀ * Acl₁₀ + Acl₁₀ᵀ * dP₁ * Acl₁₀ + Acl₁₀ᵀ * P₁₀ * dAcl₁) +
          (dAcl₂ᵀ * P₁₀ * Acl₂₀ + Acl₂₀ᵀ * dP₁ * Acl₂₀ + Acl₂₀ᵀ * P₁₀ * dAcl₂) -
          (dK₂ᵀ * K₂₀ + K₂₀ᵀ * dK₂) + (dK₁ᵀ * K₁₀ + K₁₀ᵀ * dK₁) - dP₁)
        ((dAcl₁ᵀ * P₂₀ * Acl₁₀ + Acl₁₀ᵀ * dP₂ * Acl₁₀ + Acl₁₀ᵀ * P₂₀ * dAcl₁) +
          (dAcl₂ᵀ * P₂₀ * Acl₂₀ + Acl₂₀ᵀ * dP₂ * Acl₂₀ + Acl₂₀ᵀ * P₂₀ * dAcl₂) +
          (dK₂ᵀ * K₂₀ + K₂₀ᵀ * dK₂) - dP₂)
        (((C₁ᵀ * dP₁ * C₁ + C₂ᵀ * dP₁ * C₂) * K₁₀ + (1 + C₁ᵀ * P₁₀ * C₁ + C₂ᵀ * P₁₀ * C₂) * dK₁) +
          ((C₁ᵀ * dP₁ * B₁) * K₂₀ + (C₁ᵀ * P₁₀ * B₁) * dK₂) + (C₁ᵀ * dP₁ * A₁ + C₂ᵀ * dP₁ * A₂))
        (((B₁ᵀ * dP₂ * C₁) * K₁₀ + (B₁ᵀ * P₂₀ * C₁) * dK₁) +
          ((B₁ᵀ * dP₂ * B₁) * K₂₀ + (1 + B₁ᵀ * P₂₀ * B₁) * dK₂) + B₁ᵀ * dP₂ * A₁) := rfl

end Coordinates18

/-! ### Entrywise Matrix Norm Bounds and Bilinear/Cubic Remainder Estimates -/

section EntrywiseBounds

private def MatAbsLe {m n : Type*} (M : Matrix m n ℝ) (c : ℝ) : Prop := ∀ i j, |M i j| ≤ c

private lemma matAbsLe_add {m n : Type*} {M N : Matrix m n ℝ} {a b : ℝ}
    (hM : MatAbsLe M a) (hN : MatAbsLe N b) : MatAbsLe (M + N) (a + b) :=
  fun i j ↦ (abs_add_le _ _).trans (add_le_add (hM i j) (hN i j))

private lemma matAbsLe_sub {m n : Type*} {M N : Matrix m n ℝ} {a b : ℝ}
    (hM : MatAbsLe M a) (hN : MatAbsLe N b) : MatAbsLe (M - N) (a + b) :=
  fun i j ↦ (abs_sub _ _).trans (add_le_add (hM i j) (hN i j))

private lemma matAbsLe_transpose {m n : Type*} {M : Matrix m n ℝ} {a : ℝ}
    (hM : MatAbsLe M a) : MatAbsLe Mᵀ a := fun i j ↦ hM j i

private lemma matAbsLe_mono {m n : Type*} {M : Matrix m n ℝ} {a b : ℝ}
    (hM : MatAbsLe M a) (hab : a ≤ b) : MatAbsLe M b := fun i j ↦ (hM i j).trans hab

private lemma matAbsLe_of_eq {m n : Type*} {M N : Matrix m n ℝ} {a b : ℝ}
    (hN : MatAbsLe N a) (heq : M = N) (hle : a ≤ b) : MatAbsLe M b := fun i j ↦ by
  rw [heq]; exact (hN i j).trans hle

private lemma matAbsLe_mul {m p n : Type*} [Fintype p] {M : Matrix m p ℝ} {N : Matrix p n ℝ}
    {a b : ℝ} (hM : MatAbsLe M a) (hN : MatAbsLe N b) (ha : 0 ≤ a) :
    MatAbsLe (M * N) ((Fintype.card p : ℝ) * a * b) := fun i j ↦ by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ a * b) fun k _ ↦ ?_).trans ?_)
  · rw [abs_mul]; exact mul_le_mul (hM i k) (hN k j) (abs_nonneg _) ha
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]; exact le_rfl

private lemma matAbsLe_mul3_fin3 {X Y Z : Matrix (Fin 3) (Fin 3) ℝ} {a b c : ℝ}
    (hX : MatAbsLe X a) (hY : MatAbsLe Y b) (hZ : MatAbsLe Z c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MatAbsLe (X * Y * Z) (9 * (a * b * c)) := fun i j ↦
  (matAbsLe_mul (matAbsLe_mul hX hY ha) hZ (by positivity) i j).trans_eq
    (by simp [Fintype.card_fin]; ring)

private lemma unpack_sub (u w : Fin 18 → ℝ) :
    unpackP1 (u - w) = unpackP1 u - unpackP1 w ∧ unpackP2 (u - w) = unpackP2 u - unpackP2 w ∧
      unpackK1 (u - w) = unpackK1 u - unpackK1 w ∧ unpackK2 (u - w) = unpackK2 u - unpackK2 w :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp⟩

private lemma matAbsLe_unpack (x : Fin 18 → ℝ) {b : ℝ} (hx : ∀ k : Fin 18, |x k| ≤ b) :
    MatAbsLe (unpackP1 x) b ∧ MatAbsLe (unpackP2 x) b ∧
      MatAbsLe (unpackK1 x) b ∧ MatAbsLe (unpackK2 x) b :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simpa using hx _,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simpa using hx _,
   fun i j ↦ by fin_cases i; fin_cases j <;> simpa using hx _,
   fun i j ↦ by fin_cases i; fin_cases j <;> simpa using hx _⟩

private lemma pack18_add (R₁ R₂ R₁' R₂' : Matrix (Fin 3) (Fin 3) ℝ)
    (RK₁ RK₂ RK₁' RK₂' : Matrix (Fin 1) (Fin 3) ℝ) :
    pack18 R₁ R₂ RK₁ RK₂ + pack18 R₁' R₂' RK₁' RK₂' =
      pack18 (R₁ + R₁') (R₂ + R₂') (RK₁ + RK₁') (RK₂ + RK₂') := by ext k; fin_cases k <;> simp

private lemma pack18_smul (c : ℝ) (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ) :
    c • pack18 R₁ R₂ RK₁ RK₂ = pack18 (c • R₁) (c • R₂) (c • RK₁) (c • RK₂) := by
  ext k; fin_cases k <;> simp

private lemma pack18_sub (R₁ R₂ R₁' R₂' : Matrix (Fin 3) (Fin 3) ℝ)
    (RK₁ RK₂ RK₁' RK₂' : Matrix (Fin 1) (Fin 3) ℝ) :
    pack18 R₁ R₂ RK₁ RK₂ - pack18 R₁' R₂' RK₁' RK₂' =
      pack18 (R₁ - R₁') (R₂ - R₂') (RK₁ - RK₁') (RK₂ - RK₂') := by ext k; fin_cases k <;> simp

private lemma abs_pack18_le {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ} {c : ℝ} (h1 : MatAbsLe R₁ c) (h2 : MatAbsLe R₂ c)
    (h3 : MatAbsLe RK₁ c) (h4 : MatAbsLe RK₂ c) (k : Fin 18) :
    |pack18 R₁ R₂ RK₁ RK₂ k| ≤ c := by
  fin_cases k <;> first | exact h1 _ _ | exact h2 _ _ | exact h3 _ _ | exact h4 _ _

private lemma prod_rem_identity {m p n : Type*} [Fintype p]
    (X X' X₀ : Matrix m p ℝ) (Y Y' Y₀ : Matrix p n ℝ) :
    (X * Y - X' * Y') - ((X - X') * Y₀ + X₀ * (Y - Y')) =
      (X - X') * (Y - Y₀) + (X' - X₀) * (Y - Y') := by
  simp only [Matrix.sub_mul, Matrix.mul_sub]; abel

private lemma matAbsLe_cubic_conj_rem {A B A₀ P Q P₀ : Matrix (Fin 3) (Fin 3) ℝ} {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hA : MatAbsLe A 1) (hA0 : MatAbsLe A₀ 1)
    (hP0 : MatAbsLe P₀ 19) (hQ : MatAbsLe Q 19)
    (hAA0 : MatAbsLe (A - A₀) r) (hBA0 : MatAbsLe (B - A₀) r)
    (hPP0 : MatAbsLe (P - P₀) r) (hQP0 : MatAbsLe (Q - P₀) r)
    (hdA : MatAbsLe (A - B) δ) (hdP : MatAbsLe (P - Q) δ) :
    MatAbsLe ((Aᵀ * P * A - Bᵀ * Q * B) -
      ((A - B)ᵀ * P₀ * A₀ + A₀ᵀ * (P - Q) * A₀ + A₀ᵀ * P₀ * (A - B))) (378 * r * δ) := by
  have t1 := matAbsLe_mul3_fin3 (matAbsLe_transpose hdA) hPP0 hA hδ hr
  have t2 := matAbsLe_mul3_fin3 (matAbsLe_transpose hdA) hP0 hAA0 hδ (by norm_num)
  have t3 := matAbsLe_mul3_fin3 (matAbsLe_transpose hBA0) hdP hA hr hδ
  have t4 := matAbsLe_mul3_fin3 (matAbsLe_transpose hA0) hdP hAA0 (by norm_num) hδ
  have t5 := matAbsLe_mul3_fin3 (matAbsLe_transpose hBA0) hQ hdA hr (by norm_num)
  have t6 := matAbsLe_mul3_fin3 (matAbsLe_transpose hA0) hQP0 hdA (by norm_num) hr
  refine matAbsLe_of_eq
    (matAbsLe_add (matAbsLe_add (matAbsLe_add (matAbsLe_add (matAbsLe_add t1 t2) t3) t4) t5) t6)
    ?_ (by linarith)
  simp only [Matrix.transpose_sub]; noncomm_ring

private lemma matAbsLe_quad_row_rem {K K' K₀ : Matrix (Fin 1) (Fin 3) ℝ} {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hKK0 : MatAbsLe (K - K₀) r) (hK'K0 : MatAbsLe (K' - K₀) r)
    (hdK : MatAbsLe (K - K') δ) :
    MatAbsLe ((Kᵀ * K - K'ᵀ * K') - ((K - K')ᵀ * K₀ + K₀ᵀ * (K - K'))) (2 * r * δ) := by
  rw [Matrix.transpose_sub, prod_rem_identity (Kᵀ) (K'ᵀ) (K₀ᵀ) K K' K₀,
    ← Matrix.transpose_sub, ← Matrix.transpose_sub]
  have t1 := matAbsLe_mul (matAbsLe_transpose hdK) hKK0 hδ
  have t2 := matAbsLe_mul (matAbsLe_transpose hK'K0) hdK hr
  exact fun i j ↦ (matAbsLe_add t1 t2 i j).trans_eq (by simp; ring)

private lemma matAbsLe_bilin_row_rem
    {X X' X₀ : Matrix (Fin 1) (Fin 1) ℝ} {K K' K₀ : Matrix (Fin 1) (Fin 3) ℝ}
    {c r δ : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hdX : MatAbsLe (X - X') (c * δ)) (hX'X0 : MatAbsLe (X' - X₀) (c * r))
    (hKK0 : MatAbsLe (K - K₀) r) (hdK : MatAbsLe (K - K') δ) :
    MatAbsLe ((X * K - X' * K') - ((X - X') * K₀ + X₀ * (K - K'))) (2 * c * r * δ) := by
  rw [prod_rem_identity]
  have t1 := matAbsLe_mul hdX hKK0 (mul_nonneg hc hδ)
  have t2 := matAbsLe_mul hX'X0 hdK (mul_nonneg hc hr)
  exact fun i j ↦ (matAbsLe_add t1 t2 i j).trans_eq (by simp; ring)

private lemma matAbsLe_lin_ctrl_diff {B₁ C₁ : Matrix (Fin 3) (Fin 1) ℝ}
    (hBC : ∀ i : Fin 3, |B₁ i 0| + |C₁ i 0| ≤ 1) {K K' L L' : Matrix (Fin 1) (Fin 3) ℝ} {b : ℝ}
    (hK : MatAbsLe (K - K') b) (hL : MatAbsLe (L - L') b) :
    MatAbsLe ((B₁ * K + C₁ * L) - (B₁ * K' + C₁ * L')) b := fun i j ↦ by
  rw [show ((B₁ * K + C₁ * L) - (B₁ * K' + C₁ * L')) i j =
      B₁ i 0 * (K - K') 0 j + C₁ i 0 * (L - L') 0 j by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (hK 0 j) (abs_nonneg (B₁ i 0))
  have h2 := mul_le_mul_of_nonneg_left (hL 0 j) (abs_nonneg (C₁ i 0))
  have hb : 0 ≤ b := (abs_nonneg _).trans (hK 0 j)
  nlinarith [hBC i]

private lemma matAbsLe_noise_ctrl_diff {C₂ : Matrix (Fin 3) (Fin 1) ℝ}
    (hC₂ : ∀ i : Fin 3, |C₂ i 0| ≤ 1) {L L' : Matrix (Fin 1) (Fin 3) ℝ} {b : ℝ}
    (hL : MatAbsLe (L - L') b) : MatAbsLe (C₂ * L - C₂ * L') b := fun i j ↦ by
  rw [show (C₂ * L - C₂ * L') i j = C₂ i 0 * (L - L') 0 j by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]; ring, abs_mul]
  have hb : 0 ≤ b := (abs_nonneg _).trans (hL 0 j)
  nlinarith [hC₂ i, hL 0 j, abs_nonneg (C₂ i 0)]

private lemma matAbsLe_coupledGAREResidual18_rem
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ)
    (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ) (x₀ x_lin u w : Fin 18 → ℝ)
    {r r_lin : ℝ} (hr : 0 ≤ r) (hr_lin : r ≤ r_lin)
    (hBC : ∀ i : Fin 3, |B₁ i 0| + |C₁ i 0| ≤ 1) (hC₂ : ∀ i : Fin 3, |C₂ i 0| ≤ 1)
    (hx_lin : ∀ k : Fin 18, |x₀ k - x_lin k| ≤ r_lin - r)
    (hAcl1_lin : ∀ i j : Fin 3,
      |(A₁ + B₁ * unpackK2 x₀ + C₁ * unpackK1 x₀ - Acl₁₀) i j| ≤ r_lin - r)
    (hAcl2_lin : ∀ i j : Fin 3, |(A₂ + C₂ * unpackK1 x₀ - Acl₂₀) i j| ≤ r_lin - r)
    (hAcl1_bd : MatAbsLe Acl₁₀ (1 - r_lin)) (hAcl2_bd : MatAbsLe Acl₂₀ (1 - r_lin))
    (hP1_bd : MatAbsLe (unpackP1 x_lin) (19 - r_lin))
    (hP2_bd : MatAbsLe (unpackP2 x_lin) (19 - r_lin))
    (hu : ∀ k : Fin 18, |u k - x₀ k| ≤ r) (hw : ∀ k : Fin 18, |w k - x₀ k| ≤ r) (k : Fin 18) :
    |(coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ u - coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ w -
        coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin (u - w)) k| ≤
      760 * r_lin * ‖u - w‖ := by
  have hr_lin0 : 0 ≤ r_lin := hr.trans hr_lin
  set δ : ℝ := ‖u - w‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hrδ : 0 ≤ r_lin * δ := mul_nonneg hr_lin0 hδ
  have hd_unp := matAbsLe_unpack (u - w) fun idx ↦ norm_le_pi_norm (u - w) idx
  rw [(unpack_sub u w).1, (unpack_sub u w).2.1, (unpack_sub u w).2.2.1,
    (unpack_sub u w).2.2.2] at hd_unp
  have hnear_lin : ∀ z : Fin 18 → ℝ, (∀ idx, |z idx - x₀ idx| ≤ r) →
      ∀ idx, |(z - x_lin) idx| ≤ r_lin := fun z hz idx ↦ by
    rw [show (z - x_lin) idx = (z idx - x₀ idx) + (x₀ idx - x_lin idx) by simp]
    exact (abs_add_le _ _).trans ((add_le_add (hz idx) (hx_lin idx)).trans_eq (by ring))
  have hu_unp := matAbsLe_unpack (u - x_lin) (hnear_lin u hu)
  rw [(unpack_sub u x_lin).1, (unpack_sub u x_lin).2.1, (unpack_sub u x_lin).2.2.1,
    (unpack_sub u x_lin).2.2.2] at hu_unp
  have hw_unp := matAbsLe_unpack (w - x_lin) (hnear_lin w hw)
  rw [(unpack_sub w x_lin).1, (unpack_sub w x_lin).2.1, (unpack_sub w x_lin).2.2.1,
    (unpack_sub w x_lin).2.2.2] at hw_unp
  set Acl₁u := A₁ + B₁ * unpackK2 u + C₁ * unpackK1 u
  set Acl₁w := A₁ + B₁ * unpackK2 w + C₁ * unpackK1 w
  set Acl₂u := A₂ + C₂ * unpackK1 u
  set Acl₂w := A₂ + C₂ * unpackK1 w
  have hdAcl1_eq : Acl₁u - Acl₁w = B₁ * unpackK2 (u - w) + C₁ * unpackK1 (u - w) := by
    rw [(unpack_sub u w).2.2.1, (unpack_sub u w).2.2.2]
    dsimp only [Acl₁u, Acl₁w]; simp only [Matrix.mul_sub]; abel
  have hdAcl2_eq : Acl₂u - Acl₂w = C₂ * unpackK1 (u - w) := by
    rw [(unpack_sub u w).2.2.1]; dsimp only [Acl₂u, Acl₂w]; simp only [Matrix.mul_sub]; abel
  have hdAcl1 : MatAbsLe (Acl₁u - Acl₁w) δ :=
    matAbsLe_of_eq (matAbsLe_lin_ctrl_diff hBC hd_unp.2.2.2 hd_unp.2.2.1)
      (by dsimp only [Acl₁u, Acl₁w]; abel) le_rfl
  have hdAcl2 : MatAbsLe (Acl₂u - Acl₂w) δ :=
    matAbsLe_of_eq (matAbsLe_noise_ctrl_diff hC₂ hd_unp.2.2.1)
      (by dsimp only [Acl₂u, Acl₂w]; abel) le_rfl
  have hAcl1_near : ∀ z : Fin 18 → ℝ, (∀ idx, |z idx - x₀ idx| ≤ r) →
      MatAbsLe ((A₁ + B₁ * unpackK2 z + C₁ * unpackK1 z) - Acl₁₀) r_lin := fun z hz ↦ by
    have hz_u := matAbsLe_unpack (z - x₀) hz
    rw [(unpack_sub z x₀).2.2.1, (unpack_sub z x₀).2.2.2] at hz_u
    exact matAbsLe_of_eq
      (matAbsLe_add (matAbsLe_lin_ctrl_diff hBC hz_u.2.2.2 hz_u.2.2.1) hAcl1_lin)
      (by abel) (by linarith)
  have hAcl2_near : ∀ z : Fin 18 → ℝ, (∀ idx, |z idx - x₀ idx| ≤ r) →
      MatAbsLe ((A₂ + C₂ * unpackK1 z) - Acl₂₀) r_lin := fun z hz ↦ by
    have hz_u := matAbsLe_unpack (z - x₀) hz
    rw [(unpack_sub z x₀).2.2.1] at hz_u
    exact matAbsLe_of_eq (matAbsLe_add (matAbsLe_noise_ctrl_diff hC₂ hz_u.2.2.1) hAcl2_lin)
      (by abel) (by linarith)
  have hAcl1u_n := hAcl1_near u hu; have hAcl1w_n := hAcl1_near w hw
  have hAcl2u_n := hAcl2_near u hu; have hAcl2w_n := hAcl2_near w hw
  have hAcl10_1 : MatAbsLe Acl₁₀ 1 := matAbsLe_mono hAcl1_bd (by linarith)
  have hAcl20_1 : MatAbsLe Acl₂₀ 1 := matAbsLe_mono hAcl2_bd (by linarith)
  have hAcl1u_1 : MatAbsLe Acl₁u 1 := matAbsLe_of_eq (matAbsLe_add hAcl1u_n hAcl1_bd)
    (sub_add_cancel _ _).symm (by linarith)
  have hAcl2u_1 : MatAbsLe Acl₂u 1 := matAbsLe_of_eq (matAbsLe_add hAcl2u_n hAcl2_bd)
    (sub_add_cancel _ _).symm (by linarith)
  have hP10_19 : MatAbsLe (unpackP1 x_lin) 19 := matAbsLe_mono hP1_bd (by linarith)
  have hP20_19 : MatAbsLe (unpackP2 x_lin) 19 := matAbsLe_mono hP2_bd (by linarith)
  have hP1w_19 : MatAbsLe (unpackP1 w) 19 := matAbsLe_of_eq (matAbsLe_add hw_unp.1 hP1_bd)
    (sub_add_cancel _ _).symm (by linarith)
  have hP2w_19 : MatAbsLe (unpackP2 w) 19 := matAbsLe_of_eq (matAbsLe_add hw_unp.2.1 hP2_bd)
    (sub_add_cancel _ _).symm (by linarith)
  have hc11 := matAbsLe_cubic_conj_rem hr_lin0 hδ hAcl1u_1 hAcl10_1 hP10_19 hP1w_19
    hAcl1u_n hAcl1w_n hu_unp.1 hw_unp.1 hdAcl1 hd_unp.1
  have hc12 := matAbsLe_cubic_conj_rem hr_lin0 hδ hAcl2u_1 hAcl20_1 hP10_19 hP1w_19
    hAcl2u_n hAcl2w_n hu_unp.1 hw_unp.1 hdAcl2 hd_unp.1
  have hc21 := matAbsLe_cubic_conj_rem hr_lin0 hδ hAcl1u_1 hAcl10_1 hP20_19 hP2w_19
    hAcl1u_n hAcl1w_n hu_unp.2.1 hw_unp.2.1 hdAcl1 hd_unp.2.1
  have hc22 := matAbsLe_cubic_conj_rem hr_lin0 hδ hAcl2u_1 hAcl20_1 hP20_19 hP2w_19
    hAcl2u_n hAcl2w_n hu_unp.2.1 hw_unp.2.1 hdAcl2 hd_unp.2.1
  have hqK1 := matAbsLe_quad_row_rem hr_lin0 hδ hu_unp.2.2.1 hw_unp.2.2.1 hd_unp.2.2.1
  have hqK2 := matAbsLe_quad_row_rem hr_lin0 hδ hu_unp.2.2.2 hw_unp.2.2.2 hd_unp.2.2.2
  have hB1 : MatAbsLe B₁ 1 := fun i j ↦ by
    rcases fin1_eq' j with rfl; linarith [hBC i, abs_nonneg (C₁ i 0)]
  have hC1 : MatAbsLe C₁ 1 := fun i j ↦ by
    rcases fin1_eq' j with rfl; linarith [hBC i, abs_nonneg (B₁ i 0)]
  have hC2 : MatAbsLe C₂ 1 := fun i j ↦ by rcases fin1_eq' j with rfl; exact hC₂ i
  have h1x1 : ∀ {L R : Matrix (Fin 3) (Fin 1) ℝ} {M N : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ},
      0 ≤ b → MatAbsLe L 1 → MatAbsLe R 1 → MatAbsLe (M - N) b →
      MatAbsLe (Lᵀ * M * R - Lᵀ * N * R) (9 * b) := fun {L R M N b} hb hL hR hMN i j ↦ by
    rw [show Lᵀ * M * R - Lᵀ * N * R = Lᵀ * (M - N) * R by
      simp only [Matrix.mul_sub, Matrix.sub_mul]]
    exact (matAbsLe_mul (matAbsLe_mul (matAbsLe_transpose hL) hMN zero_le_one) hR
      (by positivity) i j).trans_eq (by simp [Fintype.card_fin]; ring)
  have hΔ1_d : ∀ {P P' : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}, 0 ≤ b → MatAbsLe (P - P') b →
      MatAbsLe ((1 + C₁ᵀ * P * C₁ + C₂ᵀ * P * C₂) - (1 + C₁ᵀ * P' * C₁ + C₂ᵀ * P' * C₂))
        (18 * b) := fun hb hPP ↦
    matAbsLe_of_eq (matAbsLe_add (h1x1 hb hC1 hC1 hPP) (h1x1 hb hC2 hC2 hPP)) (by abel)
      (by linarith)
  have hΔ2_d : ∀ {P P' : Matrix (Fin 3) (Fin 3) ℝ} {b : ℝ}, 0 ≤ b → MatAbsLe (P - P') b →
      MatAbsLe ((1 + B₁ᵀ * P * B₁) - (1 + B₁ᵀ * P' * B₁)) (9 * b) := fun hb hPP ↦
    matAbsLe_of_eq (h1x1 hb hB1 hB1 hPP) (by abel) le_rfl
  have hbRK1a := matAbsLe_bilin_row_rem (c := 18) (by norm_num) hr_lin0 hδ
    (hΔ1_d hδ hd_unp.1) (hΔ1_d hr_lin0 hw_unp.1) hu_unp.2.2.1 hd_unp.2.2.1
  have hbRK1b := matAbsLe_bilin_row_rem (c := 9) (by norm_num) hr_lin0 hδ
    (h1x1 hδ hC1 hB1 hd_unp.1) (h1x1 hr_lin0 hC1 hB1 hw_unp.1) hu_unp.2.2.2 hd_unp.2.2.2
  have hbRK2a := matAbsLe_bilin_row_rem (c := 9) (by norm_num) hr_lin0 hδ
    (h1x1 hδ hB1 hC1 hd_unp.2.1) (h1x1 hr_lin0 hB1 hC1 hw_unp.2.1) hu_unp.2.2.1 hd_unp.2.2.1
  have hbRK2b := matAbsLe_bilin_row_rem (c := 9) (by norm_num) hr_lin0 hδ
    (hΔ2_d hδ hd_unp.2.1) (hΔ2_d hr_lin0 hw_unp.2.1) hu_unp.2.2.2 hd_unp.2.2.2
  rw [coupledGAREResidual18_def, coupledGAREResidual18_def, coupledGAREDiff18_def]
  dsimp only; rw [pack18_sub, pack18_sub]
  refine abs_pack18_le ?_ ?_ ?_ ?_ k
  · refine matAbsLe_of_eq (matAbsLe_add (matAbsLe_sub (matAbsLe_add hc11 hc12) hqK2) hqK1) ?_
      (by linarith)
    rw [← hdAcl1_eq, ← hdAcl2_eq, (unpack_sub u w).1, (unpack_sub u w).2.2.1,
      (unpack_sub u w).2.2.2]; dsimp only [Acl₁u, Acl₁w, Acl₂u, Acl₂w]; abel
  · refine matAbsLe_of_eq (matAbsLe_add (matAbsLe_add hc21 hc22) hqK2) ?_ (by linarith)
    rw [← hdAcl1_eq, ← hdAcl2_eq, (unpack_sub u w).2.1, (unpack_sub u w).2.2.2]
    dsimp only [Acl₁u, Acl₁w, Acl₂u, Acl₂w]; abel
  · refine matAbsLe_of_eq (matAbsLe_add hbRK1a hbRK1b) ?_ (by linarith)
    rw [(unpack_sub u w).1, (unpack_sub u w).2.2.1, (unpack_sub u w).2.2.2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul]; abel
  · refine matAbsLe_of_eq (matAbsLe_add hbRK2a hbRK2b) ?_ (by linarith)
    rw [(unpack_sub u w).2.1, (unpack_sub u w).2.2.1, (unpack_sub u w).2.2.2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul]; abel

end EntrywiseBounds

/-! ### Linearity of `coupledGAREDiff18` and Preconditioned Operator Estimates -/

section LinearAndGAREBridge

private lemma unpack_linear_add (u w : Fin 18 → ℝ) :
    unpackP1 (u + w) = unpackP1 u + unpackP1 w ∧ unpackP2 (u + w) = unpackP2 u + unpackP2 w ∧
      unpackK1 (u + w) = unpackK1 u + unpackK1 w ∧ unpackK2 (u + w) = unpackK2 u + unpackK2 w :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp⟩

private lemma unpack_linear_smul (c : ℝ) (u : Fin 18 → ℝ) :
    unpackP1 (c • u) = c • unpackP1 u ∧ unpackP2 (c • u) = c • unpackP2 u ∧
      unpackK1 (c • u) = c • unpackK1 u ∧ unpackK2 (c • u) = c • unpackK2 u :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp,
   by ext i j; fin_cases i; fin_cases j <;> simp⟩

private def coupledGAREDiff18Lin (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (x_lin : Fin 18 → ℝ) : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ) where
  toFun := coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin
  map_add' u w := by
    rw [coupledGAREDiff18_def, coupledGAREDiff18_def, coupledGAREDiff18_def]; dsimp only
    rw [(unpack_linear_add u w).1, (unpack_linear_add u w).2.1,
      (unpack_linear_add u w).2.2.1, (unpack_linear_add u w).2.2.2, pack18_add]
    congr 1 <;> simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add] <;> abel
  map_smul' c u := by
    rw [coupledGAREDiff18_def, coupledGAREDiff18_def]; dsimp only
    rw [(unpack_linear_smul c u).1, (unpack_linear_smul c u).2.1,
      (unpack_linear_smul c u).2.2.1, (unpack_linear_smul c u).2.2.2, RingHom.id_apply, pack18_smul]
    congr 1 <;>
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub]

private lemma coupledGAREDiff18_eq_sum_single (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ) (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (x_lin h : Fin 18 → ℝ) (i : Fin 18) :
    coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin h i =
      ∑ j : Fin 18, coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin (Pi.single j 1) i * h j := by
  let L := coupledGAREDiff18Lin A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin
  have hh : h = ∑ j : Fin 18, h j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change L h i = _; conv_lhs => rw [hh]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [L.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

private lemma pi_norm_le_of_forall {n : Type*} [Fintype n] (v : n → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i : n, |v i| ≤ b) : ‖v‖ ≤ b :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun i ↦ by simpa only [Real.norm_eq_abs] using h i

private lemma mulVec_norm_le_of_row_sum {n : Type*} [Fintype n] [Nonempty n]
    (M : Matrix n n ℝ) {c : ℝ} (hM : ∀ i : n, ∑ j : n, |M i j| ≤ c) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ c * ‖v‖ := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans (hM (Classical.arbitrary n))
  refine pi_norm_le_of_forall (M *ᵥ v) (mul_nonneg hc (norm_nonneg v)) fun i ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : n, |M i j * v j|
      = ∑ j : n, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : n, |M i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : n, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right (hM i) (norm_nonneg v)

private lemma mulVec_eq_zero_of_right_approx_inv {M J : Matrix (Fin 18) (Fin 18) ℝ}
    (hright : ∀ i : Fin 18, ∑ j : Fin 18, |(1 - J * M) i j| ≤ 2 / 5)
    {y : Fin 18 → ℝ} (hy : M *ᵥ y = 0) : y = 0 := by
  have hid : y = (1 - J * M) *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero,
      sub_zero]
  have hnorm : ‖y‖ ≤ (2 / 5) * ‖y‖ := by
    conv_lhs => rw [hid]
    exact mulVec_norm_le_of_row_sum (1 - J * M) hright y
  exact norm_le_zero_iff.mp (by linarith [norm_nonneg y])

private lemma pack18_eq_zero_iff {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {RK₁ RK₂ : Matrix (Fin 1) (Fin 3) ℝ} (hR1 : R₁.IsSymm) (hR2 : R₂.IsSymm)
    (h : pack18 R₁ R₂ RK₁ RK₂ = 0) : R₁ = 0 ∧ R₂ = 0 ∧ RK₁ = 0 ∧ RK₂ = 0 := by
  have hp : ∀ k : Fin 18, pack18 R₁ R₂ RK₁ RK₂ k = 0 := congrFun h
  have hsymm0 : ∀ {S : Matrix (Fin 3) (Fin 3) ℝ}, S.IsSymm →
      S 0 0 = 0 → S 0 1 = 0 → S 0 2 = 0 → S 1 1 = 0 → S 1 2 = 0 → S 2 2 = 0 → S = 0 := by
    intro S hS h00 h01 h02 h11 h12 h22; ext i j; simp only [Matrix.zero_apply]
    rcases fin3_eq' i with rfl | rfl | rfl <;> rcases fin3_eq' j with rfl | rfl | rfl <;>
      first | assumption | exact (hS.apply 0 1).trans h01 | exact (hS.apply 0 2).trans h02 |
        exact (hS.apply 1 2).trans h12
  refine ⟨hsymm0 hR1 (by simpa using hp 0) (by simpa using hp 1) (by simpa using hp 2)
      (by simpa using hp 3) (by simpa using hp 4) (by simpa using hp 5),
    hsymm0 hR2 (by simpa using hp 6) (by simpa using hp 7) (by simpa using hp 8)
      (by simpa using hp 9) (by simpa using hp 10) (by simpa using hp 11),
    by ext i j; rcases fin1_eq' i with rfl; rcases fin3_eq' j with rfl | rfl | rfl <;>
         first | simpa using hp 12 | simpa using hp 13 | simpa using hp 14,
    by ext i j; rcases fin1_eq' i with rfl; rcases fin3_eq' j with rfl | rfl | rfl <;>
         first | simpa using hp 15 | simpa using hp 16 | simpa using hp 17⟩

private lemma abs_pair_quad_nonneg (s a b : ℝ) :
    0 ≤ |s| * (a * a + b * b) + 2 * (s * (a * b)) := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]; nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_neg (lt_of_not_ge hs)]; nlinarith [sq_nonneg (a - b)]

private lemma posDef_of_diagDom_ball_fin3 {S S₀ : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ}
    (hS : S.IsSymm) (hdiff : MatAbsLe (S - S₀) r)
    (hdom : ∀ i : Fin 3, (∑ j : Fin 3, if i = j then 0 else |S₀ i j|) + 3 * r < S₀ i i) :
    S.PosDef := by
  have hSdom : ∀ i : Fin 3, (∑ j : Fin 3, if i = j then 0 else |S i j|) < S i i := fun i ↦ by
    have hii : S₀ i i - r ≤ S i i := by
      have h := (abs_le.mp (hdiff i i)).1; simp only [Matrix.sub_apply] at h; linarith
    have hpt : ∀ j : Fin 3, (if i = j then 0 else |S i j|) ≤
        (if i = j then 0 else |S₀ i j|) + (if i = j then 0 else r) := fun j ↦ by
      split_ifs
      · simp
      · rw [show S i j = S₀ i j + (S - S₀) i j by simp]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (hdiff i j))
    have hoff := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt j).trans_eq
      Finset.sum_add_distrib
    have h2r : (∑ j : Fin 3, if i = j then (0 : ℝ) else r) = 2 * r := by
      rcases fin3_eq' i with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring
    linarith [hdom i]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS) fun z hz ↦ ?_
  have hge : ∑ i : Fin 3, (S i i - ∑ j : Fin 3, if i = j then 0 else |S i j|) * (z i * z i) ≤
      z ⬝ᵥ (S *ᵥ z) := by
    simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [hS.apply 0 1, hS.apply 0 2, hS.apply 1 2]
    nlinarith [abs_pair_quad_nonneg (S 0 1) (z 0) (z 1),
      abs_pair_quad_nonneg (S 0 2) (z 0) (z 2), abs_pair_quad_nonneg (S 1 2) (z 1) (z 2)]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hSdom i).le)
    (mul_self_nonneg (z i))) (Finset.mem_univ i₀)
  simpa using lt_of_lt_of_le (mul_pos (sub_pos.mpr (hSdom i₀)) (mul_self_pos.mpr hi₀))
    (hle.trans hge)

private lemma isUnit_det_fromBlocks_fin1 {A B C D : Matrix (Fin 1) (Fin 1) ℝ}
    (hd : A 0 0 * D 0 0 - B 0 0 * C 0 0 ≠ 0) :
    IsUnit (Matrix.fromBlocks A B C D).det := by
  set d := A 0 0 * D 0 0 - B 0 0 * C 0 0
  let Minv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    d⁻¹ • Matrix.fromBlocks (Matrix.of fun _ _ ↦ D 0 0) (Matrix.of fun _ _ ↦ -B 0 0)
      (Matrix.of fun _ _ ↦ -C 0 0) (Matrix.of fun _ _ ↦ A 0 0)
  have hmul : Matrix.fromBlocks A B C D * Minv = 1 := by
    dsimp only [Minv]; rw [Matrix.mul_smul, Matrix.fromBlocks_multiply]; ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      rcases fin1_eq' i with rfl <;> rcases fin1_eq' j with rfl <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte]
    · exact inv_mul_eq_one₀ hd |>.mpr (by dsimp [d]; ring)
    · ring
    · ring
    · exact inv_mul_eq_one₀ hd |>.mpr (by dsimp [d]; ring)
  exact IsUnit.of_mul_eq_one Minv.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

private lemma isStabilizingCoupledGARE_of_residual_zero
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) {γ : ℝ} (hC : Cᵀ * C = 1) (hγ : γ = 1)
    {x₀ x : Fin 18 → ℝ} {r : ℝ} (hr : 0 < r) (hx : ∀ k : Fin 18, |x k - x₀ k| ≤ r)
    (hP1_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |-unpackP1 x₀ i j|) + 3 * r < -unpackP1 x₀ i i)
    (hP2_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |unpackP2 x₀ i j|) + 3 * r < unpackP2 x₀ i i)
    (hBC : ∀ i : Fin 3, |B₁ i 0| + |C₁ i 0| ≤ 1) (hC₂ : ∀ i : Fin 3, |C₂ i 0| ≤ 1)
    (hΔ1_pos : 1 / 2 + 18 * r < Matrix.gareDelta1 C₁ C₂ 1 (unpackP1 x₀) 0 0)
    (hoff12 : |(C₁ᵀ * unpackP1 x₀ * B₁) 0 0| + 9 * r ≤ 1 / 10)
    (hoff21 : |(B₁ᵀ * unpackP2 x₀ * C₁) 0 0| + 9 * r ≤ 1 / 10)
    (hres : coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ x = 0) :
    Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ
      (unpackP1 x) (unpackK1 x) (unpackP2 x) (unpackK2 x) := by
  subst hγ
  set P₁ := unpackP1 x; set P₂ := unpackP2 x; set K₁ := unpackK1 x; set K₂ := unpackK2 x
  have hP1_symm : P₁.IsSymm := isSymm_symmMat3 _ _ _ _ _ _
  have hP2_symm : P₂.IsSymm := isSymm_symmMat3 _ _ _ _ _ _
  have hx_unp := matAbsLe_unpack (x - x₀) hx
  rw [(unpack_sub x x₀).1, (unpack_sub x x₀).2.1] at hx_unp
  have hP1_neg : (-P₁).PosDef :=
    posDef_of_diagDom_ball_fin3 (S₀ := -unpackP1 x₀) hP1_symm.neg
      (fun i j ↦ by
        rw [show (-P₁ - -unpackP1 x₀) i j = -((P₁ - unpackP1 x₀) i j) by
          simp only [Matrix.sub_apply, Matrix.neg_apply]; ring, abs_neg]
        exact hx_unp.1 i j) hP1_dom
  have hP2_pos : P₂.PosDef := posDef_of_diagDom_ball_fin3 hP2_symm hx_unp.2.1 hP2_dom
  have hB1 : MatAbsLe B₁ 1 := fun i j ↦ by
    rcases fin1_eq' j with rfl; linarith [hBC i, abs_nonneg (C₁ i 0)]
  have hC1 : MatAbsLe C₁ 1 := fun i j ↦ by
    rcases fin1_eq' j with rfl; linarith [hBC i, abs_nonneg (B₁ i 0)]
  have hC2 : MatAbsLe C₂ 1 := fun i j ↦ by rcases fin1_eq' j with rfl; exact hC₂ i
  have h1x1_r : ∀ {L R : Matrix (Fin 3) (Fin 1) ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ},
      MatAbsLe L 1 → MatAbsLe R 1 → MatAbsLe M r → |(Lᵀ * M * R) 0 0| ≤ 9 * r :=
    fun hL hR hM ↦ (matAbsLe_mul (matAbsLe_mul (matAbsLe_transpose hL) hM zero_le_one) hR
      (by positivity) 0 0).trans_eq (by simp [Fintype.card_fin]; ring)
  have hΔ1_00 : 1 / 2 < Matrix.gareDelta1 C₁ C₂ 1 P₁ 0 0 := by
    have hdiff : Matrix.gareDelta1 C₁ C₂ 1 P₁ - Matrix.gareDelta1 C₁ C₂ 1 (unpackP1 x₀) =
        C₁ᵀ * (P₁ - unpackP1 x₀) * C₁ + C₂ᵀ * (P₁ - unpackP1 x₀) * C₂ := by
      rw [Matrix.gareDelta1_def, Matrix.gareDelta1_def]
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hbd : |(Matrix.gareDelta1 C₁ C₂ 1 P₁ - Matrix.gareDelta1 C₁ C₂ 1 (unpackP1 x₀)) 0 0| ≤
        18 * r := by
      rw [hdiff, Matrix.add_apply]
      exact (abs_add_le _ _).trans ((add_le_add (h1x1_r hC1 hC1 hx_unp.1)
        (h1x1_r hC2 hC2 hx_unp.1)).trans_eq (by ring))
    have hlow := (abs_le.mp hbd).1; simp only [Matrix.sub_apply] at hlow; linarith
  have hΔ1_posDef : (Matrix.gareDelta1 C₁ C₂ 1 P₁).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_gareDelta1 C₁ C₂ 1 hP1_symm)) fun z hz ↦ ?_
    have hz0 : z 0 ≠ 0 := fun h ↦ hz (funext fun i ↦ by rcases fin1_eq' i with rfl; exact h)
    rw [show star z ⬝ᵥ (Matrix.gareDelta1 C₁ C₂ 1 P₁ *ᵥ z) =
        Matrix.gareDelta1 C₁ C₂ 1 P₁ 0 0 * (z 0 * z 0) by simp [dotProduct, Matrix.mulVec]; ring]
    exact mul_pos (by linarith) (mul_self_pos.mpr hz0)
  have hΔ2_posDef : (Matrix.gareDelta2 B₁ P₂).PosDef :=
    Matrix.posDef_gareDelta2 B₁ hP2_pos.posSemidef
  have hΔ2_00 : 1 ≤ Matrix.gareDelta2 B₁ P₂ 0 0 := by
    have hnn : 0 ≤ (B₁ *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ (P₂ *ᵥ (B₁ *ᵥ fun _ ↦ (1 : ℝ))) := by
      simpa using hP2_pos.posSemidef.dotProduct_mulVec_nonneg (B₁ *ᵥ fun _ ↦ (1 : ℝ))
    have heq : (B₁ᵀ * P₂ * B₁) 0 0 =
        (B₁ *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ (P₂ *ᵥ (B₁ *ᵥ fun _ ↦ (1 : ℝ))) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [Matrix.gareDelta2_apply, Matrix.add_apply, Matrix.one_apply_eq, heq]; linarith
  have ho12 : |(C₁ᵀ * P₁ * B₁) 0 0| ≤ 1 / 10 := by
    rw [show C₁ᵀ * P₁ * B₁ = C₁ᵀ * unpackP1 x₀ * B₁ + C₁ᵀ * (P₁ - unpackP1 x₀) * B₁ by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel, Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl (h1x1_r hC1 hB1 hx_unp.1)).trans hoff12)
  have ho21 : |(B₁ᵀ * P₂ * C₁) 0 0| ≤ 1 / 10 := by
    rw [show B₁ᵀ * P₂ * C₁ = B₁ᵀ * unpackP2 x₀ * C₁ + B₁ᵀ * (P₂ - unpackP2 x₀) * C₁ by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel, Matrix.add_apply]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl (h1x1_r hB1 hC1 hx_unp.2.1)).trans hoff21)
  have hwd : Matrix.IsWellDefinedCoupledGARE B₁ C₁ C₂ 1 P₁ P₂ := by
    refine ⟨hΔ1_posDef, hΔ2_posDef, ?_⟩
    rw [Matrix.gareCoupledBlock_def]
    refine isUnit_det_fromBlocks_fin1 ?_
    have hprod : |(C₁ᵀ * P₁ * B₁) 0 0 * (B₁ᵀ * P₂ * C₁) 0 0| ≤ 1 / 100 := by
      rw [abs_mul]
      exact (mul_le_mul ho12 ho21 (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
    nlinarith [(abs_le.mp hprod).2]
  have hk2_s : (K₂ᵀ * K₂).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hk1_s : (K₁ᵀ * K₁).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨hR1_zero, hR2_zero, hRK1_zero, hRK2_zero⟩ := pack18_eq_zero_iff
    ((((Matrix.isSymm_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP1_symm K₁ K₂).sub
      Matrix.isSymm_one).sub hk2_s).add hk1_s |>.sub hP1_symm)
    (((Matrix.isSymm_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP2_symm K₁ K₂).add
      Matrix.isSymm_one).add hk2_s |>.sub hP2_symm) hres
  have hblk_zero : Matrix.gareCoupledBlock B₁ C₁ C₂ 1 P₁ P₂ * Matrix.fromRows K₁ K₂ +
      Matrix.gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ = 0 := by
    rw [Matrix.gareCoupledBlock_def, Matrix.gareCoupledRHS_def, Matrix.fromBlocks_mul_fromRows]
    ext idx j; rcases idx with i | i
    · have h := congrFun (congrFun hRK1_zero i) j
      simpa only [Matrix.gareDelta1_def, one_pow, one_smul, Matrix.add_apply,
        Matrix.fromRows_apply_inl, Matrix.zero_apply, add_assoc] using h
    · have h := congrFun (congrFun hRK2_zero i) j
      simpa only [Matrix.gareDelta2_def, Matrix.add_apply, Matrix.fromRows_apply_inr,
        Matrix.zero_apply, add_assoc] using h
  have hΔ1_u : IsUnit (Matrix.gareDelta1 C₁ C₂ 1 P₁).det := Ne.isUnit hwd.1.det_pos.ne'
  have hΔ2_u : IsUnit (Matrix.gareDelta2 B₁ P₂).det := Ne.isUnit hwd.2.1.det_pos.ne'
  obtain ⟨hK1_eq, hK2_eq⟩ := (Matrix.coupledGainEq_iff_blockSystem A₁ A₂ B₁ C₁ C₂ 1
    hP1_symm hP2_symm hΔ1_u hΔ2_u K₁ K₂).mpr hblk_zero
  have hid := Matrix.stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ (Cᵀ * C) 1
    hP1_symm hP2_symm hK1_eq hK2_eq hΔ1_u hΔ2_u
  have hstep1 : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - (Cᵀ * C) -
      K₂ᵀ * K₂ + (1 ^ 2 : ℝ) • (K₁ᵀ * K₁) = P₁ := by
    rw [hC, one_pow, one_smul, Matrix.stochClosedLoopOp_def]; exact sub_eq_zero.mp hR1_zero
  have hstep2 : Matrix.stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + (Cᵀ * C) + K₂ᵀ * K₂ = P₂ := by
    rw [hC, Matrix.stochClosedLoopOp_def]; exact sub_eq_zero.mp hR2_zero
  have hgare : Matrix.IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C 1 P₁ K₁ P₂ K₂ := by
    rw [Matrix.isCoupledGARE_def]
    refine ⟨hP1_symm, hP2_symm, hwd, ?_, ?_, hK1_eq, hK2_eq⟩
    · have h := sub_eq_zero.mpr (hid.2.1.symm.trans hstep1); abel_nf at h ⊢; exact h
    · have h := sub_eq_zero.mpr (hid.2.2.2.symm.trans hstep2); abel_nf at h ⊢; exact h
  have hk2_psd : (K₂ᵀ * K₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self K₂
  have hasms_cl : Matrix.IsASMS (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) := by
    rw [Matrix.isASMS_iff_exists_posDef_lyapunov]
    refine ⟨P₂, hP2_pos, ?_⟩
    have hlyap : P₂ - Matrix.stochLyapunovMap (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁) P₂ =
        1 + K₂ᵀ * K₂ := by
      have h := sub_eq_zero.mp hR2_zero
      rw [Matrix.stochClosedLoopOp_def] at h
      rw [Matrix.stochLyapunovMap_def]
      conv_lhs => enter [1]; rw [← h]
      abel
    rw [hlyap]; exact Matrix.PosDef.one.add_posSemidef hk2_psd
  have hasms_adm : Matrix.IsASMS (A₁ + B₁ * K₂) A₂ := by
    rw [Matrix.isASMS_iff_exists_posDef_lyapunov]
    refine ⟨-P₁, hP1_neg, ?_⟩
    have h1 := hid.1.symm.trans hstep1; rw [hC] at h1
    have hlyap : (-P₁) - Matrix.stochLyapunovMap (A₁ + B₁ * K₂) A₂ (-P₁) =
        1 + K₂ᵀ * K₂ + K₁ᵀ * Matrix.gareDelta1 C₁ C₂ 1 P₁ * K₁ := by
      rw [Matrix.stochLyapunovMap_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.neg_mul]
      conv_lhs => enter [1, 1]; rw [← h1]
      abel
    rw [hlyap]
    have hk1_psd : (K₁ᵀ * Matrix.gareDelta1 C₁ C₂ 1 P₁ * K₁).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hΔ1_posDef.posSemidef.conjTranspose_mul_mul_same K₁
    exact (Matrix.PosDef.one.add_posSemidef hk2_psd).add_posSemidef hk1_psd
  exact ⟨hgare, hP1_neg, hP2_pos, hasms_adm, hasms_cl⟩

/-- **Preconditioned 18D Newton-Banach Contraction Theorem for Third-Order Coupled GAREs**:
given rational center `x₀`, linearization reference `(x_lin, Acl₁₀, Acl₂₀)`, preconditioner `M₀`,
and approximate Jacobian `J₀` satisfying the finite-dimensional contraction and definiteness
inequalities on the $\ell_\infty$ closed ball of radius `r`, there exists a vector `x` within `r`
of `x₀` whose unpacked matrices `(P₁, K₁, P₂, K₂)` form a stabilizing coupled GARE solution. -/
theorem exists_stabilizingCoupledGARE_fin3_of_contraction
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (B₁ C₁ C₂ : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) {γ : ℝ} (hC : Cᵀ * C = 1) (hγ : γ = 1)
    (x₀ x_lin : Fin 18 → ℝ) (Acl₁₀ Acl₂₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (M₀ J₀ : Matrix (Fin 18) (Fin 18) ℝ) {r r_lin : ℝ}
    (hr : 0 < r) (hr_lin : r ≤ r_lin) (hr_small : r_lin ≤ 3 / 1000000)
    (hBC : ∀ i : Fin 3, |B₁ i 0| + |C₁ i 0| ≤ 1) (hC₂ : ∀ i : Fin 3, |C₂ i 0| ≤ 1)
    (hx_lin : ∀ k : Fin 18, |x₀ k - x_lin k| ≤ r_lin - r)
    (hAcl1_lin : ∀ i j : Fin 3,
      |(A₁ + B₁ * unpackK2 x₀ + C₁ * unpackK1 x₀ - Acl₁₀) i j| ≤ r_lin - r)
    (hAcl2_lin : ∀ i j : Fin 3, |(A₂ + C₂ * unpackK1 x₀ - Acl₂₀) i j| ≤ r_lin - r)
    (hAcl1_bd : ∀ i j : Fin 3, |Acl₁₀ i j| ≤ 1 - r_lin)
    (hAcl2_bd : ∀ i j : Fin 3, |Acl₂₀ i j| ≤ 1 - r_lin)
    (hP1_bd : ∀ i j : Fin 3, |unpackP1 x_lin i j| ≤ 19 - r_lin)
    (hP2_bd : ∀ i j : Fin 3, |unpackP2 x_lin i j| ≤ 19 - r_lin)
    (hM0_bd : ∀ i : Fin 18, ∑ j : Fin 18, |M₀ i j| ≤ 52)
    (hleft : ∀ i : Fin 18, ∑ j : Fin 18, |(1 - M₀ * J₀) i j| ≤ 3 / 10)
    (hright : ∀ i : Fin 18, ∑ j : Fin 18, |(1 - J₀ * M₀) i j| ≤ 2 / 5)
    (hJ_err : ∀ i j : Fin 18,
      |coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin (Pi.single j 1) i - J₀ i j| ≤
        1 / 20000)
    (hE0 : ∀ i : Fin 18, |coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ x₀ i| ≤ r / 104)
    (hP1_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |-unpackP1 x₀ i j|) + 3 * r < -unpackP1 x₀ i i)
    (hP2_dom : ∀ i : Fin 3,
      (∑ j : Fin 3, if i = j then 0 else |unpackP2 x₀ i j|) + 3 * r < unpackP2 x₀ i i)
    (hΔ1_pos : 1 / 2 + 18 * r < Matrix.gareDelta1 C₁ C₂ 1 (unpackP1 x₀) 0 0)
    (hoff12 : |(C₁ᵀ * unpackP1 x₀ * B₁) 0 0| + 9 * r ≤ 1 / 10)
    (hoff21 : |(B₁ᵀ * unpackP2 x₀ * C₁) 0 0| + 9 * r ≤ 1 / 10) :
    ∃ x : Fin 18 → ℝ, (∀ k : Fin 18, |x k - x₀ k| ≤ r) ∧
      coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂ x = 0 ∧
      Matrix.IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ
        (unpackP1 x) (unpackK1 x) (unpackP2 x) (unpackK2 x) := by
  let E := coupledGAREResidual18 A₁ A₂ B₁ C₁ C₂
  let dE := coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin
  let G : (Fin 18 → ℝ) → (Fin 18 → ℝ) := fun x ↦ x - M₀ *ᵥ E x
  let s : Set (Fin 18 → ℝ) := Metric.closedBall x₀ r
  have hlips : ∀ u ∈ s, ∀ w ∈ s, ‖G u - G w‖ ≤ (1 / 2 : ℝ) * ‖u - w‖ := by
    intro u hu w hw
    have hu_le : ∀ k : Fin 18, |u k - x₀ k| ≤ r := fun k ↦
      (norm_le_pi_norm (u - x₀) k).trans (Metric.mem_closedBall.mp hu)
    have hw_le : ∀ k : Fin 18, |w k - x₀ k| ≤ r := fun k ↦
      (norm_le_pi_norm (w - x₀) k).trans (Metric.mem_closedBall.mp hw)
    set h := u - w
    have hsplit : G u - G w =
        (1 - M₀ * J₀) *ᵥ h - M₀ *ᵥ (dE h - J₀ *ᵥ h) - M₀ *ᵥ (E u - E w - dE h) := by
      have hlin : ∀ v e : Fin 18 → ℝ,
          v - M₀ *ᵥ e = (1 - M₀ * J₀) *ᵥ v - M₀ *ᵥ (dE v - J₀ *ᵥ v) - M₀ *ᵥ (e - dE v) :=
        fun v e ↦ by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
      rw [show G u - G w = h - M₀ *ᵥ (E u - E w) by dsimp only [G, h]; rw [Matrix.mulVec_sub]; abel,
        hlin h (E u - E w)]
    have ht1 : ‖(1 - M₀ * J₀) *ᵥ h‖ ≤ (3 / 10) * ‖h‖ := mulVec_norm_le_of_row_sum _ hleft h
    have hdJ_norm : ‖dE h - J₀ *ᵥ h‖ ≤ (9 / 10000) * ‖h‖ := by
      refine pi_norm_le_of_forall _ (mul_nonneg (by norm_num) (norm_nonneg h)) fun i ↦ ?_
      dsimp only [dE]
      rw [Pi.sub_apply, coupledGAREDiff18_eq_sum_single, Matrix.mulVec,
        dotProduct, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin 18,
          |coupledGAREDiff18 A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x_lin (Pi.single j 1) i * h j -
            J₀ i j * h j| ≤ (1 / 20000) * ‖h‖ := fun j ↦ by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hJ_err i j) (norm_le_pi_norm h j) (abs_nonneg _) (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [norm_nonneg h]
    have ht2 : ‖M₀ *ᵥ (dE h - J₀ *ᵥ h)‖ ≤ (5 / 100) * ‖h‖ :=
      (mulVec_norm_le_of_row_sum M₀ hM0_bd _).trans
        ((mul_le_mul_of_nonneg_left hdJ_norm (by positivity)).trans (by linarith [norm_nonneg h]))
    have hrem_norm : ‖E u - E w - dE h‖ ≤ 760 * r_lin * ‖h‖ :=
      pi_norm_le_of_forall _
        (mul_nonneg (mul_nonneg (by norm_num) (hr.le.trans hr_lin)) (norm_nonneg h)) fun k ↦
        matAbsLe_coupledGAREResidual18_rem A₁ A₂ B₁ C₁ C₂ Acl₁₀ Acl₂₀ x₀ x_lin u w
          hr.le hr_lin hBC hC₂ hx_lin hAcl1_lin hAcl2_lin hAcl1_bd hAcl2_bd hP1_bd hP2_bd
          hu_le hw_le k
    have ht3 : ‖M₀ *ᵥ (E u - E w - dE h)‖ ≤ (15 / 100) * ‖h‖ := by
      refine (mulVec_norm_le_of_row_sum M₀ hM0_bd _).trans
        ((mul_le_mul_of_nonneg_left hrem_norm (by positivity)).trans ?_)
      have hrl : 52 * (760 * r_lin) ≤ 15 / 100 := by linarith
      calc 52 * (760 * r_lin * ‖h‖)
          = (52 * (760 * r_lin)) * ‖h‖ := by ring
        _ ≤ (15 / 100) * ‖h‖ := mul_le_mul_of_nonneg_right hrl (norm_nonneg h)
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
  have hG0 : ‖G x₀ - x₀‖ ≤ r / 2 := by
    have hEnorm : ‖E x₀‖ ≤ r / 104 := pi_norm_le_of_forall _ (div_nonneg hr.le (by norm_num)) hE0
    rw [show G x₀ - x₀ = -(M₀ *ᵥ E x₀) by dsimp [G]; abel, norm_neg]
    exact (mulVec_norm_le_of_row_sum M₀ hM0_bd (E x₀)).trans
      ((mul_le_mul_of_nonneg_left hEnorm (by positivity)).trans_eq (by ring))
  have hmaps : MapsTo G s s := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    calc ‖G u - x₀‖
        = ‖(G u - G x₀) + (G x₀ - x₀)‖ := by congr 1; abel
      _ ≤ ‖G u - G x₀‖ + ‖G x₀ - x₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖u - x₀‖ + r / 2 :=
          add_le_add (hlips u hu x₀ (Metric.mem_closedBall_self hr.le)) hG0
      _ ≤ r := by linarith
  let K : ℝ≥0 := 1 / 2
  have hcontr : ContractingWith K (hmaps.restrict G s s) :=
    ⟨by norm_num [K], LipschitzWith.of_dist_le_mul fun u w ↦ by
      simpa only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm, K, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat] using hlips u.1 u.2 w.1 w.2⟩
  obtain ⟨x, hxs, hfix, _, _⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmaps (Metric.mem_closedBall_self hr.le) (edist_ne_top x₀ (G x₀))
  have hx_ball : ∀ k : Fin 18, |x k - x₀ k| ≤ r := fun k ↦
    (norm_le_pi_norm (x - x₀) k).trans (Metric.mem_closedBall.mp hxs)
  have hEx : E x = 0 := mulVec_eq_zero_of_right_approx_inv hright
    (sub_eq_self.mp (show x - M₀ *ᵥ E x = x from hfix))
  exact ⟨x, hx_ball, hEx, isStabilizingCoupledGARE_of_residual_zero A₁ A₂ B₁ C₁ C₂ C hC hγ hr
    hx_ball hP1_dom hP2_dom hBC hC₂ hΔ1_pos hoff12 hoff21 hEx⟩

end LinearAndGAREBridge

end Papers.arxiv_2311_14992
