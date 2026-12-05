module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Optimization.Control.QParameterization
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2307_04966.SystemDynamics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Tactic.Abel

/-!
# Youla Parameterization, Regret Benchmark, and DR-RO-MF Setup

Formalizes Sections II-C, II-D, and III (`sec::ROMF`, `sec::pb`, `eq::E1`–`eq::V`) of
`arXiv:2307.04966v1`:
- Causal controller space $\mathcal{K}$ (`Matrix.IsBlockLowerTriangular`), closed-loop feedback
  well-posedness, and the Youla parameterization bijection $E = K(I - JK)^{-1} \leftrightarrow
  K = (I + EJ)^{-1}E$ (`eq::E1`, `eq::controller`).
- Transfer matrix $T_K$, Gram matrices $T, U, S, V$, noncausal optimal Frobenius benchmark
  $E_0, K_0, T_{K_0}$ (`eq::E0`–`eq::V`), regret $R(K, w, v)$ (`eq::regret`) and symmetric regret
  matrix $\mathcal{C}_K$, and the RO-MF (`eq::ROMF`) and Wasserstein-2 DR-RO-MF (`eq::DROcost`)
  minimax problems.

## Main declarations

- `IsCausalController`, `youlaE`, `youlaK`, `isUnit_one_sub_mul_of_causal`,
  `isUnit_one_sub_causal_mul`, `isUnit_one_add_causal_mul`, `isCausalController_youlaE`,
  `isCausalController_youlaK`, `youlaK_youlaE`, `youlaE_youlaK`, `closedLoop_eq_youla`
- `transferOpOfYoula`, `transferOp`, `closedLoopCost`, `closedLoopCost_eq_quadForm`, `gramT`,
  `gramU`, `gramS`, `gramV`, `gramT_posDef`, `gramU_posDef`, `gramS_posDef`, `gramV_posDef`,
  `noncausalE0`, `noncausalK0`, `benchmarkTransferOp`, `transferOp_noncausalK0_eq_benchmark`,
  `regret`, `regretMat`, `isSymm_regretMat`, `isHermitian_regretMat`, `regret_eq_quadForm`,
  `roMfValue`, `wassersteinBall`, `drRoMfWorstCase`, `drRoMfWorstCase_eq_quadForm`, `drRoMfValue`

## Source correspondence

- `main.tex:118–152` (`eq::E1`, `eq::controller`): `IsCausalController`, `youlaE`, `youlaK`,
  `youlaK_youlaE`, `youlaE_youlaK`, `closedLoop_eq_youla`, `transferOp`, `closedLoopCost`.
- `main.tex:155–169` (`sec::ROMF`, `eq::regret`, `eq::ROMF`): `regret`, `roMfValue`.
- `main.tex:172–210` (`sec::pb`, `eq::DROcost`, `eq::E0`, `eq::T`, `eq::U`), `main.tex:220–230`
  (`eq::DROcost_v2`): `wassersteinBall`, `gramT`, `gramU`, `noncausalE0`, `noncausalK0`,
  `benchmarkTransferOp`, `regretMat`, `drRoMfWorstCase`, `drRoMfValue`.

## Formalization notes

- `main.tex:155` writes *"Given a noncausal controller $K_0 \in \mathcal{K}$"*, whereas
  $\mathcal{K}$ (`line 122`) denotes the space of causal controllers; $K_0$ is non-causal in
  general (disproved in `noncausalK0_not_causal_counterexample` in `FlightControl.lean`). Here
  `benchmarkTransferOp` follows `eq. (201)–(210)` directly via `noncausalE0`.
-/

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Causal Controllers and Youla Parameterization (`eq::E1`, `eq::controller`) -/

section YoulaParameterization

variable {N n m p : ℕ}

/-- The space $\mathcal{K} \subseteq \mathbb{R}^{Nm \times Np}$ of causal (block lower-triangular)
measurement-feedback controllers. -/
def IsCausalController (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) : Prop :=
  K.IsBlockLowerTriangular

theorem isCausalController_def (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    IsCausalController K = K.IsBlockLowerTriangular := rfl

@[simp, grind =]
theorem isCausalController_iff {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ} :
    IsCausalController K ↔ K.IsBlockLowerTriangular := Iff.rfl

/-- Youla parameter $E = K (I - J K)^{-1}$ (`eq::E1`). -/
def youlaE (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  K * (1 - J * K)⁻¹

theorem youlaE_def (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    youlaE J K = K * (1 - J * K)⁻¹ := rfl

/-- Controller recovery $K = (I + E J)^{-1} E$ (`eq::controller`). -/
def youlaK (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  (1 + E * J)⁻¹ * E

theorem youlaK_def (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    youlaK J E = (1 + E * J)⁻¹ * E := rfl

/-- For strictly causal $J$ and causal $K$, $I - J K$ is invertible. -/
theorem isUnit_one_sub_mul_of_causal {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : IsUnit (1 - J * K) :=
  (hJ.mul_left hK).isUnit_one_sub

/-- For strictly causal $J$ and causal $K$, $I - K J$ is invertible. -/
theorem isUnit_one_sub_causal_mul {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : IsUnit (1 - K * J) :=
  (hJ.mul_right hK).isUnit_one_sub

/-- For strictly causal $J$ and causal $E$, $I + E J$ is invertible. -/
theorem isUnit_one_add_causal_mul {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hE : IsCausalController E) : IsUnit (1 + E * J) :=
  (hJ.mul_right hE).isUnit_one_add

/-- Forward Youla map preserves causality ($E \in \mathcal{K}$). -/
theorem isCausalController_youlaE {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : IsCausalController (youlaE J K) :=
  hK.mul (hJ.mul_left hK).isBlockLowerTriangular_one_sub_inv

/-- Inverse Youla map preserves causality ($K \in \mathcal{K}$). -/
theorem isCausalController_youlaK {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hE : IsCausalController E) : IsCausalController (youlaK J E) :=
  (hJ.mul_right hE).isBlockLowerTriangular_one_add_inv.mul hE

/-- Push-through identity `(1 - K J) * (1 + E J) = 1` for `E = youlaE J K`. -/
theorem one_sub_mul_one_add_youlaE {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : (1 - K * J) * (1 + youlaE J K * J) = 1 := by
  set M := (1 - J * K)⁻¹
  have hdet : IsUnit (1 - J * K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_of_causal hJ hK)
  have hinv : (1 - J * K) * M = 1 := Matrix.mul_nonsing_inv _ hdet
  have hJM : M - J * K * M = 1 := by simpa [sub_mul, Matrix.one_mul] using hinv
  rw [youlaE_def, mul_add, Matrix.mul_one, sub_mul, Matrix.one_mul]
  have hrearr : K * M * J - K * J * (K * M * J) = K * (M - J * K * M) * J := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hrearr, hJM, Matrix.mul_one]
  abel

/-- Alternative form `youlaE J K = (1 - K J)⁻¹ K`. -/
theorem youlaE_eq_inv_mul {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : youlaE J K = (1 - K * J)⁻¹ * K := by
  have hdetL : IsUnit (1 - K * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_causal_mul hJ hK)
  have hdetR : IsUnit (1 - J * K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_of_causal hJ hK)
  have hcomm : (1 - K * J) * K = K * (1 - J * K) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc youlaE J K = 1 * (K * (1 - J * K)⁻¹) := (Matrix.one_mul _).symm
    _ = ((1 - K * J)⁻¹ * (1 - K * J)) * (K * (1 - J * K)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdetL]
    _ = (1 - K * J)⁻¹ * ((1 - K * J) * K) * (1 - J * K)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - K * J)⁻¹ * (K * (1 - J * K)) * (1 - J * K)⁻¹ := by rw [hcomm]
    _ = (1 - K * J)⁻¹ * K * ((1 - J * K) * (1 - J * K)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (1 - K * J)⁻¹ * K := by rw [Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one]

/-- Left-inverse Youla identity: `youlaK J (youlaE J K) = K` for causal `K`. -/
theorem youlaK_youlaE {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hK : IsCausalController K) : youlaK J (youlaE J K) = K := by
  have hE := isCausalController_youlaE hJ hK
  have hdetE : IsUnit (1 + youlaE J K * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_causal_mul hJ hE)
  have hinv_eq : (1 + youlaE J K * J)⁻¹ = 1 - K * J := by
    calc (1 + youlaE J K * J)⁻¹ = 1 * (1 + youlaE J K * J)⁻¹ := (Matrix.one_mul _).symm
      _ = ((1 - K * J) * (1 + youlaE J K * J)) * (1 + youlaE J K * J)⁻¹ := by
            rw [one_sub_mul_one_add_youlaE hJ hK]
      _ = (1 - K * J) * ((1 + youlaE J K * J) * (1 + youlaE J K * J)⁻¹) := Matrix.mul_assoc _ _ _
      _ = 1 - K * J := by rw [Matrix.mul_nonsing_inv _ hdetE, Matrix.mul_one]
  have hdetL : IsUnit (1 - K * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_causal_mul hJ hK)
  rw [youlaK_def, hinv_eq, youlaE_eq_inv_mul hJ hK, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mul]

/-- Right-inverse Youla identity: `youlaE J (youlaK J E) = E` for causal `E`. -/
theorem youlaE_youlaK {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular) {E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ}
    (hE : IsCausalController E) : youlaE J (youlaK J E) = E := by
  set K := youlaK J E
  have hK := isCausalController_youlaK hJ hE
  have hdetE : IsUnit (1 + E * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_causal_mul hJ hE)
  have h1mKJ : 1 - K * J = (1 + E * J)⁻¹ := by
    have hmul : (1 + E * J) * (1 - K * J) = 1 := by
      have hKJ : (1 + E * J) * (K * J) = E * J := by
        calc (1 + E * J) * (K * J)
            = ((1 + E * J) * (1 + E * J)⁻¹) * E * J := by
                simp only [K, youlaK_def, Matrix.mul_assoc]
          _ = E * J := by rw [Matrix.mul_nonsing_inv _ hdetE, Matrix.one_mul]
      rw [mul_sub, Matrix.mul_one, hKJ]
      abel
    calc 1 - K * J = ((1 + E * J)⁻¹ * (1 + E * J)) * (1 - K * J) := by
          rw [Matrix.nonsing_inv_mul _ hdetE, Matrix.one_mul]
      _ = (1 + E * J)⁻¹ * ((1 + E * J) * (1 - K * J)) := Matrix.mul_assoc _ _ _
      _ = (1 + E * J)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hinv_inv : (1 - K * J)⁻¹ = 1 + E * J := by
    have hdetK : IsUnit (1 - K * J).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_causal_mul hJ hK)
    calc (1 - K * J)⁻¹ = (1 - K * J)⁻¹ * ((1 - K * J) * (1 + E * J)) := by
          rw [h1mKJ, Matrix.nonsing_inv_mul _ hdetE, Matrix.mul_one]
      _ = ((1 - K * J)⁻¹ * (1 - K * J)) * (1 + E * J) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 + E * J := by rw [Matrix.nonsing_inv_mul _ hdetK, Matrix.one_mul]
  rw [youlaE_eq_inv_mul hJ hK, hinv_inv, youlaK_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdetE, Matrix.one_mul]

/-- Closed-loop measurement and control resolution (`eq. (125)`, `eq. (150)`): if $x = F u + G w$,
$y = J u + L w + v$, and $u = K y$ with $K$ causal and $J$ strictly causal, then
$y = (I - J K)^{-1} (L w + v)$, $u = E (L w + v)$, and $(x, u) = T_K (w, v)$. -/
theorem closedLoop_eq_youla {F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ}
    {G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ}
    {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ}
    (hJ : J.IsStrictBlockLowerTriangular)
    {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ} (hK : IsCausalController K)
    {w : Fin N × Fin n → ℝ} {v : Fin N × Fin p → ℝ}
    {x : Fin N × Fin n → ℝ} {u : Fin N × Fin m → ℝ} {y : Fin N × Fin p → ℝ}
    (hx : x = F *ᵥ u + G *ᵥ w) (hy : y = J *ᵥ u + L *ᵥ w + v) (hu : u = K *ᵥ y) :
    y = (1 - J * K)⁻¹ *ᵥ (L *ᵥ w + v) ∧
    u = youlaE J K *ᵥ (L *ᵥ w + v) ∧
    x = (F * youlaE J K * L + G) *ᵥ w + (F * youlaE J K) *ᵥ v ∧
    u = (youlaE J K * L) *ᵥ w + youlaE J K *ᵥ v := by
  have hdet : IsUnit (1 - J * K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_mul_of_causal hJ hK)
  have hlin : (1 - J * K) *ᵥ y = L *ᵥ w + v := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hu]
    calc y - J *ᵥ u = (J *ᵥ u + L *ᵥ w + v) - J *ᵥ u := by rw [hy]
      _ = L *ᵥ w + v := by abel
  have hy_sol : y = (1 - J * K)⁻¹ *ᵥ (L *ᵥ w + v) := by
    rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hu_sol : u = youlaE J K *ᵥ (L *ᵥ w + v) := by
    rw [hu, hy_sol, mulVec_mulVec, ← youlaE_def]
  have hx_sol : x = (F * youlaE J K * L + G) *ᵥ w + (F * youlaE J K) *ᵥ v := by
    rw [hx, hu_sol]
    simp only [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, add_mulVec]
    abel
  have hu_split : u = (youlaE J K * L) *ᵥ w + youlaE J K *ᵥ v := by
    rw [hu_sol, mulVec_add, mulVec_mulVec]
  exact ⟨hy_sol, hu_sol, hx_sol, hu_split⟩

end YoulaParameterization

/-! ### Transfer Operator, Noncausal Benchmark, Regret & DR-RO-MF (`eq::regret`–`eq::V`) -/

section RegretAndDrRoMf

variable {N n m p : ℕ}

/-- Transfer operator $T(E) = \begin{bmatrix} F E L + G & F E \\ E L & E \end{bmatrix}$ in
terms of the Youla parameter $E$ (`eq. (150)`). -/
def transferOpOfYoula (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (RespIdx N n m) (JointIdx N n p) ℝ :=
  Matrix.fromBlocks (F * E * L + G) (F * E) (E * L) E

theorem transferOpOfYoula_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    transferOpOfYoula F G L E = Matrix.fromBlocks (F * E * L + G) (F * E) (E * L) E := rfl

/-- Closed-loop transfer operator $T_K$ for controller $K$ (`eq. (150)`). -/
def transferOp (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (RespIdx N n m) (JointIdx N n p) ℝ :=
  transferOpOfYoula F G L (youlaE J K)

theorem transferOp_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    transferOp F G J L K = transferOpOfYoula F G L (youlaE J K) := rfl

/-- Closed-loop normalized LQG cost $J(K, w, v) = \|T_K [w; v]\|^2$. -/
def closedLoopCost (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) : ℝ :=
  ‖(transferOp F G J L K).toEuclideanLin (jointVec w v)‖ ^ 2

theorem closedLoopCost_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    closedLoopCost F G J L K w v = ‖(transferOp F G J L K).toEuclideanLin (jointVec w v)‖ ^ 2 :=
  rfl

/-- Closed-loop cost expressed as the quadratic form $[w; v]^T T_K^T T_K [w; v]$. -/
theorem closedLoopCost_eq_quadForm (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    closedLoopCost F G J L K w v =
      (jointVec w v).ofLp ⬝ᵥ
        ((transferOp F G J L K)ᵀ * transferOp F G J L K) *ᵥ (jointVec w v).ofLp := by
  rw [closedLoopCost_def, ← Matrix.inner_transpose_mul_self_toEuclideanLin,
    Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- Gram matrix $T = I + F^T F$ (`eq::T`). -/
def gramT (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  1 + Fᵀ * F

theorem gramT_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    gramT F = 1 + Fᵀ * F := rfl

/-- Gram matrix $U = I + L L^T$ (`eq::U`). -/
def gramU (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  1 + L * Lᵀ

theorem gramU_def (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    gramU L = 1 + L * Lᵀ := rfl

/-- Gram matrix $S = I + F F^T$ (`eq. (309)`). -/
def gramS (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  1 + F * Fᵀ

theorem gramS_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    gramS F = 1 + F * Fᵀ := rfl

/-- Gram matrix $V = I + L^T L$ (`eq::V`). -/
def gramV (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  1 + Lᵀ * L

theorem gramV_def (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    gramV L = 1 + Lᵀ * L := rfl

/-- Gram matrix $T = I + F^T F$ is strictly positive definite. -/
theorem gramT_posDef (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) : (gramT F).PosDef := by
  have hpsd : (Fᵀ * F).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self F
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- Gram matrix $U = I + L L^T$ is strictly positive definite. -/
theorem gramU_posDef (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) : (gramU L).PosDef := by
  have hpsd : (L * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- Gram matrix $S = I + F F^T$ is strictly positive definite. -/
theorem gramS_posDef (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) : (gramS F).PosDef := by
  have hpsd : (F * Fᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose F
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- Gram matrix $V = I + L^T L$ is strictly positive definite. -/
theorem gramV_posDef (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) : (gramV L).PosDef := by
  have hpsd : (Lᵀ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- Optimal noncausal Frobenius Youla parameter $E_0 = -T^{-1} F^T G L^T U^{-1}$ (`eq::E0`). -/
def noncausalE0 (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  -(gramT F)⁻¹ * Fᵀ * G * Lᵀ * (gramU L)⁻¹

theorem noncausalE0_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    noncausalE0 F G L = -(gramT F)⁻¹ * Fᵀ * G * Lᵀ * (gramU L)⁻¹ := rfl

/-- Optimal noncausal Frobenius controller $K_0 = (I + E_0 J)^{-1} E_0$ (`eq. (197)`). -/
def noncausalK0 (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  youlaK J (noncausalE0 F G L)

theorem noncausalK0_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    noncausalK0 F G J L = youlaK J (noncausalE0 F G L) := rfl

/-- Noncausal benchmark transfer operator $T_{K_0} = T(E_0)$ (`eq. (201)`). -/
def benchmarkTransferOp (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (RespIdx N n m) (JointIdx N n p) ℝ :=
  transferOpOfYoula F G L (noncausalE0 F G L)

theorem benchmarkTransferOp_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    benchmarkTransferOp F G L = transferOpOfYoula F G L (noncausalE0 F G L) := rfl

/-- Whenever $I + E_0 J$ is invertible, `transferOp F G J L (noncausalK0 F G J L)` agrees with
`benchmarkTransferOp F G L`. -/
theorem transferOp_noncausalK0_eq_benchmark (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (hunit : IsUnit (1 + noncausalE0 F G L * J)) :
    transferOp F G J L (noncausalK0 F G J L) = benchmarkTransferOp F G L := by
  have hdet : IsUnit (1 + noncausalE0 F G L * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hcomm : (1 - noncausalK0 F G J L * J) = (1 + noncausalE0 F G L * J)⁻¹ := by
    have hmul : (1 + noncausalE0 F G L * J) * (1 - noncausalK0 F G J L * J) = 1 := by
      have hKJ : (1 + noncausalE0 F G L * J) * (noncausalK0 F G J L * J) =
          noncausalE0 F G L * J := by
        calc (1 + noncausalE0 F G L * J) * (noncausalK0 F G J L * J)
            = ((1 + noncausalE0 F G L * J) * (1 + noncausalE0 F G L * J)⁻¹) *
                noncausalE0 F G L * J := by
                simp only [noncausalK0, youlaK_def, Matrix.mul_assoc]
          _ = noncausalE0 F G L * J := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      rw [mul_sub, Matrix.mul_one, hKJ]
      abel
    calc 1 - noncausalK0 F G J L * J
        = ((1 + noncausalE0 F G L * J)⁻¹ * (1 + noncausalE0 F G L * J)) *
            (1 - noncausalK0 F G J L * J) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 + noncausalE0 F G L * J)⁻¹ *
            ((1 + noncausalE0 F G L * J) * (1 - noncausalK0 F G J L * J)) := Matrix.mul_assoc _ _ _
      _ = (1 + noncausalE0 F G L * J)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hunitK : IsUnit (1 - noncausalK0 F G J L * J) := by
    rw [hcomm]
    exact Matrix.isUnit_nonsing_inv_iff.mpr hunit
  have hdetK : IsUnit (1 - noncausalK0 F G J L * J).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitK
  have hcomm2 : (1 - noncausalK0 F G J L * J) * noncausalK0 F G J L =
      noncausalK0 F G J L * (1 - J * noncausalK0 F G J L) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hdetR : IsUnit (1 - J * noncausalK0 F G J L).det := by
    have hconj : 1 - J * noncausalK0 F G J L = 1 + J * (-(noncausalK0 F G J L)) := by
      simp [sub_eq_add_neg, Matrix.mul_neg]
    have h1 := Matrix.det_one_add_mul_comm J (-(noncausalK0 F G J L))
    have h2 : 1 + (-(noncausalK0 F G J L)) * J = 1 - noncausalK0 F G J L * J := by
      simp [sub_eq_add_neg, Matrix.neg_mul]
    rw [hconj, h1, h2]
    exact hdetK
  have hinv_inv : (1 - noncausalK0 F G J L * J)⁻¹ = 1 + noncausalE0 F G L * J := by
    calc (1 - noncausalK0 F G J L * J)⁻¹
        = (1 - noncausalK0 F G J L * J)⁻¹ *
            ((1 - noncausalK0 F G J L * J) * (1 + noncausalE0 F G L * J)) := by
            rw [hcomm, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      _ = ((1 - noncausalK0 F G J L * J)⁻¹ * (1 - noncausalK0 F G J L * J)) *
            (1 + noncausalE0 F G L * J) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 + noncausalE0 F G L * J := by rw [Matrix.nonsing_inv_mul _ hdetK, Matrix.one_mul]
  have hE : youlaE J (noncausalK0 F G J L) = noncausalE0 F G L := by
    calc youlaE J (noncausalK0 F G J L)
        = (1 - noncausalK0 F G J L * J)⁻¹ *
            ((1 - noncausalK0 F G J L * J) * noncausalK0 F G J L) *
            (1 - J * noncausalK0 F G J L)⁻¹ := by
            rw [youlaE_def, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetK, Matrix.one_mul]
      _ = (1 - noncausalK0 F G J L * J)⁻¹ * noncausalK0 F G J L *
            ((1 - J * noncausalK0 F G J L) * (1 - J * noncausalK0 F G J L)⁻¹) := by
            rw [hcomm2]
            simp only [Matrix.mul_assoc]
      _ = (1 - noncausalK0 F G J L * J)⁻¹ * noncausalK0 F G J L := by
            rw [Matrix.mul_nonsing_inv _ hdetR, Matrix.mul_one]
      _ = noncausalE0 F G L := by
            rw [hinv_inv, noncausalK0, youlaK_def, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [transferOp_def, hE, benchmarkTransferOp_def]

/-- Regret $R(K, w, v) = J(K, w, v) - \|T_{K_0}[w; v]\|^2$ (`eq::regret`). -/
def regret (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) : ℝ :=
  closedLoopCost F G J L K w v -
    ‖(benchmarkTransferOp F G L).toEuclideanLin (jointVec w v)‖ ^ 2

theorem regret_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    regret F G J L K w v = closedLoopCost F G J L K w v -
      ‖(benchmarkTransferOp F G L).toEuclideanLin (jointVec w v)‖ ^ 2 := rfl

/-- Symmetric regret matrix $\mathcal{C}_K = T_K^T T_K - T_{K_0}^T T_{K_0}$ (`eq. (221)`). -/
def regretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (JointIdx N n p) (JointIdx N n p) ℝ :=
  (transferOp F G J L K)ᵀ * transferOp F G J L K -
    (benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L

theorem regretMat_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    regretMat F G J L K = (transferOp F G J L K)ᵀ * transferOp F G J L K -
      (benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L := rfl

/-- $\mathcal{C}_K$ is symmetric (`IsSymm` and `IsHermitian`). -/
theorem isSymm_regretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (regretMat F G J L K).IsSymm := by
  rw [regretMat_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- The regret matrix $\mathcal{C}_K$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_regretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (regretMat F G J L K).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_regretMat F G J L K)

/-- Regret equals the quadratic form of $\mathcal{C}_K$:
$R(K, w, v) = [w; v]^T \mathcal{C}_K [w; v]$. -/
theorem regret_eq_quadForm (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (w : EuclideanSpace ℝ (Fin N × Fin n)) (v : EuclideanSpace ℝ (Fin N × Fin p)) :
    regret F G J L K w v =
      (jointVec w v).ofLp ⬝ᵥ regretMat F G J L K *ᵥ (jointVec w v).ofLp := by
  rw [regret_def, closedLoopCost_eq_quadForm, regretMat_def, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  rw [← Matrix.inner_transpose_mul_self_toEuclideanLin,
    Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- Regret-optimal measurement-feedback (RO-MF) minimax objective (`eq::ROMF`):
$\inf_{K \in \mathcal{K}} \sup_{(w, v) \ne 0} \frac{R(K, w, v)}{\|w\|^2 + \|v\|^2}$. -/
def roMfValue (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) : ℝ :=
  sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧
    val = sSup { q : ℝ | ∃ (w : EuclideanSpace ℝ (Fin N × Fin n))
      (v : EuclideanSpace ℝ (Fin N × Fin p)),
      jointVec w v ≠ 0 ∧ q = regret F G J L K w v / (‖w‖ ^ 2 + ‖v‖ ^ 2) } }

theorem roMfValue_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    roMfValue F G J L = sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧
      val = sSup { q : ℝ | ∃ (w : EuclideanSpace ℝ (Fin N × Fin n))
        (v : EuclideanSpace ℝ (Fin N × Fin p)),
        jointVec w v ≠ 0 ∧ q = regret F G J L K w v / (‖w‖ ^ 2 + ‖v‖ ^ 2) } } := rfl

/-- Type-2 Wasserstein ambiguity ball $\mathcal{P} = \{P \in \mathcal{M}(\mathbb{R}^{N(n+p)})
\mid W_2(P_0, P) \le r\}$ (`eq. (191)`). -/
def wassersteinBall (P₀ : Measure (DistSpace N n p)) (r : ℝ) : Set (Measure (DistSpace N n p)) :=
  ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r

theorem wassersteinBall_def (P₀ : Measure (DistSpace N n p)) (r : ℝ) :
    wassersteinBall P₀ r = ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r := rfl

@[simp, grind =]
theorem mem_wassersteinBall_iff {P₀ P : Measure (DistSpace N n p)} {r : ℝ} :
    P ∈ wassersteinBall P₀ r ↔
      IsProbabilityMeasure P ∧ TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r := by
  rw [wassersteinBall_def, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  simp

/-- Symmetric characterization of membership in `wassersteinBall P₀ r` with `W₂(P₀, P) ≤ r`. -/
theorem mem_wassersteinBall_iff_comm {P₀ P : Measure (DistSpace N n p)} {r : ℝ} :
    P ∈ wassersteinBall P₀ r ↔
      IsProbabilityMeasure P ∧ TauCeti.wassersteinEDist 2 P₀ P ≤ ENNReal.ofReal r := by
  rw [mem_wassersteinBall_iff, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Worst-case expected regret for a given controller $K$ over the Wasserstein-2 ball
$\mathcal{P}$: $\sup_{P \in \mathcal{P}} \mathbb{E}_P[R(K, w, v)]$. -/
def drRoMfWorstCase (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) : ℝ :=
  sSup { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
    val = ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P }

theorem drRoMfWorstCase_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    drRoMfWorstCase F G J L P₀ r K =
      sSup { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
        val = ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P } := rfl

/-- Equivalent quadratic-form expression for `drRoMfWorstCase` (`eq::DROcost_v2`). -/
theorem drRoMfWorstCase_eq_quadForm (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    drRoMfWorstCase F G J L P₀ r K =
      sSup { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
        val = ∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P } := by
  rw [drRoMfWorstCase_def]
  congr 1
  ext val
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  have hpt : (fun z : DistSpace N n p ↦ regret F G J L K (jointFst z) (jointSnd z)) =
      fun z : DistSpace N n p ↦ z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp := by
    funext z
    rw [regret_eq_quadForm, jointVec_jointFst_jointSnd]
  rw [hpt]

/-- Distributionally robust regret-optimal control under measurement feedback (DR-RO-MF)
(`eq::DROcost`, `eq::DROcost_v2`): $\inf_{K \in \mathcal{K}} \sup_{P \in \mathcal{P}}
\mathbb{E}_P[R(K, w, v)]$. -/
def drRoMfValue (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K }

theorem drRoMfValue_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (P₀ : Measure (DistSpace N n p)) (r : ℝ) :
    drRoMfValue F G J L P₀ r = sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K } := rfl

end RegretAndDrRoMf

end

end Papers.arxiv_2307_04966
